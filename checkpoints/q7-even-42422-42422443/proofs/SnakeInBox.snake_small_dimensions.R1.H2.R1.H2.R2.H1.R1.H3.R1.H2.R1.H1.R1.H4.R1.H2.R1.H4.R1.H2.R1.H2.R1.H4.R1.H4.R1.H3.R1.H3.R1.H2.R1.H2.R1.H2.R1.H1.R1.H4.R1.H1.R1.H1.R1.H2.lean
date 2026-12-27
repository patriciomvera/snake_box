import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s32931 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3260753) (lf 8560226106682844512324) (lf 286725)) (node (lf 1384489) (lf 981879282807193644) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 1022408384407977998) (lf 14564270277) (lf 14564270277)) (node (lf 1049465172316979368) (lf 7010483405318030360596) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1812045835) (lf 3391869) (lf 1812045835) (lf 1812045835)) (node (lf 855780697633505422) (lf 9371972909123995729972) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1080978823225868432) (lf 137999447457824) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 13577312605488510992464) (lf 828744800982728726) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3556941843) (lf 638983) (lf 3556941843) (lf 3556941843)) (node (lf 31339772698647) (lf 139652607492186) (lf 31339772698647) (lf 31339772698647)) (node (lf 103972048137830297584074776) (lf 1022431477910601798) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114783975) (lf 7969822190140798730272) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214813711) (lf 119855693889626) (lf 2214813711) (lf 2214813711)) (node (lf 4228325425) (lf 1144040757645852750) (lf 4228325425) (lf 4228325425)) (node (lf 15101206689) (lf 6936669404126758780942) (lf 15101206689) (lf 15101206689)) (node (lf 3293453) (lf 855780692398161968) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3440987) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 9298167914032467279916) (lf 12416524453) (lf 12416524453)) (node (lf 14698504331) (lf 1022405086275698708) (lf 14698504331) (lf 14698504331)) (node (lf 1941707) (lf 7674674278363839266836) (lf 1941707) (lf 1941707))) (node (node (lf 11611021453) (lf 810742499852582956) (lf 11611021453) (lf 11611021453)) (node (lf 132503030833321) (lf 138550679928886) (lf 132503030833321) (lf 132503030833321)) (node (lf 5973368853) (lf 1022435873809694758) (lf 5973368853) (lf 5973368853)) (node (lf 8892402629997261095088) (lf 936831192039817238) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7896026202252887867526) (lf 1089656) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642742935) (lf 16107110512) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066955) (lf 127558583386204) (lf 122610245066955) (lf 122610245066955)) (node (lf 2089211) (lf 7969876233336327274528) (lf 2089211) (lf 2089211))) (node (node (lf 15100813465) (lf 125353252028516) (lf 15100813465) (lf 15100813465)) (node (lf 13624729795) (lf 1026940569861783642) (lf 13624729795) (lf 13624729795)) (node (lf 134705812644005) (lf 6789149494732342476814) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178789) (lf 7969840217733447778360) (lf 3178789) (lf 3178789)))) (node (node (node (lf 188423) (lf 3359079) (lf 188423) (lf 188423)) (node (lf 33538393350157) (lf 119858847760436) (lf 33538393350157) (lf 33538393350157)) (node (lf 1062963875027697860) (lf 1022431474689376278) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8389501029) (lf 999913476418306068) (lf 8389501029) (lf 8389501029))) (node (node (lf 5435957261) (lf 1135001672419213319) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 117661435084876) (lf 1482805) (lf 1482805)) (node (lf 12618104419007622332438) (lf 846777893270290488) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056419) (lf 999895884634652698) (lf 2056419) (lf 2056419))) (node (node (lf 12416393367) (lf 1035940073541779532) (lf 12416393367) (lf 12416393367)) (node (lf 8120639529) (lf 8486484170782192386124) (lf 8120639529) (lf 8120639529)) (node (lf 8389402717) (lf 999887087601975308) (lf 8389402717) (lf 8389402717)) (node (lf 1720444884832141374) (lf 7231952429390097743908) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 88255274378863047984037892) (lf 138546787581959) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026932878649892996) (lf 9298194966416557129828) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870068535266394310) (lf 7010609502809062080526) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424565) (lf 122058139467832) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1253511) (lf 3359091) (lf 1253511) (lf 1253511)) (node (lf 8707709974640019669132) (lf 1026919677798498356) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192783) (lf 1022407286104293408) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 7674566193072293806102) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 1144013270459334708) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 16912449614) (lf 103916265447573) (lf 103916265447573)) (node (lf 8191327264458147414166) (lf 1130507972691607612) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958517) (lf 7305649331493499338784) (lf 958517) (lf 958517))) (node (node (lf 10805797005) (lf 8926462030) (lf 10805797005) (lf 10805797005)) (node (lf 1423205656064065580) (lf 1135019264605880396) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 53332555735073) (lf 7010429358823966933006) (lf 53332555735073) (lf 53332555735073)) (node (lf 16913400032) (lf 999917875672842278) (lf 16913400032) (lf 16913400032))) (node (node (lf 8412526040113556504708) (lf 123156845821996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 1022413881831981068) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 972855591012335630) (lf 66527500738633) (lf 66527500738633)) (node (lf 3547567) (lf 972880879779774524) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3424597) (lf 999913479773749318) (lf 286739)) (node (lf 7046766631) (lf 1144008871808450604) (lf 7046766631) (lf 7046766631)) (node (lf 15638143177) (lf 1022420479036063758) (lf 15638143177) (lf 15638143177)) (node (lf 893027) (lf 7969714097152671875092) (lf 893027) (lf 893027))) (node (node (lf 10403045515) (lf 3506557) (lf 10403045515) (lf 10403045515)) (node (lf 1071961176731336846) (lf 9298239976024551850036) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1728595) (lf 1022413883442593828) (lf 1728595) (lf 1728595)) (node (lf 13577312604388730732592) (lf 846759199492243478) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12147925139) (lf 14630821978) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730989123407855638) (lf 15033368672) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008925627905540248) (lf 1044959921408114758) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16577781943) (lf 7305757417884556427296) (lf 16577781943) (lf 16577781943))) (node (node (lf 4228128783) (lf 1144034161180262490) (lf 4228128783) (lf 4228128783)) (node (lf 4094107681) (lf 8486511197877514797142) (lf 4094107681) (lf 4094107681)) (node (lf 843875) (lf 693632414114856974) (lf 843875) (lf 843875)) (node (lf 3195157) (lf 999906881227489328) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 9371981911925203976236) (lf 15637881001) (lf 15637881001)) (node (lf 44535388872717) (lf 1022418280415428628) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958059) (lf 7231970434992514236436) (lf 1958059) (lf 1958059))) (node (node (lf 1171471) (lf 11543814188) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 100063611830326) (lf 3691421747) (lf 3691421747)) (node (lf 6241853461) (lf 1022420481317765168) (lf 6241853461) (lf 6241853461)) (node (lf 974899) (lf 1044957169407819798) (lf 974899) (lf 974899))) (node (node (lf 1677910037) (lf 16912523388) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925142) (lf 17046683768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331868874) (lf 6493920523659648335884) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 14020088513050675347548) (lf 891800693324169248) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2617548835) (lf 1144039658738401380) (lf 2617548835) (lf 2617548835)) (node (lf 6778560579) (lf 9298239996915272777818) (lf 6778560579) (lf 6778560579)) (node (lf 9003074085041039229124) (lf 7674593210272011567118) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309861) (lf 7969849224932702535736) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1237127) (lf 3506535) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651596) (lf 131953475846196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062962225558880396) (lf 1044959918186889238) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389500973) (lf 6493947550754970746902) (lf 8389500973) (lf 8389500973))) (node (node (lf 9731956877) (lf 12080685108) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286629) (lf 126457528238156) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110881991) (lf 1022424879901212728) (lf 122610110881991) (lf 122610110881991)) (node (lf 1728691) (lf 7010609509406131847194) (lf 1728691) (lf 1728691))) (node (node (lf 14563877013) (lf 1135019265344110668) (lf 14563877013) (lf 14563877013)) (node (lf 101717107974297) (lf 8412724216084984234060) (lf 101717107974297) (lf 101717107974297)) (node (lf 140202833862875) (lf 792710506405560332) (lf 140202833862875) (lf 140202833862875)) (node (lf 17114783935) (lf 7674692301558441803812) (lf 17114783935) (lf 17114783935))) (node (node (lf 99517145063587) (lf 1144052852877934716) (lf 99517145063587) (lf 99517145063587)) (node (lf 56630687899719) (lf 1144039658134372452) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870067985174806694) (lf 8560136005003482988558) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408183) (lf 7305766440476973973564) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1253509) (lf 3539315) (lf 1253509) (lf 1253509)) (node (lf 11879669903) (lf 1135006070466002996) (lf 11879669903) (lf 11879669903)) (node (lf 101553901283135817486237712) (lf 1022418281220735008) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523735143) (lf 8560009908611962896406) (lf 8523735143) (lf 8523735143))) (node (node (lf 3422773267) (lf 100064484245558) (lf 3422773267) (lf 3422773267)) (node (lf 134702591025301) (lf 125358687682646) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 124807186972732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 138554908639412) (lf 7969741125347505913888) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 12684845197) (lf 981902375571374166) (lf 12684845197) (lf 12684845197)) (node (lf 16980091053) (lf 117655797940302) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401323032608) (lf 5903633721598635327502) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3514795) (lf 7674674293757002055728) (lf 3514795) (lf 3514795))) (node (node (lf 10847144904496058220550) (lf 11543707692) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047028807) (lf 1022425976460066828) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205487591464) (lf 5903633724897170210836) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3211591) (lf 999907981678657598) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 972891874896052304) (lf 1204357)) (node (lf 3825606697) (lf 9298122878036193493036) (lf 3825606697) (lf 3825606697)) (node (lf 6107537483) (lf 1022431474152505358) (lf 6107537483) (lf 6107537483)) (node (lf 909387) (lf 7010501419716539875348) (lf 909387) (lf 909387))) (node (node (lf 13624369291) (lf 3408255) (lf 13624369291) (lf 13624369291)) (node (lf 3288702993) (lf 12214452278) (lf 3288702993) (lf 3288702993)) (node (lf 14698602707) (lf 1022431475628900388) (lf 14698602707) (lf 14698602707)) (node (lf 16175177961) (lf 855766398747000854) (lf 16175177961) (lf 16175177961))) (node (node (lf 5838675991) (lf 15033491552) (lf 5838675991) (lf 5838675991)) (node (lf 105015777091751) (lf 131956697071716) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159866572952) (lf 1044959922079203408) (lf 123159866572952) (lf 123159866572952)) (node (lf 13872496543863466164280) (lf 999902482107170848) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4228046863) (lf 1035951068658057312) (lf 4228046863) (lf 4228046863)) (node (lf 1441185969646010400) (lf 1026938370838528086) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1859747) (lf 6936696425724523053070) (lf 1859747) (lf 1859747)) (node (lf 3326229) (lf 999913478297354288) (lf 3326229) (lf 3326229)))) (node (node (node (lf 303109) (lf 3473761) (lf 303109) (lf 303109)) (node (lf 11611234467) (lf 100067638165556) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114947140) (lf 1022431474555158548) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056363) (lf 999902481301864468) (lf 2056363) (lf 2056363))) (node (node (lf 79174434898054) (lf 963864887317676076) (lf 79174434898054) (lf 79174434898054)) (node (lf 3691405331) (lf 9298140897932261146678) (lf 3691405331) (lf 3691405331)) (node (lf 12544308438262711205908) (lf 1022425978875985968) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 2023669) (lf 7010483408616565243930) (lf 2023669) (lf 2023669))) (node (node (lf 2214797333) (lf 17046741118) (lf 2214797333) (lf 2214797333)) (node (lf 1515577) (lf 1035940071326990412) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 999881590043754508) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852565098911132447113276) (lf 972865486616985632) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11476967587) (lf 126451891093511) (lf 11476967587) (lf 11476967587)) (node (lf 97926681079912863791333380) (lf 8855464099248444571744) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074083391570215076) (lf 6936768483318561112078) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309863) (lf 7969876246530466807864) (lf 3309863) (lf 3309863)))) (node (node (node (lf 204817) (lf 3457387) (lf 204817) (lf 204817)) (node (lf 97318390243469) (lf 918833285265195060) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920481182758551622) (lf 1022418280818081818) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175177933) (lf 7969687076654419230742) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805715085) (lf 963869285364187188) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025198314593337380) (lf 139651667968076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441649815) (lf 972878682836893752) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131109) (lf 855768597770256410) (lf 8121131109) (lf 8121131109))) (node (node (lf 7969822190145161576596) (lf 119855827861582) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 833265998702641304) (lf 8855464088253328293964) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123160269373654) (lf 7231979437793722482700) (lf 123160269373654) (lf 123160269373654)) (node (lf 9408965512754617893054) (lf 972867685640241188) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125906229436579) (lf 8043591158634331406380) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217785703672605851654) (lf 124807724097604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 999903580410855438) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244349) (lf 999903583497863228) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1384593) (lf 3424633) (lf 1384593) (lf 1384593)) (node (lf 12819243151) (lf 9298122882434240004148) (lf 12819243151) (lf 12819243151)) (node (lf 132505178579145) (lf 1130507970812559392) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114734831) (lf 6789194535126662774806) (lf 17114734831) (lf 17114734831))) (node (node (lf 14161191059) (lf 1026920779659116598) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 138552827412566) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120901719) (lf 124807321190462) (lf 8120901719) (lf 8120901719)) (node (lf 8121147479) (lf 7674638256163890004000) (lf 8121147479) (lf 8121147479))) (node (node (lf 12684796045) (lf 1035945571099918422) (lf 12684796045) (lf 12684796045)) (node (lf 8523341879) (lf 1135026961187029070) (lf 8523341879) (lf 8523341879)) (node (lf 15101321433) (lf 7010438366023221690382) (lf 15101321433) (lf 15101321433)) (node (lf 3211529) (lf 8560118009296671146032) (lf 3211529) (lf 3211529))) (node (node (lf 100616656707747) (lf 8043699245025388494892) (lf 100616656707747) (lf 100616656707747)) (node (lf 5973352521) (lf 124809469067276) (lf 5973352521) (lf 5973352521)) (node (lf 128108608659625) (lf 7674521155976508391444) (lf 128108608659625) (lf 128108608659625)) (node (lf 3440973) (lf 972881979291402302) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335431) (lf 3277145) (lf 122060286951512) (lf 1335431)) (node (lf 11879653543) (lf 9298140892434703007788) (lf 11879653543) (lf 11879653543)) (node (lf 13758980291) (lf 124809469083662) (lf 13758980291) (lf 13758980291)) (node (lf 109412288176133264657432618) (lf 7010555462912068419604) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9887797121270128132100) (lf 3539327) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11879686289) (lf 125356540198966) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 1044959919126413348) (lf 14698569875) (lf 14698569875)) (node (lf 16175145169) (lf 999906879482658838) (lf 16175145169) (lf 16175145169))) (node (node (lf 118209782161559) (lf 16107044869) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669479) (lf 131956831289446) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765696388745191374874) (lf 1044959922616074328) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1024123) (lf 855771896305139744) (lf 1024123) (lf 1024123))) (node (node (lf 1318945) (lf 1144037459715145824) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 8486511200076538052698) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 720654011879129102) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326231) (lf 1044931877553274928) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1351813) (lf 3391845) (lf 1351813) (lf 1351813)) (node (lf 1417261) (lf 9297978767246163886132) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1022401787874983958) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194661) (lf 882786896999645204) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473615) (lf 1035922481221517356) (lf 3288473615) (lf 3288473615)) (node (lf 12148170899) (lf 1035927977907241014) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 124809469362224) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007219) (lf 6789194537325686030362) (lf 2007219) (lf 2007219))) (node (node (lf 5972959257) (lf 963882479503720524) (lf 5972959257) (lf 5972959257)) (node (lf 8120639543) (lf 8486466156383682871372) (lf 8120639543) (lf 8120639543)) (node (lf 6241869901) (lf 7010483400919983849484) (lf 6241869901) (lf 6241869901)) (node (lf 1139548161054703804) (lf 1044957170078908448) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1351717) (lf 1144040758250029158) (lf 1351717) (lf 1351717)) (node (lf 918844288368394372) (lf 9298194964217533874272) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563847118798918) (lf 6936804512115580141582) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309873) (lf 936849883737489464) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598041) (lf 3441009) (lf 598041) (lf 598041)) (node (lf 6936768500368374268044) (lf 9298077846437966217268) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 1022431474957811738) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 6493974572352735019030) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027071633) (lf 1035926879402246196) (lf 14027071633) (lf 14027071633)) (node (lf 103916265447603) (lf 15301640270) (lf 103916265447603) (lf 103916265447603)) (node (lf 122609976533143) (lf 138001058070584) (lf 122609976533143) (lf 122609976533143)) (node (lf 1024117) (lf 122056126201882) (lf 1024117) (lf 1024117))) (node (node (lf 14698111123) (lf 126452763508814) (lf 14698111123) (lf 14698111123)) (node (lf 4094074925) (lf 8855473095452583051340) (lf 4094074925) (lf 4094074925)) (node (lf 139652943790294) (lf 972854491500707852) (lf 139652943790294) (lf 139652943790294)) (node (lf 16980517089) (lf 7010609516003201613862) (lf 16980517089) (lf 16980517089))) (node (node (lf 125906229502117) (lf 112161729380396) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035937878814244998) (lf 1022401787203895308) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500755017) (lf 891790797719519246) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440961) (lf 999907981544439868) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1646761) (lf 3539321) (lf 1646761) (lf 1646761)) (node (lf 12819193999) (lf 8855446060660679245876) (lf 12819193999) (lf 12819193999)) (node (lf 132506252353737) (lf 1022431475360464928) (lf 132506252353737) (lf 132506252353737)) (node (lf 2089199) (lf 999895884366217238) (lf 2089199) (lf 2089199))) (node (node (lf 12013756563) (lf 1135007169977434117) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 126458467762266) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120967257) (lf 1022435875822960708) (lf 8120967257) (lf 8120967257)) (node (lf 8523800631) (lf 6936804522011184791584) (lf 8523800631) (lf 8523800631))) (node (node (lf 103364831690892) (lf 1135024762902249558) (lf 103364831690892) (lf 103364831690892)) (node (lf 17047216310) (lf 1080989262411497550) (lf 17047216310) (lf 17047216310)) (node (lf 15101321377) (lf 675618015605342222) (lf 15101321377) (lf 15101321377)) (node (lf 3326217) (lf 999902483180912688) (lf 3326217) (lf 3326217))) (node (node (lf 15503515811) (lf 918828890037256236) (lf 15503515811) (lf 15503515811)) (node (lf 14027399367) (lf 1022401787338113038) (lf 14027399367) (lf 14027399367)) (node (lf 132506789388457) (lf 6051252713483388846100) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490127) (lf 999907982081310788) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 155655) (lf 3342673) (lf 972885277826285636) (lf 155655)) (node (lf 2751782949) (lf 1008900880974069804) (lf 2751782949) (lf 2751782949)) (node (lf 15638012101) (lf 1130494775464869902) (lf 15638012101) (lf 15638012101)) (node (lf 1080992019110232232) (lf 7231844334202947633172) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1812062219) (lf 3416479) (lf 1812062219) (lf 1812062219)) (node (lf 1071961176731369638) (lf 8855473082258443518004) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1080987069898653840) (lf 124809469231136) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 13577312605488510992432) (lf 999900282412793878) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3556974613) (lf 1105998) (lf 3556974613) (lf 3556974613)) (node (lf 65424767508519) (lf 125359358771296) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709622509769) (lf 1022435875957178438) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114783959) (lf 828750298540867616) (lf 17114783959) (lf 17114783959))) (node (node (lf 4228128795) (lf 119855828107354) (lf 4228128795) (lf 4228128795)) (node (lf 4228325409) (lf 1135039055815114830) (lf 4228325409) (lf 4228325409)) (node (lf 1013431976446263456) (lf 7010456380421731205134) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326221) (lf 999903582692556848) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3473755) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 9371954890327439704108) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 1022407285298987028) (lf 1679437) (lf 1679437)) (node (lf 1941675) (lf 7969822183543728963604) (lf 1941675) (lf 1941675))) (node (node (lf 13758505101) (lf 810742499986800684) (lf 13758505101) (lf 13758505101)) (node (lf 132503030833297) (lf 139650191573046) (lf 132503030833297) (lf 132503030833297)) (node (lf 6241804357) (lf 124805710577702) (lf 6241804357) (lf 6241804357)) (node (lf 974965) (lf 999913476552523798) (lf 974965) (lf 974965))) (node (node (lf 963870386017198214) (lf 983047) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 135802505322663) (lf 138554572243056) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066907) (lf 138004279394396) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056411) (lf 882793494069411872) (lf 2056411) (lf 2056411))) (node (node (lf 15100813457) (lf 125353386246244) (lf 15100813457) (lf 15100813457)) (node (lf 14161600707) (lf 9298185953719744233562) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 6936723447322287325198) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195173) (lf 846777891189915704) (lf 3195173) (lf 3195173)))) (node (node (node (lf 319495) (lf 3408231) (lf 319495) (lf 319495)) (node (lf 33538124849165) (lf 123157382692916) (lf 33538124849165) (lf 33538124849165)) (node (lf 936861435992506508) (lf 1022435872735952918) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7315693645) (lf 999917874464882708) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288604689) (lf 1144008872412823596) (lf 3288604689) (lf 3288604689)) (node (lf 31339638579237) (lf 119860458373196) (lf 31339638579237) (lf 31339638579237)) (node (lf 122610110882003) (lf 855785090914435128) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056403) (lf 7969822186842263846938) (lf 2056403) (lf 2056403))) (node (node (lf 14563877015) (lf 1080976069815566412) (lf 14563877015) (lf 14563877015)) (node (lf 8120639513) (lf 981896877006602316) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057741) (lf 7010501415318493364236) (lf 68725987057741) (lf 68725987057741)) (node (lf 1720444884832075838) (lf 7674674287159932289060) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 88255274414891845003001860) (lf 138547525812344) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 9371981942711529554020) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 7674692289463813898254) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473717) (lf 1044936275599786040) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1384583) (lf 3391859) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488437388) (lf 1035926877187457076) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192781) (lf 1022408385615937568) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211047) (lf 7969714098252183502870) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812111379) (lf 12214902838) (lf 1812111379) (lf 1812111379)) (node (lf 134702859493557) (lf 17046683726) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798002144061571222) (lf 1022424880169648188) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549861) (lf 6494001599448057430048) (lf 16980549861) (lf 16980549861))) (node (node (lf 12684894363) (lf 9060679758) (lf 12684894363) (lf 12684894363)) (node (lf 12685058221) (lf 1144026463994839116) (lf 12685058221) (lf 12685058221)) (node (lf 53332287299617) (lf 7674512145478718750734) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162371) (lf 6936804530807277813808) (lf 3162371) (lf 3162371))) (node (node (lf 8412526040113757855876) (lf 125355869110316) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4899528773) (lf 1022418279878557708) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642313) (lf 999917874062229518) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227973) (lf 999917877149237308) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548899) (lf 3473749) (lf 999917877820325958) (lf 548899)) (node (lf 3288670245) (lf 8043744281021662281772) (lf 3288670245) (lf 3288670245)) (node (lf 8560262142083443769540) (lf 1022421578547707918) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 893003) (lf 720657310414012436) (lf 893003) (lf 893003))) (node (node (lf 11476787339) (lf 3539325) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176328683662) (lf 1135006070466347060) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 712787) (lf 1022418281489170468) (lf 712787) (lf 712787)) (node (lf 16175194345) (lf 999902481436082198) (lf 16175194345) (lf 16175194345))) (node (node (lf 12147957909) (lf 14630838362) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730989123407757334) (lf 138553498501216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123159866687640) (lf 1022435876628267088) (lf 123159866687640) (lf 123159866687640)) (node (lf 16577650871) (lf 7674692299359418548256) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812127759) (lf 1026943869269082208) (lf 1812127759) (lf 1812127759)) (node (lf 4094042145) (lf 8855446079352376918102) (lf 4094042145) (lf 4094042145)) (node (lf 1876195) (lf 999883789201260558) (lf 1876195) (lf 1876195)) (node (lf 3227925) (lf 999907980739133488) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 1135001672419835948) (lf 1400875) (lf 1400875)) (node (lf 59929625501773) (lf 1022420479438716948) (lf 59929625501773) (lf 59929625501773)) (node (lf 1859787) (lf 7674692292762348781588) (lf 1859787) (lf 1859787))) (node (node (lf 5301739535) (lf 11543085063) (lf 5301739535) (lf 5301739535)) (node (lf 3557187619) (lf 1135007169977630774) (lf 3557187619) (lf 3557187619)) (node (lf 5973254165) (lf 1130506872374657072) (lf 5973254165) (lf 5973254165)) (node (lf 811059) (lf 6051252716781923729434) (lf 811059) (lf 811059))) (node (node (lf 2214797335) (lf 16912449543) (lf 2214797335) (lf 2214797335)) (node (lf 9076626847213796245654) (lf 139654889193596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126021967331868826) (lf 7969660049559096819724) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 14020088513050675347516) (lf 999907979665391648) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2886000675) (lf 1080990363332509798) (lf 2886000675) (lf 2886000675)) (node (lf 5167980613) (lf 1135026961187274842) (lf 5167980613) (lf 5167980613)) (node (lf 9003074085041039229092) (lf 7969741115451901263886) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162407) (lf 855785090444673080) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1368199) (lf 3309929) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307602444) (lf 12080578612) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1062963875027648652) (lf 1022405086678351898) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7315497005) (lf 6936669408524805292054) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715087) (lf 12080701492) (lf 10805715087) (lf 10805715087)) (node (lf 33538930286613) (lf 131955086458956) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653084887) (lf 1022431476971077688) (lf 135804653084887) (lf 135804653084887)) (node (lf 9224480056518695862450) (lf 846761398515499034) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416458905) (lf 1144026464598868044) (lf 12416458905) (lf 12416458905)) (node (lf 833265998702641304) (lf 9298167931624653324364) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 140202833862871) (lf 7231952416195958210572) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114718431) (lf 846766896073637924) (lf 17114718431) (lf 17114718431))) (node (node (lf 125905424130211) (lf 98967589650476) (lf 125905424130211) (lf 125905424130211)) (node (lf 56630151012419) (lf 9298240003512342544486) (lf 56630151012419) (lf 56630151012419)) (node (lf 1908841) (lf 7674701296663068655630) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 7674701321951836094524) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1384581) (lf 3252619) (lf 1384581) (lf 1384581)) (node (lf 12819243175) (lf 1144013269854961716) (lf 12819243175) (lf 12819243175)) (node (lf 101553901350691461298454544) (lf 1022420480244023328) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7449927759) (lf 6789149499130388987926) (lf 7449927759) (lf 7449927759))) (node (node (lf 10134659219) (lf 100064618463286) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 126458199326806) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 1022424880303865918) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 6789194540624220913696) (lf 2023543) (lf 2023543))) (node (node (lf 10805747853) (lf 1026938371710943318) (lf 10805747853) (lf 10805747853)) (node (lf 138551150149804) (lf 1135024762163740750) (lf 138551150149804) (lf 138551150149804)) (node (lf 1585320401054597152) (lf 6124994650483552600078) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3547567) (lf 7969822198936891752496) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120682653817520134) (lf 138550008840236) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416069) (lf 1022431474018287628) (lf 5436416069) (lf 5436416069)) (node (lf 108807751488355205353373736) (lf 6493929535256949604372) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3293511) (lf 7969930293024530235454) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3473751) (lf 999917878491414608) (lf 1597573)) (node (lf 7046832169) (lf 8265123224305089069100) (lf 7046832169) (lf 7046832169)) (node (lf 6107553867) (lf 1022435872199081998) (lf 6107553867) (lf 6107553867)) (node (lf 909355) (lf 7674584206371291693076) (lf 909355) (lf 909355))) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 7583703085) (lf 117659958689846) (lf 7583703085) (lf 7583703085)) (node (lf 14430134467) (lf 1022435873675477028) (lf 14430134467) (lf 14430134467)) (node (lf 16175177937) (lf 999903580947726358) (lf 16175177937) (lf 16175177937))) (node (node (lf 5838921751) (lf 15301910628) (lf 5838921751) (lf 5838921751)) (node (lf 105015777091735) (lf 15301804132) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 124809066020952) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466033208) (lf 8560136014899087638560) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1288063580436119574) (lf 1080987064797626464) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 1441185969645944864) (lf 9298239994716249522262) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1876069) (lf 7010483402019495477262) (lf 1876069) (lf 1876069)) (node (lf 3162391) (lf 972874282710007856) (lf 3162391) (lf 3162391)))) (node (node (node (lf 565253) (lf 3490145) (lf 565253) (lf 565253)) (node (lf 11611234443) (lf 819754093462863924) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 1022435872601735188) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1663147) (lf 999903580813508628) (lf 1663147) (lf 1663147))) (node (node (lf 1187857) (lf 981879282806915077) (lf 1187857) (lf 1187857)) (node (lf 11289650596080848748562) (lf 8855446061760190873654) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 12544308436063285182484) (lf 1022431476434206768) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 2056437) (lf 7969714100451206758426) (lf 2056437) (lf 2056437))) (node (node (lf 3825410069) (lf 17046683655) (lf 3825410069) (lf 3825410069)) (node (lf 3825655861) (lf 112158239735884) (lf 3825655861) (lf 3825655861)) (node (lf 6510321755) (lf 6051252709085342334988) (lf 6510321755) (lf 6510321755)) (node (lf 14020088509751603462204) (lf 999917875270189088) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 12013838499) (lf 126452897874022) (lf 12013838499) (lf 12013838499)) (node (lf 112713432342723) (lf 9298185957018279116896) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892455) (lf 7010555459613533536270) (lf 1892455) (lf 1892455)) (node (lf 3375405) (lf 882806688208945208) (lf 3375405) (lf 3375405)))) (node (node (node (lf 335889) (lf 3285391) (lf 335889) (lf 335889)) (node (lf 103915728511117) (lf 8043699249423435006004) (lf 103915728511117) (lf 103915728511117)) (node (lf 12322920481182758551566) (lf 1022420479841370138) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175177901) (lf 693636812161368086) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879456909) (lf 981883683739484212) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025198314593337364) (lf 14362001486) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415255) (lf 101161714286648) (lf 135804250415255) (lf 135804250415255)) (node (lf 991349) (lf 999903581216161818) (lf 991349) (lf 991349))) (node (node (lf 1269787) (lf 123154362794062) (lf 1269787) (lf 1269787)) (node (lf 101717040758936) (lf 1026932873280389196) (lf 101717040758936) (lf 101717040758936)) (node (lf 1144037465621479638) (lf 7969876222341210996748) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 17114833137) (lf 122056797290532) (lf 17114833137) (lf 17114833137))) (node (node (lf 99517413531813) (lf 8264952087519248678956) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821732469624815622) (lf 1022395190134030348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498665) (lf 7674728318260832927758) (lf 57731273498665) (lf 57731273498665)) (node (lf 3350935) (lf 8560145037491505184828) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646737) (lf 3449251) (lf 1646737) (lf 1646737)) (node (lf 16040583345) (lf 9371909858729212428340) (lf 16040583345) (lf 16040583345)) (node (lf 132506252353741) (lf 1022424878290599968) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974511) (lf 6936768487716607623190) (lf 1974511) (lf 1974511))) (node (node (lf 10403111059) (lf 1080963975053443126) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 139652339056726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401625) (lf 1044959920871243838) (lf 5973401625) (lf 5973401625)) (node (lf 8121147447) (lf 7969786161343779700768) (lf 8121147447) (lf 8121147447))) (node (node (lf 846764701211852940) (lf 1080981567239487574) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1040447) (lf 1026943867054456910) (lf 1040447) (lf 1040447)) (node (lf 123710025179297) (lf 7305586271203111387150) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227913) (lf 7010609521500759752752) (lf 3227913) (lf 3227913))) (node (node (lf 12282306727) (lf 8265060173910305767468) (lf 12282306727) (lf 12282306727)) (node (lf 7047094345) (lf 1044959917515800588) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404873) (lf 999881590580625428) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457357) (lf 999917877283455038) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597575) (lf 3342681) (lf 1044953867785830488) (lf 1597575)) (node (lf 12416524455) (lf 9371927868729675431980) (lf 12416524455) (lf 12416524455)) (node (lf 14698520779) (lf 1044959917650018318) (lf 14698520779) (lf 14698520779)) (node (lf 1958125) (lf 792714904452071444) (lf 1958125) (lf 1958125))) (node (node (lf 9887797121270329483268) (lf 9060335621) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16174686381) (lf 126456051843126) (lf 16174686381) (lf 16174686381)) (node (lf 981902380672499858) (lf 1022413883576811558) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175145137) (lf 7674737329858134196246) (lf 16175145137) (lf 16175145137))) (node (node (lf 118209782145171) (lf 16107217008) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669463) (lf 15436021862) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765696388745191309338) (lf 14898978908) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1040507) (lf 999903581618815008) (lf 1040507) (lf 1040507))) (node (node (lf 270361) (lf 1035953267547095140) (lf 270361) (lf 270361)) (node (lf 13356277955) (lf 8855446081551400173658) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 999887087736193038) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359007) (lf 1044957171152650288) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1613957) (lf 3424613) (lf 1613957) (lf 1613957)) (node (lf 24741897609229) (lf 112162266251316) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 1022405086409916438) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389533805) (lf 999906879348441108) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957263) (lf 1035922481355735084) (lf 5435957263) (lf 5435957263)) (node (lf 12282388643) (lf 9298194941127789690934) (lf 12282388643) (lf 12282388643)) (node (lf 12618104419557713788998) (lf 1044959919931719728) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023651) (lf 6936768489915630878746) (lf 2023651) (lf 2023651))) (node (node (lf 5973155865) (lf 1008918475643289676) (lf 5973155865) (lf 5973155865)) (node (lf 3825639465) (lf 963882478497087564) (lf 3825639465) (lf 3825639465)) (node (lf 8389369947) (lf 7231844329804901122060) (lf 8389369947) (lf 8389369947)) (node (lf 2089087) (lf 7010555471708161441828) (lf 2089087) (lf 2089087))) (node (node (lf 29140078370853) (lf 1135039056553410672) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 9298240000213807661152) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798886) (lf 7305739393590442262542) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277107) (lf 999913478834225208) (lf 3277107) (lf 3277107)))) (node (node (node (lf 598057) (lf 3457393) (lf 598057) (lf 598057)) (node (lf 8707709976289488486564) (lf 9371864822732938641460) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750412365) (lf 1022435873004388378) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484301) (lf 6936696430122569564182) (lf 16980484301) (lf 16980484301))) (node (node (lf 14027202705) (lf 1080962875676033076) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740197) (lf 15435874382) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653068439) (lf 122058139525176) (lf 135804653068439) (lf 135804653068439)) (node (lf 8389566517) (lf 6493992592248802672672) (lf 8389566517) (lf 8389566517))) (node (node (lf 14698111115) (lf 126452897726542) (lf 14698111115) (lf 14698111115)) (node (lf 8389107765) (lf 1035940072535146572) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 5534689832924518449166) (lf 1843297) (lf 1843297)) (node (lf 17047716080) (lf 855775194840023078) (lf 17047716080) (lf 17047716080))) (node (node (lf 6641602578041397330052) (lf 11543363628) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466154191170060422) (lf 1022405085738827788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500754985) (lf 999907978457432078) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473729) (lf 7969930291925018607676) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7379454317793767374980) (lf 3187075) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12819161231) (lf 1008905280631341108) (lf 12819161231) (lf 12819161231)) (node (lf 132506252353681) (lf 1130517866417356832) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 8560081966206000955414) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 1135007170716205110) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 131956025983066) (lf 1499191) (lf 1499191)) (node (lf 6510288921) (lf 124807723843652) (lf 6510288921) (lf 6510288921)) (node (lf 7986798679) (lf 7010591498306157215776) (lf 7986798679) (lf 7986798679))) (node (node (lf 103364428988556) (lf 1144031962157006934) (lf 103364428988556) (lf 103364428988556)) (node (lf 4228358201) (lf 1144039658134208590) (lf 4228358201) (lf 4228358201)) (node (lf 15101272273) (lf 999881590177972238) (lf 15101272273) (lf 15101272273)) (node (lf 3195149) (lf 7231979457584931782704) (lf 3195149) (lf 3195149))) (node (node (lf 127005875298467) (lf 9298077842039919706156) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270279) (lf 1022405085873045518) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110461640) (lf 6493974571253223391252) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3178833) (lf 7969930296323065118788) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155659) (lf 3375445) (lf 999917877686108228) (lf 155659)) (node (lf 3288670247) (lf 1080958476085739564) (lf 3288670247) (lf 3288670247)) (node (lf 14564335817) (lf 1022413881966198798) (lf 14564335817) (lf 14564335817)) (node (lf 1080992018976014504) (lf 7305631310497920057364) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9597722763) (lf 3441021) (lf 9597722763) (lf 9597722763)) (node (lf 1071953479747289230) (lf 9298194940028278063156) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1080987069898621072) (lf 1044959918857977888) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 13577312605488510795824) (lf 7010609507207108591638) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10182836929063844724740) (lf 14362386518) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638307581975) (lf 126458870415456) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509721) (lf 124807858061382) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114783927) (lf 999900283083882528) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214780943) (lf 1135026961791287386) (lf 2214780943) (lf 2214780943)) (node (lf 4228259873) (lf 138546787582030) (lf 4228259873) (lf 4228259873)) (node (lf 1859683) (lf 7674539167076483022862) (lf 1859683) (lf 1859683)) (node (lf 3162383) (lf 8560145030894435418160) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3490139) (lf 1597587) (lf 1597587)) (node (lf 12416589993) (lf 9371972904725949218860) (lf 12416589993) (lf 12416589993)) (node (lf 51132727140421) (lf 1022408384810631188) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958115) (lf 828743701471100948) (lf 1958115) (lf 1958115))) (node (node (lf 13758734477) (lf 819749699107340332) (lf 13758734477) (lf 13758734477)) (node (lf 1080961228892078224) (lf 8486421108292781178934) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6241804309) (lf 1044959919260631078) (lf 6241804309) (lf 6241804309)) (node (lf 958547) (lf 999917874599100438) (lf 958547) (lf 958547))) (node (node (lf 963870385950048390) (lf 1106040) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7010591510958326464662) (lf 139654083887216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 127558584352872) (lf 122610245001371) (lf 122610245001371)) (node (lf 2072701) (lf 999906880153747488) (lf 2072701) (lf 2072701))) (node (node (lf 123156108083344) (lf 1135032459483644004) (lf 123156108083344) (lf 123156108083344)) (node (lf 8338874188302428700867) (lf 9371972930014716657754) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307497435301) (lf 7010510423617259749390) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227941) (lf 999902483717783608) (lf 3227941) (lf 3227941)))) (node (node (node (lf 581639) (lf 3424615) (lf 581639) (lf 581639)) (node (lf 90671650296583557193433100) (lf 125356405981236) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707800064226900869260) (lf 124804636835862) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693613) (lf 122055723548692) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436088337) (lf 819754097153851444) (lf 5436088337) (lf 5436088337)) (node (lf 33538661834773) (lf 123158993305676) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311441748167) (lf 1022421581366280248) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859795) (lf 828747000005984282) (lf 1859795) (lf 1859795))) (node (node (lf 10805780629) (lf 112159112495180) (lf 10805780629) (lf 10805780629)) (node (lf 94300641405253634983526424) (lf 9298140910026889052236) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8389369933) (lf 7010555458514021908492) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902529086) (lf 828752497564123172) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88255274414894044227608580) (lf 139646903238776) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 47834058006599) (lf 9298240002412830916708) (lf 47834058006599) (lf 47834058006599)) (node (lf 8781695141208057757862) (lf 846754801445732366) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522869) (lf 1044957171689521208) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1646727) (lf 3424627) (lf 1646727) (lf 1646727)) (node (lf 11879669927) (lf 1080962874132250676) (lf 11879669927) (lf 11879669927)) (node (lf 62128917192777) (lf 1022413883174158368) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523751535) (lf 720658409925640214) (lf 8523751535) (lf 8523751535))) (node (node (lf 3422724115) (lf 12214919222) (lf 3422724115) (lf 3422724115)) (node (lf 101716973625493) (lf 119861129461846) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 1022431477239513148) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549813) (lf 6789149504627947126816) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403094669) (lf 138547525812302) (lf 10403094669) (lf 10403094669)) (node (lf 139100905971885) (lf 9372081008709192351820) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585320401323098192) (lf 999880490666328078) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260675) (lf 7010591507102250238000) (lf 3260675) (lf 3260675))) (node (node (lf 1368103) (lf 126455380754476) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 1022421578413490188) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642281) (lf 122055320895502) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342661) (lf 122058407903292) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 122059078991942) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 8265105209906579554348) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 1022424877082640398) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 999887088138846228) (lf 892971) (lf 892971))) (node (node (lf 13624270987) (lf 3359103) (lf 13624270987) (lf 13624270987)) (node (lf 1450033) (lf 1144013269855305780) (lf 1450033) (lf 1450033)) (node (lf 745555) (lf 1022420480512458788) (lf 745555) (lf 745555)) (node (lf 16175194321) (lf 7674701301061115166742) (lf 16175194321) (lf 16175194321))) (node (node (lf 810731505810817156) (lf 15033171973) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091763) (lf 139653010145376) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311374549144) (lf 124808529150032) (lf 119311374549144) (lf 119311374549144)) (node (lf 66527500640313) (lf 7969840204539308245024) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 4228079639) (lf 1026943869403299936) (lf 4228079639) (lf 4228079639)) (node (lf 3825606689) (lf 9298167937122211463254) (lf 3825606689) (lf 3825606689)) (node (lf 1892579) (lf 6493974567954688507918) (lf 1892579) (lf 1892579)) (node (lf 3277077) (lf 7969930285327948841008) (lf 3277077) (lf 3277077)))) (node (node (node (lf 106501) (lf 3408225) (lf 106501) (lf 106501)) (node (lf 3020251147) (lf 1144008871808794668) (lf 3020251147) (lf 3020251147)) (node (lf 51132727140365) (lf 1022424877485293588) (lf 51132727140365) (lf 51132727140365)) (node (lf 1859755) (lf 7969840197942238478356) (lf 1859755) (lf 1859755))) (node (node (lf 9961593089371192508422) (lf 918828890909671468) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3557187603) (lf 963870383869182006) (lf 3557187603) (lf 3557187603)) (node (lf 6241689621) (lf 1130507971886301232) (lf 6241689621) (lf 6241689621)) (node (lf 679987) (lf 6493974574551758274586) (lf 679987) (lf 679987))) (node (node (lf 3825410071) (lf 16912539772) (lf 3825410071) (lf 3825410071)) (node (lf 9076653869361651826838) (lf 1008918473160114252) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331803290) (lf 666609716838957068) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 14020088513050675216444) (lf 936836689597956128) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3422871587) (lf 1080990363466727526) (lf 3422871587) (lf 3422871587)) (node (lf 6778593349) (lf 1144034160576233562) (lf 6778593349) (lf 6778593349)) (node (lf 8707908163813707907236) (lf 747675609643401230) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211559) (lf 999903583229427768) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1630343) (lf 3342697) (lf 1630343) (lf 1630343)) (node (lf 103915728511147) (lf 138550545711156) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535523139599) (lf 1022407285701640218) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175177957) (lf 7010456384819777716246) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456911) (lf 98965106835508) (lf 11879456911) (lf 11879456911)) (node (lf 31339638464533) (lf 13691191372) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 972878681226281016) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007157) (lf 7674701303260138422298) (lf 2007157) (lf 2007157))) (node (node (lf 14563942553) (lf 117656670355534) (lf 14563942553) (lf 14563942553)) (node (lf 101717040857256) (lf 9371954907919625748556) (lf 101717040857256) (lf 101717040857256)) (node (lf 140202699612375) (lf 828739303424589836) (lf 140202699612375) (lf 140202699612375)) (node (lf 17114718399) (lf 999902482375606308) (lf 17114718399) (lf 17114718399))) (node (node (lf 99517413499043) (lf 7527082324569524437036) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687948871) (lf 1135033558257041510) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243941) (lf 7969849201842958352398) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178809) (lf 7969849227131725791292) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1646725) (lf 3375481) (lf 1646725) (lf 1646725)) (node (lf 11879637135) (lf 8265105214304626065460) (lf 11879637135) (lf 11879637135)) (node (lf 101553901350691461164236816) (lf 1130506871300915232) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523735119) (lf 7674593214670058078230) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403094675) (lf 981884783251111990) (lf 10403094675) (lf 10403094675)) (node (lf 134702859460773) (lf 131955757547606) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510288983) (lf 1022431477373730878) (lf 6510288983) (lf 6510288983)) (node (lf 8523817079) (lf 6936768493214165762080) (lf 8523817079) (lf 8523817079))) (node (node (lf 12684894357) (lf 1026938371845161046) (lf 12684894357) (lf 12684894357)) (node (lf 1564735) (lf 1026940568519524430) (lf 1564735) (lf 1564735)) (node (lf 12986944727638820388896) (lf 6789077437138304417806) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3383707) (lf 828759094633889840) (lf 3383707) (lf 3383707))) (node (node (lf 10847144912192706764806) (lf 139649520484396) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 5973286981) (lf 1022435872064864268) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404901) (lf 7010438369321756573716) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342663) (lf 936853182272372798) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 122059750080592) (lf 1138823)) (node (lf 7046897705) (lf 8855419034664868462636) (lf 7046897705) (lf 7046897705)) (node (lf 6107521091) (lf 124804099964942) (lf 6107521091) (lf 6107521091)) (node (lf 811083) (lf 738671708923527188) (lf 811083) (lf 811083))) (node (node (lf 9887652990688889487364) (lf 3473791) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583703057) (lf 119858981978166) (lf 7583703057) (lf 7583703057)) (node (lf 14430134419) (lf 124805576359972) (lf 14430134419) (lf 14430134419)) (node (lf 16175177905) (lf 7674728322658879438870) (lf 16175177905) (lf 16175177905))) (node (node (lf 84023517546404981246148614) (lf 15436128358) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505339063) (lf 138553766936676) (lf 135802505339063) (lf 135802505339063)) (node (lf 51133398212635) (lf 138003205554264) (lf 51133398212635) (lf 51133398212635)) (node (lf 13872496543862660726840) (lf 7674701306558673305632) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1288063580436086798) (lf 1080987064931844192) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 1441185969377509408) (lf 1135024762164019286) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 64328477483045) (lf 7674566188674247294990) (lf 64328477483045) (lf 64328477483045)) (node (lf 3211543) (lf 999917876343930928) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155205) (lf 3514795) (lf 1155205) (lf 1155205)) (node (lf 1400995) (lf 8264961099116549947444) (lf 1400995) (lf 1400995)) (node (lf 100344827939107644646129676) (lf 124804502618132) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224444023323630321834) (lf 7305793440084505690132) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1140973581) (lf 981879282806915079) (lf 1140973581) (lf 1140973581)) (node (lf 12282405043) (lf 8486529194683838267446) (lf 12282405043) (lf 12282405043)) (node (lf 12544308438262308438036) (lf 1022435874480783408) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 2007267) (lf 720660608948895770) (lf 2007267) (lf 2007267))) (node (node (lf 5972893717) (lf 17046757502) (lf 5972893717) (lf 5972893717)) (node (lf 66524279136309) (lf 1135019264605536332) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555817037) (lf 6493974566855176880140) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980549821) (lf 8560262115688654241824) (lf 16980549821) (lf 16980549821))) (node (node (lf 12013854883) (lf 1135033558861054054) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 9371972933313251541088) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616135) (lf 792711605917188110) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457325) (lf 7674737348549831868472) (lf 3457325) (lf 3457325)))) (node (node (node (lf 598033) (lf 3375473) (lf 598033) (lf 598033)) (node (lf 130304812916909) (lf 8265060178308352278580) (lf 130304812916909) (lf 130304812916909)) (node (lf 12322920481182758518798) (lf 1022421579353014298) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16980484325) (lf 999883789738131478) (lf 16980484325) (lf 16980484325))) (node (node (lf 14026940557) (lf 1026919680013271092) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025196665124454420) (lf 14630469710) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976631447) (lf 124806918537272) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121131061) (lf 999913476820959258) (lf 8121131061) (lf 8121131061))) (node (node (lf 6107127827) (lf 125353251864654) (lf 6107127827) (lf 6107127827)) (node (lf 101716906541208) (lf 9298185946023162839116) (lf 101716906541208) (lf 101716906541208)) (node (lf 139653010940122) (lf 999906878811570188) (lf 139653010940122) (lf 139653010940122)) (node (lf 17114833121) (lf 7010555472807673069606) (lf 17114833121) (lf 17114833121))) (node (node (lf 125905692598437) (lf 100067101294636) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023044291) (lf 1022398488668962828) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642343) (lf 882783598464761870) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375425) (lf 7969876248729490063420) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1384601) (lf 3473785) (lf 1384601) (lf 1384601)) (node (lf 16040468623) (lf 8855419039062914973748) (lf 16040468623) (lf 16040468623)) (node (lf 123709085556881) (lf 1022425977802244128) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114718439) (lf 7969786155846221561878) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013723795) (lf 1080963975187660854) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 123159932829786) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769431) (lf 1022425980218163268) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800679) (lf 792721501521838112) (lf 8523800679) (lf 8523800679))) (node (node (lf 87971266199692) (lf 1080981567373705302) (lf 87971266199692) (lf 87971266199692)) (node (lf 8523341879) (lf 1080987063388209230) (lf 8523341879) (lf 8523341879)) (node (lf 15101321425) (lf 7674521152677973508110) (lf 15101321425) (lf 15101321425)) (node (lf 3260681) (lf 7674692308155511570480) (lf 3260681) (lf 3260681))) (node (node (lf 127005875314855) (lf 8486421102795223040044) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047159881) (lf 1022398488803180558) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404841) (lf 6493947549655459119124) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490125) (lf 122058542121022) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 8412724198492798189612) (lf 15637749927) (lf 15637749927)) (node (lf 13758980235) (lf 1022399588717477908) (lf 13758980235) (lf 13758980235)) (node (lf 1941731) (lf 7010591491709087449108) (lf 1941731) (lf 1941731))) (node (node (lf 11610988683) (lf 131950455947269) (lf 11610988683) (lf 11610988683)) (node (lf 16174686377) (lf 131953610063926) (lf 16174686377) (lf 16174686377)) (node (lf 6241853523) (lf 1022424878693253158) (lf 6241853523) (lf 6241853523)) (node (lf 132506789224625) (lf 891795195766030358) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 819738705199775878) (lf 16107233392) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015642841255) (lf 138553901154406) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584816600607743361050) (lf 15235530844) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007707) (lf 8560145022098342395936) (lf 1007707) (lf 1007707))) (node (node (lf 270353) (lf 1035953267681312868) (lf 270353) (lf 270353)) (node (lf 13624713411) (lf 9298167939321234718810) (lf 13624713411) (lf 13624713411)) (node (lf 107598678058756990325784612) (lf 8560009904213916385294) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3490079) (lf 7010609525898806263864) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3457381) (lf 1105927) (lf 1105927)) (node (lf 33538393350181) (lf 12080234548) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724033677) (lf 1022424877619511318) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194637) (lf 999907978860085268) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214731789) (lf 94566926450732) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 1135007169977974838) (lf 12282388627) (lf 12282388627)) (node (lf 12618104419557713788950) (lf 846777891659677752) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023635) (lf 7010555466210603302938) (lf 2023635) (lf 2023635))) (node (node (lf 10268893333) (lf 1008918475777507404) (lf 10268893333) (lf 10268893333)) (node (lf 3825639449) (lf 8265123241897275113548) (lf 3825639449) (lf 3825639449)) (node (lf 68725718605901) (lf 7674566187574735667212) (lf 68725718605901) (lf 68725718605901)) (node (lf 1720444884832141422) (lf 792723700545093668) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 55528894341157) (lf 1144046255808168048) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026930679425286276) (lf 9372081019704308629600) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563297027211302) (lf 828740402936217614) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375413) (lf 972878680756518968) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79791760605869320014184452) (lf 3482023) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707655931444491223180) (lf 981883680853704756) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843434573) (lf 124804905271322) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484269) (lf 7010483406417541988374) (lf 16980484269) (lf 16980484269))) (node (node (lf 7674638256168252850316) (lf 98964972961844) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716973740181) (lf 16107044942) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 1044959920468590648) (lf 135804116066455) (lf 135804116066455)) (node (lf 958565) (lf 6789140497428692369440) (lf 958565) (lf 958565))) (node (node (lf 119857170497674) (lf 131950321729614) (lf 119857170497674) (lf 119857170497674)) (node (lf 8389107757) (lf 9371981929517390020684) (lf 8389107757) (lf 8389107757)) (node (lf 53332555800657) (lf 5903624714399380570126) (lf 53332555800657) (lf 53332555800657)) (node (lf 17047716064) (lf 999907980068044838) (lf 17047716064) (lf 17047716064))) (node (node (lf 8412490009117514285188) (lf 117659287601196) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575462789254) (lf 1022407284762116108) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66528037642341) (lf 936826793993306126) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506497) (lf 936852082760745020) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 16040386703) (lf 8486529193584326639668) (lf 16040386703) (lf 16040386703)) (node (lf 1080987069898653896) (lf 1022435873407041568) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856913489) (lf 7305739397988488773654) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7748434236364146507923) (lf 13691297868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 14630715482) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901705) (lf 124809469526084) (lf 8120901705) (lf 8120901705)) (node (lf 7986798647) (lf 7305739403486046912544) (lf 7986798647) (lf 7986798647))) (node (node (lf 103364831641740) (lf 1008926172358901850) (lf 103364831641740) (lf 103364831641740)) (node (lf 4228358193) (lf 126451891093582) (lf 4228358193) (lf 4228358193)) (node (lf 123709622460577) (lf 5903651735997144842254) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244301) (lf 7674701315354766327856) (lf 3244301) (lf 3244301))) (node (node (lf 15503646887) (lf 9371864818334892130348) (lf 15503646887) (lf 15503646887)) (node (lf 15638012103) (lf 1130491476929937422) (lf 15638012103) (lf 15638012103)) (node (lf 1080992019110461608) (lf 6789122476433113088020) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3211601) (lf 936856480807256132) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 286731) (lf 3391829) (lf 122058944774212) (lf 286731)) (node (lf 3825541159) (lf 94566053691436) (lf 3825541159) (lf 3825541159)) (node (lf 15638077641) (lf 1022418280012775438) (lf 15638077641) (lf 15638077641)) (node (lf 909421) (lf 7674566191972782178324) (lf 909421) (lf 909421))) (node (node (lf 10403029131) (lf 3473789) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176731369614) (lf 9371981916323250487348) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8855446076609772716176) (lf 1022408385884373028) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488242360368) (lf 7674692293861860409366) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10268876947) (lf 14362402902) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407855654) (lf 131956428636256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159866687688) (lf 124809469542470) (lf 123159866687688) (lf 123159866687688)) (node (lf 16577781975) (lf 7010609512704666730528) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228128791) (lf 1135026961925505114) (lf 4228128791) (lf 4228128791)) (node (lf 4094107697) (lf 8412724221582542372950) (lf 4094107697) (lf 4094107697)) (node (lf 827491) (lf 7969687072256372719630) (lf 827491) (lf 827491)) (node (lf 3178773) (lf 882802290162434096) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597603) (lf 3539291) (lf 1597603) (lf 1597603)) (node (lf 15637815465) (lf 9298194935630231552044) (lf 15637815465) (lf 15637815465)) (node (lf 59928820162629) (lf 1022413882368851988) (lf 59928820162629) (lf 59928820162629)) (node (lf 1958091) (lf 7010609506107596963860) (lf 1958091) (lf 1958091))) (node (node (lf 7527046280383705464964) (lf 11543085061) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 9298077847537477845046) (lf 1466419) (lf 1466419)) (node (lf 6241853509) (lf 1022418282294476848) (lf 6241853509) (lf 6241853509)) (node (lf 974931) (lf 122055857766422) (lf 974931) (lf 974931))) (node (node (lf 1253401) (lf 16912449541) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 16912449656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 999877191997177868) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366109) (lf 7969885240535582031904) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1335331) (lf 1144039658604183652) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 9298194960918998990938) (lf 1613893) (lf 1613893)) (node (lf 134705543946405) (lf 7231871352502177021966) (lf 134705543946405) (lf 134705543946405)) (node (lf 3260709) (lf 7674701319752812838968) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1171591) (lf 3457383) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307651620) (lf 126455917625396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062963875027697804) (lf 124809469149206) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8389501005) (lf 5903651740395191353366) (lf 8389501005) (lf 8389501005))) (node (node (lf 5436219409) (lf 819754097288069172) (lf 5436219409) (lf 5436219409)) (node (lf 29140480991253) (lf 125358016593996) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748119) (lf 855785092525047864) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859763) (lf 999900282681229338) (lf 1859763) (lf 1859763))) (node (node (lf 12416393365) (lf 112159246712908) (lf 12416393365) (lf 12416393365)) (node (lf 101717107974313) (lf 9371927886321861476428) (lf 101717107974313) (lf 101717107974313)) (node (lf 123710025195735) (lf 7969786150348663422988) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114783967) (lf 7010609514903689986084) (lf 17114783967) (lf 17114783967))) (node (node (lf 95119098552483) (lf 139647037456504) (lf 95119098552483) (lf 95119098552483)) (node (lf 56630151028807) (lf 1135032458745413732) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076843046387410583718) (lf 999902480899211278) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359031) (lf 7231979464182001549372) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1187973) (lf 3473779) (lf 1187973) (lf 1187973)) (node (lf 12819243179) (lf 98964100202548) (lf 12819243179) (lf 12819243179)) (node (lf 101553310987325458780586000) (lf 1130500274231050272) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584211023) (lf 999887088273063958) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812127763) (lf 918834388467810358) (lf 1812127763) (lf 1812127763)) (node (lf 134702591025317) (lf 123159664394326) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061472918) (lf 1022435875286089788) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443547829) (lf 6936723457217891975200) (lf 16443547829) (lf 16443547829))) (node (node (lf 12684845205) (lf 139647037456462) (lf 12684845205) (lf 12684845205)) (node (lf 16980091061) (lf 1008923970718318670) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401323098144) (lf 5682272792713718054926) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3416479) (lf 7231952435987167510576) (lf 3416479) (lf 3416479))) (node (node (lf 10846928731713944436742) (lf 131952938975276) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5973286983) (lf 1022424876948422668) (lf 5973286983) (lf 5973286983)) (node (lf 108807456308923179341512744) (lf 1044957168870948878) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162439) (lf 999906882167013438) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1044957172629045318) (lf 1138821)) (node (lf 7046766629) (lf 8855401020266358947884) (lf 7046766629) (lf 7046766629)) (node (lf 5302231115) (lf 1022425976594284558) (lf 5302231115) (lf 5302231115)) (node (lf 909411) (lf 6789140490831622602772) (lf 909411) (lf 909411))) (node (node (lf 11476885643) (lf 3383707) (lf 11476885643) (lf 11476885643)) (node (lf 3288703017) (lf 112162400469046) (lf 3288703017) (lf 3288703017)) (node (lf 6107619411) (lf 1022424878559035428) (lf 6107619411) (lf 6107619411)) (node (lf 16175194289) (lf 7969849206241004863510) (lf 16175194289) (lf 16175194289))) (node (node (lf 1237015) (lf 15033475168) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 126459138850916) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008925627905540248) (lf 124809469624400) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543863466164312) (lf 846764697050382368) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4228079631) (lf 1035951068523839584) (lf 4228079631) (lf 4228079631)) (node (lf 1441185969646010416) (lf 8486529212276024311894) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1859779) (lf 6789122473134578204686) (lf 1859779) (lf 1859779)) (node (lf 3293461) (lf 936845485690978352) (lf 3293461) (lf 3293461)))) (node (node (node (lf 172037) (lf 3440993) (lf 172037) (lf 172037)) (node (lf 1417387) (lf 9372080991117006307372) (lf 1417387) (lf 1417387)) (node (lf 51132458639373) (lf 1022425976996937748) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056395) (lf 846758099980615700) (lf 2056395) (lf 2056395))) (node (node (lf 9731956875) (lf 94567060324396) (lf 9731956875) (lf 9731956875)) (node (lf 3691405347) (lf 9298122883533751631926) (lf 3691405347) (lf 3691405347)) (node (lf 12544308438262711205956) (lf 1022424879364341808) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 111830139851395718072385586) (lf 6936696432321592819738) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972893719) (lf 17046683653) (lf 5972893719) (lf 5972893719)) (node (lf 9076653868811560468630) (lf 1026932871938031692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126020317460381850) (lf 999880490532110348) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14020088513050138345532) (lf 999913477223612448) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11208532131) (lf 126452763656294) (lf 11208532131) (lf 11208532131)) (node (lf 6778626117) (lf 8486529217773582450784) (lf 6778626117) (lf 6778626117)) (node (lf 9003056068993060733092) (lf 6789194530728616263694) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260711) (lf 8560145035292481929272) (lf 3260711) (lf 3260711)))) (node (node (node (lf 598023) (lf 3359083) (lf 598023) (lf 598023)) (node (lf 103915728511141) (lf 139650057355316) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523106831) (lf 1022413882771505178) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980517101) (lf 7674539171474529533974) (lf 16980517101) (lf 16980517101))) (node (node (lf 14026940559) (lf 963869285229969460) (lf 14026940559) (lf 14026940559)) (node (lf 33538661720085) (lf 138552156323916) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415303) (lf 1022435875017654328) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389599349) (lf 7969849208440028119066) (lf 8389599349) (lf 8389599349))) (node (node (lf 14564139161) (lf 117656804573262) (lf 14564139161) (lf 14564139161)) (node (lf 101717040857240) (lf 8486529206778466173004) (lf 101717040857240) (lf 101717040857240)) (node (lf 1144037465621479638) (lf 7010609501709550452748) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 17114587327) (lf 882795693092667428) (lf 17114587327) (lf 17114587327))) (node (node (lf 125905692565667) (lf 810742496161595436) (lf 125905692565667) (lf 125905692565667)) (node (lf 98530627489893313900199942) (lf 1135039055815180400) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 855762000700489742) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277113) (lf 855787289467928636) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1253521) (lf 3408249) (lf 1253521) (lf 1253521)) (node (lf 16040468647) (lf 8855401024664405458996) (lf 16040468647) (lf 16040468647)) (node (lf 123709085556937) (lf 1022421579755667488) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194343) (lf 747680007689912342) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013707411) (lf 1026920779524898870) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 14362280022) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401673) (lf 1022435875420307518) (lf 5973401673) (lf 5973401673)) (node (lf 8121147495) (lf 7010555469509138186272) (lf 8121147495) (lf 8121147495))) (node (node (lf 12684894349) (lf 1035945570965700694) (lf 12684894349) (lf 12684894349)) (node (lf 516151) (lf 119854821228622) (lf 516151) (lf 516151)) (node (lf 123710025179345) (lf 6936651389728249266190) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178761) (lf 999900284157624368) (lf 3178761) (lf 3178761))) (node (node (lf 11342766243) (lf 918828887218683948) (lf 11342766243) (lf 11342766243)) (node (lf 7047028805) (lf 124803965747212) (lf 7047028805) (lf 7047028805)) (node (lf 128108608659657) (lf 7231799298206673846292) (lf 128108608659657) (lf 128108608659657)) (node (lf 3375437) (lf 999913479236878398) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204359) (lf 3227993) (lf 1044957173300133968) (lf 1204359)) (node (lf 11342766245) (lf 981879284820557868) (lf 11342766245) (lf 11342766245)) (node (lf 6107521035) (lf 137998239498254) (lf 6107521035) (lf 6107521035)) (node (lf 614443) (lf 6789194534027151147028) (lf 614443) (lf 614443))) (node (node (lf 9887797105876965343236) (lf 3506559) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11216124826914660876304) (lf 123157516910646) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698569923) (lf 124809469263908) (lf 14698569923) (lf 14698569923)) (node (lf 132507057660081) (lf 882787996511272982) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 100615582834835) (lf 15436144742) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107859607) (lf 139653278580836) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696388745191374922) (lf 124809469689944) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 13872496542763149099064) (lf 7969849211738563002400) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1288063580033433614) (lf 1135030260460388448) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 1441184869865881632) (lf 1144031961552978006) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 57731139018789) (lf 7969714093854136991758) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277079) (lf 122057602596912) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1220741) (lf 3375461) (lf 1220741) (lf 1220741)) (node (lf 1400971) (lf 8855256909476329340980) (lf 1400971) (lf 1400971)) (node (lf 100344827939109294114897932) (lf 1044959918052671508) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 7969876226739257507860) (lf 1941613) (lf 1941613))) (node (node (lf 2214731791) (lf 1026915281966759980) (lf 2214731791) (lf 2214731791)) (node (lf 12148170915) (lf 8855473083357955145782) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 124806381666352) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 999887088541499418) (lf 2007251) (lf 2007251))) (node (node (lf 3825475609) (lf 112159246368844) (lf 3825475609) (lf 3825475609)) (node (lf 3825655833) (lf 8265105227498765598796) (lf 3825655833) (lf 3825655833)) (node (lf 68725987057755) (lf 6936696424625011425292) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980484285) (lf 122056528855072) (lf 16980484285) (lf 16980484285))) (node (node (lf 8338730055520019054755) (lf 1135033558995271782) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840344261) (lf 8855473106447699329120) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273252903) (lf 999895883829346318) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244337) (lf 891813887463702584) (lf 3244337) (lf 3244337)))) (node (node (node (lf 335897) (lf 3408241) (lf 335897) (lf 335897)) (node (lf 103915460010125) (lf 8412634130898297126964) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920480632667160590) (lf 1022424877887946778) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 15906676941) (lf 6051252714582900473878) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879587985) (lf 1035926879268028468) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025198314593222676) (lf 15033172046) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 118211661586583) (lf 101163324899384) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566565) (lf 999917874867535898) (lf 8389566565) (lf 8389566565))) (node (node (lf 6107127819) (lf 125353386082382) (lf 6107127819) (lf 6107127819)) (node (lf 1548349) (lf 9371972922318135263308) (lf 1548349) (lf 1548349)) (node (lf 139653010940118) (lf 999907978323214348) (lf 139653010940118) (lf 139653010940118)) (node (lf 17114734817) (lf 828753597075750950) (lf 17114734817) (lf 17114734817))) (node (node (lf 125906229469349) (lf 7896026213243641315372) (lf 125906229469349) (lf 125906229469349)) (node (lf 963880284776317062) (lf 1022399588180606988) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129454243913) (lf 999906878945787918) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408193) (lf 882808887232200764) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1646745) (lf 3506553) (lf 1646745) (lf 1646745)) (node (lf 11476983951) (lf 8486511179185817124916) (lf 11476983951) (lf 11476983951)) (node (lf 132505178579089) (lf 1130512368859136032) (lf 132505178579089) (lf 132505178579089)) (node (lf 1958119) (lf 792716003963699222) (lf 1958119) (lf 1958119))) (node (node (lf 14161207443) (lf 100064484589622) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 125358956118106) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288969) (lf 1022431477776384068) (lf 6510288969) (lf 6510288969)) (node (lf 8523800663) (lf 999895885037305888) (lf 8523800663) (lf 8523800663))) (node (node (lf 103364831690900) (lf 117656804851798) (lf 103364831690900) (lf 103364831690900)) (node (lf 17114325175) (lf 1135030259721961550) (lf 17114325175) (lf 17114325175)) (node (lf 123710025113761) (lf 7969669057857863204878) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293449) (lf 7969840213335401267248) (lf 3293449) (lf 3293449))) (node (node (lf 12282290339) (lf 8855355984270085161004) (lf 12282290339) (lf 12282290339)) (node (lf 13490512069) (lf 1022399588314824718) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388489) (lf 6789095454835348815892) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457359) (lf 1044939574134669374) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 8855446056262632734764) (lf 11879653541) (lf 11879653541)) (node (lf 14698504387) (lf 1022401787740766228) (lf 14698504387) (lf 14698504387)) (node (lf 2056429) (lf 7231952420594004721684) (lf 2056429) (lf 2056429))) (node (node (lf 13758472331) (lf 138547525812229) (lf 13758472331) (lf 13758472331)) (node (lf 16174686353) (lf 12214796342) (lf 16174686353) (lf 16174686353)) (node (lf 5973368901) (lf 1022425978204897318) (lf 5973368901) (lf 5973368901)) (node (lf 16174948529) (lf 999907978994302998) (lf 16174948529) (lf 16174948529))) (node (node (lf 963853893275631750) (lf 983045) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015642841239) (lf 139653412798566) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696388194831515674) (lf 16846143580) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2072827) (lf 7674728328156437577760) (lf 2072827) (lf 2072827))) (node (node (lf 794657) (lf 1080989263955099748) (lf 794657) (lf 794657)) (node (lf 14161584323) (lf 8486529214475047567450) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 999889286759481358) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522847) (lf 7674692312553558081592) (lf 3522847) (lf 3522847)))) (node (node (node (lf 122887) (lf 3506533) (lf 122887) (lf 122887)) (node (lf 26941055082509) (lf 117659824472116) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 1022425977131155478) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194605) (lf 936830092528189460) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288473613) (lf 94567060668460) (lf 3288473613) (lf 3288473613)) (node (lf 819754100241744018) (lf 13690847308) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 103367511405016791359471638) (lf 1022420481854636088) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023603) (lf 7969786158045244817434) (lf 2023603) (lf 2023603))) (node (node (lf 10805780631) (lf 1026932874287022156) (lf 10805780631) (lf 10805780631)) (node (lf 8120639541) (lf 8412697194487219961932) (lf 8120639541) (lf 8120639541)) (node (lf 6510321741) (lf 720652912367501324) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902529086) (lf 7010591500505180471332) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88253503491431971867082756) (lf 138546787581957) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026932878448541828) (lf 1035953266674679908) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805324288167) (lf 999900281875922958) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391797) (lf 999917876880801848) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1187975) (lf 3506545) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486540) (lf 1008905279020580916) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523155985) (lf 1044959918455324698) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906480301) (lf 7305631311597431685142) (lf 15906480301) (lf 15906480301))) (node (node (lf 1204243) (lf 1135006071204577332) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 983118) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571270) (lf 1022421581634715708) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852564533) (lf 6936714450018637217824) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805797013) (lf 131950455947342) (lf 10805797013) (lf 10805797013)) (node (lf 68723570810925) (lf 1080976068808933452) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555800609) (lf 6051198666989325418510) (lf 53332555800609) (lf 53332555800609)) (node (lf 17047617760) (lf 999913477626265638) (lf 17047617760) (lf 17047617760))) (node (node (lf 8412526037914533249156) (lf 119858310889516) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575395639430) (lf 1022408384273760268) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129454227529) (lf 999913476015652878) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522881) (lf 999913479102660668) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1006739467) (lf 3375485) (lf 1006739467) (lf 1006739467)) (node (lf 16040583311) (lf 8855464075059188760628) (lf 16040583311) (lf 16040583311)) (node (lf 1008921229187940496) (lf 124805307924512) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 62129454063665) (lf 7674674279463350894614) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 13691314252) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 138553095848026) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120901657) (lf 1044959921273897028) (lf 8120901657) (lf 8120901657)) (node (lf 7986667575) (lf 7674674284960909033504) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214813719) (lf 1035947770123173978) (lf 2214813719) (lf 2214813719)) (node (lf 4228358177) (lf 1135033558256894030) (lf 4228358177) (lf 4228358177)) (node (lf 15101272225) (lf 6493947546356924235790) (lf 15101272225) (lf 15101272225)) (node (lf 3260685) (lf 7969849220534656024624) (lf 3260685) (lf 3260685))) (node (node (lf 8486322021408760414342) (lf 963864884029276204) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027399365) (lf 1022407284896333838) (lf 14027399365) (lf 14027399365)) (node (lf 8855486620552901755048) (lf 6936696429023057936404) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3244369) (lf 999913479639531588) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p32931 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x172208fc049023d04860248120824b012409241238092048a058c0470161029e01a80a6821b00dc086411d809204722d5c58b0b5516be2c585ae8b8f16342e345c58b1a17122e1c58d0b8517062c685c083b700e40ed41e38072078a0efc03903bd078601c81e0877700ec1dd43b980760ee21dfc03b077d0ef601d83bc878300ec1e0503b8e3240ea2d6c58b0b5916c62c585b08e731c7c39c515b808e456a8aac71922a944ee329913aa1cf1c8c87347638ec600328b1c5730a1145863ff846c811b023431a515f80ba04143c4877087470f6c2c783a30d95124e2498495005145760be8177010e029a8adc0cf22b10e861d083d8a2b302340585157808e012c14251558e3a2bfa8a9c04d09c1381e207845b08a538167038d5d089e38128a8ce411aca113c71e514f8092012c1974eb59d6a39940c58d98a1db409441b4881a1da22028a6c54511f9452e36b86410e571c6439547b590ba1ed28a4c413204d451e2b981a4a28b1f541c8472d8e321cb2126c24d0c69450e8a18fd28fef21743fb51438b2e3f1a8a0c373216944fe008800f0a4a057285ac719216a1caa262c4c50d9544f60de86450b0e1b7c1ac82a90666166c41ec2d10f8720f442e87c2a27700d401c829b045e097289cc2a906660c1a894c3f1225144de1018ca4a25344a402e513580ba44a404d51338cde170a898c53f2085207640e888f105615923f7c7ef086144be42e883ca25b19a42dc477390d61dcc02e446b88d6445e88b805ca233017488c81be90fb20ec43988848f2721ec3c948639106218c357478990fa1e22895c05d012a44a63bd8770967b151459e4b9d973a14cc29c8b4a973b2e7429f8b44a24f11ec03d47cb90e61f2a432c87310ca1aba3dfc8830f7d205e43588168f0b21ec3c2512586e22a82409c6fb0976204c2dc51238ffa1dee43e877aa243028412f511f86b6291288ec3a7095d446e02e81c122331e8c3b851178ee621ac3ff5115854601ea3d2c86b0f49444e3ea838ea223053c03d510f853644363398286825b04b409d84bca217409c36c860b0e514426197832701e6050408f5107841606fa879c7230a5a14ac31390f2a20b439c29786350932125c1199103846200a2880c0d9034a01dc24250ff8ad2412e825881ca1fb17f487dc0d70349204643988108ff320d43fc484790ba211a85fc459217d2236447888d0e7943e64168566a1ef1a0c87ac28d050543ce35e8750a1e3123c28b50ef80f20a923b6c81d033e1db44158568a1db220c41650898b124222875c6f50cd21cf2874c1fd0509439e31586c50a5d43961e685b8a1c7033405850e18bfa437e1128354a1bb136419750db880601ea3bac77500b91d0e38d874290a3199439e461990a2186286cc6730505428638c90a0a1af1c6437b8740a1ab12a47f947678ece2202869c45d0d0943468568634a19f1c943ad50b9a1722042866c65f014a097a865c88f10391d0e1b98742a1931c6c3a150c7833e15a2862c66d0e85430e44088830fad20ce37c87408ed31da441950c181e60492285c4ed0979141e28380770a1542fe1468684a17b1c2c19750bb8f660922273c1ef0515138627386bd09c142e64398892a16f1c6c39490b5a0fa1cfe38d86f50cd21cfa2dec5890b7942ce32387338db21cca427c76d109e1862412c769104942c6441881ea15f108420f8028a15b107420c8028a1571cf4241c483103d42a61498682a14f17342dd50a5908a224a851c58f0b2200a2850c6d90e55427e37b873c8fe721743f9509d8d06426e440888310ad42668128854a12f123429c8516a12b1994849c71b0e7d42461498684a11f195c31a508d8b161b8c32a85aaa117029412e507da0fa2232422c873108942261e685bc9027211c42e8812a10f0294130508582860472841c48b09751cf638d873c8fdf207444787eea103053c1aa507f903a41f6447887ea0f719dc0ff507981d604323bac8530ee941de15e86cb01ee0ca283ac39b07b141ce01c8217035e077a17cc31306950bbe17786b905f141c6248852a81df03c407786caa0df0474385811ea0db0ad419450238e12408a265c3f90901130e26184cb0d9541ae01b814700f540860d781dc87bb40841ee83f707f2110282fc22f20bd41a6025821b00f5419e33c8378a0cb05940b48dfea0c708bc32f9061883618d282fc6770509417602683fd00f5416e12982a4a0b31d3c77b505782be058c17b50558d360d4c03b86028f4721f43d15051842e4142829c14b0349414602581af03fd1f9e43d87e6a09f11bc03d47458e361be41ba8744a09b101c03d504b911e20aa241c767112111f623e8073090541267e38d4f08523f2a823c45b0ad140d62c386df0c8a40d2822c3330721410e27685648b53162c2d450418e161b2a81fc723083614ba3efc71f0cb6106c39c86b70a5d1dae3b587dea07b4094415503b8db619241af872aa0731c6c3a087430d46181c39550378b0e40d60de859ea067116c2b250318806180a817c71b103a207c3b6876710fe224439486070e790d3e0cf84f90acd0d361a78075069940b636786470e5540ae27a86f120531b5419f8712a04f1c74246853b0a2d1f563ea9025911e2232397c64906ba1cba811c58d0cee07f42e4502187420f7a80fc7050ea1407620783cd08a117f60378075054917ee2fd80790bf9) (ReplayFast.packedGroup 6 0xccc1548308a4e3225c44490c90e82181c3518728a4df2b7422d8acaa4db1bb4925526b8372166a934c4090c09499e0de86df0b3549961ba8832a4c70aa443252618db21cb292fc22f04bd49761178286a4b7162c92cc6e70d95495e1178634a4ab06f41685253875e167a928c6d90e5141161ad9044a49f0ce4389524d891a1462925c72920fa1d02924c7070d95491e37385a8a48b185428b5243810a00a2920c6490e5148fe3368744a47b044c91dc4f1097948e627884aea46f044c1e684c0a46b04f408e523383b216aa918c5890dfa2192917c6db0e5948b641d8712a45705fc0c18e8ea45301e403a8510a44f044c37f850b8916142a912c6cf22fd488e1548a48a44318cc12f521f8286048a357c7c50d5d48762e585aaa43705342888073034948660a58352a42f159c90ac76910ed484e3818750a4230dcc862520f9d4a06146f1520d827e0472905c36d241319e43a851b5891646d28fac66d218a116c8fa8e06a40f076432c85b0a40b191c8bd884ca40741fc4265201883647728ffc8930e8147f632e91fb86d21ce28fcc48b095d47de3a0903d0acd47d60c48568a3e71b64276872d1102159a8f8c3f3042a445e88b8468a05f1bb4367902ea36f19b48db873ca3df22443b38728a3db190436b8728a3d746148c451e9839a096a8f3c6ed23b3476442651e58dda473e24691cea3c7106c29451e18db21bdc27691d5a3aa159a8efc39f0771477632f80a5088d476e324835d0e554766412889723ad473e36c853b205f21c481785171122473a8ebc3730e8142e685c84bca3ab20b44158767204a474e39486070e7947468128517239f184439e480b875e190c36e848b095e202c402912f1002166425d91cd8b960f0c2e051cba0fa1caa8e4c72910fe40943a151c78cee17028e2c1b303b5470e4068888a3830e6c1eb51bf8a8645fc22d9177111146f644491bb8ed245aa8dcc6750e020fec20485c0815f08dc0578286a0df03cc83747d38fa601728dbc891216244b28dac4f1097546ce435870f101f203c43651b190c622428d7c33105e1463e32a918ea35b0ebc88451ab8ece21ba8d4c1410239469e0a78510a34b08a42ff51a385be0d328d0c6d10b9e1c428cfc2290c05467629b84ed21f321c487c48498e2620ec41047f98826123c421884921621fe440a851f08ae062c260519b8ee21ec40f35199850e0a2411a81fe9dd33ba42db8f34a32f173c843c643210d442629c91091099465644890b110991cc683f873090e342c43b38870a32704543c98764a32315048b5518f8dc616a28c6c08921c5462e04480b0a31314d4208885ca30f14d48b85185a096159a8c1c599230312bc406883ea2ff150c8bec6470e51219e22d8866a2e7191c29e917322f741fc394517989f214cc2b251778ed21592821c541208545d6113807aa2e7123c29e91718822145a8b7d12d22db432c415916b833e159a8b4c21f03c544d611385fea25b1234885c4130a2d4426257910790122082882c0f3023943c636984f90e1d146e208851aa1cb151c84bc4910a51421e1d78598a0cb1904398505b89ea1c3a82ac2270c0540763b18764911f13c4387484d88222132441c02d226921ee3919104902716244094873a29e4422438c719221521ae37d90e487bb01341ee4869844a4152433c66b203921862c4912c90bb1c74878485b8062441a397c7190e5d0be60a082f890a7197c84344e7846a139a419c71b1065213638e909690830584832483981a6416a2ccc5870b31041601781048b7316242dc41c1806207020e1c031038506fe01881be876300cc1d84099805a026204ac02d0129025e0168096813700b404d411580820452056c03f015907a602181e883d7010c0f541e78086079a0e2c031038907b602181ec87a301141e843d3808a0f4a1e7c045079d1d0638d87408b7716242dd48079106201a41ac88310711dde4478776901f223c4204801911e203a3e3c88f0f8d1e6e447879a801b214c00647af90a61eba3d3c8530f4d1dfe429877e8fc7214c40047e190d61f8a3c5c86b0f151f163f087c48f3f1f843cf4815906a2052406c83510191fd641a87f48f3b20d43ce461990ba1862425c85d10b520ee43988708f8321cc3e0480990e620223f2c87310751f4e3e987e490531f4c426481b8fa6206a401c7d310051fb63e987ec8f7720a442547b990521ee23d8c8290f611ea641487a88ec721ec3b147ab90f61eaa357c8690d5d1de643386ae8eef218435742b38f760aca02ec77900b91dc63bb805c8edf1dc402e47658ede0172006c7650019459e1d786430dba10d4049826122cb06e42cf50a78cc61624853481f9122220c40f851ea18b1c6c86247298e321ca2398c7190e6140b638c902c8a371c7428d451f8e3a147a28bc71d0a2d146638e85188a3b1c7428e459b8b0e166a2cec5870b39167e2c3859e874301341d05159808e4562842c0492109438e02390e2a2671634899510f845e443a837c04920dd41ee025907aa0f300dc83c5075809a41d2860c0492181427e336909ea0e31c8c8385021842e40820ffc04b03fd0f6e02683da87bf01341ef43d9809a0f621ebc04d07ad1d463908750a03f1c8480f41dd80720772296c7230a5914ae391852a8a631c8c29845298e4614a2297c7230a5d06de2c881b6874b163c1d245c98b1a)) (q (ReplayFast.packedGroup 6 0x2d7c5adc5cd16b54fee2ee85cf075e2d629fcc0fd214544de9f18cff07d63442643cc87226e32629fbc2cf25354fd634d85faa7e704e40988c32a7e30c5c0ff53ef807200d413053ed810202529f5c58b0b224b629f4c1490a214f9e9f38c2b0592308a9f3c2cb059a3232959c34d25660d4a643c20f0412321a957d2af03894f960198031191d4f8e1f983ef19ed44660d49118a7c34a7439f53df817a03145f553dd8ee61dbc3be92e98f124ba29edc02f006630b29ecc2e527694f5e68885631a31329633f85d69937326c65d82051949326e109820919354f5661784b918394f4e03b807906a94c4631c9310950729fc2e78a82a7a30f943b74a35867228d29dac58b0b224ed29e7d3cf175e17745db53cf8b9e17545d853cd98a231341668c1ea797165c63953c98d761b142c6858f07b213929ddd3c718fe4eec63e53c7a78e158c2b08d12a78f34342af8d0aa78b162c2c8822303bd460e32183af23054f0e2c5858f07794f063dd8770a77f0ffc1dd53bd860230ea9ddc55d18f14ec601b93b093270ffc1de493b8b161634036806b006a17fc49d498f99ba0e3465d498b9916165c664493b8c56162c2c6803b131e262c4c984490b9a24ec6908bf3085e33fa9dcd07305054ede3d58764a76b08840ef53b398d231841668c20988f341c68b84b9188d4ec6076808721454ebe203869d275b036c24253ab86d24ea63718738a74f056c0ac8028a74b19943769092a4671b9c91953a38c36188c14353a187360ef226ec14309a20fec28644d789ae1374365539f8f1204129cec21b03fd41e609e9078a73706bc0ed52bf891e4afa9ccc5b1044616a29cbc657076a16c29cac65f04c14c963689324a727194423b80d1088d1e3e3dd878ea723106c296522d86e220cc19c922d11254e3e37c9092911b2234436538d8c82173c8d7538b8a6e13e487c538990da1c4a9c3c3890e254e168e5873ca70706f4357486b8b1221aa9c0c1911b214dfe09f811ea6fb1ca483f910aa6f720748855379a09645e29bbc6f10a6e13d49bac72923561c3a9b9cf8306fe3de20e0c20f03814dc62a68750a6df3bc478a83811dfd4db60898e66a367199c2c485d523654dae0a08122a6d3124426f53678ece1caa9b2c5dd0e1d4d8e449883b0e1d4d862a39070a64f191419f81bd264d4d7e991859aa6bb173433190a8a6b7151c8f15359a6461c3a9abc70f101e16e29aac7c11076219416984a10e254d4e388935190762162123c293048d4d3e38385c0a15318fc8545037875e40da9a6c70d095d4d2e94e90928d5f4b4c15486aea69344bc4115347886a1fd441f534588060f029a1c2a90eed4d061e6909f112a1fdc228533f89c61f2c0878308a67b0e9c218533b8e421c1499cc2b50d954cde3fa885ea66b0a4c1c753338b960a34341533184520d4a988c6650dda17749889092a35f2254449912f1076166c38881b9235d4c4e1469312a65f1afc1785319a6322252996c1d90cb2096a41ac83510ad4cae9618892a6531774993c59b26461c42992c5dd0b314c8e41a886ea64344bc935531f81b2069298ec2b902120bca98dc5cd0b314c664258682a62f043c8365315a1321cf2989c1b904b545961d39164a46719649195311a1321a02928c54124a14c3e98785330a822862987ca130a762882986c0f701ea1b2a985c23503f24c2633b82828897112c3108442a60f16dc0f453058c4618cc22347ed8cae194493447b98dce16c23ccc7ed0f31177e33a87508baf1dc43dc82968383010c01881a90bae07a43d587a10eca177c0e0529f80f24a7a981c14d03494c0630d8627088d4bfe2fe81a4a5fb197c92b511b80ee06922ebc0310bae173488d52fb80f201c4242509d8c76427297cc3e90ee54bde31d86db06b61caa97ac7090cee07f42e147db90961f6a979c6210c66096a21fc65d08731b9439c432d887210fc31a4325865a1afc1925269845249a2978c13501c212e408a52c981924b22977c0f90d954bb62d081dea5d7168c302478180b2015402d81bf0f521e3c3c092e9820a001404a430f86360c3c36552e78f521e02972c5a307794b8e31a808b01614b863d4878ea5bf01fc05652dd810a032405852db8d8e1aec19552d9843e077a84ed09d0e514b5e17982f725ab08840ee52d385520ccc16852d18db24b3e2a0872ca59b035c82950db8076436a235c3f10ac6031423552cb86b227aa964c085014d2e662a0853b17314b1e24884e2a58b201c43752c390761c4240ac81510ed4b064f0835d16154afe37884f509754af61ae89dca577181c84952b9828e0b841aa52b7840a07b295ac3f11a214ace0a382f6a563340c65085b71a314abe3d48770a55b0c4c09145eb8ee21eec2f552ab80e201bc1aa52a9862605041a950a18c924282953c9e906ba2c9a952cef51f26158c7c752a38926138a950c6f50e7e4294430529f80ee0d4a94ec83b11254a6e0d481bea53309440ee5297877a110294ac35d06b6272a949c03b006a1112948c19f251f4324946d03d0ad14a2e24584b0a4ef04fc0914d938316364a939c36f24e5142e27692770a154a26367872ca50f122c91e528589da159a941c64324a54a0608280950efe1e3293fca79176206f450f527d8dda1d02939c1130dfe49ca93dc1fd065d49e6079811ea4ef159c400882aa4eb1a9c3088516a4e7) (ReplayFast.packedGroup 6 0x21ba3fcd4ed17522f3c5c18b930dde19ac3fc54ed8cc653b436985d50dde16ec422884710b221d4854870f09e22842a76cbab170a2e5437d87f9879a1fe42de449b8042126aa75c71d091a218a51cc33f147153a62d590310b61539e2019054a9cb4d4438754e3819a0a928d9c6d323654e3e2d8939903b5435e1b990d690ab0dc49c7484fa152213c42a53218bba1b4431c9319274a0a3444a932104b54cbe358932ea3d308c48f454e1a25e212c2cd823d0d05537e15a81cd29a953760fe942f065e0c9c01294db8282047aa6cc1fd0e124bd419385cb06621c42999c67705064ccc2e154d78a9252faa6ac23503ee06daa69c6410dae166aa68c5dd293942be36482b9215e14c2a5fd4cf04620adc0e681b706ee09ac0f792f3297e14a435b92b2a99f53249d3852b0a5a1264a66c4210051532e0fd81b6a993125c20f8528a98f106c052865f08915276379949ca98b4acc17854c3839a06daa60c6c50c694596389839109d606642c1504f88e60294982844b22ca214a23ac475209d52fea5f86c90a5152fe29685290d6e125c17881cd274d52f698c86ed070e52ee2ee932b274952e61148604a633199431c93a50bba4c62a5bc66506b20a4c59e50f78cee4bd40fe85cb21ed52d611786530c6950be811942f25e952ce36f85dd29594d6e248935aa5b3197c9ca92d904bd4d4e9a98682a963191436f85dd295a4c8c93354afa53a4e928e5d1cb2125449e23c9126a95b0cd43798710a94718bca5151ef8c7647baa4fc63b293d02661018098a837051ca0d522d8dda48b287cc53321f14c9e36f932688d704e423551f38a8247ca91ec6ff24790e8e02683a2a72f0d8c9cb51f98db247e284dc63b213512fe27884bea68319b49a052878dfe4a1aa55c725254d44262469108a35b1b748d6538f8cca4e3aa49c703292552160979484849704cc12552598b1649629fbc20327ed337e1988cde9277187449d530784124c1a438c53b10e1468637791a0a953100428653ab8cae4eaaa47c0d3291d52260a19488a873088ca1c443986ce10e2976c22325d9509609e9424a83315bca0c52eb84464baa9cdc40327354a6e101929aa64b18e499254098c3a5022435c66b10d54b7e05a92dea533087c94c52ad82824ab2430c6f510c120e61128838a7430fdc9d054a788024f0a2efc7010bbd481e3739206a94b0fe41d0507587ee41d2810c0392041528e977809102b952860c28dbea3df47bc9c75475857251d2a4fd1cb271d527619c8710a2074bf421d825c90f702942c5841b10f6112431a815902b60ed4881525f8536497a9cbc6e703b2214c9cb8233046200a415c810905ed526e1b493a8a93350b42e054978e121722a4ac4090a21524e33a85df09b2172286ed02303fa4372888c2252221524633b85c4a91f087c12882a4a91b087c0ed548b880e1a741138604a913134c09047c990c61f24183544b8772512c1de54878cb61ce2a1cc4032871521625c80e70229520e020812f0ee552060ed924703b909f611b827d011951fe025802903f60472a3ec0cf231551ee32986a0a8f3186c314825aa8ab0354a2a504d844e4132a3bc091011e18d2a3ac2b7005151ce01381dca3f315148fc5471881e10c284dc29323b6426c342428987f20f62140c2890c520a02a37caa320462c7a9d4c655275151b6296852f0922155aa35cde30972376a221c443088e195c9d0459f910e44bc2cf531b8c724c6aa34c0cb2315519e26a92790a5d5196248854d0a5146ce37d84f12365435686a8e32a8c7378c809844f2015518633785c0a8bf0f34409c5cf1025517626c811ea8b70504189811c90331dd440c8500a8b319342d55457804a0f5aa2ac43d014d514e2be81a4a5df03ec9775451885a513603f944ca89f01d403881a4a89b02d404b544b8cae16aaa24c1a903cd511e1fd807aa88b0c5c1a954438af20692a20c577034950fe2118096a87b16dc0f6516387f605342649162a87700740584263819e02c212cc2590c46098a3ccc1150f320f4aa1cc5a30c0141ee0ff907b0b8150de0a78352a86b100c1de5433819602c2a18c14f08121432a17c3fd07ad496615a9258a85b0e6c1fb83b8a85703042148096a853020404b5427a61a047aa12c0eb023d0c3618a830d0d95508e1148354a5f3011497c54218022005c03d42e785ce0b6c36552e98ef64ba2a0fc06f00e61442a0ec2290c01506e08682dd05d21b2aa0cc40502861334284539b8b460eea972c40325c94b9e10b939a897f1bc424586d30e2621b440084be973b1b3c3954b3d8df20dc41999113212510fe1b2843e8c1b0e7c1df427584ea2e742a08b3c84eb14ec5ce426984d209d431a409981324b9c94d424b81c60b340824245848a183412552eb88064baaa0bc043233507ae3d881ea89ab135407b811ea82b03cc84241c3840606a40e15413845208842d55411890a11fc3288448a3830fdc8e0504d81b6413266fccc50706337a612cc250b6e30ba654c4b91891329e6538ca9071a32fa653c3890716329a662c38906fe3312a07c089214550263169408a6f712349bd53e7a7ce322c65f82cf1851503605b8c10a81740943a0540984c24fac12f54078cfe31e2a02c7870fce0f428fdc65d0d6a47eaa01c06500c21442a00c27118194ffe0a793fd880a14429fdc84b10452d7e2c693fb075e))) (q (q (ReplayFast.packedGroup 6 0x20844268acf0cbe0294ab2825d06ae06e43578cc30e9e336a5aac755154208bc33c833f125a24a43ab872129c21524aac85911bee418c5aa4df7804619640e7825d04b605c40b4816f25ba37dc8429542a9c30dbc369875522aa2bfc2469103104254f4570451b8a72146a881c6f305520cfc3e5883b24c648c489c949d19862c740f285cb0e92170a82cc3a7298d1fb63aa87ed22062c9c3ab875529c2416459154e18eae1d5459187570eaa5382aa0c26b036d53862fe952d051a24a449689eb15420dbc19c94e10dce556c437886d10f242c4400876b071e0e541ab931d023a550457f8ae12a7a4a1c0bf8af10a963a0aaa0c5492ab2550415b823503a209b40db555b8de60ce43698679293a1c4c2e585d509e22c7457887010b86152c1358750a9c32a841b7863f0da62c542ee94e0aab31524a675505a72e558a0e6c3630cbe029442993ef02f205ec0ec81cd0b0204248ee844b083242b403283bc9d870d8c0d0810b2a7d388e7618e232a09530e11894c2a86318843198260a2071d5c3aa8721164e2c8c33c822f20b20d8c59386d3164624b44948aa128620ce4379939710a62c540dc93289d8308bc88192688fdb1fb476051038cbe08bc2c5920703b2440aa18cb5524d3162c32c9207073a557a760d55b0eae1d545938b231d8241661bb8705056a559c2a58ae129ba2bc48d98b1c9d831d5c3aa8b2313d60a4c550836f1f363b043ab8755164627ac1498aa106de3e6c5938339125a24a45aa956f0dce2bfc9b0852d0a56533c57886210932074427881130b56049473a94311ce13e6e3aa8b270e9e5562760c75515420dbc59383391d821d5c7b78f831f361b9c32b941324324aa482c4f9b96462c9c58a85dd1f3649a4a5c84031f113b0675e874f1d8155be3aa8aa106de1d5c59189eb05262b3c29c8f970e9e3e0282cce7902fe4162aadc7570eaa08bc1b19565265a2d5433c83772ace49742bc8e7ba5ba05e25e7c29307252d565938b2315422b3cab58b148ff308d40fc81b68fdb2d5433c87570eaa1c845938929125a27ac5918293179e1fe42a4815902b6533c9ad841b2ace428c11a8af121822a8431a84f102260ce432b8e751ce22c543f685dd1cf51fe63aa89eb0eae2c8c14986790e421fe4550836f2ab62c542c586e70cae528c3a387491f05528ea5192ef0c6a08dc0ae47f986ee1c1415a95670a961fe4a6e8b1caab71d545938757164617744f582930c7e1b4c1b794e1a9a254ac43a94e10cce2b825e7c755164e1b4c3ab8b23125a24a45aa8acf179e15240ad94cf2ace5324a3a823515420ce4ab58b1503a206dc0f281f929e62c725e7c755159e1d5c5918b2702a61c8457f851d162a162c3738bcf15421c14ab3925925de152c24dc49b02b92f3e0a98755159e14e428d88270ed6208441d8b270eae2c8c28e8b150b1627ac14986d30cf21c841b78339293a0e542e585d52ab62c743a787490b864bbc13d8bce96ab054c33c87570eaa0d8c11790cd265a455c5aa556d807200d412c54d78a9219e4117915706c6533ca6b81cd050e4b7412c556b8da60ebca689323264955a60ae80ed02f9559e33c8377203d2d561b18679164e24a45918acf162a1b4c5aa85dd075e14742cc8aff225e1524a6b8875203e5344550555d8f7255742d55565814a43340bc85812609558e903923324b20e7caae523b8de248ea2d7d0a90d0a172c22c85af289610042c1556188de0ef2aafd2072466557620183b896ab18f431c8b54804b00940ae555b8eaa3e0caacc5710a963dfc2788af0aaaf0ebca985555aa621a0c253885910761c5aaa9c1f92a9941863289060aaa30e2c781554f88e64572931c6f324c5553638391329b6b3bd46da81851ced552e06980a6aa93192c30c5547839a0982a2dc0f328b53b0ea8284a9095a3ec26fbcdf71d85551674581851b8d550eaa08f049c47387c2538e22aa835284741553f814a05f27c4cf971f2a129c7c4553d891a104c28f50d38cce434aa9dc07100de0d4a545c5d50d0528e651c8a8b06662af251cc33914712f3e7b78db728b6061473c4bc5979e2f142e78bcaaa7317745e6553790961a128b3d12f0fe6459a994c639265154d67b68f6b0952385a77dcf9d1eca0e2c77d55338f8e21b2a98c6390bba54c4992451d8a721472a98c8350d050e761ce8634aa5f186c3138440aa2f0ccc9699517071d54b611283528a3b1b7431c85dd091a0ebc208851d0b3154ae19c94d1071e1dac43c451da6921472a94c4a71ed5549e0be80d322b954966e28f0f030a3a22a91c1d100514cf699e85a8aa434e3ca7a83b8aa3f0e741dc551d80ba200c233551b8de213c438955198b9606e42d555178f7e1f5aa8ac65d0e71544e0a4810caa2301341ea8028a1eb079487a550f843e538aa86c6390b9a4d7441a9266aa17116422555098286047a984c1fd2611541e11382a4a4f71c2493d5503aa060e041c18ef2a983530429455059f7a38942558fb2aa073dac1c28f009eef0e047bb52c5a58a1c3a762c0db054917c62f8821f0b5537de76284a91bed540614190e3051553fe01080b0a9fb07cc97394fb8c0616aaa7cd2e729d153de1dc93990c0616a2a7ad38f00f2100c0ed85aaa9e71bbc33185d50b76203c38854f19096172c85454ef8c7e0922a76c44b088e00ec85647f990e607943fc4b93a9d6) (ReplayFast.packedGroup 6 0x1b742c384110a7218f489787f30c32421c33e84309f3302948ee93050896097420c92e49f1303fc2584f6787063bd279ec3a70126112a73bc4ab1e613536322859881a71abc0698d4c9c7f1b4c3e0883b19b60b4c38984a919a5386e329947b0aea11e4a6783b9039e16b270bc4910d9537ae08c850502a1353659587591649352601383b5271d351e870941306aa467c9848141046e08d493d8d29857a00a2080c6d30201335ea7290a8998f1c242e349338da6546a497c48b2471223e36994c2906b199c41a484f875e4c9228ec3bd0895040e3dc83a70205110e32d8438887b10a471f41bba02210a46ac41038da616ac17a85cb01fe4b12080c6f1111d034e66382fb0d5e19ec3ad86d3126624bc49889350a3a27b4149953106ae1cd439b9555149e0cfc41e8b171a52351c0808f6d0bfa37d406992eb1ece3f0a069c67b126224d44f682931eda17f46fa83b719ae334c31f85ab1e8a172c826822720aa436c0699023014608ec2218ae3081a199c42741018cf64f4c95590e1282641ac70d8355020604040d08141029e3bd473b8f9309e213f425581151f0e1e5c21e87750bca06ec7cc85a31e7910f606280bd1f1e10f46a44d4795a2351c7b69031043e523ca4682a51a9a009c03980db07723ee42148fb29a8f24d49e992ab21c2504c8358e1b06aa05040a78f9309e212ac5798f870e1650b48ef84e49a531abc369851d13da5554527953106ae0cfc41e8b170cf61d6c39b8735052624d44988cc71c2e34a46f585fd1a8e087ca47948d08ea0a9400f8023088e068c086841b02ba05d26a3c6d313da20f458b863f1a8d37d62d885a9291e41342254deb8da627b45278357107a2c5c31f867b1bd6351c6fa92eb1ee23d9e2ea8dfba5ea2c7a6fac44b1ece15eca944deb82e254d42b88f6e9a5319ec663851d0d5e27b414995312aaa293c19f86d306ae20f458b8e170eb61cdc39a863f126a4f4c95590e1282641ac1aa81a10282053c694809302ea351c0ed801f0046057420d926b088e12a42ba8f949a8f1b4c2d585cb2aca21643e0883b0e2e1c4425486a905a534a66f58d47095234a26f5c1691f1212a46fd8deb02fe37d27c4ce751de605fc75f4e178d5e1d6c39b87350e3e2b4429c8b011f12385c2fe903125ce087c0ed82a5004e008c15d807329ee04341dc87092046388c26e832aa06316ac2d88227285a408c8184e179c2e05b40b390791dd63ae40bf8e709c2f385ca9a84ad0ae23d9ca648b549f132b4429c8b010b1624d49e992ab21c2504c83583550342053cab781db004e007c15d83b929ee029c38481750d96148c7c4556f85f616ac2d8919f285a16cca3755658d06199c571555b80ea1812069cd4d1eda3f0c0699506aaab1abc33d875b06ce54c2962d2c5096554c6357851d13da19ec3ad86d32a62293c19f83592aca20f631f81bd0bba4ca42cd86a9107954c6357867b0eb61b94a438ad127522c5c4068ae28a3b1abc33d875b06d21472935c6d308364d6c579848b0de213c4389887510de212c40387bf09660b5c1d381b9088216c45718459162e199c41fc6390bba1a0241ac45d0d011476357867b0eb6197466382fb0a3a2c049d48739162e1adc571880d15a2106c9ad91e315e615d422091c1236651ba406c6670bba18e41d7845d264a1fd641a86808a3b1abcaad8a4f067e19ec3ad95550cba1b4ca4d8b170c72177428e8ad1014a55bc57186672a621a0c1d3885908921f9493594308a3b18e424686d308220ebc28e932502a620fc3fa880d086a12d404980ff02f55556369853927522b4458b86390bba2b8c33395552adf0a34a8bc22f2199331e3578aa3198e1abc33d875b2ae655bc1ab87350e6e1b4c35789ed149e0a4c1b79516aa574b240ba5517aa2e06e4a95556faae6331c357867b0eb655bc37189ed149e52c458b55738d5e19ec3ad86e506ce55baa95c3392a560e3c58b87d90b5653ae41d94eaaae317f4a96556fa90e2b44ab59565a7522c5aaadc6af0cf610fc3ad54eb8b965272663c6af15461bcc19c867b0eb61b4c1bc836f087e293c1a682a9198e330c7d5949b162e52cc43a886f225e218c2519324a9cf1bec43254e1a40e48cca738ec0a987162437794eaa6ab0adca614f9b8cea1c042e147ed89e212c2357c7ed0eaa1abc59348498a92559a357d355067e1d54357836b0eae27ac5918359052621247cd836f03062a84ab385791dda438477c4849a6aa1abc3aa89eb06b20cfc3698f9b06de2a84ab3854b0a922b845788aff0de213c4424953c9f371d5c3aa8b2313d60a4c1b5838f0fb220eca70956706ee3e6c8708f9ca9c30d34550955b1ec54d563aa8a4ca2ab03b408646af8eaa1abc593510383f2170a741c153033206040bf8dbf1d064b7483c817499b71b4c9aa41c18de652740e0913896ab10041dc47c7839e096a357c7570eaa2c8c33c822f0d5e0ddcab3854b15c22bc48d98b1d03fa50bc01095008d5f1abc14c8679051a1d54526833f0eae2c8c1a68aa106de0aa4379955b10da21e43e3876b06120e54089818502fe2bc4a70854b20e2462c6df46af8eae1d54591822f0d5e0ddcab393090a962c7457091b315e11abe11786790eaa293419f892d12520d345508b5502a61abc2a4955920e2008c578812502263a0a357c1530de60dbc19f86d30eaa455457f848d2206)) (q (ReplayFast.packedGroup 6 0x40c13d47f9835e0caa081c7f90a924d6c8f186b70d7a040cab386d913aa2a4c8ed8885107604042e585dd0baa2a6454d86570b5247048e341038a92478c36484890d6e532432f841b298e4774482803b08de1bc4278826f077a232c0ec81028ff3290454a82b50e0a559c1bb854b15aa2b94a6e91b315f1179633185d50dde16ea13dc339067e18ec36c85e504f6221c442912f108e212c41d89010a92275c80e95670a9223944718a312472533c15b81d10ff1240631d8331067e0ce42f2827b110a20ec443884b14822a5415a87051d061d3c2a58327120207f457c4e83aace2a522f2c63b0db23a0c2a490c3110e1ca42a285e4a18744bcab38a8f1462213ca984e838c761c8436c8ac314822a542a287050e52558c4438d9f95ee282e897884e93af198c2ea86ef0b7242a43878101078613ac40a956713ad240633185d52152040450548158e064da20e0c0e901a61b640e089011b3e15249ad8815110a20ec499851913ba2bac96285e2902b15249ad86d923b6277440a951a9b3f1b644ef91db0bc622141b6883b1266146457292eb15f1240674189010a92478c36289051b3e4d444994d9f8c76106c3908d9f203a19d497e4905a6b6241c482826e92033a0c31d86d9152a559c2a58ae5126621d4437912f10961d9c97b89009d073a0c2a58549102a2b92741c6f30db23a0c499851929a252742e590c3110a1f2c8d18af9258a45328d1d35b15d637dc2ef514d95f219d493550c38cbe1c8497b955f0cea1c042e1804b2186106c9ad9391299253044828231274d430e4848a41272e2bda741c63b10ea21bc897884b0ece4bdc48091e30d7a48246fbd1e30d8a106c390874d25f9367e33185d50d0211648ee4901921624245209397014a2bdc56a85dd0b32199c34083a72a15205694388151265178e8ed90c32669070607480d30382178c2b885750a9615245728ac315aa13c42a2845d2021178e31d86d90bc609ec442888b10761dac28c94e68bc71b6448085190bc60db42ef901c8bc7178c2f2d567151d178e36c863b0a8a1ca4443888b225e1dac42795672a622a5447288e3153228c41a6822f06b60e3c1c8828d299e3a0c6fb42958cb216b20e0c0e903821d3c2b885750a96152456a8ae515861174278836f1fd5070637980d30c761b640e0827b110a222c3e5883b0ed624cc28c949d0e26172c275829506da177c57582b18cf2484a14ad33513be27744f28703092219d42e184e303ca043c185427b8db21ca48ed854513b1070637980d30c761b6448089330a325344a4e85cb229a1ca444287cb03822b045648ac70e0619d42ef85c324660db40f291391475070606986d90a3224cc33c94f701a61b6431d8729110a1f2c379949d0b96534428c87130cf2222c3b587c1110e1fcc27f85e50bc608e417d93b7071e0e4414a867f05620abc02087710f523f940e0955f038a367c38085df04f6170a6cfc1852942468c6cf41c18552070416853b781a61b6431d8729110a1f2c2e5867911161dac1ad955f0e02177c2e1827b03ca09ac18593b7072a53be0c28db6a76f19fc1c58436a4d72b9457c8af70e06170c91981e5227229028a6c545229a2b0c47f8ac11592533c881c7030cea440a480c63b0db221bc3b3872925ee15148a68ac311fe28eca67935503ca53cc0fc8ac8855f0c2418582af00864edc0f44437a02a160479b42b1806600b421b40e981a618ec36c855b0a7612343948887110a21fc3da884b1012432c935842329ca03a41588341068644b428b890113b60a4c1ae86170c22104ca77909b215203042f1951caa37559c4ea42b181d20ac406986d90c7614ec394888b0ed621fc8658885107624cc28c956529cf4074ab385df2a3627523bbc381071a3c62074c2b124d6034c36c863b0a761ca443f90cb110a20ec4438847091a539c0748777067e55bc3a787470a9644b456d8a91147a0ad4a6e556fa9ce1b64246863b0a761ca443f8887108e221441d80e90e42407433a858d0db2123431d853b0e5221fc8658517081a4bf2aafcb0f2466291a3bbc0d30db218ec29d8729110a20ec499887f219644b43bb854b15a55396017803309694076ab38a9a8eef559c54840e98e32162433185d50dde16ec28c8777035a0cfc1a080e90f5f079c3d782b29a3706741ca45198baa1bbc38842b1a4d6034c36c863b0a761ca4442883b091a0ce4379949d12661c4c2f185e509fe1464aaf94e505f618ec394887f21961c6428b8fc11a36105420b95710eee3e5c15782b105260a5445588a72039539636c863b0a761ca4445876b10fe432c2a5912d29ca27faaafc6d90c7614ec394888510760ce4499887f2196557cab2c54b225a2b4aaafc1530a760ce417d822f039a55561a68fc08a3318ec394887f21961462a98c72115320e762c5955f240e196433c822f073949ae93580d2aa53432c426551b86da4cd2a7bc36d0bbe1d443818aeaa66b0d7499a54e78db218ec29d872910fe432c92654e586ba0a4ca61c36f071d4bae2a585dea58b0db42ef526b8db218ec29d872910fe432c426912d157d48e6547884f1531467e563845d15b109be20d87230cbe0294a6391dd0aea11bc8f194cf29920ef43648231039e21ec12e826f036d1abe2c494e681a71abc0698b288b5f07442d7505585765352818c2371f6708d4014467d875e) (q (ReplayFast.packedGroup 6 0x7f431a930905160a648ac5333a1a62b5a97bc82110994b1607492c5158a2b2c5618ac709f212342ee863922d64bae3698831105e44bc404883b0b3612c438b81b9059a03fc19882ef14754b1692784f92476493c6cfc0e908c613e46cf819f0ad9367e4188d9f091a20b48589186a49f2bd45838b03109e54a441b47f188c618f43f8882f10b215b41c586850d1218442e5933ca47348e4a4d8760a23b1b4c404883b0e2e1c4c2e586a7223a16a291cc0e90da648e45628acb151e2b1c0cf84f9242e534291cc0e9241613e40cf923924772c448d68afaa47313e436984630ada20c4417912f107648e4909c6f3249d482e8d38b06a35b12348d651a7952e55ac5814f99867e0ce45184ec1a7a6469a074c0e90a7e14e457a40e9958a14cc56140d381a603a43ab8b289c37126481f4dfb88e648023f6c48b0fd92bce0e794d48f5f0f3425d46af891648ea218c22f24ba540496e81af04b90bb623981d98ca2073620d844681a70734074875701a61b640ec82ed08e6194420d935b088210c44f68a4f15e6476c19f92f7110910c61d386d9058227b457991db091613c43788887110a47045718847101220ec259893306720d04a3786af0cd60f342de80e5035a1eba176c0d301d21d5c0e681d9258a1b6439292eb110e1fcc17684590b0215d434c847b086224c449a8ad1149e0daca678545067e553c0118fa3028e0432218c9ed15a2482c57186490a8a51c2176c6d9258a4bac442883b0e4a0bb45688a4f06d6151419f843112662bca176c6d9258a4bac442883b0e4624c449a8ad10a8a386c579854709224d8487294cf0c560adc21881630b0613ac6fd833915461c2ca6a82ed0d9537ee38987170de61bbc2e58dfb1545386e41d880909e2040490991f88863151c7f241d981d219cc0e6875701a61b64329822f053610c43508f990b962b442a286470e52221c442912f0f8220ec843810103b2386c527833f0e221aa416881b904b609740b4936115e5386e3918ec1162d07661ab835b04b6076452744318aea532434684730d321a7c22c87570db22b44498893515c61514323840f1c361ca458b8887075e1fcc21852f7907624ca975d1db205a27f2962c35d13d93e66339865105363e64350526b8e1e129c2cc5269a10e0ebc9a652478bda4bd27b3c4f102022d1e6fb84ae9537173c5ae41cd81d21d5c5808b4701d21d5c069853b0db20734527835b0e5a21fc8658a9a839b03a43ab80d308e61b640e689ed23b621fc865914915c5073649a89310a7602949cb9305162e07348f6887f2196054c7b352318282437a909c5cb24170e9c1d78b170c9a491a901d2030e59468ea1685a8968f034c0748757168e1b64580920515a1459619c949d071e172c14686a0968f151429d8b46a29b111cab08448a15f42bc891c62b0d9542be15b90aea20751d436546af8db21c6435750f58aea4772357c48b0d5d430e7f285791e1d07660ec8b16a14f07e4999509b83823db280ec59707613e1e01a803702e93d9e29d924c9d070fcc3b94df78b960e9c2d44a9ba25a2b8a074c0d30e4a03a43ad4a9383163792545c70f093e4c92424c04b009a17222a5c63304b909be3318a8a81d303a459080e901a609bc4f3854b153a2a4c4248afa952714ec36c89e71536476a2a5c6d923b6222c3b5835d0672221441d893315da1c0c2a5920b071e0a3c1c880c30de61c4c27f84fd09d61f2c48c8a9315f6124440a84e321ca459408794a50b660aba549c6d923b621fc865853b152509be6fb85491236247436c826f159615143238729110a20ecab3891d1236556436c8a9d06723a0ca4e89331632172c8818aec9bef37dc57d4e838b121b6438c83391d0629241ad827b110a1cb2741c3391ece221441d949d2342172c9198b109bef14ec48d891d0e421b645728b111d062a7438295051bee2922741cae5162214ec36c8e8314923d9c91994eb11093d9e48d891d0e5247b43238b11272e2b2a741c53b0db237de1ad8a9b0e592b9629d91ed153721fc8658a93a25a2b724ebc3391265241619f8339146d178e19f893284f71bcc13d44379986336a158c53b0db2481213dc2a919b503a606986d901d224142a484370bbe2c6c331827b13d2426c2a486790ea21af48f185ae84f724142a485df0db2275c158827b2ace2a7a158c54909160ac4577443781d210dc1bb8a9e8b5f2b3422e8ade886f1d343a4836d01a603a44828549124a248431d86d9086e27a4a55829323b6178c443888b0666212c3b58a4b07260664a6794c9046a0adc2d78b1b03f2170c0db85c907fa088c0e886048b5f0a4c331935d16261b9c2d744378e9a1d2406980e9120a152431d87210db2275c3948887225e08bc549833314962a6c566843724d22c4c1d790870b96173458d85c30b8209ac9d08f86886f0ccc52580d30db218ec3948887225e1d34390828d071a3b0458990870cfe10da54dc5491bed2a4e48289d70db218ec394888b0ed60db42a489251242533c549828d04d60e3c9aa835b14952a4e2a4892105f6535caaa49d7924a24842a2826f1599241631d89018db22bf429d86fd891a1ca443f90cb22162b7a13dc63b0e52221c42388850e421c6458d86630dfa48c41548a4b0cf208bca708b130b9a429c87a909c83833d9c7c04103a246119a074c0d301d20704198833f0672) (ReplayFast.packedGroup 6 0xece1b18a6483e71b4c8ed88851076204420d946503e61b4c6698a9683e7106ca3286510ce21c8438282b52ace0ddc8a794dd07ba37d47c6815b02b2148c43990a324b207cc0fb8635274e09941d283b30c021a8423b807b069241b408786af15cd3e3620d903f21ce3ae624b8499206218d26fac06d007600d40339411252528de5d88bb7146d351e6a38932976f14ec57a4a37946e2edc57a4d4786624c5c25e4bb793c21cbc43f90cb176d334e90984f115cd2ede8968ad697631d4c5854b9b87860f348118bb897272e2c43f90cb109a2b125c5d1db0e52191c4f94ab39b9e3a440c28f18946f0d8c5328a3694eb452456b4a658536545a25fc10f097d28de57a875304ea1b4c5859205158928d65858a970e5a24168d592128f932a5c369921310de201c3b384af074e481c58591ed160517c62b08f8c8bdf3fc41c28f92897f0cc4836443b8a66461498443618a66461492640e981a61d84074865b08720d8421d86e3160e292457d833f09f212fa21dc65b087210ec58384f914920cfc57d85331f86172c58885cf25ea2c6221dc65b087210ec27c85ef0da62c4454e8afb0b0e1c7424691808bdf13e43698a75146e484c43790b12612299221dc9050da62e6c53c8bb115661c7424685870de60aa48c0933309e221b45c5949d23421c0c2e58bb70cea170c0f2836f0f910d863b0865b08722e4c37193ab27520d5c21d84f9146a4b1439086d320960cfc2f782930fa2334c87085fd0cf2559c1bb83611f7a14cc4858af90be24bd40fe82a5209a033405193050515334e6698f6b1eda14cc57c91b90a2205340cf8eea99a7504c7608355029648e22f7c4f913be12fe299851a86c3162c2838361099a132415d8325204653d4a7e443b8ec2196c21c8b930dc64eac9d48a43067e0d5c51a8705258a35242c5872113c2244414984bf09d619e41bb94a30bde41dc66985fd1bea43ec08681750876027c7d9863499a754d47b28eb902da060c77545efa58a504c95593d321c2351c82992b90b5605d497392dd050112fe4f0891114860cfc1ab8a35258a352436987d1160a0ddc97a81fd204617bc6a383250786043ca4984bf15cd28d61a6901b20960cfc27c86d319a62a5451a921299a70cfc27c86d30e3a1234299913d19a62a448c0d3352425412e520913d1479406e1a6856d14862bd438e8a9713c21bcc15482931c7e46025c9c7611726412c80d513d88c24de4984504b89f2196c21c904b148a44f42998af6a27b0cfc32d84391f86172c2ea92f5161d412e27c865b08721b4c2ee863920960cfc41e87171f8621d4299912f0b3606e489e836913bd44f68dd89dea09713e432d84390da6412c2998a40a0971774382865b08723f0c198837720960da44e582930fa2291c97a81fd20460c941fe84dd0c0a089c7c9504b8cb610e439c86b9064e41cc0fe91bb148e1f444e5501b9726412c3b04fc39f864f4c76094b92035412e32d843914862c0c19f87050cb61b4c2ee904b10ea040428c883d2ace0ddc89e87390d722b9c86e8b04907b0cfc41e504b8c7244bc933859b0372412c89ec36913c1412e8dd89e09f873f0c7de4b938ec2196c21c86d31726412c89e873906d2290454a8af72962277a89ec65b08721cd47cc8a41152a2bdc37985dd227a4ca44ef81b9237708bc429504b8a6613e43b0865b08721b4c7cc91bb20953f0e7e194950812556a5c9caf50cb610e43698a4316062a5ca5982a90b0e1bcc5c9533590da4cce379934281d3034c07453098a6644b297bc2b502160d2417952eb8cea170292bc65d23f6495a927c4010781469e29f91a699af212c41847d18cc617543778cd68b6319542d8439d8a7e13e4369884f0bba0e7489786a710ea1c3a1b0c4c30a0d03a63b086d306c203a43e88ac515962b0c4ec84f9091a45ac418882f1096202425783a7249e42a43338abea49f172c2ee918f158d45de3798339249d1f4607492eb09f245dc3e88afaa34f116c97b5177a5d613e41b080e90c7a118c98489df0526469c54a933322ee217a999c6850d12198c2e592f515f1469e23184f90da61bcc19c91a6a6134bac27c80e90fa14bde40e884ca5d70d8457a89e1160e0a4c426863d1046212c99952c5807600e42d8524f8e2646ee8dd8876907b0d6441e523baa46557291cc19f1de5469e389917710ed46063ec94c29b3f1c0c26f439d8da646021b0c7610e4219741b4836101d20e7427c92390e0a367c5658ac3091a45ac41791a7158e1b8cab1911d067e28ea8d3c5dd0c724baa6cfd2390e0a1d841b0839d09f203a432e87211b3e558c8d3833f0fa229028d3c7610dc613e4074851a9b3f1d841b0839d09f248ec3b083611b3d46061d79181109d367e6cf839ca0971c5c38985dd0de62a621ced1fb0cba1c844878911158a0e74382924f2a0a4c221cecaf50e3a2b145838369152e469c19c839d069a290c65e827b25ed0e76390839c946b21e43b587f1833e0dbc1c847d1a2d61e2e825884c8adb0cfc51a43618ec20da48fd865d0e4a1c8407492390e0a4b14371956306c22b1451d84f90ad90d8611c930909f20d84524856d867e146e88e882f22d50d8627c86d308c61fc4404911d067e0d0c1c48a4106c215b424687d1105a12c43c590b1020a038c28d53098da62bd45838a43067e4bdc41d8519160a19d4390822f06ee))))) (q (q (q (ReplayFast.packedGroup 6 0x3242a684910a521d84381867909d62054271804d0c6641c40ac811d00ee01a403783a1299e4564aa981f90d360a121eec3dd13c124ee3258b03206e290a1eed56701920c241ee836b0e0a1c8c33c83770e6e24ec36485230a42453c75c806700d206947c3493b965a0f74064830906d61d4c5738a0d10b21bc4278848b0e6e1cd41bb870506ae07cc369893b054e0aec50e8ac50c965264437886d0f7e200425d83c3204629b419f82d124fe06f414990d316e5283637884f10916204450693b7097528760f9938f285a408c8bd8b06941b204441d8933067e29b249dc723229e1b2c2c7859121ce24ec9d343dd965a0c240f986d306ce0f744f98a21141a15148be848b09e22214404883b095e04041d383af0b96287437385a90c9a1d821eec3dd2acd204ea50875087bb0c241b38b2d01920ad438287230cf20ddca6e8761229e0f74409864d24b21b9c96285230a423ae2409c6d3102615148be8887110a211c408883b166e0cc4499949317112cde1948327021e07943578b67171237d45c34813971a2ddc5dc8bb3091613c45cd866b10250f760f986d316962cdc8ed848b0de20f744424b2d819224362a69566901b12442a6853086132784184873b101a2dd44868a9706720dc459682c1069a0de47ce4b2d8612203439d8b2c96eb0d64596d455148524364f0880d06121bb439d93a9146e2c0c3728a43264e172c2e7934690e700e401b82f6901b0c2437686d313c22c2c4068a9706e24cd480d480d86124b0436981f3158a2c2c2a2917d10fe40944f086ed06e64e94406854522fa221c897864b216a2c1497a92470b96480a406cbbb203619b45ba46ab9696406c3368b2c89fb1ce4310946486130c2458681f30ea62b1458393a91606203456b430981924b04a37887306120db427e8b0d29424dc227fc67926e113f63698b0b15ce15142788a34861321cca378b0d2582032439186d3121a2c2c54b87190a8a45f43798339146a221444584eb09e213fc27e87cb10761dac573949d07220e3c38184910a9a084c06184e3021e0c2415786ad0d560a9c2e78fc324b62c0a9b8c70326e15286338876090e751bc3698873161615148be8885107652845869499a9320322a50cb0d056a0db406487052ace1534a6e8b0515ce1bbc24583dca933559c2a685e290e751bc06492c110e615147e783771619524e8d08b8690e72ef4ab383770a9a141c4398b8ca8df07cc5625195a32a1d02817c48d205d47fe33791fea8ab1b9451b52538dda42aa064c0c924a54d1e97a8b0481930dcc06450aba1562132929caf50192494c99ac66d15ad494e0f98ac50dda46548495203a10e2c0a8ffc5ed293216a28e5c643075e193c38f86730536495c117840d25e6097c0dc8093268e494a51bc75f0c9e1ce2064cb0d146e03227d9c825109928de3a980e8819303241ab81f304ea1b4c5858af524062b12064cb0d03e609d451b80c9069a15b45c98fa2819303245c9cfb3161503260f982750ec22e4c329867119d21c841bb94b5045e0a6c887825f019245625c9c1f304ea1b4c5858b9315e9334e1129218946f28dc3b04833912620ca0f9ccd3266a15b41a681f30da6472c38d86ed23fe0dc4916874111260de46618fab093b12747e151ff99a62a5a13dc27b23fd502e3369092a48b21948589244a12318fc84853b78786408a9bcd40b10d93ae68738eb90a5d4d36384913299a7334c8e5933506e61bb49a1c741112620ec2f1533588864cd299ec37316194cd60f9875ca62f106ca3652638bba4c94253870ea3734e848114df58dde19ac8dc4cd383e6460436981f319a62c343769263160e334c24881f3161a1bb481f83730e82224c41d8df525270da45324df58836196c6fa86ed0da619cc221865b02b2056c20d87231222290c851833f0c6a1c4411a85cb274e4bd458291a116061b8c6a4526386e6106c90394c723ba0ffc9e18b0724731c8c3399062a40f1d04448876713c2476c5854cd383e6334c8c0c67b0ebd334e8c091cb160e0dcc5218cd30e1619cc19f86ed0cb61c7c36991d7112622643e0883b0ed61c442e592f5160a4684581858b0dc64eac2d485ab2752528c0dc835705ae0e3c1c880ff051a06640ba86a1013e5152902c73f111e22428e5c1f3161946e62e785baa303110c669501b8c920d748e54cd383e62bd458591e51619334633994b483e746e40f99205199b141c2b6834d0da62b9c24584f119a233345219181152d07ce80d841b03e646e4669876128ca1c8433c92570bc645ec56b89e110ea4bd433394f0a40b461480d47c996162b9c24587c8a37307cc2218760a30b106ca32517b95ce2b5c8d98b04a0971c8433c9062a06314a435e8750a0371cec0f980e89f87290c9318a9699b7336c4424d478a7645ec8a44cd383e62c1a53bc83b02011f2639286d315ce13c451a87c906ba27820f9c75303e62c2a53ac5ed0d4107ce0f986710e42334c53a841b28ca178c43787670ca2351c4f08911121e452c43d8b0294db29b452f8a770f5f122c27886f10f5d3ece1ad8a4294eb334c0f986d315ea14ec6a38a750e59351e1ab835b14ca274a669c1f30da6476c442883b19a6106ca3285e299a71b4c8ed8a7590fe432c53a45e395ce178c5214a7594ea2bd20f9ca3703e62ec2439c4f11f990f7641d881109e2351a0f9c1f313c2) (ReplayFast.packedGroup 6 0x537627a9212a9af423497385c2a03b0fbc80e54d5921a50ba6a4c6571a914186391906094eb193453a540b8dee502a71fc7231c7d4a0e36e92828b7b1bd42de4a358db228d292bc71f24ad421e36e9086a9970aeca6552678c8a499a9c6c6d7271946be36891aea9a301c430254398ca219cc052829b045e0974225943928f54c8e32285cf24ce4c8c8d054cd853610c2a61c40508fd4bae38092eaa98315248f154bf82263a92a52c077294952e62ea85cf14fd2176858885c9713202441d8b88a93f527c8f652c58caa4b1227ec6e506ce13f2a38c3af28e11f26ab687230f9152d6037847ea967173c5cd932321e1527e2e7949ea8e3116ca3854b18c7252b62ee933d26a21a02a52c06f09011a0633384610d01528678b81851b99527e8d590f0a933029412c54938b96463a5a3cb4721e1434e31e90d2a8df067c2b5483f8cce118441f5455853651ea8cbc5470922465c39c53b787360eea9c7c29b0d414d9627c86d324254d3e2308684a68f19943404baf8cda2eba831c7230b1a19dc8314a758cde29d254bc86f10da1d9c8128a96a68711642b2533f8daa52b299ec6d126c92cbe2308463165d4cd62318a509beb19bc6fa52c1845e19cc14d8282a57719cc142527f8baa21aa931c28d071d496e27c80c8a4b3031c3b750d5a1aa3fd2924c22f0509491638386770b8548ee172817ca41703b4a8945c58cde1712419c3751065481e1e18450a407027c20e8446a397195c85691cb005147be38384e290c3175443051cd827a04828e5c3b508812e263698b88a38f193450ec6e7143938fe2c68e3ea34719dc9a745a98e0e16a28cbc6b109c545f633787070bda17028bdc6d324c5441e07a8124a14f1b4c1d78bb090f7189c1424833a50e204441947c98f9221ea81bc665293d386e09290c11c35406e33785aa9f8754442e447ed8da61fb27b3c63b0e5137d632685ed1be916a62d4942d238d38fe24892489bef106ca4386b70a5137d68d185c49a53103c34091cd08a133369868124998745f483e909e977b08d48534bbba5ba51f42234bb38cca47ba5d8c5dd26b24c925d7c40f2a912e6e36991968b7317542dc4b8d8dda21425c5c71d0e7a224c92288909713122c7b34b878cde1c242d54b7789e2122c3698809107612cc6fb81008587177431c86ed0da622544498a8b225e20ec2cd82c30e212dd60b0844696cf21944108516969b12c48838516951717742c386ed0e361b4c44a8893225e20ec5458864969718cc1434b378ce61c8c3288f8c965b18a412f4b0d8c9a16a2581c65304b92b9e0fb8326952f4aec3944a79876a0e92536d4c9299a14a252fc15b084214c252ac6330c4e28360fb9500927719b439e47c98c5243322dec6690b79178e2ee8bae8b571bc4278848b102220ec25d91cd0201127631c861887bb0efc205427b83b653d4a7d41f387ba2952064c5ab01922b9c0f98b0d0bc621b4812909f15ad07ce24e8b0b03e62b1406485ab04f6178c43a912f0f922c1c427893a8f932ec424ec1f3158a03242d586d3146a46ac2f140c984f628343e48a9701922c341b8871b0de616ac0f98ac50da62b5c3369093112620ec9098a5f06ae4ea4581920b0b0e12748e54a5f81922c3438d85ab14861f2454b82a90de60d3419f8e3e941b1d74064c7c903e62b1413d80c90ea6526c90540c98192153438185ab14861f2454b82a90de60cfc0f98ac509221b4c585881306b628d41b68a0d110a13ac99f493ba9362c0a3e4c70b0b56290c19f81f3158a0324248827b0da6243449d8a351616297c3e4875e94bf032413d86d303e62b1448685ab14860cfc49d8a3506d22c2a51ac54522f924ee58686ed110a21fc41d90250e22172c97a8b05267a1cfa487c2bb1a511f2632e8723045e19cc14d925722ae096c12f87c920e64b7414247c9a3f6197439186e3039e1b2c15e856c8b5716ac21f827a8b571f242d58a970de607cc56286d316162c342a2917d06e221fc812933521251f262d587c9019209ec381854d10261d843a6854d06c608bc14d913b22ae52fa2d5c27b087e1d7413d843f0b551aae1d78f228b5709ec1b187610ca60ddc117829b221e4b7412f456d8c66107c21093ef00510f7653c845d14bd0c2638186ca84f70c24355836707ba0d5c2d58a3506f24cf42b6834d19861bb438d856d148609ec54b45ab86121aac1b380c907ba0d5c51a86ed13c229b40ad8159267a4d0c37680c90e4607cc36984910e1624444878ac514862b5c851833f0cda424c44a8893225e1f0441d893b0e221b8c32a85cb0d9616ac15381b905a129b651a8373146a1bb418486ab06ce4d0c06486ab21ce28d44f086ed06120d9c39181f30da61244385852f0c42107c3a08895225e2cb43718a6c965b1b2c15d952114db24ec5624a3587ba2c32355c3dd267a1b4c3558a6d17791aae1ee933d03e61b4c3558a3517151aae0f986d30a8a2d344f986ed0d5529b63769206946b21fc812927d16192056a818fa887bb0f7440a80c9061207cc2b68ccd06d60d3439184910e06153483894650ea653240ac81670c66189c31587350d960afc0da8a3522b20a142fe82a5023a01e428884e2946b01cc03783b90a22388a40ac30906ce0f7440a87c8943b4b1491d47c983e62b1458585450f9120561b38357102a28360f986d3158a2c2c2a28a34902b)) (q (ReplayFast.packedGroup 6 0x45ee372929322f6156c3ae4baf8c8249423f9c4ed251508ee3f9840f04762eba9e0c53b23d94e1e29d9027104a49c28bdd3c1161245ec3e38641160a1b3456f9211112a22448978767229628d41ab938729554f069498b2896df48445b7532b8956389a949cadf27822c2499587c722f619042a091ed110e22243f9876928e22bf456686b7033e4a14949532b95be1f1c995917aa7831d5c5824731a29214ec3985387a09e2b3288dc07322354e0e2459382896b12341d785390969450e8a18f46a70713b4257537da04a48429bcc4ed17292c16582873b0dca1d6a3f7c6390a660ebc208884d08c61fba9bac6f7239d4d2633290c8a6672204942532b8c821b346a3529395de15348f151918b9a21aa821c46124a22204821517b8dca2c9a800c5cd20012c163728b04a1f31234299937c8f8f1f1c3738b12960b034c3b04adb8ce641823e3cadb160a1f1c06490f924a2181c96886ed09f21b3448a873d112620ec9c350f9960a416643f902516371bb48eb47c7960a1bb437387c710fe409439e866d15b11f1e58286ed15b6473c3e386770dce1ac451a8ac715ee4d6c5748ad9213e16ac4494b05960a1efa587c3fd04461812582c6e715b61f1c82c8b0516362c3a5e1c63b24a12c6e27c85410cea1b343588ad915ee46fc2a68ac715d216ac41788850aca490422c920113c52c3e58284f915b61b9c36686b715ee2b648df91e3158d2c1627c8b1b15b52be602280430b791f1e3e38af90f7d1f1e57c80c9160a0db43768adb0dce1f1c39f8893112220443b38a35158e473c57b935b15d2122c27884bb079a2b62582caf901920dcc58286ed15b61b9c5878af70e7e224c4488767146a2b1c9ad8ae9091613c441984bf15312c1637691cf15b52be657c8b05178641663738b1697871b3456d854109f21bbc334873d122a224c448883b0ece1c4c1c4872c960b1b9c5e186ed15b613e42a091f695f32c1457c4b1f89f22c6e0cf90f8963313342834b0595b62c14444876909f24642582c6cd15b6150427c8aeb0dce2b6c2a086cd146a2b1c58892410766278a575c6ef0c7617549ba44bf8d9a1ac4408883b097a12fc3894adb8dce1b9458a484f912a224c897883b109d2b26376932b1719291e33d875a93cb1cec06944358baa17345e3423b847610d22f4d3c10bd10b0e3e38b1d20b22c143ac82c2909f1bb48bd42c3a0b22c143e38b1d16322be458f8b1b0dda2e34449883b109e2b242218a47067e24cc57582c32665213e57c8b1f16322c6c5c68895109644bc3e38b1d109e2c3ca4d89e529ea2b6a82ccb1b15f22c7c37684f920b21f1c58e8443148e40a41b99378a3ef067c1b991f6a0b3067c56495190a7e159c415902520b22be63e38b1d15f22bac2459293160a13b43a98b191636067c3789349159214fc2b39493105d4d263e38b1d15f22bac58d86f125262c140cf8753163213b42218a47205221dc3b4856b08c22b6a949c7c725254b4e426934925052be63e38b1d0eaa1f1c58e8b0525a62be42a691850ea62b2423e8b190a7e118c80a52d395b654648ead309219620ac48bc53322d524562a086d909f21bb48ea47c78f8e2bac2378b05033e5414564891525a221fc81292d3122e2be2969c41b28ca416656d9211163d245e9c58b1a922b11bc582819f0a8254145648915122e0d741ad89e5148e4e5c58791ed10fe432c82c8af926122b6a82cc64124021164a7e47c788de2c140cf85412a0a2b2436c848b09da4a148ce91f3105e2be41ae880913ca4164257446faa360d5ca908b190c76546c9698aeb01a61bdca828ac9239e2be49c1873d112a212c48a891706ba279490094c70cbe11642ba846f0d0a5324a67828d077a08c43e35521a5a62bac06986f72a0a2b248e78af927061cf444887670db211cc90091db13c9546e9698aeb01a61bdca828ac9239e2be49c1873d11221d9c36c9385214218ec4f28dfb16314e0e3368adaa5a7541456486d926b64e0c57c848d2a362c7c3ab8adb16324b4c9be551baa0a2b249ad8af910e222449088adaaa0b28d4444876910fe40942a2950515b5546627c8b1aaa0b484482380d31609411e0cf9046a9fb1b5c39488810ad144863299120a28b0dcc8a2927ca9f7035c15254f7867e1b5438854f58526434a898c45b226153ce376873ca9e30aa43708862a9d721c444842c3971a0b0c44890b1225a2b6a161c5330a722c14564875908862c6458d8a470da60cfca73889305861f0441d8b0f0e261c449d484a90b960d5c16b81b92119539e3328742a9271b4c404883b095e4cf438783a729262c3a9c1c5450a762b24999d35b15f14b4e31d92938eaa2c7288cc6a10c9e1d72660c20322311fc636a87c110764b4ca8c933e8f8b194435084730eb90b4e527834f05a61fc42e583570da60da44f68cc125a61f1443c93650f7d33060dc81bd211a2c5a3f8c3570da60ce4a4e88790ed6034c3f880c885a70b4c1a74cbd949e0d6c595434f81a61d72169c0d305a603249b288770ed20d3a50dc3390fe10d3e29f834e85a70bec1a68a4f05a61efe06980c8894b0d649c142d395a24d9443b876909f2156c19c875f22d614cc16983592526286a169c86f0f7e21b415486d319820b4c2528cbca52727b4900819f08b215aa50dd293143532f665e9332a9c3534c43e91eca65b08bc14d83632659) (q (ReplayFast.packedGroup 6 0xd842858809102220ec0aa8111095e12c495f870f07520eb408285cf28090ba629984f122dd0b9e174846f05ce45ec17184f10de21f1c37286cd0d661f8c8e18b31293e12fc06447e396fe2cd42e7935917351ace8bd82e309e21bc4a3887c70dca1ac433a9357214e470c5c18757019214fc40542e7a2f651c435b94c101920b8c27887c705ce557a25fd17b05c613c437894710f8e1b943668757157e429c8e186b288df2b54174c46f22f61f1c17182e909e20b9a237d17b05c613c4a3886e508de1f8c06484bf10ed261671684ad1fa912fe171917b01921b343e384f124d21b9435b86b1097e2abc417913126ae106ca5789850a512abe24584b7102248f45574985a8e245ec06482e3096e141c25f874f09e21adc89893570ca2106c81f8bbb21822ac478b86e79b2e064473144bfa2f603240cf898505c645ec06484b70a0e13c424586f128e21b9c35b8b450e9e12fc41791310ad64d5c22c8651083614bc2208bbb2742365c2278f26968b51c4171917b019213c424586f1156220bc1bb84be95630b8c8bd84f10d6e44c42b5935708b2194420d8b75207d2616ab3947090ef12dc2838551033e3cccab384b7156249dca5f47e3a8e21d5c237d17b08de1efc3e3917b05c613c437886e529622c8a359cbcb24d22e0a171c46f01a61acc171846f0dca034c5788aa128e245ec92d80c90dca1b3435b921310ee067c3b487e30ace14fc2998acf23c62bfa3f1c54d0ace14cc57f46b3a2f61f1c064925b05cd16ee0218cc085c745ec17182e9a9260322171d17b09f21f1c17182e78a824f82171c7e32ab60b8c3728af085c71ac435c914f22f613e42ad94710f8e1b9435b86b50d66517c86e890d130a2dc45d38ba90dde173c33594b321e22d1443a8877033e211c3b485bb0ace15ac0f28459064e0cbc92682e305d20b9c08d815d02ee4154856939320a52ea65b88ba723aa2ea286ed4710d721ac486e85dea49b156c13a86512405475637794b08fc745ec27c91d52aba45ec3e382c10d9a557c29984f9091a202425783ad096220ec8d6864127824e2c438887f026220b442b90cb22f2493428b80c501c61844082878d0fc611a42ee8683071a1c5aaafc6e515c155763e386e5104222149848baf15c152661b19498aab70ddca3854fd8c82150c22d94fca117197c84552698de20f343359268aab3031c2eb55578e9e3cda82dc6f120b5497e1fe83d890bf194c92f42b3aaae217a006c00d05fa0acaa4fc6ef0a82527a8c1d087225e21d427c853f21e21a9c8c155578ed251baaaad25b23a9554e32884732a69553e0649549a4b6245aa9ac41b0881548e3288440aa3718cc2205293a52615a2a82cbaf23564d92a57d17b033e0322a49c46f01a546d637891b4a8e311bc372834ea6af11bc8bd87bf26ae517e2a0917b09f21f1c9f0d1bd175d4d5e3728acea52722048f64837875e1bb433285dd264a555c41b912f204a21d484983810e2149ae376926a954b470c55251f989e2470e1d78a35238647e2935d4af267949a62e79356a3a30dc49f0949c849347442b480c3017a09228e8c0c70182092258ec57b0afe3cba557cabb20362aba545d0cb23a117069848483127516760fe92c088df17042ce846f0dca4a4c44890b1225a2b822e0c59d08de45eca8280c90f8e1b9436685c116462bfc5c685dd2a362a2c5648895112613c4356912f10122bc4934935b159d1706237917b2a0a0324376873b0f8e1b9c37286b115fe517c1b98acf0e820ebc44a8893225e2e6c8438b1d0b9619bc80d94710b822bc417d93a10a8e0de47f3459d88de1f1c8bd95210dca2c8c237917b2a0a03243729535159e11cc94986e508de54d4567952305f61f1c8bd86ed0d9a524c449883b112a44bc387926b094e19142ce89eb03720d8ca18c0a528624772a2fc46f0dca45eca8280c90dda1f1c358935b15c22bc4336893b09e2122ca2f889320362c72a9ac46f0dca548c17d87c722f61bb4570893b112a44bc5cd90870b9651c2a91c7c722f65484237950501921b94a91853916462bfc494892d15424994419889515e244bc2a38b9b210e533c58e85cb2aa5548e3e3917b2a4211bc3728b232a4645ec23786e50d9a2a8493288931076527423786e524ca224485888930f9622543fb917b06ea1bb43e386b10b96173c58e866f226617040f28ae107860ce4185866d2a7a104c0c58456aa4745ec237950501921b9457f8aa1159e4d6c4198af0aa43213c5c6446fa2f6541406486ed0e761f1c3668641239e11bca9895210a8a475c44a88931122213c897883b0ece49ac8a591db0b960d5c1b99549245a13c425387c70dce1b34358953505860de4a91866f2a52170456093a10a8e3f9aaa4c7c70d9a2a74547904f13a954c632086ed0b9e43ac44a8893112244bc41d876724d647b2237d53122f61bb43e386412a0a0324366837324961d0444a8893225e20ec93585cf08dd54d65618afb209e277aa98d17b0f8e190437686cd25ea172c1b9924b0e822254449912f107649aaa94d35b083611cc8ee89dcaa472b2c9ad8aecaa4345ec37687c70d9a19041b9924aaa371bb45c6929d267954667fa81891bc954168bd950524ca224c41d9364aa0b4a4c4488767112620ec8bd86ed0f8e1b945d790f12927172c2e7947185864bd45505293963645ea945d21115bd) (ReplayFast.packedGroup 6 0xd3c8fd858b0b1e50d4a59875923a20354315861d087211045128a8719f528965128cf7094e342a512c55d150e33e24e2c6250c3a52cc350834f0eb247445128d1924b6271c4e28d21293e14cc5d64a25880a14440a7814d131d27f606a834f23f652cc315858b0c3a262c3ac869b0d3e47445468a2d144a1b448c184f916ba27f2546cc990b162ed45d28bc9037a2a325d2d1d10b162e9454084f9067e34647608cdc974b06f45d24bb58c3a10e25d2c6d10c5618748c184f914b62d7668c94a70881269e20489a696af1b748c14a878b1a556c1d78b6313fa2d7452d86ef264d28a611492c2934f089c40540d5869e47ec06a898b2966162c30e858d0d6a269ca5887590d3e1ce421c816902e22a1c51493b31537067c8e84a29806a1b1436385910b1e437c9e9814100c2053c07e802923a24f0c04f93c7145231e4639842518fd269e06a94b30d3e162c2c789a715360efa514c58b0b1a28a254dc62b0c3a111a4d3c62b0b1618742c68445134e28a654d8b56934f0d3ca59875923f603544c5858b1452269c4d48bb5293e2e9429a8bef1a1a10a467d4a2999224f824c5c58b0b22501a06acb2901aa173c2c682c281ab03544c5858b069e52cc30e8759176a1ad439c816f1452524c63f4a298b1626a44d3949f0a662e9206ac58b069e52cc3ac80d523f616440ee81e100ea08840d2836728bd262e2c5834f2966172c30e86250eb22ed4350862b131611242c586250c3a172ca5986a1069e1d645da898b08e24f0a4c5c58b0b1e2d5c9df898b17ba323c2178c94931747ec2c58a251352269c4c58bef0a6a52fa4c5c23f195e10bc65b40d5869e47eca5986250b1618742c6859100e601c40ee860119764f5c35080d508f611dc06c898b144a2ed40cf956e9317162c2c78073077616448fd807103ba163451493cb2ac20e2c1c6898b2556557c1b38c8caabf165caaf4c91a982165c2128c90a9832f9c2168cf6a7af0a7ca594cbb80e616342c580710c020d3c8fd94b3298255d45128cbb01ae036c642875927ae2ed265dc6250c3a32eaa60c0730b1a162c0388601069e47eca5986250c3a28b4abb8cbb8d42530465d557780e616342c580710c020d3ca5980d701b632143ac93d7161155d6039858d0b1601c4300834f296655d406b80db190a1d6406493d780e616342c580710c02507c9eb55758da201cc2c6858b00e218041a791fb2966189430e86a1197611ec23b94c113fa460c511557398ca08f463554c18b16164403880d503ba5302ab8c35b149d4f069e093c2aadf2f6c632823f18c155b6204880aaacb32dc64a823f17dd30265fd8c0707123022ab1c0390c5a187412f81d301aa01eaab0cc890b2e32ba88ac58b0b2200e410f911503b913462c6858f09a20f6a54dca9b16c5557e11f8be6945328b42e78a28aabb0ffc9e1555b8b162c5aa79c6bb0d8e0ca413592daa7974f2c63054c1993208fc5f954bfa93e2e9243bc62b0c3a21daa4fc5910b1e527aa59c0d30ebd52c630e86b502de1ce2a57c58b0b1a01cc03885fea4bf16342c7925ea93f4e9c8735493833e2ed24c7c98f190951c635d86c704e209b4193545f994e31ac634838718c9511e2bc857f09bd503e2c58591049e501e10f81dca80b3214a038c64a7c332542cb8cfaa78318ac2c5861d0b1e0ffc9c9c447077d4e26079940e9e970b2c1668f4aa6b3507c2028484a587101c4054a87951a2a042e78a86a49b4b0c44251d181922c228e1c649173945ee83f92d083f7009c0fd83d8a0831bb429986d324b62a2c9c44b1da4b61c4a575c90f208124ee35886b71fa9239603080650a1a2494575924d122245ec026804909d61b4c4818755127624d4485849109d21c1c38582c311ca1d6448e85d523a124ee49286d323861d5449a866d1276224c855883b11fe1c4c221833f11952bae926891109d624b458e910326b6249448591c30d9e14ec8e7893522461d5c1618aeb1239403680a8de5089e403258ec92d12064d6448e88ff00be0194240845d249a24448bd80470092377c751818516394d66926891126b21d5c49a535991fe240c492916f26af224480bc76714693d7e8048f5f0b6e180c80b52838e0612447ea524d8ab6500a91ed0eb058548d603280610a1148762079340a3ab150448851c38dda1bbc49a9123058545ee2b89402a2df19b4a79516ba6820b0a8a7c5cd058544e61e682c2a24719d43808848a2070184032850ca1bb061479490af889e3cb2853c44f1af1422679c85b71e55411637c837122713f5e37794b29fab012402684e892bb257c4ae80289c2f03ac91a4bcb809a511a5ddc54d20e12ea60cf8f32970714fc80a4b75828249e25a2cfd71c5e12ac7f0446f833e11ba59ad4cb0b42170a598c1811ba12c161fc83da89631bec2584ab182221c8c315842122052abe39191230a6121f608887230922153438190af10190b9e24b84990c420b9a24ec587093921de04f8448901716342c586008fc704443e3c367146d1b9651a887d25051ace31d872a8cd708a41a8450b9b823c1c0c28e84897f044417b82f304424862258c66b211112be39b921d0d0511be1b790448753021c01443618e46385a174c111007200dc17a42e78842106c50e42e38c9a2e22088cb0505821b343e3917b05c60b9ca38875701920ba429984f109161bc48b5819f105e)))) (q (q (ReplayFast.packedGroup 6 0x7b461e81290f22010c01786bb0d8e1b042c686b5040e035c03b814f029633e463980bd0ede0f9e1f393c92a0d081e03980b30ede07a406780d9103507a62c5858d0ba1035e64e81ed187a04a43c88043005e035c657859519f9035e0f68c3d03d2035c60641e983da30f40f4858519d507a664e81ed187a04a43c8805700861eb4017830503ce06a40c68c8f18ae00e4103947d03d21dba0f6c5e103da32ba2f0c14100ae3274021802f0c4a18b42c6858f051a0814142811d003a178451280730196033c1ec8c7319ee33d409893d0944b050402b862d0c4a0a34142943b0239178605980b08ba3507489b43c98b16163433d867f0bf633fa0f6c1412a5a015e64e80430f5a00bc35d86250b1618742c882fb07920124189814100ae1d442f08cff0ba208240f685b719ea079c0d48c8f00724ed411081dd05be47ec3ad875d144a449c1fd8cf70d4233e494c813517ce03043b745e18c4a18b42c5858d27ea0a0a02bc2fb0f5a162c2c685e100ae04c409a8c7319f2458c67a943d19fe1024a0e45e1805e1e442f08cff0b1a163c16185b719ea21a626c83de8bc317840a0804905f6010c3d688692892323a434c2290b16164401c807b25860f8467b876f0182031c5f39299195d1e461028209195e1e4467f45e1828201242c5858d00e6178410182050412323c6578cff222a46922f0c0b300e6010c2c5858d0ede1744a0e8cfe87930bec64e80430f5a1e5401786bb0d8e1b042c686b5187a0cbc09480e1022a12dc2c28caf040a33f43bc859500e602cc1d1876f19ea0f2495b45958bc2165440dcc0d030a31ca3bcc12901c2045425b86bb0d8e1b042c686b500ee053c1d18cf925e233d22f0c59518e605fc8c58c568b2b06942b9857719f233dc1f892588b0b500406bc18518e633f40a580d7288511ae112858d0b2207fc135831704da33ac61e83038322303217fc04304121dba17ec0430082327418b8c3c840f08842c6820710d233fa103cbd527c60fa406d8bcb19e907a60608cf6800300040938137027631cc67c857f21f5000617f800103d2081c021858b0b2208ec4c5929904722f9c016876f0eca1dec3d581e7000e025211dc043191e4f940d4919a8003000417d83011c2e30f20f4c58b0b1a0f84aaf83e119fe44dc5ea80db0d3e15ec2424001800231cc19887cd0bc20c0461e830305fa30b464782cd03521b1c35a82f502664f6c10381e500862f442c282ff0672206c3b787730eca33043d187ff0f5608e40e181e927ae191467f85b70b9a165467a8ab707f20fec67b8cf90ac611ac53d881908da122c06984a904761de255bc58d0b1e0f6c26c8cfc9037162c2c683e10ba2557c67f45d187c22f541f484d189a233d2000c3310f9a17841808c3d185a323c16681a902664f6c10381e50086035cabc8011002e037c09f81a5103604143c3878d0f561e9c0f481c305fe00043ba904d0ba233fa3e6c6c70d6a503c17993ea8bc330b409993db040e07940218c8f03520b340f387ad0f561e8c3e681c3068a0bfc3c887650bc233fa19bc0e122bd000606b82ff066e000240dc79119fe1c343d0c57f19f11e462c5858d27e9000667b820700860d143e687cf0f56079c00081a90eea323c89b83e50072087c82e8cf4866f035c103804306020cdcabc8c3d0022005c06f80eb185a4f6c082878d0eea0f848ba913685ff081c02a805125b6323c0d49575195e55dc3d08c730f56337c0f38c3d05f60bfc19c9579027e33ac07580f321f630b462b855b024612dc12587911036140467c82710afa303405d8cf68f431e8496d8c8f156e303405a80bb17ce33dca4592feaaf30bec180920d18794bfeabb8c730166160434f92fea91708e4129929b0592338a55bd57718e61e8455b87cd25b6323c028820704e233ac17f837b068a338c166816d18592ade96d8c8f067e2adc94d8c3d052232bca458c732aef0e0c05b940119d5522e059858b027e55dc60680bb19ee522c67f870d034a15f467c5577827e43ec96e8be70182160467b52dba5b632bcabac0c3017e0e1c6398be702de338a96dc3310d8e162c2c886b5281e4a649f58ce317ce0bcc1c480c118e633dc0a2858121f52ade19881e5021e4b6c19c833f191e070c94d8239052232bc55b8cf701822f9cab180bb1819558e315861d2ac311049644ab78b161634a458cff0b9e177434f8ab6aabf089c34d85feaab70e346575507874633d2a5fc2432535337e103830103cd331605b80c3180932fe6628cdf197d52ce2e785cd1641524ea498c2982fe06045fb4c2798520e3461353d78d364f5a10cc58d0b2208640ff54af829a43ea9ded3bd18d1524e61d818b17f5501e01b85910b1e02240768028a7af52bca8353bf8b1a164410e81fea77b4ef463153b386f20a2a612cc25186d4ad62c5858f08860efa8c1ccbb18e93b1676283f507e6342a762d2b51a3132ee63185b71909326621183be8b3f190436b859f23d932466488c33095a344a648c4ab094e30d2646ccf9095233ea5eac3ef07ea33e20e1cc8f038632725dac58d0b224e725d6c58d0b1e0f625d2cc930956308a5aecbe717da12ac5ea4a8d8af61442512c61d0c5a4fbc312807b054651ecab1825a93fb089476249c5a796321206ad4b3069e27f43ac80d5138a2894543c409292a01d44054a2581aa27f44e294b30d32) (ReplayFast.packedGroup 6 0x30f4070808717ce0454082878d00061e9c06381ed195e3274a798218822b002c664858b0b220b0416682cb191e338c12b81e0810f000461e80e10082035c67b800b199204cc07f802f0b1616440608003020a0b041668c8f0f9a4f140f08caf19fe44dc17c400381c2010467b800b199204cc017858d0b1e1e1c3c687930eea0f8489b83e519ea0f6c25b811505f60c049df8c9c8003035c67b800b199204cc017804903d2081c3c680010006303401f876f0ef6021c64782cd0496041462b80df0476038e2c8858f006a0ea2043c0d719ee000401781e9001633240998003181a00fc3b7877b040e1e3402485910b1e00e417f82c1020a037c071802918ae021c11dcbe70476513217fc00b01fe1f34657803f199204cc017858b0b224f140f08cff05f308e4652400381ae33dc00082070f1a07a4024800b199204cc017858b0b220be46578003191e00e49c48c5701c6041416082cb20e64f140f08ce3193a33fc11c825705fe2f9c3bd82fc8007081c3c682f9195e035c67b800103d201240058cc9026600bc166824b020a315c001800927121dbc01a87a317ce08fc0df42f98092002c664813301fe1f3464782cd0496041462b80df271201a4a38811c8003002c66480c7017632bc606800105f1081e06b8cf70f4e081c06380bb03da32bc60682f984da3272103c0d719ee07a40058cc9026600bc312861d0eea0114021803f19ea3274606820707f60ff467c8cff04da1c3465786a10cfe2c82103c02f01ae33dc0f4800b199204cc3ba8045175a33d20f4c3e107e20f942688cf881af002c664813301fe00bc36386b503d2035c62b80e305f20b0417a81050f9a1e3465783a3181a00fc05c8775071a31cc06c8581034a053409f82068747002c07f86c70d6a0be417a87cd195e0bcc664858b0b22033c1c68c730b0206941b1807503b90be60058cc905f231ccaad82f918e6002c66483c9074630321e4c38304e233aa1d1c2f918e6035c0c08c5685f3002c66480d905f2000464e821929e604fc181c58103490be61d18c8f01ae315c071800b199204cc17c81050f1a1dfc657830317ce08fc17e4303995e002c664816f06050e8e06b8c5701c6002c664813305f204143c6877f01fe162c2c887cd03c232bc11c82fd17ce095c181c38719c50bf604080bf01290be606b8c57001633240f4813301fe00bc2c5858d0b22163c16682cb191e338c3e681df278a078412b8caf00f233fc11c8be7017e4fb43be92f907cd035e0058cc905f231cc06b82cb02c6338a06bc00b01fe18ac363861d0b22163c35a82fd17ce0c0c64782f501ae338ca048243114622849d38cfb0892274429c89cc86070be463982fd001603fc316858b0c3a16443e6830303c2058c12f430380161b1c07f86b505e6035e17c80d685fb0be40b08c7285f3002c6648383071a33ac657826b000232720f4c58b0b1a080410a821119fe32bc34e84070bfd002e0f4800b19f612a49ff8cf883d3002c2bd8c8c81af058c6394057a5ba0c0a005c00b0f4600bc02b8c9d008607b40f48caf040a0bf4639813119ee0f2406b85d7071608e417c8ce317ce18ac30e844102d24b2462b83038302303217ec1e9195e002c3d18057193a07b43bd862b0c3a0bf45f38161296233ec22090e709521e8413a42fd81260be411d809a85f3162c2c88239047e4b5464741e980161e8c02b8c9d03da1dec0f48c0d05f22f9c03f830318e6025411c898b05fa323a181c1e9181a06246758585030230f4a2d8c5685f307a460682f902d2315c0b7818118e50be62c8858b2532323c0f4822500ae327400587a30f1203fc312862d0d8e1ad467182f7059e4fdc11c8303010e315c0718105025230f417c828a860718ac30e84412a95080e315861d04a655820f4c057193a002c3d181ed0606035c0f48c730262080a11dd4c119f5080e647820304e233ac11d82fb060a30f40a0952c8607011c112800b0ef6162c2c88039276a077494c82c104722f9c97493ed0252315c9c48c3c83d3002c3d18057193a323c0f48be705fb0bf4671824327ed0bf65f3800b0f46015c64e81ed0ef6058c62b8cfb298250a20f4c16f2ac607a467141ed99ee162c2c880c7017603040628caf181a2f9c639816f2532558c6718c8f03d308e49fb405781ae33dc02b80c7017632bc1368c0c81af0f840f4405780ae2ed418b8c3d02520c4467582fd05f600bc312862d0eea1e5c235877919fa0a1c0c38c730196510a02bcbb5062233ac18b8c3d00ae32bc136830280af2ed41888ceb0b16082c647907305be0df4671400b8c4a18b40058bb5062e0c442358c3d19d60a1c0c3818d18e651a462b400b993a07b461e81290f2200bc02185950ede02cc02b80d7001633da06bc0c7018a32bc6698c728017035c5f381ed0b2a30f464e87ad0fd20e8c20283f9080e33e467a8cff09724c1c2db800b07a50e8e01a8c9d03da30f40948791005e010c3ca85950ede03fc35d86c50d8e1b042c686b50ba233e49e483a319ea4bc41828ceb0b0a32bc06180b918e63034023808502c24fe22e8cc9d03da30f40948791005e010c3ca85950ede053c2e884b719fa15bc28445d1829e03840948115060a33ac2c28caf0186514c63945958b1a163c1f081e9145233fc1f483e787b233d2103c3e10d761b1c360858d0d6a0f9c67c40d7993a)) (q (ReplayFast.packedGroup 6 0xc4c1bc45e18bc2015ca2d8be519da514467845e18002180410386c70d6a3104622945117ae05a40b282f727a64f0a1a2c0310bc20d140b28c4c8f2b020c34e809918360be462f818503123124a2d8cf28f2319fc602844f19611e1e04193c723a11e0e0228043193d0f261e48d048d3b0004315858b0c3a163c1df92dd088d02b64f2875a813300043008207015a0262300c0792785081e315858b0b22163c0ee91dd077d026610380830ef21a7476293c70332000404c8c1b1826301c5ff82150e1a00c40f486011812059c5fc41e9808a07a46074601903212dca128c288133081c04187790d3a3b14000862b0b1618742c782f901321e0c3008c4d0592314c0b893928c03081c000862b0b1618742c786008f0700fc6658cd519ba3144645820f02ca00c43b78be30ef6514234ec139026e333a04cc20701061de476280010c56162c30e858f05f20264300c16527250d16018802d17b90be60c08082813300fc62f8c510132313410a80310eea1f3c1a282fb030a385c61c420781063b14000862b0b1618742c8820727e6111c8ee93c32742019403c81dd0f0600fc0c087870c02317417c8c1e8c03178436386b505ea18740008207240600ec85180df0c56111c041877902d21a749cf86008f0f4f9c0b493cc8f07304c60a84a917e91de6062940c8d3b1dbc6438cbf04d6329a300cbf5185e30c42278a3c8bc300bc0188c22815b02b400045959a3232a468445018eae1562268ccb3071a332a041c001015a020a1f3c58107531a7c3b041a9810a02240bd409998b6317c3868c50810702640418001182a06a45fa83a90afe12a460941a9aaba140204cc0830002162c2c78bfb286a557464283e718c2083c0188047007616342c88c7907e61654a538c7d01323194a0284d1018e06a43d29483187603ac85180852ade178410d93f08bc3318c94d85d3858241e20d4c0c70ffe31fca538c7d0b16163c2ae8c9908d9026663c809901822f6c04290e281330f9c630826d18c606a42ca94a718fa002c6428c7907e6083c0188047007616442c7809917b6021401480eb187604bca0b82fb060231a40a3952c8133318c0218c4b190a31e41f98c61041e00c42c5858f010202643b7877b287e0efa04ccc4b0102318ca538c7d027604bc6348c3b040e108c83c82c105c202641218c6a8ba30c141388c6e8b2b529c63f8c21095231f2268cc69190a1c3426843e7990a0f9c63482152aba31e41f9858b0b22163ca538c7d02761c34268929913162f6c11c83bf274203042118c75008a220a268c6250c3a50143508b2087cf55742c5859104420774125c62b23ba081a0e1c22920d502b696e93c0810700042c6808320ea02b49e183ff038615e41d48000815b163483a8c75089e0f9a041c0010b16020c05693a118e902b6000955d0002162c2c794350a02134431586c50b1616340f48d09185e092c103842302c214bc56c82c3005e0fcc05d803f0b9a174c88b8129026a30fc6818d070ae602b22c2c77f012913462c593a11a01020e000808307ce5574268850182d6092a268d55d1862529c68584a91a1911ae09f81a487b7162c2c683da87cf557463c43db8d3a44d2106c3171769020e0418c7f0106083400043c99a2612e4622420d88b2083412543a9a2364f0a106c62b0d8e162c2c886b502de05ac6748c35040e477496b858b0b2207841d48c9481070f0c22c83e50002020c106824b02c205ac60f82f927850ea61678a3c85f310042548c5a849718ac2c5861d0b1e4e4a106cc4b041a02ec22c862b0b1618742c7844717b60eec03f842d012e10043c18c7d10061574233420d807618742c8858f0d6a015c0b48c3b0e7208344b293a70322320c63786bb0d8a1d3c2aa85590ae21392106c5910b1e08349d3853b15a908362c5858d00ca018c025895b0c02460a041c0830a82020c2ae86c50c56054c297858b0b2208345b68b7123f64ad45008a5d03c206f4a538c92841b14cc04142078b16163c1df40ad899a1542041c58b0b1e32641f280bb0106119c3fd8785015907a62c593a08387343c2278d0681c704fc93c4057809203cc07140018002081c2b88cfc80030004103857519f9000667c820d18e633ec103855b000230b42c6858f19ee160c1f880c500ae315c0058165181a2f9ca60944d0f06200c233844f03d233d44348c3c80af0834639805702a6081c106858318e633dc0628cf907e204e467d855b000230b45f381792982020404b81e903061df43c18c3d19d61e9440b8803027a03ac83c9425023a0c843a7846d05820bac25b81c301aa4d244278500841b081c2bc8cfc840f0004616820701d604f410682f9074600dc67d949f04950e8e35d86c505ff012402684e485f3083467e84cd040f30f41038cfb000230b431586c502be14bc043c62b0c3a1ad4043424b806e1874851810d10ee10e413a423b97322ee42998ba6826704cc584420d800230b4a128c3d041a439c0af8206841b00046168cfb0c56187435a820d18e6021e0b5816d010d08360008c2d284a07a461e420783d231ca043c449010d07b6023924283d30004616817f030a315c0058c0c8267162c2c693ce822b03ac85140d78d3217ea043c73904e9002e0239406800716342c78b04800300040058cc901fe08441068caf0f9a323a000c0d719ee002c66481330002) (q (ReplayFast.packedGroup 6 0x4b1a1edc53f0376400a145c28b12410f3e1e6908285171b4c1e7913b0ea61d5c064925b051624a42a083f9114a1cbc444876907b6239c82388e887b719441ed43f98a8222a49b291ab0e5d0f6e2a0803500762294474872f0c92222487c876911da106c9a1844485171d5c064875322760f6c145892887b724a406486d30a820f6c912924111590f6e064854124b622243b4856703323e1a145c06706ee1d5c92d913b0cf2003c01c803b0ca20a2c2d680b107b50a2e2a0803500760a2c92888890ed2542c2b243db8ca200d401d86990d362d2c22243cf92361efc034806d0ab614441e785dd07b60fde48981eb12510f6e2ad87250ec10f3e27c855b0ec2156c034806700d601b40f58605034a067c79a428b8c82192445b42198d9e4dda101c96f12d62534211803b090217fc4b9845d200107b63858111056a0d820f5c6e32589040e1b380b281cf0da404c40b382220ad44394099845e19749f740858096011c319862705150156a26844f0205014e1fb93b680a33ffc2278ff88007015c000800300a230ec0b58c45095a3072028c00300ae00041d3862b0d8a187435a808502d605940b88c7f0e7214bc0288c79088202ec2128bfb00a604245678c6b06b614ec529405180ae000c042816b00a20594625949302d60be42c6826d068a460c1614051800602140b2805702d6312c07386c70c5a05c4362862b0a5e187435a873918fe014402a80010d76162c2c6859118ca02e40638bfb18f2014c1a2810918ea0e642538c7d01324f6483981e1278a0cac9de90cd19762aec55a8aa50f31026630e86b50e7231fc316825b18c255cc280930e810b000c02b8001010a058461084ad18fd021600180570d8a1b1c07e8053010a1b1436380fd03d6000c01a80b30c5652c429781ed017602e404c857d080a080c17c83cf0432062c62e421980020e9c2c6823b04ea21dc851804d184a12b400042038316313a0f6c00100a62fd42568c1483d73244000409983163162042d4931895014e01a85910b1e07b2001c085017e02640018cb50002129c65b400387b6021405a80570166101c00182fb0432414c61d8bfb0ba2318a001c40707b6021405a80570166000c136905317f5000e20383f905f20264101800307b6015c028805500a602cc000857320a631f4631918318ea0e6425c83d30f321fac00481ea8ae7101c1ed80570166414c61d440787f20be404c820300060f6c02b94f3043215cc20385e118d1101ea79821905f21ad410180030c3a15dc20383e702da1ce22f0c58d18fa32148c1870d157115de4c591fb07cd15cea798219277a15cc87d42038d761b1410184e48ae753cc10c82f900ee05149e487cd0006101c2b98001188612ac60e45738ae600042c58ba50956496c61b93d50b2e2e422b9cccf06023282203c0010b1616345d28407256215cc68c4407800212ac92d93d515590fe61fc8099880e0214060805718f205341ed80988ae7165c55a440781660f6c981840507b6021405f80570166319434f848487b7021402b83db080e15f4280c56f1905101e06080570afe31e21edc0850182015c35d86c507b6139427183450af231e21edc085017e02d402b800107b60fe42808573080e129c62245738002163463e8c13196a15dc17c826d188e344c958842f1671140600083a708cf18ac30e8448880f02fc05a80570002162c2c6858117f6319463a82f904da12e48c18b39075e2e3a1fcc0850182342c00084a71a190f6e2c6858f07bd080e1fc93c8810b0214000805717b60e9c5f883db040615cc5ae43db80020e9c0a68b5c8407015c5ed809981660692042cbf100ae2f6c0a280b300022fbc253914717d9015e05e80b700ae4f7c5e9808517ae51f40bf8bd8810b02f402b809927be0be45f980b717a609b45ef834517d216dc101804727120212101c0010b16163401c899b0b2e2f72042c0bd00ae2f6402b80bd013202dc5e9827103062f9202bc0c500ae02640008779074e080c672827106fe33b202bc099016e02141ed826b1816101c02b818317f1101e605818717ed0f6e05b808507b60d14607800101320be460d85910b164a645ff8597180216dc20382250b22162c94c86250c5a1b1c35a869f107227f495991fb05160ddc3ad44079826306c2c5858d180e1c345df43db816e02141a28c0f0002026417c8c1b0b22162c94c8bff0b2e00d4059858d080a0f6c5fb83cf180216dc4ce911129e6301c1808ab487b702dc042941918310f3e0258219222253ca042c08521c602621a2c58d0b1e0a2217cc40707b5035e1cc83ce8133331496e80988107162c2c680d680030004a5380828497162c2c88c9b2532321a103ccf3030e31220f4c58b0b1a17742ea899c822b012408a40838002162c2c79435000255740414099818602f45f04083810600049e38ec50c02081c34e87790f2a02646098bff03d204e4018820f00ba200c60886010496162c2c793c300e60fdc1df842308da119c33d82a50f21026604180010076162c30e85910b1e026409c93f30256310c07580490052480c1df40998f2a020c0cc87870b06000430082070d3a092c3bc80991d8a00ec35d86c505f20d14643820f0426012c5da8c89293e4f0c18b807307ee0a942728500868b00043008207068a00fc04181990b061dbc3bd81850312178462a8c390e9e) (ReplayFast.packedGroup 6 0x1504030805f034a0134023819f1e5242bc6cc425780c2017c2e8403b80761e1c496403b924a240c8e8916f112620ec3e586ed0bc20184026804900c6095c46f86d50ede124401d84e50e161c1c47d8351136e0dd419a933f05521c4c18385b71f6a15747db476f80c2013402380650aae25e428784f528c5095e8e882570bc117462e8876f034a1cba12bd16f112620ec37682570b9643c212bd3a90caa1b8c00c801b00c601948c7944b0772076c12b81cc8f334234a4d81da8f0f195421c445f827204dc38940ab881e117c05584528bc3011c02485550bc21e1c4be89530f221cbc3cc90c5112242c43d18d7b02fe54f23d1c04d009206143d0ce9f089e3a8a3ccc04700921e560c481871af51e46030805f03491dbe02380490edd1e1e030805f034a1e1c4a8819f0e5d1e1e0cf85331e6d1dbe2b08ddf030a3a8a397c04d008e3cbc6cd844f1e55190e2ae8f2e8bc315544cc898912ce14cc2e8c04d008e40322cec31f0d950bd608882f48b334aac0d244db822241e225ac0cb20a512860a084d5061e047409184db2619127e007907721a112062168243013510f601680b50ec90fde0a494a887b70f3495f4365833e4a349a4435fa60a4c04225825d0b4651ea174c6390de213d4a5642c78de213d499e42af8cce212c3fb845d1a510a461bb859c8407103c333845083d70aa419a80688377496c8e884ed15dd040e231845d15ad039e12c825f0362077a059c00f08ea477204cceff1b1e113c77e406d804210749018993089101ae319844480d31b7c92a405180a2375a01dc4eb205100e62a290b6806f214483e8f66806b0dc4149911310a900ae88990c88027199434140118cca42a2007c02b001e004400986cf006e00e4a98887f204a45bc01a85cb25ea256201ac00f0022004c01b86ed007221fc812874106da221441d8887225e00ac36795310b0e00d411c87250e363534388870f0662127c2538865054e5364174876e806f238c01a801106ba004c19c801300560044007914b110a20ec38d86ed006a161c03685930d9e1c948d08713126600dc43282a700760ba437488d7119e38fc8e788d2807701a40358352806f01a401b803b00d6128424f83531c3d01b681d835f066a0aa466d4039802200d432480130d9e1cac1ab80b30f0d00ae01a800f0022004c36786ed0e4a1cec8ed888510fe20ec812802b171a43ac8b7806d0b961c4419f89550eb6193401c803b248e1ee446b406d807200ec97a89ab133619342d6402b801e004400980350d9e476c445876b110a20ec3e5835d0c921bb4015806d01320ce41b8949d24261cbc85a839107ea04e410982910bce0abc414804100b9026601c803b11de23cc32685ad0f72172c2e8871080db003c0088013006a1b3c8ed887f204a2154471406786e22eca01ac8a9001e0044392873b22761d6a009c00f00221b6400988bd23b621fc9be89608027004436c8035007208bc89d8b210c76004c51a872b128a0d5c9ca4013802244ec590863b001e1994117888710fe212c812885511ee43ac9a489af06da43da008c9290022039c454401192520044009892100d601a403382c106aa06f401b803900760cfc3c8406791fa110c464401383d6244a008c92907ee004400780350072004c47b8067117a08bc89d8b210132197412e83650cca0d5c1468b3d11b9019e0098011075e01ac0348353007200ec03385e111ba06f47a04067806e00e403340138022003c009806d0dba20dc479406daad6246a009c3af00d601a40088353007601b489d8013114a0ce43ac851124b63ec2009c06b00d200441a980370072004c033c36705dd004e1d7806b00d20d4c01a8039007601b400988c506723d046a58759047e4744288925b07b5004e01c803b037a17447a0401183d6004408180131212244c42688211012208c897848d0da6003c376871b0b0e0ebc32192d31736166425a88650b960b1c97a88d6802707ac4d088dd13024b4c0de80e7117900460f58069007601b4073810300224744288853f0026496c80183af1225004e01c803b134222f446e83af037a3d3a008c10300d201b40f5801100261e542a3811f0a1a50bc0dd87590846019c03684810f3106ee03681eb00d2143421180670eb2120421e806b00da019c49081bb095613c4101443d806e00d401d8d2d087a38e23ccc037006a1e643d0842f094e34aa3d0c06d00260f5c0338037007601ac71b8e351bde12e41014799806a00ec25684a91aa610b47fd479583d61e64034806b06aa1e5401b803900763d4c72290071f820ebc16688d48f2b00d401d87a1095a3554802842d0f291e8601b8035007638ec2178d2e8f3300dc01d8799094e12a471d4799806e00ec72284ab200d1e562bd85711ffd06ee01a803b2032400c2ba81ba87b714fc1ed869f1f251e467078f41095a3d123c3d03b11911de602091928edf26d445c88d7037a53823b6d033207a45ba397c37106720e3a34ec66d270918060c58e668bff3b741678ef88bc3174446e833311ed174619c833f118915de7588d931cb915ce3b693088a0318ec82144079e4639dc705400f801e24c2145c33f1c45003e145806900da2484069851124b6003c01b803b1c8640142569018801f0044007815d00ce00d401d806d0a9244fc064925b2822112c47e83db806a00ec1ed43f98e06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3da41c18f7c97e31f3c78a4bdd9ee20e0c7c24bd99c1a2f746b24b5f8c022d7a2f1c5d50bc517c65ec85f11f252f662b1855f1f1d2f4e5ec8bd31ab51a260d081a300f51a1e34486070d0d2fa630f862f088d023611b808d050902e605c8d9497cf180c891807a97cb0d9c3b0412182820c5c0904be1847e278a5efc1851d512f760c28df297b706146984bd9830a06246f64bd78b221874363948105e92f561c38f0a97a7061c6b0408f811e0a125e8c74f0eb916762ce811c97970c8408e4bbf9e0a3bdc1c38f1097730b2c1678f3e976b085474149618dee2582462c48d11892ece590846308c22cca5d8cd911d5e062c72d4baf9c9a3ac40c28d82974f2e9c0c78183031a35a25d3c577030205fc6b8459d898e1672300cb8b0c0205fc6bd4b8b9d6e18046cd460f8c1e2e2a01ac33900692e96088858d0e124ce25cdc22f0b16196431a4b9986b64b4210fc21f049e0a9240cc3f5042a1c3440c4b718362076a5b6c02f27b90f5e06594ff07ad2d9e24689818da62602096c12d072204ac09c84bc8c0306043004b5f9afe3ab40c28e488dff122c37f923696bb043c75a817f030a36225a3cf1f085e34f259ec45b14092c162318b04967301240258324966f20ac2b34b1d83660782586c6dd0b352c1622e8a028f8701a43e190348207040c9378b068207040c5628461157d2bae72a81851b152aee2cb83ef0bd52ae654782a914752ade52082a915291c9e13c915b0c691a9630586a50e4e145a55ad34911221d9c5e14ab18dda53da552cf471f3a0b347134a7b856e0772536c83b14b9251620f8944910315a4440873294bb1b4c58e4a538da21f9441d859b0e2206e419882f08f171e2c8bc46f39c620b347a64335866a1bcc3894a258c7a118c3444a01a9661fd498d49fdaa6e2252424c849136526f62f68b0c8a5f0e7c1de40f18a5e03c40864225844a088412c49bb805a02fc3ba49b5818a1c4c387845f23e1183e308860f16cd26be02581af11ed26ae7d98988934326243a090c9104a49d24cdc2b505e1264e017813101861d9230ac6f91312209438d8533091a145c3088615212653c44484989912e49f48628ade8c1b2c4c525926713d1014e029860d249e137a07fc0ff06620bca4c0c4f9168d25ce08582f483eb07d42fa934c8b7f16fc828496fa94a160a16ac031005e0b524b5c86b214a427a4b0c11321721d124acc0ef2a2525561e68dda8d5b1234a7242d590121f04a7286ad05a904561ad8a3a801f003c08a494d801e527a43ec00f10f925160078ab09263003c5e5492f801e2baa494c00f1f85248600791ca921f003c487491d801e29b248dc00f1d71244e0078b369213003c7c648ff801e544247ec00f2a4d11d6007847491ef003ca6748f3801e449a477c00f272d23b6007947e91d3003ca3a48e7801e4e9a471c00f2545124e007849291bb003c8ae48d7801e42b246ac00f2145234e00790688053003c014407b801e01ea36bc6d720c90c263908308896312c4852940a919f1b1435e86c30d6e3332464c1af04a24a64a40864d291d23162ad90409073194c41c40e98e7603a22ccc14b0b3122f60a290fa8b7700c42dd48b98da249a245bc6d91a8d1cc636c8730915b1b6487c448181821202101c45d040522a6369892e8f9b1b443e648a58222415a3d6c1290f59035e1f180d691430d748e143f98a9a0fe2441c11125ed21ce088931c90d3044499d42f182220bc217bc11105ed0bce08882f28dd3044437448658a9a4a0a428c11125d9213e088938c907b04448d748398ce65332218c01f08611f2632b87c8906f1b445d8456d8c4215b2414c64d23fd206e36a883c848f18fc123467d8e3a19f23bbc6d1265107063bb81c08fd71b44a5e47cd8dda52ea3dfcb5f00011ee62a091e08f5b0384082476f862e46a207bc32f064e03dca6d45e1830235e21a8cb8d21da4c92183c5330a82261a01dc03b12ce2664030804700ca271c2f089c90a22150492d83510fd60c1c6f045e18076259c4cc87ad137a11841a885e10a7e252a2f0c5e108361dbc32d87b88f5b00ec2f0864f0f5a252c20d876f0f730734a36816927511eb601d89670f5a26622e8c53f075e3ff201dd1d10ba200ec2f0801b00ca1efc23087b908361dbca36881b105220dc3e683bd0882150432889ba8f9b011c3e64837a3a217443df85e1007611843dc876f083651b440d8829003601942b08187218a22443b388370ca24a5a41bc9bb23da267a414c7eb0ac2205a40dc161039a194448e4817809a011c0248d69089e397a3f5c04d008e01248538e9c8f9b0c1c6cc47bf8f721efc2e883510076178400d804900ca106ca3687cd095a0ef42258e9502c2061478f47cf8312064473047cd8bc2106ca36801b00ca14740268047009205940b08df1030a38123dfc03b0036011c03287bf077a374a3dfc5e1008e17446ef855709220d441d387b9207e112c0b284ad1ac51ee647f91d10ba21eb622d853f06a11e9e35886b709c90d46023804906a1174601d91d1003601944ab85d112ca1dbc49b83bb0a7e018402f87ad034a1e9a3d6c3af12ad1e9e02380491e4637540c28e968f4734fc79684291e451dbe2f0801b00ca106c32d92968ba317444488767175d1746026926521d6256c81188ea86a33a846ee830780c2017c02681a521b900ee48191d10076) (ReplayFast.packedGroup 6 0x1b443214c6f8daa190a635cff11fda158c78c4c5b8d9e49b2446c6230509190e376888d0e2111de3218476981b303462d476d8a7e13e43b64bf797ee3f92634cf1b1fe6157c7fa4c63847e3b7a630c23515b5316e7f08f0f0ac63f7223bcc5b1e6d11c623b847100f5317e03b94b4981b30342af85611fb52aee1078aba98b740542b1901898ab31541be837b1dd5315677d83871ddd190e62a86431e6531562af856120253036786855d1e152fde788855f1fc52fd6570845b159d2fae6cd81911ccd2d4e3468b5297cb409458d928a84ab0adc5fa41c1838209547814b8b800210bc2128bea968714cc29f8b4296bf00041d380a508cd183e299848d0c1d2a4e7538a931db12d4e3498634963b063c0c88e52804b301401280f316392d3620484050d412d065a08187030a373a5a0ce91031235e2598cea3030e3fba15fc2bf1be507be140867303f207bc8cc4aeb80020fbc1f18d0894670ce419f8a32927b26341d7893c938b0dcc3d1498f891a2d324acc19f1e6d0a7614e829f00f50a8615082a300f52206323854308b62202399c19f06e61cca3d1c871270e224430887428e6715042b3876924e11a9639986a50e591d3638d86f5236243aa360cb41075e2e7a30ad3010d4117f6299937a8bc745ec984459d951620aa28ec3710c29133632089e287a71e8c38b408f87a6023c33d836906c90336066915904d10c7618e8446861313340c48308899b2cc4769441984a654aa1e9c67b0ec10d962fe941f21de144218ec4190a390c260c18d8a84e7099c1398634840f3cdc75381851bc907863f383d2836b18045758b8a811f507c047867b0ebe16342c585fb0d76189498181b50ea24d64266831d0bc6081a0dac08f0d8a162c35d867b17ca1ad4360876106d20784760941f26061d7c00083a70b1a17ec3a78fd5036a05a44e285e3131d06d6a0f8001074e19ec0da8405090e144443b814302921b1a0dac58d0cf6162c2fd8b52811f19ec1b2872309222f943af870328ca219427f854d283e189c838915918aa056418481b5011d0d9690d867b0ebe0d94381872118aa1d8439b8bf70cf61d8439b875f0b3a48221b2c67b0ebe1c0c3908be50e9e1d3462a87611d82256439b94a302ea0d9496e8b5e86cb1c0c390814306c91676a0f872116321d2c606857686cb4c342ce409f86e60d92036c09f00d903de36480f680ab0f9402a4839803e20e261fd5451e212ce61468c3e8c03054c30042d58dc20b5205cc0c3017129e620c8a78827f04fc87d487d90ca21f2427c5b31ebd127e59c849e895f1b8c25746598dde213a1afc65906bd0156060805492371c8c48d49098e462422494c70712513166a8c8f3692fb011401f8dd8860f0c1c4cb853b12f9315e1fd83d898ab1cd43b04b4b9696246a3fac7f50b3530fe313863322ad2d4e6878cb90cfe349238bc71716a52d1e84a909900251e8e5a387a28507186c3118282864f4b9c8e28326968f30fc5a34c539fbe3eec1c48f2e98a308f41208d32989f0dc45474c4d9c5e38941648e14989710942168d3b1a960e0c6a84c47a62a1a1261cc6390c7e278a5adcc391e6d2d4e5ad8b5297bf2f7c79c4c419dee53bc73c4c3f885a109469d4c3d9b8606147434c3b91d20bda24dc52309353086a12857684a3094414a4b7396e6393c6c281911d992dce5b98c3b1ae92dce0c7818b1d192d7661081748bc32dcc5ae85e11d6930ee0c68dca98733b640bf8ea6985f061c0c48d6e985b39940c88d9897bf2f7c6f34b5f96be2e2a047c08f050a08d447b408f850a023c31692ee80d7188c0354531a2b214c253dc61d0c56110246ac3811dd90bbe1798a7b05dd1b1e36386c511a930a647482f2984b03ac8e64c239dea3c3c1c38f0288031004a8f4c21a5ba15da60fc07300de14325d3c9e50a0d2dce5ae8e52969353240124255a13607041c28faa849b095412647858f0a2e9a597cb2f16e62cbc22e8b48969f4aac434953a965b18849104aa98c362cb238bc5dd0baa2d3a1ddc40107751c561998aa88d471c543518716844f089ca714c1d8c721b449af933c982319e4142454b8c42152a53ec67b2972177453e4bb397662c225f9ccd70d092f069b78bf3071a0e147d345ff8bfe37e46fe82c91bfd0b365e08c111c560b347a4425382ea094c0bb4bc198220b2c1648e12886b10d4a9c8bc098331b6c3594c119e8638841678f9e980b007c6024c0fa31e10242d845e3833e178a606d15925c5302e0c381851b9507ce33d81f308c24cd25eecbdd070a0e347d7431d8cf616342fd9404857f061c7194025804200920dac1b5063a0afa4e2c9c52ade278a604cd9d1cd2064478e4baf9bd238040c88d5c8aef2ebc2bb4c05804605725eac6232a35235607e88d4908305a40b288408f0b1e147cf838b1ed116c630185fb044616c25d3cef117aa3bfa3e7cd750f9e3a322efc5df0cf2559c8cc4b5f980a2d7a2bbc577174e35f40c88e46908317fc4204c0782fe061c7694c05871a550a05cc0c701712c76a3b802883c32c740f085910d951e161c4838d1ee910f621e878525bd17fe2ff82cb059a3b7a420c8411bfa0b246fc4c01819611aa5ffcebf1cea06347bf4bfb88c6118449b408f811e05725fcce51030e3b3a2f1c5e316112fde33c94a2975f2e9c5d78189030e359a5f8cbf11b292fd60e482f497e7)) (q (ReplayFast.packedGroup 6 0x18742c686b500161ce43ac85fb00fa15d42bd8d1d1a7a30cc1fe8d2b026d0ff66198001094e10bc0b88bec843b10e483c407d80161ad43ac861d0e7201f42b880d5043a00041d38a7b026e10945c584ad02e230c210ec58d0b1617ec692407d8002002c2c6858b0d6a1d642fd861d0e7201f468c8001074e29ec09b820d894e083203ec001074e29ec2c6858b0bf634346908d2d026e10a40b88bee801701f42bd800a80fb002c2c6858f18ae002c03e8571190504de2c6858b0e2e2d44a598b5880fb04dc1fe800100fa1094687407d826e01f468742018d82173c59f407d80020e9c53d83fd00fa04dc692861d0c4a18ac3628529086a1a8433d8057226e156c65a87ff0fc2162c2c88201281e262c94c885e8403341c0008399203a325a09bc571001501f600585711906497c00584091016087410080750b1a162c2fd89a70ae2507433d83fd0ab61e0c68086c518ca000435d850d09d2517c2568c2702e2003c5c5807d09a20004019846d0ffe1ff43b9877b026e50ac5f143fd801603562b88d1c8017002c06a85750002129c68b40d5801602b43ab80d50002189430e858308322eb41fe86a1186616ec63e8001094e304a2ddcbad00ee16ea609cc4306e6061467782711825305662481851835106600083a7015a1d5c005858308323054205861d0c4a1a8469f813d053932d6212846c982b00042c5858d27ea305463ec4a718f9305600084a7196a0e2c1c68ce71a76333a20ccc33001508362128d0a8017002c2ba8d1c801731fc00080ad074e189430e8a7b0b0608345d6807300ee0ff43508419001631142ddc0eb28b9106663f8419231630540c28c4501e65172106c58318fe344c09c800107da02b43ab83a70c4a18746968d3f027a41e4160820d0d42102c14e420d80ae162c2c693f5196e0e3466a8d3b27b208346748c95194608f42dd4d3f929a1aec36284e50ab1106663f8c5d0832060460a44358b16163421a87bf0a8a14ec59f4d3d800234662538d18801705fc0c28c5d00163052696c0011a5a344a2cac3a319f20134024858b0b1a25d44cf89ad2966165269dc2292571252696e910c927b0e8c02680490002162c693893d12920f22615c001095a30aa699cce919aa0e1c65b4d3182d634b62558c3484bb18b42c5861d04ba55944f14c3398660002680c00107c60fac6804d2b82e2119a694ccd5071233a2619c4a7095a30ca63cc4d90245319602b8c79018e3192693c0010b1624e41d7896c9a134a549658a4c9a07088c1784cff98fe31740bf8c4499fb189430e938e890f019402f848699f716dc4b8498d961226342e7899099f30194031880a99ef1c148364b6989da2da267ac31506f10c8e1bc8323249130265f8867f181133ce72581851b01023e0478ba694cf1c2c1954a3396e2423c0f148e38dda4d2c38944cf89c2013447144c5899e131238aca6714661c52678c02f006237e2631d48f2a8104d66318dff026a3c32676c043007e368a631c139026238b25dccd3718c63bb2164cbb91c220b2470e4ceb8446076a672c2310925338e7f184b91d152a0e5418b2094cf28cc5334cd79f423ddc7e640e78cbe039a5f9ccd722591bee149863f166d0f3e37d83ce966f2fcc2b4485d95162cda10cd05b043221bc305885c99bf172c1e18cdda5d60b0a19ac6d506691fd631c87f49007200c236444788e6194422344838a3e120c8624cdb8cee0a1a66bc825112e45ba669d18f162d333619c8a8e983b06e42ee8c1c8e9b16243a6480f901e146263ac23518e92f1615a82f4886b10d45e24ccb8d9e1c3a664c6ed0dee2bba662c459240d330689c91b4997f19dc0fc85c8810b108420f80850051327e33b82af8c7a0aba64ed14b0e5619244f140bb81765472379c6f31f492efe64f8bbe887b00fc21e45f98bf23dca603cc9d180e3c6a64fcc9f1f4a0e347bc4b6989f22da265dc111191e333224dc4f926f103ee07d849a99730e6c9cd4b3b8a7e2c7627684f9167506360c68dcf1d22062c768418d963a36240c68d7897b72f6c7598f17031a398a34bc69719723a3c0c58dcc997306340c78d769967089412c8cb185ca0d525f0ccb1195206346bd4b9b973608bc9dc45f9a2863d1c5f08d4e8bef17e42fb807a968b2d1478b8b451d66063c6cb46979b0e3b3c0c88e5084d3456c34b82689963063c6544caf8c42189c35040d981b2414a64ecc07193932a66e88ed303163a4a4a4c5410a7e252264dcc9b1f2d1856328861499170ad41794815902a540c78b838d1efd1b9e64586e6993f0e2c1c48f6e980f327c6038e54994f2aa4a3d4ca58c4618a43504ca19d563b84a428e5698ab03d418f812491ab315478388d51df1327e0c1817f1d2530b60c0817f1add2fe60e381b697b748ac5fc4b45968a3b3c0c08dcc968b060c0c48d86968335045ed8d26960b374474981851e3526164c28b4495673f947f184a91c61287e5a08c2d156527ce4f98b05143d26164c284a7095238a264eceb7031a399a64dcf950abe3bda648cee91e4d17c62f892a519223bc21bac375164927f64fe93489933106c23e4c918aba3bca643c07329a10dd61ba8a9c98d7321c635855d0abe3c52647c1112671323615d832a9403198c5004c8b830e06246bb4c89830a36f2266c6490999321e6358feb0ac23c5a63ac1f90509037605080dc98e7) (q (ReplayFast.packedGroup 6 0x1b02362c48d10b91b060cf8bce8d771bb493e929d21e11ad633785ed29ad17f623085fc81fb03bc07e46358c921caa316c6d50c570cfc4714247848e06e425746258222531230ece1726d60bca2ddc35d13bd16e63238641167d12ae7f98fe7095638ca2cbc3b122b6443a2cac35b14911646438886e8b1f2c4c19c8a988b1b2b342788ac08b171b8c384882888674cdc219447999c63f620fac49108f21c2c9b484e307b204640fa449f84fe127a000c0011465131600084c484d30004134456f800232ea2afc00118c113960008ada89af00045a944d18002323a012c001004909ce000827289870004a13424d80020932250c001169d0236000808c893f000439344678002128221ac001093d0c3e000830e83db00040f64425800224ba1b0c00106c1106600094a287fb000491c43ed8002412a1e4c00120c10ec60008cd084fb000413e43a380024bba186c00106190d16000941a865b000426b430980024c32183c00125f90c06000886885f3000419640ef800203ba175c00120ed0afe00084c284bb000431a424b80021b2a0fac1f511e508ee33f8394843b21b44da401d824a048c00e806f0161083e5e683cd172908363399454840354eca1d91a883d303cc8379369023d078637783410bb61c420b8c2fb022643047334139901e1bbc09c414981524972066c001019904e633185b8826f483c7994133a5ea0b0a093c339164103de5ef8c41181219fc59840e18c4e108447685c281af0c8492440d5857e3832060c6ed0e21021e376924c8107020c1848eb7031e366a041c3091e3502060a98be080fb1af407b40578cee31d2019c53316cd003e9d18b4a8017058442040038dc6303a000c00b00ca018400785110016000c30e86b50746000439c816d1865000600583a3001e000c00083a7127a0c1c233816121cd003e001857f001601f4106400b800600041d3862b0c3a1ad4005800f00ae00cc39c94b102da112407081268067000c019814d00164ff44a6800f001600041d38a7b04e9015e0018033029a002ca4a4033801e30cc4a6800f0016000c00083a7010d003e005800f0066000c0a686250c3a144487d8b4c80672a1c69081330006053400083a70b1614442028a7b1a1a04dc3df846308b62de2007c00300020e9c007846702d634b2007c00b0006003c6908d2d02da05ac45e808327b234ca007cd1300060004316858b0c3a1634696816d02d633a45f7800f1a1a10a49fa8cb704be496c12089f8801f0be45148d328017000c2bf800b0066253400180010c3a1ad400784a718662fb40b6842f0e722b3c29d8ac2801f000c0b58c32801703542ad80030002344c1f6800b0006187435a8d2d02da1ce4056400b801619ec686805717de10a4060846d0ffa1dec00740578002344c69880028067000c00083a70b0229ea007c4ab285630d4040815f18b9002e2c0800380020e9c2c5858d0b22002c00780630096013467c800318fe460c6428991133a4f2c0ee91fb136e150c5af89408007003c67c806100c601940058001074e162c30e858d0b2200cc4c680030abe015c5af94810a2233e4026804b0002162c2c68c932562165c4ce40578006003c2c6800b0b1600cc4c6853f07f9000e007800b0746000c25b92348067003c67c8049008e3052001ccf9009a2bac0248003009600f40008033188a328c6828d21025608241cc85b703c21d92007c00b00020e9c00780d714f610149f480d700020e9c43b8b5f001e29ec202846700ae002c30e86b5027248a428885cb029e050c5eb86c702d21ce46848c2a82730004914956d024f12b461b40d780ae002c06b80e183d2474206bc057001e002ca0f92292ada321406b94c31a21035e2b091d0810700041d393e104b9015e63f8057001e002c00083a70a0e507c91484b72ada4744041807b126210146828d0d1a3a01141cc8b19188a04ac06b8a7b01c1035e02280011a420fbc01983a708b610a406b8bef0fce1d94109820f049632dc4648c9481c300046908c7f00ae0e9c30e8591026e038467e948081c300041f78033074e4f8464a83b1041e1f4a041c0012ada34841f780330b1a16440938149029e050c61a8cd5188a038410a877905f60c040ff8ca2801f002c00083a70c3a1ad404191d10272119c00785410a6630cc9d890e7040205c439c42018b1616345d5823b0b9e2e8a007c001074e04e42338d13095630d49d88877001e33fa09cc00b0106474409c81e98a7e00042c5858d0a6607a44a6820083d325345a141398016162c04191d12776000435d86c50c3a344c1a2813903d213b4255925b075e30d45c8821d09c907a6005858b1a26000492d83af178e0ac44a68ba08273002c2c6858b23a24eec63f8d13068a3414022813900ae000401986bb0d8a1c5c58e84ab24b6139461a8abb20f232549ec82eb1a51020e04180011a323482041c08300164eec8e8400b8d761b14005842500fa15bc20c407d8002162c1d181e908e601f42a283af0eb226920f4c3a319f2013402580010d7618942ca8d3d03d2129c958884887470e8c67c804d009601242c68d21194634141e48cfa884b002c35d86c5041a15c420ccfd522050ff62c5858d128e25042e7893e841b00041d38a7b009a01241d18d270792083403ec04d19f20e8c693804b0b1a251c4a084f12561002e00083a70b16) (ReplayFast.packedGroup 6 0x12400b801502ba06d2028c8e5009a011c806801b00ca160ca3184a7095201448a883bd077205ac32b81cc8177011c0268061007a01944b38965113608ec4a9847912a214244a789630a1a13c43f090192026378c8058341068615141f280ba8a13011c02487d526b615fc49b8545040d11e64b391e512c508ee4b289670ab60184023804900ca08ec284894f0f7213b4907423b8ab6018403285110fa9015602a823b08f215263a9803a88f305b44b38953009a258c4af912312b61754030805f00c601945f3804b109e2fec22188cd06aa0cfc7e2423b80aa08ea14cc8a30526236a11dc73b02da1d7c4a98061009a012c032851112c61bb427c86d31ec2402c91688eb0a42256c87585b726c505b612b91d0816b496c276897680ab018402f806300ca1d643aa805509d615fc286893b23fa0a9406980b50cda1cbc0b68385071a0a64149823b117d0a66590823b8da6238a0b6c04d008e0a647c540b580be018c15280470092257c4578293188101562ad85830332013402484e1008e01544ba897b129e25dc3768b1b06e61e84449889910761dac05a93111bbe25b40c593a902c63b5205ac45d1582110c468833f047653da02ac055008e013400b80150032006c4ae8b2109e2518a02ac19900aa259c4b18373016a0d5c1b39145067e233205ac04d00924ea423c87eb12ad015602f804d009600f4023804900c6019480694630f4204bc25c8ddb1eba402422e805527521814807867f04123e2c05a82a51aae5244052871680ab0134023816f02da12a402a4521809a012c337949688ff011c024857717a206d2184c31326d646a4184837887fb199c9a7434b82f2482c0be42999b6e113c7c84291a5a24742119c11111d2092a0eac65f04ba08cc67241078c7a53dc9a8883481e3027c684835715c203c45c9819f03aa041c65e866d06e64a3c148853f159d0a4649683fd01cd041e684809f01e22e4c0ea819f06ae041c248854d23c60a4462f931f07522efc25093d308fd0a462a68a4d1e5e513c4868aa106663eec0a5834a820f148404f8af105322b3c52680f11726041c68481d515c2067c1488b23174e126c2b5901310621d2c3fb82af10ce0b0a290c09f15e20a645678a4d01e22e4c6848ae108fa0a468988831105e1fdc3e5886724e60b0c1488aa083ab11649008bf4820f1c0c3828af115422c9c815953324e503c64f2809f149a041c0ea409f8a4255c41ad8d0906ae15b43e48a3b0df648042a4845901e22e4c2a0809e8adb1484ab8837306b615b45c9854324e21da48238a3c8adb1484ab8835b0ada28fc9ab90d68adb1484078837906b655c44658d0906ae151c872870b147a23dc31392111046415444a86fb0372073c89782af223e453ca69452186b61cec51e8299022a102c0698b928817150c8238323a02e20b214cc3ed1a11080e2a1917f110e21fc44487f7204a1da48fa40f183aa55c41ad8d0906ae08bc0788a3d221e19b490886fb112a18ec42582991192080c1468a3f05024e8c12d8547135d0a6690090bf2a2d080e1ad8a3d022a232422e921d051a336c16141d596560dcc684892d149a0a6447b8231003e53241ab8ae1107203c442e8b2303ee415450682030502073c30d8627159e523c8a64107997a0d6c57083571a121524567822f06f20dcc496872304062c8c32983b10536217c3398823127e096c210841f0a4a14842b680a125ba0c8c92485790a8e41cc0ea890f285e0f7c0bb81072842092c2fb88f3169a102a101d349112a1fdc425863d040620d41e190230586175459345498e46106c32f82732a2d0a661ad8ae10a9232f41b9854715e2502c44a884b10ba34241ab8949164615e4570854715e208bc078893d0a460a644988ace853319b431e845d081e43dc8b540f18e464b74424829921c646348ac81a902f2051407849499a120d5c4a3c22f0536252442f493f925a23dc411c23110be19cc96e882290bb0dcc39d837915420ccc91f88930f9649cc578854710b924f661081769047194c14d9249035e096a3e4cd0906ae1f245328a588f9334241ab8a6502291bee2ca8a8887ff118433386fa81cf4804a6383ff014a4bec9d687c901cd19f633e88229263106c87a91e2925f15e40bc49299e4a375c0c28e988f9f2fc460587ce91db084410a8682919328f48698a3a90ef05dc0bd80d1034921a67778db303023af2407c08d01610c26381830889a7203c269921e90bb0d347d643d58e1643dc0fe90230cee2ef411b83d51252243c08d927a90b703cc906432d865a42f22d3c7ad25c2216a26dc4db02e5102e2d3840a89b3517426c9456909309645548b2d173502d605a802d225251420ebc1d71335131ea4484c704951e863d08d7a9083322474048198ac63efa09dc13b103120a62a290b280ab38f46978e4100aa3592407c3092109202e2ea85cd16251f9e7728da1030a39aa22fc45f06860e421e3c3c70bb24a823f0c933253a2c6a202c40515191f5602491528cfb14e4208867d0456459a3e9c3090249091e31f82930f6a212c12347bf8bda44cc97394588f0703a44fc47798526276239cc64f08711c9e56083730dee1cec5668b1b112620ec39c8a3b02220d9c3938a368e732b342c690288e4f2b343c387590b1a2b1c9358aca8d970e7c5aa461da04a499207ac12501ea1872363d3490faa)))) (q (q (ReplayFast.packedGroup 6 0x54006801713721d7c026804b0d32171200bc015138e2664006804b008e1d743af869f0d1a1a6492480190036018c03288c3002e26a4846918f03b6110c1dc40178dde173c5ab93271296110c470401581a601443ab800d0d3e018402f804b008e012405c91d1034a0054140874f016a04da00ac06100be1d5c0d28753002e0054432809881730184202409982ba11fa028c00d00be0194242403d8a76472201dc04d008e2552009c35d2141003600680130e4a1d740068051007a018402f81a50a9a011c3a7804900ca143c4888a1f18d6011c024803b00ab1574373403d80a200343a7806100be069400b8015008e01240ae85768027004c496800d0a9200340288055013200f43a791d117f600ea04cc00d0ebd0156006875f0cb60034891940302fe018c02f801b00ca0c741de80a508820a9459c91d100c2017c0d285f0807b018402f80170036018c03289950ebe448c5f389ad0a2200f432d844302fe0d5446d810d077a0a2a01ec943003601941dc8fd7231e267a009c01300a200343af874f16122c8401d846112c500ee030805f008e01240d287ce8027270c3a9803b001b0154006801316421d644e1401380aa003404c80bb0026034c875889310220064031803d06620ce405c875906ce10fc3c388f503ba266a05cc04b009223ec15a8a670f5e25e204cc9650eb2257a01ec01301a643ac449883b0dea00f43698710807b004c028857900c2018c04c83530b96004c02880d321d622643b585790ae2011c1b9812f007a02e468d412f809a012c024819b192204bc40b8e60807b034c1b982fb0ab601442b885790026015400681550bb6176404c85cb058243ac44c876b112a1fdc334804d009600f402380490ee61dc43ba87b70ffe1ec43c6879702ae1eb40b68185192245141ca8e05052e0b94628823d02ca32820b6c16d08aa115c207846c82db0444025804700ca16dc6d28da9180636b46d584a708da0c346d3842323bd055e02580470092055c2db8e6d089e35aa0abc8470cd21c6c2c4804d008e01242de8e9b1ae63a74236844d0856079c0d58618813301340258047009202643f381570b6e39f20aac89f0eb2227205dc00d00aa014400980d321d6224c41d86f50af20184026804700c605544b288df06aa0cfca7b80bb0132055e026804b008e01243f381850b6e36ea0aac5b30032018c3ac88db067e46840b6899e801b0154028801301a643ac449883b112a212c42386f50ae208ec2ea800d02aa055c4b594f71199055e026804929ee234400887a723fa228a0aac5d521d6224c41d8895108e012c024896511be49fc36a933f12f22b2447d833114ce1c2c36482fe801b17548758895108e17944308891216200f41608257113e259436991b307962b244bc8547130e54f4447815702aa06b400642578cf6017c025804700c610fc21c82a50c36223211dc963138608ec21f8787117e4d744d1423b8cf616cc00c8063149608ec4d1816d8caa05b211dc04d00924644a868977117e1e9c8fe417f88720064031816d8dc6095a02ac0510026034c875889100aa05b44a7854710e2242a0b6c01301a643ac4488767146a015400980d321d622443b3816d12c624dc90088a1115d05b625b805101a61cec2ac405581a60144009805529d643aa02ad0eb11221d9c02a816d1216151c45088b1240228d449c416d9306151c4bb4055924a0f348758893102246d2009c0550026034c3ac804d0096256c29085c50b96258c4b288eb0d9e499494e949c802701544ad912312ce05b44b18017002a006400d895d0dda01340258b8d112620ec00989650cb6110c46694f70b96177466385c712ae23ac35893a906ae1fc2009cb8d112a212c00c806312ca24dc31e80130b9617744ab87870f31004e025804700260044146905f115d05b689190ce80ab01440b689e5136626e48b78895112244bc3b3823b02fe09ec3ad89b70d9e476c45d805511b248cc1b1899d0c8228d4827894080ab45bc449883b0dda0154814427b8032018c3ac89ad0bba267432a86e30f0e095ea4d827a82ff45bc449883b112a212c37694f711b205fc4db8759088610e44d689410c6e20d20bfd16f112620ec376817e847745bc449883b0dda018c03285cb0c061d644db817f80aa332a0b6c04d0096448c492816d0b9605fc3ac85210cde17b42e486bf04761bac06986cf0cda45bc321889311220cfc19c876711e2231c8a5864106ae294a11dc9c911f62694336833918e505fe492816d0b96448c02f804d0096011c03180650eb618143c393a929360d5c1528677292e1724375828106da05fc47088c7053219b419c802a82ff53dc436902522de24d20b6c04d0096524205dc061009a011c024806305820cfc1aa8e7f1cfa113c6b640558dda13c48e789710a8e25fa028c05113ca01440b687910092011c0da895300c2005c00a806502ba21944a7956711d6044c0b88ea30ac6143c09b405180aa01440bf80bb009a011c29d900c82ff02ec0268047009227243d0848d04ae05fc11d897882ff011c02680490f42104c3ea857f13861cbc8b7817f103d095e12b89968477104c02680470092427c24788912162147c300818b0afe51aa028c055125a015405d804d008e01442a0900c80a3474402a80bb00a2011c0268049047615fc270946312d213c44c1423b808e) (ReplayFast.packedGroup 6 0x496c19f80e7073a17743518875109620fc55f40e78cf611f459780e70a7e2b1a073cfb91d824042054c67b08fa2ecc5668b130c7219ec1d785d1140250b49a28cdc80f30da4a4d80170eaa014c33d865d014a039ca8b91bb00f2077c6028179117a05ea049c369002e1d5404980530cf602a40738a4081531d541b48a4b24b6526c8e880530cf603a423e81f30152295c52882b3107d02a6525925b0a7e40442838ec1243615346294017802e034c0544093a936041c2ad80a9020e024c0878053227a2b62087c10f0cf2495c2068093020e156c92d848d00a617740c9833f0d4621bc85885168327024c083855b24b6014c89e822b0cf60da4528819323761bbc60e4193845e294453180a523764b643808cbf20e62c3c0c942618cce11843fa422b8126041c00b805304560e7489e8b7a8457014c0498513024f19ec07440938126526c58940ef81de0e8c0b94093821e041c02983690c72049c04981b925a6014c31c8369020e043c09386dd012606e42cd87e510b2164c1159517159908ae029868120e619ec1b4865d051a523c34186870cc2198c22c8b33290e0c7422586b116fa100c2e14093845e014c1b4865d10a6098412d8093051a2b34208846308662892093c22b03721fbc093422b8b9a172c31c85930ab619ec969812720e6064c38b9517051a2df40cbd30927f60ff20c9cf9b0ebd049e11788531599043e2998107802e034c8e840a9a302014a00bc0170cba02a457e949b1626014c1b48107159a19f44264107802e02a457e810723a2526c589848d15be104c90880530cca1c6c44a8891093a42c4115844d0a3d041e029873b0cf611c2054c01700a61cec33d91fd0d621adc36686e30ebe24c4589867b0c722b342d78adf24220ebc5008895193e0b0a00bc10f015247f437186b70e76014c33d875f12622b1c05491fd0dc6043c1b480530cf61cec3af8ad90d621bb4332863d08ba049c20785790aea151c5c68017112a224c14687f7109620ec22893470786172c2ea81070f0a51e4198834d20e624cc6638b8e824f014c05491fd0dc6043c56c86b70d6214a431381078dda29140838b1b0baa225415782c2821f02a4029810f075e0d42087d1fd0d6e014c33d873b0ebe24c41b4865d0e4e439431981268153014c1b4865d0da6526c0878197067e2b2432e836900a6064ca4d85cb0baa0b0c054837125ea2a62054c19700a619741b480a92a2a064c35b86b1091a526c36986ed0cca424c315889109d613c48588ae915b2104c855851f158e054c052817b125e41e427141978cba0da40298193293629120c9c22f024f0dcc990410f8da61bb43328af70c721774520833f045e1ddc989935281531cec8c040538a12034c1b9850908aa12e41b48b2101a649f444b879d1126204421f87550856049ca8a86b712621b3435c86b1293619741ba83310652043c83c86af0956151c872936102aa014c319862702a6065c0c980a9033205f41958ff51fce12b4719432b98c6035a194c32b065241cc117826b04b512ae19f8a6e86eb49f4449883b0dda1c4c49984eb15da151c8cb805320f2388c18984aa824f2c8454e834d06f20dd4093883315da151c7d6442b8a1208bc21584550972034c59086ed15f64764565442ba93610fc1b480a50856301496c450988aa474225cc75923a101ee03d847e89270ad4088942509860c6c179404d809a3c1222ac455087e0da414d867324ae4bcc42f822f25ba0a14a4d907283a70d1c0e9899a890f156c92d91ac808f1bb4023927c88ff1c2c26844798ab606ea22ac36908f2110c22a855b01ce2bea23cc43f14922b2c590833f033e156c92d853f08ea3c0c7608f3088eb486c2cc8fbc88e3156c3af44559642156c92d819f08762b7203cc07925f60c72226c153085702949d5836925b205e40bd802303420432137d0e10b323bca09cc63b0d9e49fc1e68843108a04e43b388590d660e1c137430780ca0c1a10cc5370d9e0862212c5ab105d08ce2838476801b003411941d5801a0752073c00d01cd0f5600683d483eb00340fa43cb801a17da181c00d08e100960068024853b003414e42a1801a0a82007c00d001d0bfe00694ec85f3003461442e7801a30ea152c00d0d1102ce00680b2838700340e14299801a2512145c00d05cd0a06006842484f700344904257801a471a11dc00d121d076e0068a1c835b003448e41ab801a246a0bfc00d122505b6006890882af003423a4155801a23da097c00d11e502ee00688ee8173003447440b5801a239a04cc00d21b501ee006849280cb003446b4029801a00a2031c00d00f501862f78f3080bf48a4a1b405185f211da026c8191f75012e1be8c9a80934624231881c8077106c12e401b8322395200cc67104b9005e3328c46802b16742b2400d802e006400a803b0036003200ac8cb0032005448189250dda45bc19f804794da224a01dd1d51259006e22184390d26121a00cc01900360034483857b0fa9006e00c80150e760034026804911ca240c84f8373112a211c00d837920460b0c01d84b110d60f342e58e9f0b020614844401b809a01247f48e9309723fca00bc017001a018402f9441002a1cec02680470092287c1bc836d2046006c4888015001a1164948866d0cd2256a00dc017003315d40064017808e0124103800d00c2017c181401581a6)) (q (ReplayFast.packedGroup 6 0x7ba001c547000603dc2c1941520e103de2a3885b20e1000e00180d593ca0de2048c0cb28d214c2001c00306e627941b78aa28007000c2a390e526c25324048815f01aa03dc0b185470c420be47e881c7232e03c20e3c503054903de9b0854702be4394310815502c609547e880f10afe465a06ad219069a08840b182e68007151c2c1850501aa50dca9682292a76000c87291591609000e00190e5195e0dbc54e40d58a8e160c282850326b643949b094c909fe18cc313809101ee05641a780d502ce544c1a884172a01035620080910c4e18cca6480d501720bd44d7950081ab03c40e380d524c221fc8128373218a1c547d540d586e603542568fe6838f28e41b98fac81ef000c0698759153a000c59090e50c4213ac21c8a490dc248b2001c54726b619ec2e4936121ca05540ad86210c66189c26584e10b06140c282840113ca291c00b843906f245541a68003231a23f439a84e72a0226bc0fc94e90b622f7caa187cf08ba1c5a001c5c90a8e4394310935b26c2132c27085830a0a2794523843922aa0de400b867b00064ea446e834b190e4b7407b40038a8e132c270858326c24394310935b02aa140c4f28a4708720d341bc84010e6a05a498583790cf616c400183d317ba2f0438b8c4b0381037612d80dd038e018a1e9c67b0bf60f4c79c44e18b92439431093610cf6058c2bf83f9232e1d6a265c5c90cf6151c9ad85db034615f426584e08bb7151c2e494c90af60a222e8c3710672238a144c547092247bc27082890b05117622e87148b9319ec2e3c54726b64d8442d941512de44121b0c70b06c117167d2874f1f390d4e052834d06c63b0c1a945c38e0653241a845bf86c6074c761865f014a055c2d1c0a905fd167673d893c81030cc41ab838911a9006e0408ca90036362a2cdd5672181162646a8efb06fe0e147b145858312060c6bf44c79b7e060478240eb81d6131c61242d982220b6412542f3a4b614cc36986ed08aa123446282a715160cc417988051f1103b60768344892707b4249456d8b96202c099456583c62f222b0caf9136115762318b3c8a9319cc046421d8dda156c24685c124b623143698a8b0d8a00541c1821c866f1a2c348825c8387018c0e18d02825304a419b452183ba1892178c2291a05085e10d821705e10d1e1a3834900c50cde020802f066d08764d5821c8a3f055400f8235141a07dc31390e500fa14a213ec8051012409444291d2843f1a7c10f408d846e023413e82868a270aec5734511867e29aa287c67721d1097e117825f0c3e2122167cf4b1e8a0b3c7d140ad815a1d82165cfe51c8a0b2c7e0409381262a0a1a9c22506a514260a3915480331c8400c44b996362b321efcfcf1d1206446e243dd87be0f72255d4a11d1d105e20b9051265d10ee92d843a893b2c6c5b743ab875e0eac957447982220c3464543a5892e0e921a8c72306a1041e32b810684570ecc115423186e64a4204fc725013d075636181d481cf08c4073447184b217e222dc1471965115638e860e801f1c8c00742c985922a9203dd05500f511468928b2a835306a4a19443fa84a10fc70b444d88ce0444358831704361dbc63c866b004641ea21fc47f20f110ce18c85be885703cc3b742238446168ca3992e4882f1c1c2864415a6563f1a185d0591141085610a82090615100e1b986c687ff198c9a943c3818a15841f98bb522c10ede3c680070b090e7624c802886eb0d6ca7b91ab2059078e06981e284570294960907303e70a6c1178b0283c72b8c0f1822b03e644b20f1d1d1002e08ac289855506ea25642c9944f2436078c80c8f5324b606f4525437594125554516422b8a6647420f9c825111232f436b8b2a82933e4c8b48f50824f105420b876281930324093956704562a841948ae103e619ec0a4853f26ca48548234369a4b61a8a195c4630f1508ae3a981f393ca108c23e8103024e2e0c19441278192049c0a4822b0a9a07cc13ac75301d107ce115854d019227940f941f18a6a07c2115c127019208ac570875315b908ae064812702921d1c194845b04562bc459184f5033e15ac418882f0fee219c80d82c284570ca422d80c9024e05243a386790ea62bb411587f710ce0b0c2129131065108ae064812702920ca427a883128dd05265908753164d049e13a81270652052400b8afd13d214d41158ade82930ca4231863d0e9e032433c8aff0a6a2b840cf90c70cce0ffc4188b3713d61fdc14681491c0d049e09382758a9a19ec4f2842308fa2e9c194846308f214fc80840c993ca09d406489e5161209d62a1832b244a22243b49047110a20ec13a956726ca2a42195c3690e4a067c1958adf29fa220458994ab265a03c2195c2b115f909d613a840b15bd09d6195854d0e4a2794367827486570cac577922511121da42a1904715a50da639289e50ec10d462488a5f00190cae1948543096e1b6423c91bd22fd0ca64f291d0856739ec2f04275884609d4323872911121da41588af5208e2b52157c5cf0baa2c42115c19f07fd07ce2118b2715fe2c2c5fa878a83e345b48c441df833e40a490a856a832713d4399410f8a6e1a92083c1572a6a07341db80a300c5039e0f88bf8815308c4aa34017887e005a049ca7d149501e66209543070e30fa029d56902f1005e1b480170eaa4744029951529361b3404980790152) (q (ReplayFast.packedGroup 6 0x9a61348111290e08ec1b680110e3e10e43f184fd0c9e1d1c23e83ff0602220c07d84c319ee16741b884b516e50ffe1b780c9151d0dc6008810286d308ec008855703da0f4a134c01123a2005c9d4838f0ea609a40478b2106de098654f8b1315be27a42b686df037a0982134d3a9047600445228a4306e228f42a68753147e29241748a4a847708ec3a9836d02aa0f4c00f867304d108ee008875f047600441b691d11bee11f400b90f309fe141c23b944f28d253ec2ef423b86d208ec1b683d30cf240c21b4c62704760db400883d30ea24dc435e87530a5632640b180f9174e11da11dd56706d20d9c1b840858c66189c210841f141a08ec042849904950f4e1b7837315450e5e008875e871f0da41b8c373149d0da604782d286cb0044584808f1485073632d8011039a15421b0c75d0e06204a175c54d0b850b4e1b98b2885a319ec056422d88c6067c1164227aa1e089c84642af912e48f2123c7070d6901563e78c6b00aa287a0efc5cb0b9e04ca07cc01123a1023e008800b23a101a626980f92a11002e0cf800a807700449d4808f2021002e19f80110016496c034400b802e00ec33d800b05820044047921b1d820d9446a874f1e0901a600b803b0cf60b0403487d90fba20ec3b486a303be19fc2b541df802209bc78090fd1ed501a600580c9007601a400b81df00160abc4ef913d048d0abe00b918513b1091e157803a83bf00ec19f819f048e40ac43c876b09ea1bc40ef8461055f005c03489da848f005c4ee819f067e00ec00586d505820044149863f103601a40158ae90fb20b0c41d86750e02535c2e58368845b14d487f918680d30d64149839680770b04008819f045a1664760803b048e14cc798403b8022496c005822d058200442cc8ec125564f4c0cf833f1e621d4c29f8afb002e1d4c160801113ce2b2c79983590cb61d2c034803b090a05b40b49304848f004492d422d80161d4c157800b0ea60b0419f819f0022496c11685330a7e0d64565865b048e486c7d0816f15f6073688081cc848f00447808507230a2bea116c01108ea3c0a046c0db00224ebc9d4821f211900ae377802a8017005c00540698022091c77c400b833e0cfc11682c100221c7c1688b0113da0b4c92d8359154601a43ec882f072e0e44146829306da2c943278673011a09a42b5856708b214fc88c8ad119d607340b6816902c2002c123cec11e1901a64f68359067e1f0441d824720521a8c1d386a90b9601a466942d1867e0b0400881e3162e496c29986550dc6146a134c2351419091e4f682c10fca20ec81a9029162e1bac37782c3048b004437187bf0ebd08b619f8011045900d657e8af7048a2c043a98034848b0cfc376801713be0bac99193270586172c97a8ab7152a0b44034422d86e6011a01ac03515f907e6134854904c500ee38f865b007507ae00b89ec806b290457b8afb1036005c4ef402b8baa0ffa008c0d3006a248c48f83610eb22c840fc863f052607ac1ab866506e648440158895113244bc3da884b0ed6424400894f511da0e4c22c83f3018a16bc0cd87730efa0d9c52583711626091c257822d0372025c1224361806a2b7a16bd3610a8e03e607c836083d7005c16b81ea86e306f481a8f3d04890b5e3ac803516420b5c00b84432752292ca5b8a9f0cca1d0c44a912f0ada183216bc759006a2c840fc8293002e4ea461c83730eb200d459086650b5e27f20fcc01703d727a401ac01703d61d6401a89e683d7005c0fc93a9006a07ac0fc93a9006a278c088948706e64e9498c889514161de20fcc36706ae00d44f282d703f20d341bc830906e2005c4ea4371867e1bb438d885506e20aa421b88928613005c4e542d7806a1d64157c01713cd07e600b80350dda0dcc9d288931076272c19f86d529ee14642e5813283d7278c1b987cd067e272a0f3d245234607e447f4035806a079c376871b0eb22a7419c82af0b0e1b440f582d7069a292491184a506b21f0c2518fa285af1d6401a81e703d60444a438acb153a0dc493e88931076479c57d800313ae2bb20f5c75903ce00d454e82af0e6e10e41ab8a4903d60b4630e87bc855f1d640f38035153a2c4432a86e327520d5c1578a490fe2224c93242af8eb200d43c38b10806b1994157833910aa00d4a5b83710f9a22541ab884b275242445228443233d0abe1b9829303ce4e9498c889915321dac32a93a906ae0e3c19f84391461079e1e9875906e6079c376927d056a10e41b387870c6e2c4441e85cb296604ca0f3c4170cd20f4c17d82390dda1d6438f837314921cfc19f83590daa2254449889911c6211c3e0883b0ed62be4a7b81e108be0e441c785cb055e176448c80c30dc642343b281b925ce1e4c3d582d105ae0aac0f385bd09524bc47ad8f57061239ba20bc3d30eb229241b986ed05864bd42e594f710da409493e4407867e31ba1e9c63f05261bb41b98b470b961754099432d856a2e9481181fd065a01f21a8d1b305850cbea12817481ef03dc2038f210952380a175c35914810b9e8898740851336c41bf8db284ab352404681ef0476119ca09927b29f20cba0f7c51305d610d411b8028838f151c24890e502aa297c52a41ad83da000a07cc6c9057603e40d640f7880e129c2568e088007000c2a3849113ca16042bd90e526c2532414480f3035a456c2e3869f06f2) (ReplayFast.packedGroup 6 0xd40198015002e002c3a989f6801700cc00891d10ea600d400a80170016004450a8b2104aa1e2a01ac035011e005400b800b01f2285c503853308c215ca01ac035002a005c005801113a2274c246803b045a273201dc017002a00d400889d300162744130913d139d00d633d8443007600448e8848d045a00d201dc033002a005c00580e9142d00d60198015002e002c3c14033802247440198035002a005c1b98989104a1da49848a070022552201ac033002a005c00580111426285c04786ed13a2110c11d89f0806707ac00ac0330022474401d80150ea62c8431f8293032e2b7a00ac035088600ec52580330022108c00a8b290b661b841ac91d10a6612343a686f50cd243ac54582ad055646dc44a889311221ecc415884705aa42c42b085170c2e182c09382490ff6100c8fb823109ee11a200ac033006a110c01d801123a20054024801123a215942998051071e2682028c89121624c2456f40499496005c008875f05860914123870901ee1474556403b806a00448e8803300760044aaa403b888607ba019c0350066023c2218050806b00d401d800b00c20324561403b80162904005808f15f900d601a808d007601241c789aa809300ec04681cc807700ec01a80f9011a1234024809305862ca41958487164a162c58b4049809220848c340499076202404981110a7212340248b250c9e2ca424386ef13022c5a024c2930091024e088848d0e3e26ac8c3836d104a0cb4157408d819200d2030c11100221f1a024c4630c96198c342885721624c24571403b806a03e401d80c91652004492d91a715c500ee39d83d3135500d601d8a3b002247441b3803505e62b3201acacd002247445688753159644f455f4015802a012401a8753035500ee0478acc806b0e5c07c8015006a012404782c1096e004427685330a0e2c8411990190e9e3fc4049803b1f2601841c0847480774ea40478b210582005c04690e1044e00ec7de8de108ca0cf419d8383087a3cc40b78d588127023c58984ed096e00442838533011e005c4f482c1037a0a4c0a4404981f2005401a81e3012607c43a98b21159a14cc276804883e312dc008850701f213b425b81f1001600442a98ba883e303e400a803503c6024c0cc853309da47ac5b141e383c60d9c088801104de28da0f1c0150126002c0f1827514b5078e07c801509ea07c401a409381f2005401a865b01261b8c13084f50a662e2441789168127110c07c801503c62a0413080930ea629fa049c4f50de219ec143885910760b1404986d30e1d0b1633a87010b550a1e00b89e3052630e41fe8a6083c7110c07c8015006a123c00b81e304c21bc427a86d1058e0ba441b886f10da201c40092bf097a0f8c1cc828707a21fa43c487ad0a661fca143c6d10fa2273a0f1c443002a00d40f1875308862922137c00b04e909862218a4a806b00cc0058275160100ce0058afc802b03e40058035002a2bf437b85c103dd005601a80150dc6195407c86f70016023c1308893101220ec0198a4084c31cec1c7927c806b1e1c00ac0150022044439d87c6802b005401a80518016290201ac0f9002a292c27a86f70a6647da00ac0f90dee1cec25b800b00221c7c276848b0dc2098439380350a661b1400a8a8b033211644029383074e2f54225952f0a9e141c02840358582002c01a4261891613b416086f7002e002c01a853f0dc2104422a91ad0d8a44244c791952156005454589e3070a109c21482c50c2642ea022c04500821302040c8d50b1202041c1838d1ee508ce2fe8b2083df28f40478ade839b293c0d5c08f165103de5cb808f14e5002e00891d101ee1d4c00580f7230a0044283800b01ee08cc1308a4b03de461451f84f5033e06ac6fb87df0e9e3c5c0b081cc8357002c07b823304c2292c27a819f230a106c32d81ef04de0ddc83381ab02c61d3c799426f9e2e3fcc0b781cc84c303dc00b81ef011e27a4047835915be1d4c59084610cce42443ed86c081ef08cc1b280f704c109a6047830881ef09a458d88931076067c047800b00224c5c20d865b046607bc1cb855f02aa02d42ab852301ee1aec9b28a791462077c5224269811e08cc527426184c22ca207bc39b099211240b0816501ed098656f80111612067c1198a4b00164c5c20d865b002e07bc8628895113244bc3b589e906b21b04590855f02aa02d42ab826108920e940b08165099203da130c3a7076a40d4589400b801609843a98011011e2c24566853f04d220ac8238ade84d32f94594426180161d4c1198a4b06ca293c51e876d147508ee92d853f23ed002e1cb823306ca08ec00580c9147508ee0648acc8467004439c823b0fc610e43108529092214b43118155056e0044221847d002e4744119944f114a51a4a7d89af182108ee008823b0fc509564f9855d13de11844fb423b8e7200443a7823b289e005ca7d84390e96188c12a810b034a032c143425580221e1c1b38017289e0bbc0a5921910ee148c180423b8e9e1ce40f7801108862a6c23e81031e2908ce008823283df07bc1b4838e83df09a400b83670ea608ec00882690a9a0db438f836f019219e4137808f16122c8454f8acd04c21c1432d86e304aa352487081ee84df19e406480110e3e28fc5258a49147a272c5218a31147613d41748ba70526067c382865b148a09bc39a8d4903dd))))) (q (q (q (ReplayFast.packedGroup 6 0xd744ed88ad0a0216ec8c292bc838f032401b83570cbe18ec39083ed045e545c33c825d081a071c9288f6713ca2eda0e3c28d0c76221c43f884b21961a14333902715a9019e0e3835b0b2a28f431d88b700cd071e1ad8a4b038e0da41ad91e500cd071e1ad81c70eae290a0e3c35b00ce067c9c58a4a831f0d3c04041398a76498207fc4f11266122c07f84b2822b40ec525406b814a4334a4c806b03720e9c2cf409fa1621d9c087409390d2161475688690b0a063c6c64067813e290201bcacd03de04e45688093006e2a3c08a81ed1582435c448876711260ad40338acb038e2b1c8a583570cb22e1c16141c783b607bc09c8ad1012600dc547811503da2b0486b88910ece476c4ec80671596071c919411582722b440498a3b022a00cc5608acd067e1f8208acac502722b4425c81ef022a076c4488767259d076e36c81ee838f172c2f682c302722b448758a771125024e56181ef02722714568406783de04e4568806715822afc9ba8ac3006e2a3c0498497038e50bc16141c7958204e4568909f112620442c683ce81272afc0f7813915a2019c560937515861c8c01b8a8f01262e941a88acc812707bc36c813915a2019c56086f70cca18ec049406782722b440f78037151e019c2a0853b158a2b0c87281ed157e28ec0e388910ece0e0c60c4067957e07bc36c813900ce2b4201bc13915a21be417d80370586076c875889310762b346668a5c812704549c24037957e00dc0f7809314761b6c10c8acb05f62ae409c8ad10cda1be438c828b1582427c9c288910c12122c431428b83de1b6c09c8ad10cda1be434e873d0c1619043248895158e27643fb85ed22fa3314106421982722b4417d81ef189e40da049c03702722b4455f866d0df207bc0498acb0c761b649c24093806e04e45688abf0cda07bc3a288910ece452c563932d2142276201bc67702722b4455f866d03de0d5c01b8acb06e21d141ae88951122276489787670ca608bc14d932d23d2096c56381b923da534c2e586a10a8214ec5628093158500de09c8ad103de2afc33686f9239e00dc5628ac305f6000c0f786d902722b442c685d1159900de36c8541006d076e09c8ad1157e19b40f78acd0d9e174409c8ad10df20bec0f7858d0006473c561413983de2b34367838f1582279456281390e0a2a3c08994dd10da20043574139957e07bc1c78ac1159a2794562819f072e04e42a08425250904e60f789e5158a0e3c5608acd04322b0c27a8721058604e445c8acb158e19341cc8ccd067e28ec2688499092e0a2c0ed823700310e661c78ac1159a279456284f503de0f3437886cf0e2621b44009082872f2b341c78ac103de19c433a8acb058604e455f438f959a0e3c561839715961d5c5628b1f03dd0e5e1c78ac303de18ec45b8abe871f0e3c0308aca871f1c0c3ab8ac5033e19c49b8836d159a124439081ef071e2a3c2688a3b01e20cfc1c887d70ece2e621c7c757159a2b140cf81ef0a82496c90b9364843314dc247910b1042204410c92bf07b6337a1c1c41b035a04520e3d349213e0db462781c71581019e333863b1ece019c443887f151e212c8129349213e43ac1b68ac107aa0b0a16bc2d7000509ee901827a86e304540f7436b8afe4352170c409029e018a16fc2df24750036391839d00190b662bb81690a15023e391808f05c20b64291817486c31b6464e426393c20d74131400b80160d821b4c00b197903c600580f0841f002c10743678016126a1b2c00b1a110d6600583a8869f002c5e8433d80160f9a19dc00b0f890cae005834e8647002c9874309801626fa179c00b13810bbe005875c85d3002c47c42d580162a82168c00b15c10b3e0058b6a858f002c53442c580162f1a15dc00b14550abe0058b60855b002c5c242ab80162c9a149c00b15e10a1e0058a4c850b002c49542758016249a137c00b15fd09a60058aaa84c7002c585426180162f3212ac00b157909260058b7e848f002c595424580162d9211ec00b145d08ee00588c08467002c591423180160daa116c00b14e1089e0058a8483e3002c55341ef80162b3a0f5c00b13f5078e0058a1883af002c50841cd801628820dec00b13d506ae0058a26832f002c58a416f80161ba205fc0bf2255052696e8c3e824f1c8c27283b1014d041e0bc92dd010503ee339822f050a0c441bc40f980164a9a07bc2bb0ff1039e15d80e681db456c131847d01da08dc39184d681db456c131847d0aaa08dc349801881d3002c52586d301d2474492d8a4d0a8245dc51840e981d2279452740e9949628c40748833147d03a60058a4b149a1bb48e78a410006474492d873281bb0b3c62640ad9106044432b81072826075a049c57502a9023e0bc817d01f603b2046cc7b18ee113c5fe406180160b42028c00b08a1012639081b50106233c3a4856e8077150c0cf83230ad100d60fb8c8c8067002c001854720e206b407894c909221c2c9ad8723002e00cc26f84e303ea50b421f858302c62612019c00b00060b5c37490e50c6618842a38155004641c40d6935b0a0a140ca89857f0af600cc0be92dd006a23f465785a120a900d615080dc8067002c1b58169039e0a842a54017801602b200ac00b0a9a1d72008c011002a351411e8d42802b090c1208f3a80233d1c7b9823f1a9d002e0058015002e110c13489e88017) (ReplayFast.packedGroup 6 0x5401f837300764b4436c872b0122027481c88931076202444886090d661c6405489dd13ce1bdc24582ed2aa6218c4f48169074e0a9c3f080ff008d02a600a803f00764b4436c80910d6602a40bf8a0e815300ec81f84890d6e005401f837306c21b643958607207222643b588931022224430486370d66452c38c86f7025a218c0bf883b10220dcc5028b210fc213c4080834116ee46d431583cf01ca04141e2878f0bcd027600a803f0521024601991d0807f00ec014803f0ab60bba01fc03f007600a4036c0d3144500fe43f902500760dcc86290d7007e280c01989fe807f0dcc445876b11121da443f879b204a221440486d9002a067c2a0873329ce01b41c8839309f613dc3a080c704221a9c14b94e50f6e00fc2eb406d833e15042b4403b93be00ec4e28015027221fc86591491411019e01d80671446271450940678076067c00a832300ce22d44598b0106e62ad4938873325a213ec27b8769111615a43b5839107260844aac4067802a027c448819f25a24e2c43f90cb204e18443a18a2c8077019c01d4057818e027c416856907e2015c3cf86d925a20ac42f1888508d220243ff86ad0ee600fea41803f032900ee01d91d1033e01b49c58a0680db00542f1803a80cf00ec3ab801513ce18ec39889da80af209c445810e8073005401c922e8077277c014c029121a00ea023c9cb067e27a201dc329033e011a014c329002a275401d8029033e0dbc02b89dd02e24db47888f1b220e233c118874902222aba02bc2eb00760ca40cf8029002a08c4788402980760ca42ad806709221c0c52f809120e2056442d8b4900524b1c27483fb295e015c1ec406783320ca4023c01523e6277201dc9d5065200542a6806704621d3c01d836f24ee011c742406780ce0664194801523e615344ee40678652019c0cf85412aad019e3a381110a9a1c843e9854d13aa0ca40cf836f1cba011e08989dc8077067c1b78f068073222c3b5846e80570a8c8904015807200543d18046802b00548e8803b00562c04594887124b620b448b4047802a474401c802b15fa011c1c48914802b00e401580150076019c1ab806d015202741a980ac813b0d5c033803b002a00ac01c806d0152027405d80ad815a00da05dc1d3110602940ab82df286102b636c8647015a1bf457e40ad8c8e316c1588b00813b074c0d180ad25520c4467a809d0ab2347c00b829b0ce603ec329880e813b4d540e982a50af2140c267809d10be005a056c947002d02a6088806b014a3b0c1a982250b7e02cc084862f2a7e05ec1d183150e1615641b5406d80ce0d5c439802b002a01b41ab8067007600540548387071200e40358017015a0de414d885f191605ac77a40ad9e3215e47fa40a980ce0d5c4398039002a00ec00b80a900d60d5c7d583790536217c6458f6d02d65542054c653014a11cc2d1406d8176197c052806d0152014c2c082fe80d7151401b403980720dcc069403980760bba015c0390db20dec1be836d0e46005401d806702220d5c1e9832d0586251c1b982d3164a18ec0154039807600e45948039002e0054033806b1bf606b401b8a3510fe409486b8aee80d71b6401c8015002e0d5c53280371612080c56f403980760cac3678017002a019c0359233017617b401b82c30c8e00e2035c01700d61b3c00a8067015a37ec0d6803715d215146618ad8815b1bb4367806723a215040c98a9715d229740f6858e80d70054320806b23a2150462d406b8c8237ec01b854518b500f639188830925005601d806706ba0d5c4f6801513ce18ec36c806b13c200f40d689dd0dee0dcc86b924b112615144088037015a275494394aa815b02b44f1952113d100f61ae801513ce1b6401d89ed0cca18ec01e85ba80d70d7400a89e7007627b45e1887f204a539a00ac03b06ba27b4033806b257a00544f081ad13d247942dd401580760d744f6801513b21b6410189da802b0d7403592bd038e27840818491002a478a081c35d00d6040c33d88ab007627b445385bb043a52aa0e3c35d00d6040c01d89ed2a5216ec81789e88207150429d854513c2277ca94803680d71b6401d835d13da019c1ab937513be01ac4f081030a8a27a401b9553074e435c419889313aa202441d82b501fd040e1ae803b13da4dd44ef806b13c21bdc36c8067022227a408180372aa60e9c13e88a8820728d48fc888505c6278a035c03b06ba27b40c994aa80770d7403581c7007619441ae89e500d627840cf806702220d5c36c8541020627748ce928513be20bc416841b101220443b39383244e1ca41d389d5099a548c9cc88830605040e1ae89e500d627840cf806713d24e2c17589de80d7076c1ab8a6500772794035806706ba279c583819f0206075401d803701762c442a0929283ab2c1c576845903aa00dc2a19333146907565769201233a2bea081c06b13ca2c1c1ae89e700ce07540818afb03de02ec5728b1083df0ac401b410388b2480408141d583aa0bac57d41d5833e14dc2b488711059019624a806503a9076e0648036838f03244ec406b86ba076c4f280c9006e019c36c81c708b20d5c0f78461178621fc86585412402029432f80bb15b22b540359027051a10343088445213a4e842e585cd19b907be900863b15ea22dc56b41c783de1b640e341ef86ba076e0ed89e513c1076e06480370c76)) (q (ReplayFast.packedGroup 6 0x185401641d5994a00b20e6c55f0059071e272802c838b443401641c3853a00b20dfc2a1005906be4de802c83570d7c01641a790be00b20cad5530059064e19d802c830f20e40164183a65a00b20bfca75005905ee6fa802c82e350e4016416baa9a00b20aec2570059055e0bf802c8283491c0164131a2ca00b2097ca65005904b61d9802c82570f240164121876200b208ac12f0059043ea3d802c8213443c01641078bda00b2082c5f50059040e2f9802c81ff0a7c01640fb8d3600b2077c699005903b634a802c81d71a4c01640e58d2200b2070c68f0059037e339802c81b719c401640d78ca600b2066c6510059031e326802c81870a6c01640bf8d3e00b205ec473005902ee23d802c815b1a8401640a99142045204dcfcf1d120f7c0c394691e1d025e7b28e71032236ba02bc23500ad025600a9140812715d4076408181b6087a03fc0151739017e11482e080b7035c1bc4059819a203a02bc01f1419013e32b81d104f500b6119802d0a821b6400a872d11121da40cf8567005a13e459040418a821b6400a872d11121da40cf856709f615a4445876b07260e441088056805b00b457d832904662c949ba8040805b0ca4592802d15da1bdc11986d906e61d0400a88910ece476c51a872b13ce2b2c305920120c62b7422c916a808300b4576403ba5ba00ea016c329164a08cc8e88033138a2bea00bcf111b8e06247e8401183e209144b08ac0801708c40bc4009862e0802003c015251100160048007000a0204008929f2a7605f40a3845b0016234c0168e5b1772005c773402d86fa34d472c8edb1dc6090c00bc30513a90046040802d069201d40038041002e004411c8bb916e24b9c86c4041810200b41a4825f06c900b60038005010200b41be80111a6a08e4121836505be3b6a016c007010234dc7768011047e3b7c11082df06a9004600b885f005206f2004c08102820024008802d06aa08941b2402d810200b400b80f30282441401e815d046e4362016c14104365112008c009000a0df40038c671a6a0054040801102e6116c17281bd04863b6a008c141069a136c0b9831b01de0432005c221196100260408005000e3bb41b98009020e2dd4069800a8013005c69b8c6d0282119c22686b102223b9ca1193d306aa3c4c26c9461044208947848edf0b6e08fc01481aa800f0014040837f070a001c0c181891d760a2404492ab0161001e002808102220dfc1c28cab030e4dcc2338e72800b001404081790a1205f2002c05f010200146a280bd000e002400b86991efa00440168f7f0ac64742016c229283e0b82008c67b1a8a156c7c0842d08da1ff43bd809b05be0042004c00500be3dcc00a8d45010200247be8017194e32bc01684471f020b7c216801103d500b60cf8262801300147b980091efe0054016804100870d9c8e8402d995a044401680418aea3e0a016c0170d1a1a4c177870326e207e420c8092801302040a78404800f001402f8d45017a020416f80591a8a0b0412c80111e7600b470c8781000e0024940402d9e76016c1f08cad1ee6044416082dd021200b43be87a5037e0714a5f81a70b260eb47aa8f7b042e14bc1a283190a4100b679d8059009e016c1f0802d0136108c1d58f7b07823e0424080171efa1a64a2c40058582017c040838b0186353c0218e85000a01040088f4700fe0b7471385a7076e1eb203fcce102220bdc03f80bf1f960fac1f883e51f8e3f347e484c507ed01fe17b814707c204440e18fd3002e0fa41f794591f924e847e3404187c208840208239012e02fc1a38017286e1a6405d404185820b9471387ad0f1a1dfc6a780c30136025417e842300fe3b246e0947d1f9641241f983e51fa632e47e44005825601041c58d4f19c2030c08882c101520b9416d80051c4e084c14782050f5a3f4c7ac878d08661dfc00b824b01361a642119049073e4e6a054cd4f00223d1c10580a88087017c1c58081018e037c12c8011015a00a402140ad828202b415a82b9023902b61f0814119c2044417b80e11f9602fc0e183471fa603ac05640e187e20f947e684dd1f91037e16f8080800b0e2c1728e270262353c0618005047202a2063c141042608147e98f59062e4cc205fc01708f61a64a0f80bb9fa602b61fa8fcc812f3f2c1f983eb1fa6088c7e3400587160012021c05f0716030c1608081015a00441728e2702523a1400280431eb210ac0b9400581860b041728e2702523a1409882211a9e00b4088899313761dcc3d5878d0efa041406f80050012025c21180bb1f9a1054111942d1fa63f249838f5920420c5c0d7939d024216942d440bb884605046708405286e4124365830e815b0e2c6a780c30476066c054c02d058202fc3b88b6d000e1ea471381bf05ca3d1a02fcf0702fa3bbc00b8d3904820054040845b05760d94054867100bd02a600a823d05de0aec00b83310dda1f840eb81ad03c647640f58053083a111a02fc9e5039a31c408882dd09f23c5c02f8507057e407a04ec26d06490246319887a80db22840144047a0ea10040f440278c66008c01394cb0b42038201fc6270c661c2c27484e30a060e840fd8b3480772ec46168cf2805300ec0148015007e4b440368015007600fc96888290db20244359804713ee2b0437b90d7091627e4449883309e220444ea84bb170e27d41e689ee808f) (q (ReplayFast.packedGroup 6 0xefc0214041804206d405a8155046a007c39181110082012c06a9055061a0b7c2938c1f00c2049a025c0212992010410380b502aa007c4f2837920aa07dca6f80f703a21af48f1852907760244494954b168210bc01b404182aa008405a803b0b0627941bc90550392018408a403b82aa007c03b806f016202d401d8041009605444f2834706f1012ea648155003e02e403780b117b2081c03b814f05ea07441de8043895a24a2020c155003e01bc05889e5016a08d41bc80f100c207dc61f802d018608c201dc1b502ce042c110402182aa007c011811f00de02c4a84858300420494190823520aa01040aa823500460494010801f023e01bc0589509284a160c1908c5502fa00ec0f580be8083020401dc061005900860aa80230a3e049200ec9e500330064010836d003a47440cf80610076010457e403b8a82010c003402180c2008402580db0e42061c0648a9f006e1c1480f803b0aa1012e010801d00ce1924480402180c2036c010901f0aa2015c382801d23a2067c39080c9006e00ec03388a1008722243b4925b0a82159a01dc0c3045e07b40fd830700ca422c10585a107460af408d80fc804300748e88015152a178c548401da3a2067c155826f08760b4200cc2ef00c20012007c5450a7209ba006c1050206018a005c12104610026964800a800b279400e80090a46153402f800501c6058c0b0800f0e9e0cf48e881d9001a0064078830104460ffc7f840198446026a007c05f003a00242918005001e47440b194690a9a038c3a78019002a010c0108f7f070e3ea2010c37d06f6025a00cc09b014e335a007c4a120a50016004801d0a9a148c00287210e8e1d3c00792790ade01bc118918b0211003e00e874f23a2002402f854d0a4600140b4800f00aa07648c6918b001a128440a400f82ce51f411282290952287a002c01d0012148c00783010a9a03d48e8805f0e9e00648c692dd000900661148219002a0d9a007d1d100be00742a6800901e230343a7947d017e08645ba818e801300742a6805f0e9e4744004804b25ba055c006832f17b500361b38b6908162c72004c01d0e9e1534004805f0e42513c0068c0125ba032ca19915902ae04840d28021003e022c03b8145040a00641dc83d7018e03b414192eb03ba07fc5e280f1046211c40dd8bff07023e82006c01d23a21d3c2a6805f01b6003434b813f001d00360cc836716d200540264009803a153402f874f23a20024025814b01b2414c06884a109aa07640c68b3b0d2d002600e80690e9e01e425a815701261c142a6805f01b61c840428057001a02c48ac802100320814a6a80c701da0a0c1ee800911a60d1c01d400d81b603fc05784a12556125c00640798a9a022c13b80b100fa1282034c01d23a20d34a9d905300964b742a68747011d00ee0a3803a809700742a6805f01b6012c5a2836716d200540cf804d91022c74066816c80971d3c00e4049849a08c200ed56701b6012c034801d23a2017c390804910fa2034106834d0c423b1c026849f098d012606d804b00d200749c891d100be01e40da92ad0246317c0268049041901e6025806923a2017c296915b08ed00769b8901f180e007404140698096017c295852d272241c424c842126fe4744a198a9316763b5c752818b1bc5012e02f80db00d21d4480f86bf00f203ac025815f28d212fc07881908097474423b8c6917ee0d6402540eba3a2058c23b947d0169039600a829280d3055411a8069289e03949669219096a0c4460840e580d201e40ad816302aa057ca6482f901e203941b6874901ee08342e240e58de6559c074406980f201a48e8805f0e4211dc075849f026e081c053c54106cd01e62cd806980be0fe4034806f2ace4412034c06900be0fe407980db26e212446cf8377023a01dc84b842103ce0e82034c05f07f211ac8e880ef08ed017e283941f00d2017c2049495028605342a68079101a45640da40798a9a124438184e90e4201e4294816905320e840aa810703e608ea03cc0fb01ca12442a680db26e21c0c053801904f201e2053c29922b20882034c5070922153406d8703283e1c840b9812b243608e411e823f08420a6420094c303b60d2c0ac821d02ca029c128814902de01a211fd4650a0d08f62839097283e05a4283849105321004a61823103b6055412781f3052a08ee0b7824a84732eec28341738a0e153424886330a5100ee0788231007605ca11bc23111b905260a4817c83e706cc0f9823084672214968422b802a3f3a114c6e7095508965e98bae836f0a34611838b2a4902d61128b04802f107c20d863302fa05dc46e92dd02b2149405a806f187e005ca0a8bcb063e06da112c79517d5088e29f8036844303c461f421fa5ba05942bb421d85d603c210dc6cf0daa0a1a10cc50b185e08620c8cfd11d1606446e34219a702396a10bc37904230c8401640ad807e05ba029c23100a502163828377018608bc391812101be071406b81ed015a4b74218808510a20802106cf9914960ccc19f8a9e805b4aec016402b805600b2093c1270059082e106802c840b0cdc0164019803200b2101c2ed00590806581802c83f708ac01641f383e600b20fccdfb005907d65c3802c83e3436401641ef83ea00b20f6c597005907660ec802c83d719ec63141e9a8c200b20f1c3cb0059076e657802c83af) (ReplayFast.packedGroup 6 0x476c8a58029014a06ac589405d86ea2bf2015c02b163501461b2805f04623e72015d29d1561006e36780c10c8621bc3039366801f1bb4006800700e202a2006c061008a001c2ad826f050e0aac13a828504361bb419f800d06e6475c8a282e71126066c0ce828d10762ac481485cb07ea084c3b987ff003600dc23680bd001e07540eb823125ba3f2c0328c3c8037479c022400f80c202f402291dd05a2189c336916f0c8622642e5876b021e0dcc931400d80c2001c1b28357008a0aac3768287001a475c449883b1562172c099812f0cd2006c01b400d800e09bc1558061008a014414382d524ca224c3e5904503ca20ec1548335267e172c2788293240a05ac1614007800e0034137400780c20034022802b00fa020c06680bd000e0b4424690c5010a224c44c815310761dac15582d50da60ce4a4e85cb001e0d5c06f805b051a0e540cc817902ee385c01c821e801f018406f8130800f01f40068007091a021a003c061000e0034015807d010602f40668423008a1454007870b08fe0b443178be9218a110496e889511260aac13a82850fee20ec369805d028246e202ec0610cda156c1619075078e0784a23808d033a066c0c0805d1006114a007c00d05a20034022807d19921d04449883b10220184155808105260504660400780c200ac006800f00fa1b0c04180cd017a480c02282d1218a22548978007092a01ec0dc804f0556065c0de864503be2c32003c061008a4314449883b10221af408882ab01020a4c8da80072271021e02282d1010b104c24140838a7200da040c2ab0526065c0ef810080fb00341b980448057003401540798bc215e4549402b808a0aac5f982d0801b015c4e28afd0d9e003401485bb00f10036030807d0102220c367806301ae04b40e980c3030608bc01b85b9022a096c015820b037200343728095173d0206031807d06e6020401c822a8103003c014830b00c501f602b89c506c600a41ab8afd0d9e01e631a887f204a127403140738d9e021c816407190fe40948eb40698ab600fa020d2dd02d2086200dc2ab24a609ba007c01b001e0184020401b807e006c0308010803701840fc4005800a006a033c0050a210196002821680c700145804051800a014202fc00507a5016e002819280af00141954055800a29ca026c0051701012e0028b28808f00142ac4045800a091a021c00516f500b6188802c807f00141774039800a0de200ec20702c62a4a00cd0b320fe45c2003c107035e47040f4400593ca0064194800700c22794002826f05564d9490a954e800f27948e8803915be150400e89e524b61b3c48280068073150401f8043163e01840028a4100720072021c043002a027c3eb8a1b0039010e030800502221b3c4f2925b237e00dc0668541003a005419c95050466447457b4041825a00da01fc061000a2bf48a488251112005409c403b9e2637240c48fd2806b0aac5588286806308bc9dc908a805f00bc0188cf11c2206246af40278ae2000a011c1c7002100860ec8010803f08b41e682268037037c061805b0211004600d82ab0036008400180d30a8e332400d83730e82224c41d8811112a1fdc4f2848b09e21f84022902906820d0c168883b020220448da83e90d5e13c424588330da6202433683cf058607d400882e9015604a43b884b30f760ebc2f3401b80d6034c001854719920dcc3a088910ece006c00a92608037000c069854719920dcc3a0889310221f2c44a87f7225e15c42bc8575003e008c00183730e82224c41d88111012151c1498833003619b4134402386e633241578aef055a0bcc12a8309091619b408989610dfe49cc05584f309de09845258111004608542f44023855e421c162817f020e05ec1358ff6803f000c069854719920dcc3a08895108e44bc2bc8575003e0abc57782ad0046421c43582c502820982011c5cb25ea33243a088950fee0ab433680ab15de122c207830905e6224c4088261041e4d0425883cf0982115c1f8820909e643740c285eb23821aaa00fc00301a6151c66483730e82224c41d8811101215c42bc8575003e0b3c0fa91b50202006c2da8248803f007c010c0030a8e0a4a00fc0d30cda000c2a38cc906e61d04449883b102220242b885790aea006e1b984f111521fb4357810112663cc4808862d07de0d040628128802f15d410540038e46005c0aa81a30342532400f802300c200d400d8003035a1244385828121ca41c4078810d004205bc3108163004e078c02385ad03960a9428189848037006c01ac061002e080c0b093908037005c2c0857f02aa008c9bf806113ca007ca1994c9006a057400d89af0362072415280df276650bc01680fb07b9006e15b88a5003641541bc4035802e15fc0aa802326fe279400f9433034203c40868ab302c608c4295801b0d7a0de401a80e706a9005e030801680430b5c8728155092202b400140178042439431982d7299205544f2935b00061c2c24881ad02de00fc08c90790076160c281804100c6420400b81cf037e0284100401781e218cc118817d11fa005c96e8217064d010603880e7046d00ee001857b03dd00860aa801f004200ec02080b100e6033c2868582808300840aa80b50082415406a4041808200840aa81b3135e06d410380b50076532407880d5187e059c1188bd915e6039c12780910166)))) (q (q (ReplayFast.packedGroup 5 0xb0483c801b00120074030803f058208c4002947d25ba16040ba401d80c2002400e800525ba069a00ec061007e006c05d80bd0b02237200dc0010036018400c81d50582082c0f892e70462037200dc061003200040ea800900360844015401b803a006c0d4401d80364b740be401b80c20064160823104fe043a000c2c1006208c401f80090002002c00d85790595006e2e9800880030b04010800100c2030c11883651b8a3b2c0c08f0e8003018401f801d005a0084004800b058200e407680e1004a01d409e801b0e46004420d804923ba000406e401b80c20024005801d004200b407680e1004a04f4015801b008d0096034803f001203cc00c811f28ba12dc019897d004a336460b8d151902348c05b870d123e04ea01cc061017d00b601f8061017e160a010d18d00c2030c16082311cf5007601f80610012050c00e850303850076004814324f250941608253046205da005c2c12461002601f800b003a002416090df034200e200ec03f003a15d401f801d00161604103401d80c200ac004800b00320754030802d0389002e00482c12556462c030803f00320084160820b04620d9402182b28013002c0158021003a0022010c03f0aea1604a3e8b5a80130184010800b00324b740eb8061007e002c00c82c1041608c41b28009008706648614021807e01840058019011250cc96e80210416002c04482c100a50076138809c8017007400582c1007300c411883652a49007601f800b058215e403c8003003a057c06e8031180a5232018c0610185002e01f800b0af2002c00e8a9302be0b2a005c207007e01840188db500320b041c681b70aea32040ed800a80632104781402b80c200e401582c1041a0d3400c820b00a100ae018802a806b005400640318b0200fa015c03f0aea00fc0308003017a00dc160834d001a02fc01c85450381006e6f5803e803300640258019055600fc00c801b0066271457e40198b9600640228ab110da40941b9927d0089006601f8061067e172c160801500321bb4558807310de21b401b8767204a02f4036807f23ba029430386272126030c1b681ab0061006601f801b0066018c2e580190b2253da00cc03f003600cc03186d50b96006401b86a70dde14ec030803f017a00542e5872d110e21fc89790cb0a2e442c206804d23ba041c01492670085006600a853d06ea1a9c00c401b8056172c00d8045059e19b42038aee803700fc00a802b0b962bbc19f801b01a500ae0158061007e172c01b8011001a1b6c02b86f722e60172015c5cb058200ac02286f706e61d04449883b006900ae02b80610db603ec07785cb002a00ac86b88910ece) (ReplayFast.packedGroup 4 0x28f2005c0010032292c00d8015001600dc816887f204a2c6c02b400b800200fc03080191496006c05e801d019a002c0378057001e00a40529301260a2fa40b880c303fa0164287401d807e018400bc0bd2402005a00dc001050e006601f800b0342042c1a48151022e0ad44b9888300ee001c030803f0022080c0ca80bd009e05a4297903e8017018401f81a100160064085801d0022001400d401d807e001c00c401b80c200fc01980110406035470d804116b9006600080e8802f034c185802880170004074803f004e001a004c03f007a4b7400187230a46059423c8225095208a2002c061007e07e410192dd01f200cc06a8e1b01ca13c41144001807e000416080f100690006030803f000a000400c80bd0415000601f80090006003403580008013018401f80050032005a002c03f00c2000400c82c1000a000c00885790aea15c4211820325ba037c0118157039a016c133826504620594020948d005e33b401d8135001617fc16682c9078606246dc4005800a00fc006853b0001001601f800d0052018c0158019207621fc81290eb0265000601f8061001200ac0028313062e006c05d80010c4618c431480590aea160462c400180c200240158005062e0c4c00081f0803701840008005001200ac18b8313003207540f840058012)) (q (ReplayFast.packedGroup 3 0x2c06a8273056a037c0ab805b02d20bc404c400d80c200fc0038011017a48040198029001a015c57790d711221d9c009400d807e018400b80108003018401f8001000e0044525801d007e01840008007149600cc022822d058e2c6c3f08893041a20440fa801f2369001e01f8001001a001c06989c514810036006803e801700fc007800d007e009c005400f807e002c013803f000e000401f8015001614142758a4b0db2003c03180550de204e4442887f1076432c389914900cd003e000803f149600640078028803300fc0308019006e02f40668077014a0c7406181aa803300045258015205a21fc812916f0002) (q (ReplayFast.packedGroup 1 0xfc003800d008a00041b9800b0066000c008841b28ce080c96e85790ae2003c16c8a1f0aee0d5c0048004801f00fc03082030146065420d80cd0e46) (ReplayFast.packedGroup 0 0xc2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32931 : (runProg 6 (evenMask 217) (s32931,get4 s32931 0) p32931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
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
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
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
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h15 h29 h32 h42 h47 h64 h78 h87 h93 h96 h103 h106 h110 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32931 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3692,Z7806,(R u1 Z6 1)⟩,⟨Z970,(R Z5140 u103 103),Z970,Z970⟩,⟨(R u68 Z1859 68),Z6050,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2716 u124 124),Z7073,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u1 Z180 1),Z3874,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1176 87),Z5407,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z2079 u103 103),(R Z6336 u110 110),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R Z2880 u64 64),(R Z7244 u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u42 Z450 42),(R (R (R Z4379 u29 29) u93 93) u103 103),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1349,(R (R Z5565 u29 29) u93 93),Z1349,Z1349⟩,⟨Z2267,Z6630,Z2267,Z2267⟩,⟨(R u121 Z3036 121),Z7439,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4638 u124 124),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u32 Z1611 32),(R Z5746 u103 103),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u128 Z2500 128),Z6922,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3378,(R Z7656 u110 110),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),Z5176,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1917 117),Z6110,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2740 117),Z7122,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4126,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1221,(R (R Z5429 u29 29) u93 93),Z1221,Z1221⟩,⟨(R u42 Z2140 42),Z6430,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z2908,(R Z7279 u110 110),Z2908,Z2908⟩⟩,⟨⟨Z543,(R (R (R Z4410 u29 29) u93 93) u124 124),Z543,Z543⟩,⟨Z1384,(R (R (R Z5581 u29 29) u93 93) u124 124),Z1384,Z1384⟩,⟨Z2332,(R Z6694 u110 110),Z2332,Z2332⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7463,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4682 u124 124),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1698 65),(R Z5825 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2601,Z6960,Z2601,Z2601⟩,⟨Z3488,Z7692,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3784,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1090,(R (R Z5332 u29 29) u93 93),Z1090,Z1090⟩,⟨(R Z1971 u110 110),Z6210,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2758 53),(R Z7160 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4183,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1288,(R (R Z5523 u29 29) u93 93),Z1288,Z1288⟩,⟨(R Z2215 u47 47),Z6495,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2939 121),(R Z7340 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4496,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1412 32),Z5682,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u42 Z2360 42),(R Z6790 u47 47),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7514,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z887,(R Z4723 u124 124),Z887,Z887⟩,⟨(R Z1764 u106 106),Z5855,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2660,Z6992,Z2660,Z2660⟩,⟨Z3566,(R (R Z7727 u47 47) u110 110),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3833,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1127,(R Z5367 u103 103),Z1127,Z1127⟩,⟨Z2038,Z6294,Z2038,Z2038⟩,⟨Z2806,Z7196,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z389 1),Z4312,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1326,(R (R (R Z5540 u29 29) u93 93) u103 103),Z1326,Z1326⟩,⟨Z2237,Z6536,Z2237,Z2237⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7404,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4542 u103 103) u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1525 u14 14) u29 29),(R Z5705 u124 124),(R (R Z1525 u14 14) u29 29),(R (R Z1525 u14 14) u29 29)⟩,⟨Z2469,Z6892,Z2469,Z2469⟩,⟨(R u128 (R (R Z3316 u96 96) u124 124) 128),(R Z7624 u47 47),(R u128 (R (R Z3316 u96 96) u124 124) 128),(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩⟩,⟨⟨Z915,(R (R Z5108 u29 29) u93 93),Z915,Z915⟩,⟨Z1818,Z5982,Z1818,Z1818⟩,⟨Z2680,(R Z7027 u110 110),Z2680,Z2680⟩,⟨Z3620,(R Z7759 u110 110),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R Z7820 u47 47),(R u1 Z15 1)⟩,⟨(R u4 Z980 4),(R Z5147 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1864 68),Z6062,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2722 53),Z7077,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3878,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1180 87),Z5413,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2083,Z6354,Z2083,Z2083⟩,⟨(R Z2885 u64 64),(R Z7253 u110 110),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4390 u29 29) u93 93),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1364,(R (R (R Z5569 u29 29) u93 93) u124 124),Z1364,Z1364⟩,⟨(R Z2290 u106 106),Z6646,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3040 121),Z7446,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4648,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u32 Z1618 32),Z5797,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6928 u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3413,(R Z7664 u47 47),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),Z5186,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1937,Z6126,Z1937,Z1937⟩,⟨(R u117 Z2745 117),Z7129,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z281,(R (R Z4134 u29 29) u93 93),Z281,Z281⟩,⟨(R u57 Z1239 57),(R (R Z5461 u103 103) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2149 42),Z6454,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u57 Z2922 57),(R Z7290 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4414 u29 29) u93 93),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1390,(R (R (R Z5585 u29 29) u93 93) u124 124),Z1390,Z1390⟩,⟨(R Z2342 u110 110),Z6736,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3179 u64 64),(R Z7470 u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4692,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u42 Z1720 42),Z5833,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2607,Z6965,Z2607,Z2607⟩,⟨Z3495,Z7700,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3791,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1100,(R (R Z5336 u29 29) u93 93),Z1100,Z1100⟩,⟨(R Z1975 u110 110),Z6226,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2762 53),Z7176,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4258 u29 29) u93 93),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1299,(R (R Z5527 u29 29) u93 93),Z1299,Z1299⟩,⟨Z2220,Z6502,Z2220,Z2220⟩,⟨(R u121 Z2944 121),Z7353,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4508,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1423,Z5687,Z1423,Z1423⟩,⟨Z2430,(R Z6825 u110 110),Z2430,Z2430⟩,⟨(R u128 Z3244 128),Z7525,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z892,Z4732,Z892,Z892⟩,⟨Z1773,(R Z5861 u124 124),Z1773,Z1773⟩,⟨Z2665,Z6999,Z2665,Z2665⟩,⟨Z3574,Z7734,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3841,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1158 87),(R Z5371 u103 103),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2053,Z6306,Z2053,Z2053⟩,⟨(R u53 Z2817 53),Z7200,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4326 u103 103),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1330,(R (R Z5553 u29 29) u93 93),Z1330,Z1330⟩,⟨Z2241,(R Z6554 u110 110),Z2241,Z2241⟩,⟨(R (R Z2998 u106 106) u124 124),Z7418,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u78 Z686 78),Z4592,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1546 78),(R (R Z5722 u103 103) u124 124),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6902,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3337,Z7637,Z3337,Z3337⟩⟩,⟨⟨(R Z940 u23 23),(R (R (R Z5112 u29 29) u93 93) u124 124),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u4 Z1828 4),Z6002,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2691,Z7038,Z2691,Z2691⟩,⟨Z3644,(R Z7779 u47 47),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R Z7833 u110 110),(R u65 Z21 65)⟩,⟨(R u4 Z987 4),Z5163,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1879 53),Z6078,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2728 53),Z7086,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3882,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1196 32),(R (R (R Z5420 u29 29) u93 93) u103 103),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u121 Z2121 121),Z6378,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 Z2896 128),(R Z7261 u110 110),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z4396 u29 29) u93 93),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1372,(R (R Z5573 u29 29) u93 93),Z1372,Z1372⟩,⟨(R (R Z2294 u106 106) u124 124),Z6666,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R Z3074 u64 64),(R Z7450 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),Z4656,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5804 u124 124),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6936,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3420,(R Z7675 u47 47),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3761,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z5313 u29 29) u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1945,Z6146,Z1945,Z1945⟩,⟨(R u117 Z2750 117),(R Z7134 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4156,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u57 Z1251 57),Z5486,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u42 Z2159 42),Z6466,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u121 Z2930 121),Z7298,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4418 u29 29) u93 93),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1394,(R Z5658 u103 103),Z1394,Z1394⟩,⟨Z2347,(R Z6761 u47 47),Z2347,Z2347⟩,⟨Z3183,(R Z7479 u110 110),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z843 65),(R Z4699 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1735,Z5839,Z1735,Z1735⟩,⟨Z2611,Z6972,Z2611,Z2611⟩,⟨Z3505,Z7707,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3806,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1114,(R Z5352 u103 103),Z1114,Z1114⟩,⟨(R Z1998 u47 47),Z6250,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2782 117),Z7183,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4280,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1310,(R (R Z5531 u29 29) u93 93),Z1310,Z1310⟩,⟨Z2224,Z6515,Z2224,Z2224⟩,⟨(R u57 Z2948 57),(R Z7366 u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z595,(R Z4524 u103 103),Z595,Z595⟩,⟨(R Z1444 u124 124),Z5694,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6848,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3263,(R Z7557 u110 110),Z3263,Z3263⟩⟩,⟨⟨Z899,Z5080,Z899,Z899⟩,⟨Z1788,Z5923,Z1788,Z1788⟩,⟨Z2669,(R Z7006 u47 47),Z2669,Z2669⟩,⟨Z3601,(R Z7738 u47 47),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3860,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1163 87),Z5388,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2068,Z6316,Z2068,Z2068⟩,⟨(R u117 Z2834 117),Z7227,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4348,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1336,(R (R Z5557 u29 29) u93 93),Z1336,Z1336⟩,⟨(R u42 Z2245 42),(R Z6586 u110 110),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z3002 57),Z7428,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4604,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1560 32),(R Z5730 u103 103),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u128 Z2486 128),Z6908,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3352,Z7641,Z3352,Z3352⟩⟩,⟨⟨Z945,Z5130,Z945,Z945⟩,⟨(R u4 Z1836 4),(R Z6018 u47 47),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2696,Z7047,Z2696,Z2696⟩,⟨Z3674,(R Z7787 u110 110),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3729,(R (R Z7843 u47 47) u110 110),(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),Z5170,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1903 117),(R Z6090 u47 47),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2736 53),Z7109,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3886,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u87 Z1211 87),(R (R Z5425 u29 29) u93 93),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u121 Z2128 121),Z6394,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z2902 128),(R Z7269 u47 47),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z529,(R (R Z4405 u29 29) u93 93),Z529,Z529⟩,⟨Z1376,(R (R Z5577 u29 29) u93 93),Z1376,Z1376⟩,⟨(R Z2318 u47 47),Z6682,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7457 u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z758,Z4672,Z758,Z758⟩,⟨(R u1 Z1663 1),Z5818,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,(R Z6942 u110 110),Z2581,Z2581⟩,⟨Z3430,(R Z7683 u110 110),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3776,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1076,Z5325,Z1076,Z1076⟩,⟨Z1954,Z6170,Z1954,Z1954⟩,⟨(R u53 Z2754 53),(R Z7148 u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4170,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),(R Z5500 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,(R Z6482 u47 47),Z2198,Z2198⟩,⟨(R u121 Z2934 121),Z7332,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4480,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1401 32),Z5675,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u42 Z2353 42),Z6784,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R Z3209 u110 110),(R Z7486 u47 47),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z864,Z4708,Z864,Z864⟩,⟨(R Z1760 u106 106),Z5845,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2634,Z6982,Z2634,Z2634⟩,⟨Z3550,(R Z7719 u110 110),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3828,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1123,Z5361,Z1123,Z1123⟩,⟨Z2030,Z6270,Z2030,Z2030⟩,⟨(R u117 Z2786 117),Z7190,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4296,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1315,(R (R (R Z5536 u29 29) u93 93) u103 103),Z1315,Z1315⟩,⟨Z2233,(R Z6520 u110 110),Z2233,Z2233⟩,⟨(R u57 (R u42 Z2952 42) 57),(R (R Z7392 u47 47) u110 110),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4534 u103 103),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1511 32),Z5698,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z6874 u110 110),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R u128 Z3304 128),Z7588,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨Z908,(R (R Z5103 u29 29) u93 93),Z908,Z908⟩,⟨(R Z1814 u103 103),Z5966,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2674,(R Z7018 u110 110),Z2674,Z2674⟩,⟨Z3616,(R Z7751 u47 47),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3864,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1169 87),Z5399,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2073,Z6326,Z2073,Z2073⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7235 u47 47),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4361,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1340,(R (R Z5561 u29 29) u93 93),Z1340,Z1340⟩,⟨(R u42 Z2254 42),Z6610,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u57 Z3012 57),Z7434,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4616,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u96 96),(R Z5739 u103 103),(R (R (R Z1602 u79 79) u93 93) u96 96),(R (R (R Z1602 u79 79) u93 93) u96 96)⟩,⟨(R u128 Z2490 128),(R Z6913 u110 110),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3359,(R Z7649 u47 47),Z3359,Z3359⟩⟩,⟨⟨(R u87 Z956 87),(R Z5135 u124 124),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u68 Z1851 68),Z6038,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2705,Z7068,Z2705,Z2705⟩,⟨Z3686,(R Z7800 u47 47),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R Z7808 u110 110),(R u1 Z9 1)⟩,⟨(R u4 Z973 4),(R Z5141 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1860 68),Z6052,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2717 u124 124),Z7074,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u1 Z186 1),Z3875,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1177 87),Z5408,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2080 u103 103),(R Z6338 u47 47),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R Z2881 u64 64),(R Z7245 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u42 Z456 42),(R (R (R Z4380 u29 29) u93 93) u103 103),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1350,(R (R Z5566 u29 29) u93 93),Z1350,Z1350⟩,⟨Z2273,Z6634,Z2273,Z2273⟩,⟨(R u121 Z3037 121),(R Z7440 u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4640 u124 124),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u32 Z1612 32),(R Z5748 u103 103),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2502 u110 110),Z6923,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3380,(R Z7657 u47 47),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),Z5177,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1924,Z6114,Z1924,Z1924⟩,⟨(R u117 Z2741 117),Z7123,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4128,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1224,(R (R Z5430 u29 29) u93 93),Z1224,Z1224⟩,⟨(R u42 Z2141 42),(R Z6434 u110 110),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u57 Z2914 57),(R Z7280 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z544 u79 79),(R (R (R Z4411 u29 29) u93 93) u124 124),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1385,(R (R Z5582 u29 29) u93 93),Z1385,Z1385⟩,⟨Z2334,(R Z6696 u110 110),Z2334,Z2334⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7464 u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z799 78),(R Z4684 u124 124),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1700 65),Z5826,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,Z6961,Z2602,Z2602⟩,⟨Z3489,(R Z7693 u110 110),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3786,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1093,(R (R Z5333 u29 29) u93 93),Z1093,Z1093⟩,⟨(R Z1972 u110 110),Z6214,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2759 53),(R Z7164 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4188,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1290,(R (R Z5524 u29 29) u93 93),Z1290,Z1290⟩,⟨Z2216,Z6497,Z2216,Z2216⟩,⟨(R u121 Z2940 121),Z7348,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4500,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1413 32),(R Z5684 u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2362,Z6797,Z2362,Z2362⟩,⟨(R (R Z3235 u47 47) u64 64),Z7516,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z888,(R Z4724 u124 124),Z888,Z888⟩,⟨Z1765,Z5856,Z1765,Z1765⟩,⟨Z2661,Z6995,Z2661,Z2661⟩,⟨Z3568,(R Z7728 u110 110),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3835,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1128,(R Z5368 u103 103),Z1128,Z1128⟩,⟨Z2044,Z6298,Z2044,Z2044⟩,⟨(R u53 Z2807 53),Z7197,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4314 u29 29) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1327,(R (R (R Z5541 u29 29) u93 93) u103 103),Z1327,Z1327⟩,⟨Z2238,Z6538,Z2238,Z2238⟩,⟨(R u121 Z2977 121),Z7411,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4544 u103 103) u124 124),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u78 Z1543 78),(R Z5706 u124 124),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2472,Z6895,Z2472,Z2472⟩,⟨Z3317,Z7633,Z3317,Z3317⟩⟩,⟨⟨Z916,(R (R Z5109 u29 29) u93 93),Z916,Z916⟩,⟨(R u4 Z1822 4),Z5986,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2683,(R Z7028 u47 47),Z2683,Z2683⟩,⟨Z3635,(R Z7760 u47 47),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3712,(R Z7824 u47 47),(R u1 Z17 1)⟩,⟨(R u4 Z982 4),Z5157,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1865,Z6066,Z1865,Z1865⟩,⟨(R u53 Z2724 53),(R Z7078 u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3879,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u87 Z1181 87),(R Z5415 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6358,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u128 Z2890 128),(R Z7254 u47 47),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4392 u29 29) u93 93),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1366,(R (R Z5570 u29 29) u93 93),Z1366,Z1366⟩,⟨(R (R Z2291 u106 106) u124 124),Z6654,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 Z3041 121),Z7447,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4650,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 Z1620 32),Z5798,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6929 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3415,(R Z7670 u47 47),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨Z1023,(R Z5190 u124 124),Z1023,Z1023⟩,⟨Z1938,Z6130,Z1938,Z1938⟩,⟨(R u117 Z2747 117),Z7131,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u15 Z290 15),(R (R Z4135 u29 29) u93 93),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u57 Z1244 57),(R Z5462 u103 103),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u42 Z2151 42),Z6456,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z2927 57),Z7293,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4415 u29 29) u93 93),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1391,(R (R Z5586 u29 29) u93 93),Z1391,Z1391⟩,⟨(R Z2344 u110 110),Z6743,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3180 u64 64),(R Z7471 u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u1 Z823 1),Z4694,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u42 Z1723 42),(R Z5835 u124 124),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2608,Z6966,Z2608,Z2608⟩,⟨Z3498,(R Z7701 u110 110),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3799,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1102,(R (R (R Z5337 u29 29) u93 93) u124 124),Z1102,Z1102⟩,⟨(R Z1976 u110 110),Z6234,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2763 53),Z7178,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4260 u29 29) u93 93),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1300,(R (R Z5528 u29 29) u93 93),Z1300,Z1300⟩,⟨Z2221,Z6510,Z2221,Z2221⟩,⟨(R u121 Z2945 121),(R Z7358 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4512,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1441 u96 96),Z5691,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2433,Z6831,Z2433,Z2433⟩,⟨(R u128 Z3245 128),(R Z7527 u110 110),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z894,(R (R Z5074 u29 29) u93 93),Z894,Z894⟩,⟨Z1777,Z5864,Z1777,Z1777⟩,⟨Z2666,Z7003,Z2666,Z2666⟩,⟨Z3575,Z7735,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3854,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1160 87),(R Z5372 u103 103),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2055,Z6310,Z2055,Z2055⟩,⟨(R u53 Z2818 53),Z7216,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4328 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1331,(R (R Z5554 u29 29) u93 93),Z1331,Z1331⟩,⟨Z2242,Z6570,Z2242,Z2242⟩,⟨Z2999,Z7423,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z689 78),Z4598,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1548 u93 93) u96 96),(R Z5723 u103 103),(R (R Z1548 u93 93) u96 96),(R (R Z1548 u93 93) u96 96)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6904,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3339,Z7638,Z3339,Z3339⟩⟩,⟨⟨Z941,(R (R Z5113 u29 29) u93 93),Z941,Z941⟩,⟨(R u4 Z1831 4),Z6006,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2692,Z7041,Z2692,Z2692⟩,⟨Z3649,Z7782,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3721,(R Z7834 u47 47),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),Z5165,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1885 53),Z6082,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2729 53),Z7089,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z228,Z3883,Z228,Z228⟩,⟨(R u32 Z1197 32),(R (R Z5422 u29 29) u93 93),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2123 121),Z6382,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 Z2899 128),(R Z7262 u47 47),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4398 u29 29) u93 93),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1373,(R (R (R Z5574 u29 29) u93 93) u124 124),Z1373,Z1373⟩,⟨Z2295,(R Z6674 u110 110),Z2295,Z2295⟩,⟨(R Z3075 u64 64),Z7451,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4658,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5812,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2560,Z6937,Z2560,Z2560⟩,⟨Z3422,(R Z7678 u110 110),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3762,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5316 u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1948,Z6150,Z1948,Z1948⟩,⟨(R u117 Z2751 117),(R Z7142 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z334,Z4157,Z334,Z334⟩,⟨(R Z1256 u29 29),Z5490,(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R u42 Z2160 42),Z6470,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u121 Z2931 121),Z7302,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4419 u29 29) u93 93),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1395 32),(R (R Z5660 u103 103) u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u42 Z2349 42),Z6779,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R Z3184 u64 64),(R Z7480 u47 47),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4700 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1739,Z5841,Z1739,Z1739⟩,⟨Z2613,Z6973,Z2613,Z2613⟩,⟨Z3527,(R Z7708 u110 110),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3823,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1116,Z5355,Z1116,Z1116⟩,⟨(R Z2001 u47 47),Z6254,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2783 117),(R Z7184 u110 110),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4282,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1311,(R (R (R Z5533 u29 29) u93 93) u103 103),Z1311,Z1311⟩,⟨Z2225,(R Z6517 u110 110),Z2225,Z2225⟩,⟨(R u57 (R u42 Z2949 42) 57),(R Z7367 u47 47),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨Z599,(R Z4528 u103 103),Z599,Z599⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5695 u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R Z2450 u79 79),Z6858,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u128 Z3292 128),(R (R Z7561 u47 47) u110 110),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨Z901,Z5081,Z901,Z901⟩,⟨Z1789,Z5954,Z1789,Z1789⟩,⟨Z2670,Z7010,Z2670,Z2670⟩,⟨Z3613,Z7739,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3861,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1164 87),Z5389,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2070,Z6318,Z2070,Z2070⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7228,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4354,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1337,(R (R Z5558 u29 29) u93 93),Z1337,Z1337⟩,⟨(R u42 Z2246 42),Z6594,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u57 Z3003 57),Z7429,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z699 78),Z4606,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5732 u103 103),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2487,Z6910,Z2487,Z2487⟩,⟨Z3353,Z7643,Z3353,Z3353⟩⟩,⟨⟨(R u87 Z948 87),Z5131,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u4 Z1837 4),Z6022,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2698,(R Z7050 u47 47),Z2698,Z2698⟩,⟨Z3675,(R Z7788 u47 47),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3732,(R Z7844 u110 110),(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),Z5171,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1905 117),Z6094,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2737 117),(R Z7114 u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z254 u14 14),(R Z3930 u103 103),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u87 Z1212 87),(R (R Z5426 u29 29) u93 93),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R Z2131 u106 106),Z6402,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u128 Z2903 128),Z7272,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z535,(R (R Z4406 u29 29) u93 93),Z535,Z535⟩,⟨Z1377,(R (R (R Z5578 u29 29) u93 93) u124 124),Z1377,Z1377⟩,⟨(R Z2319 u47 47),(R (R Z6689 u47 47) u110 110),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7458 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4674,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u65 Z1689 65),Z5819,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,(R Z6943 u47 47),Z2582,Z2582⟩,⟨Z3460,(R Z7685 u47 47),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3778,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1082,(R (R Z5328 u29 29) u93 93),Z1082,Z1082⟩,⟨Z1957,Z6174,Z1957,Z1957⟩,⟨(R u53 Z2755 53),(R Z7149 u47 47),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4172,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1276 121),Z5501,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2210 u47 47),Z6486,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2936 121),Z7333,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4486,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1405 32),(R Z5677 u124 124),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u42 Z2354 42),Z6785,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3211,Z7503,Z3211,Z3211⟩⟩,⟨⟨Z875,Z4716,Z875,Z875⟩,⟨Z1761,Z5848,Z1761,Z1761⟩,⟨Z2635,Z6985,Z2635,Z2635⟩,⟨Z3559,(R Z7720 u47 47),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3829,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1124,Z5362,Z1124,Z1124⟩,⟨Z2032,Z6274,Z2032,Z2032⟩,⟨(R u117 Z2787 117),Z7192,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4300,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1316,(R (R (R Z5537 u29 29) u93 93) u103 103),Z1316,Z1316⟩,⟨Z2234,(R Z6521 u47 47),Z2234,Z2234⟩,⟨(R u57 Z2953 57),Z7399,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4536 u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1513 32),(R Z5699 u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2454,Z6884,Z2454,Z2454⟩,⟨(R u128 (R (R Z3312 u96 96) u124 124) 128),(R Z7601 u110 110),(R u128 (R (R Z3312 u96 96) u124 124) 128),(R u128 (R (R Z3312 u96 96) u124 124) 128)⟩⟩,⟨⟨Z911,(R (R (R Z5104 u29 29) u93 93) u103 103),Z911,Z911⟩,⟨Z1815,Z5970,Z1815,Z1815⟩,⟨Z2675,(R Z7019 u47 47),Z2675,Z2675⟩,⟨Z3617,Z7754,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3866,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1172 87),(R Z5400 u124 124),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2076,Z6328,Z2076,Z2076⟩,⟨Z2859,Z7236,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z431 65),Z4364,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,(R (R Z5562 u29 29) u93 93),Z1341,Z1341⟩,⟨(R u42 Z2255 42),(R Z6614 u110 110),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u57 Z3013 57),Z7435,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4620,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u32 Z1607 32),(R Z5742 u103 103),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u128 Z2497 128),(R Z6914 u47 47),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3373,Z7652,Z3373,Z3373⟩⟩,⟨⟨Z958,Z5136,Z958,Z958⟩,⟨(R u68 Z1853 68),Z6042,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2713 u124 124),Z7070,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3689,Z7803,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3707,(R Z7809 u47 47),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R Z5144 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1862 68),Z6054,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2718 u124 124),Z7075,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u65 Z202 65),Z3876,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1178 87),Z5410,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z2081 u103 103),Z6342,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R Z2883 u64 64),Z7248,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4386 u29 29) u93 93),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1358,(R (R Z5567 u29 29) u93 93),Z1358,Z1358⟩,⟨Z2275,(R Z6638 u110 110),Z2275,Z2275⟩,⟨(R u121 Z3038 121),(R Z7441 u47 47),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4642,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u32 Z1614 32),(R (R Z5750 u103 103) u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2507,Z6926,Z2507,Z2507⟩,⟨Z3382,Z7658,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),Z5182,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1935,Z6118,Z1935,Z1935⟩,⟨(R u117 Z2742 117),(R Z7124 u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z274 78),Z4130,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R Z1234 u96 96),Z5449,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u42 Z2143 42),Z6442,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u57 Z2917 57),(R Z7284 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z545 u79 79),(R (R (R Z4412 u29 29) u93 93) u124 124),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1388,(R (R Z5583 u29 29) u93 93),Z1388,Z1388⟩,⟨Z2336,(R Z6702 u47 47),Z2336,Z2336⟩,⟨Z3158,(R Z7465 u47 47),Z3158,Z3158⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4688,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1706,Z5827,Z1706,Z1706⟩,⟨Z2605,Z6962,Z2605,Z2605⟩,⟨Z3491,(R Z7694 u47 47),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3787,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1097,(R (R Z5334 u29 29) u93 93),Z1097,Z1097⟩,⟨Z1973,(R Z6218 u110 110),Z1973,Z1973⟩,⟨(R u53 Z2760 53),(R (R Z7167 u47 47) u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4254,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1294,(R (R Z5525 u29 29) u93 93),Z1294,Z1294⟩,⟨Z2217,Z6498,Z2217,Z2217⟩,⟨(R u121 Z2942 121),(R Z7349 u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4502 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1418,Z5685,Z1418,Z1418⟩,⟨(R u42 Z2365 42),Z6820,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R Z3237 u47 47),(R Z7518 u110 110),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z890,(R Z4726 u124 124),Z890,Z890⟩,⟨Z1770,Z5858,Z1770,Z1770⟩,⟨Z2662,(R Z6997 u110 110),Z2662,Z2662⟩,⟨Z3570,(R Z7730 u47 47),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3837,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1156 87),(R Z5369 u103 103),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2047,Z6302,Z2047,Z2047⟩,⟨(R u53 Z2808 53),(R Z7198 u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4316 u29 29) u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1328,(R (R Z5551 u29 29) u93 93),Z1328,Z1328⟩,⟨Z2239,Z6546,Z2239,Z2239⟩,⟨(R u121 Z2979 121),Z7412,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4548 u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1544,Z5707,Z1544,Z1544⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6898 u47 47),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3323,Z7634,Z3323,Z3323⟩⟩,⟨⟨Z917,(R (R Z5110 u29 29) u93 93),Z917,Z917⟩,⟨(R u4 Z1825 4),Z5994,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2684,(R (R Z7031 u47 47) u110 110),Z2684,Z2684⟩,⟨Z3641,(R (R Z7763 u47 47) u110 110),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R (R Z7827 u47 47) u110 110),(R u1 Z18 1)⟩,⟨(R u4 Z984 4),Z5158,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,Z6070,Z1871,Z1871⟩,⟨(R u53 Z2725 53),(R Z7079 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3880,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1182,(R Z5416 u124 124),Z1182,Z1182⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6362,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u128 Z2893 128),Z7259,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4393 u29 29) u93 93),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1368,(R (R Z5571 u29 29) u93 93),Z1368,Z1368⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6658 u110 110),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3072,Z7448,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z717 15),Z4652,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u32 Z1623 32),Z5800,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6934,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3417,Z7673,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3759,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1033 53),(R Z5191 u124 124),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1939,Z6138,Z1939,Z1939⟩,⟨(R u117 Z2748 117),Z7132,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z304 u23 23),Z4142,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u57 Z1245 57),(R Z5478 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u42 Z2154 42),Z6460,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u57 Z2928 57),Z7295,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4416 u29 29) u93 93),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1392,(R Z5656 u103 103),Z1392,Z1392⟩,⟨(R Z2345 u110 110),(R Z6744 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3181 u64 64),(R Z7475 u110 110),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u1 Z825 1),Z4696,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u42 Z1726 42),(R Z5836 u124 124),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2609,(R Z6967 u110 110),Z2609,Z2609⟩,⟨Z3500,(R Z7702 u47 47),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3800,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1104,(R (R Z5338 u29 29) u93 93),Z1104,Z1104⟩,⟨Z1981,Z6238,Z1981,Z1981⟩,⟨(R u117 Z2780 117),Z7179,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4272 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1302,(R (R (R Z5529 u29 29) u93 93) u124 124),Z1302,Z1302⟩,⟨Z2222,Z6513,Z2222,Z2222⟩,⟨Z2946,Z7364,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z590 68),(R Z4518 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5692,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2439,(R Z6835 u110 110),Z2439,Z2439⟩,⟨(R u128 Z3246 128),(R Z7528 u47 47),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z895,Z5076,Z895,Z895⟩,⟨Z1782,(R Z5866 u124 124),Z1782,Z1782⟩,⟨Z2667,Z7004,Z2667,Z2667⟩,⟨Z3581,Z7736,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3858,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1161 87),Z5383,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2056,Z6312,Z2056,Z2056⟩,⟨(R u53 Z2820 53),Z7221,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4338,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1332,(R (R Z5555 u29 29) u93 93),Z1332,Z1332⟩,⟨(R u42 Z2243 42),Z6578,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 Z3000 57),Z7424,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4600,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1553,(R Z5726 u103 103),Z1553,Z1553⟩,⟨(R Z2480 u64 64),Z6906,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3341,(R Z7639 u110 110),Z3341,Z3341⟩⟩,⟨⟨(R Z942 u23 23),(R (R Z5114 u29 29) u93 93),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u4 Z1833 4),Z6010,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2693,Z7044,Z2693,Z2693⟩,⟨Z3651,(R Z7783 u110 110),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R (R Z7837 u47 47) u110 110),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),Z5168,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1888 53),(R Z6086 u110 110),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2731 53),(R Z7091 u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3884,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1202 32),(R (R Z5423 u29 29) u93 93),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2125 121),(R Z6386 u110 110),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 Z2900 128),Z7266,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z517,(R (R Z4402 u29 29) u93 93),Z517,Z517⟩,⟨Z1374,(R (R Z5575 u29 29) u93 93),Z1374,Z1374⟩,⟨Z2304,(R Z6676 u110 110),Z2304,Z2304⟩,⟨(R Z3077 u64 64),Z7455,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4660,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5814 u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2575,Z6940,Z2575,Z2575⟩,⟨Z3424,(R Z7679 u47 47),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3763,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5320,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1949,(R Z6154 u110 110),Z1949,Z1949⟩,⟨(R u117 Z2752 117),Z7145,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4159,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1265 121),Z5494,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u42 Z2161 42),Z6474,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u121 Z2932 121),(R Z7303 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4420 u29 29) u93 93),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1398,(R Z5661 u103 103),Z1398,Z1398⟩,⟨Z2350,Z6781,Z2350,Z2350⟩,⟨(R u128 Z3197 128),Z7481,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4702,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,Z5842,Z1744,Z1744⟩,⟨Z2619,(R Z6978 u110 110),Z2619,Z2619⟩,⟨Z3531,Z7712,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3826,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1117,Z5356,Z1117,Z1117⟩,⟨(R Z2002 u47 47),Z6258,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2784 117),(R Z7185 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4290,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1313,(R (R (R Z5534 u29 29) u93 93) u103 103),Z1313,Z1313⟩,⟨Z2228,(R Z6518 u110 110),Z2228,Z2228⟩,⟨(R u57 Z2950 57),(R Z7385 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4530 u103 103),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5696,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z6860 u47 47),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R u128 Z3293 128),Z7569,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z903,(R (R Z5088 u29 29) u93 93),Z903,Z903⟩,⟨Z1805,Z5958,Z1805,Z1805⟩,⟨Z2671,(R Z7012 u110 110),Z2671,Z2671⟩,⟨Z3614,Z7743,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3862,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1165 87),Z5393,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2071,Z6322,Z2071,Z2071⟩,⟨(R u117 Z2843 117),Z7233,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4356,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,(R (R Z5559 u29 29) u93 93),Z1338,Z1338⟩,⟨Z2248,Z6602,Z2248,Z2248⟩,⟨(R u57 Z3010 57),(R Z7430 u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4608,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u15 Z1572 15),(R Z5734 u103 103),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u128 Z2488 128),Z6911,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3355,Z7646,Z3355,Z3355⟩⟩,⟨⟨Z952,Z5133,Z952,Z952⟩,⟨(R u4 Z1838 4),Z6030,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2699,Z7056,Z2699,Z2699⟩,⟨Z3677,(R (R Z7791 u47 47) u110 110),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),Z5172,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1907 117),Z6102,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2738 117),Z7119,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3958,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u87 Z1215 87),(R (R Z5427 u29 29) u93 93),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u42 Z2137 42),Z6418,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z2904,(R Z7274 u110 110),Z2904,Z2904⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4408 u29 29) u93 93),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1378,(R (R Z5579 u29 29) u93 93),Z1378,Z1378⟩,⟨Z2320,(R (R Z6690 u47 47) u110 110),Z2320,Z2320⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7459,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4676,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u65 Z1692 65),Z5821,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2584,Z6944,Z2584,Z2584⟩,⟨Z3465,Z7688,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3780,Z88,Z88⟩,⟨Z1087,(R (R (R Z5329 u29 29) u93 93) u103 103),Z1087,Z1087⟩,⟨Z1963,Z6202,Z1963,Z1963⟩,⟨(R u53 Z2756 53),(R Z7155 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4178 u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1277 121),(R Z5506 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2212 u47 47),Z6493,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2937 121),Z7334,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4488,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1406 32),Z5680,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2356,Z6787,Z2356,Z2356⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7508 u110 110),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z882,Z4720,Z882,Z882⟩,⟨(R Z1762 u106 106),Z5852,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2639,(R Z6988 u110 110),Z2639,Z2639⟩,⟨Z3563,(R Z7723 u110 110),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3830,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1125,(R Z5365 u103 103),Z1125,Z1125⟩,⟨Z2033,(R Z6278 u110 110),Z2033,Z2033⟩,⟨(R u117 Z2788 117),Z7193,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z384,(R Z4302 u124 124),Z384,Z384⟩,⟨Z1317,(R (R (R Z5538 u29 29) u93 93) u103 103),Z1317,Z1317⟩,⟨Z2235,Z6526,Z2235,Z2235⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7400,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4538 u103 103),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u32 Z1515 32),Z5701,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2465,Z6886,Z2465,Z2465⟩,⟨(R u128 (R (R Z3313 u96 96) u124 124) 128),(R Z7615 u47 47),(R u128 (R (R Z3313 u96 96) u124 124) 128),(R u128 (R (R Z3313 u96 96) u124 124) 128)⟩⟩,⟨⟨Z913,(R (R Z5106 u29 29) u93 93),Z913,Z913⟩,⟨(R Z1816 u103 103),Z5974,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2677,(R Z7023 u110 110),Z2677,Z2677⟩,⟨Z3618,(R Z7755 u110 110),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z175,Z3868,Z175,Z175⟩,⟨(R u87 Z1174 87),Z5403,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R Z2077 u103 103),Z6330,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2865,Z7241,Z2865,Z2865⟩⟩,⟨⟨Z436,(R (R Z4374 u29 29) u93 93),Z436,Z436⟩,⟨Z1343,(R (R (R Z5563 u29 29) u93 93) u124 124),Z1343,Z1343⟩,⟨(R u42 Z2256 42),(R Z6618 u47 47),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u57 Z3014 57),Z7437,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4624,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u32 Z1608 32),(R (R Z5744 u103 103) u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2498,Z6917,Z2498,Z2498⟩,⟨Z3375,Z7654,Z3375,Z3375⟩⟩,⟨⟨(R u87 Z961 87),Z5137,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u68 Z1854 68),Z6044,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2714 u124 124),Z7071,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3690,(R Z7804 u110 110),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3708,(R (R Z7812 u47 47) u110 110),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R (R Z5145 u103 103) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1863 68),Z6058,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2721 53),Z7076,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3877,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1179 87),Z5411,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2082,Z6350,Z2082,Z2082⟩,⟨(R Z2884 u64 64),Z7251,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4388 u29 29) u93 93),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1363,(R (R Z5568 u29 29) u93 93),Z1363,Z1363⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6642 u47 47),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u121 Z3039 121),Z7444,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4644,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u32 Z1617 32),Z5796,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6927,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3412,(R Z7663 u110 110),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3741,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),Z5185,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1936,Z6122,Z1936,Z1936⟩,⟨(R u117 Z2744 117),Z7128,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z277,(R (R Z4133 u29 29) u93 93),Z277,Z277⟩,⟨Z1235,Z5452,Z1235,Z1235⟩,⟨(R u42 Z2147 42),Z6450,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u57 Z2921 57),(R (R Z7287 u47 47) u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z546,(R (R Z4413 u29 29) u93 93),Z546,Z546⟩,⟨Z1389,(R (R (R Z5584 u29 29) u93 93) u124 124),Z1389,Z1389⟩,⟨Z2339,(R Z6728 u47 47),Z2339,Z2339⟩,⟨Z3175,Z7469,Z3175,Z3175⟩⟩,⟨⟨Z811,Z4690,Z811,Z811⟩,⟨Z1712,Z5830,Z1712,Z1712⟩,⟨Z2606,Z6963,Z2606,Z2606⟩,⟨Z3493,Z7699,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3789,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1098,(R (R Z5335 u29 29) u93 93),Z1098,Z1098⟩,⟨(R Z1974 u110 110),(R Z6222 u47 47),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2761 53),Z7173,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4256,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1296,(R (R Z5526 u29 29) u93 93),Z1296,Z1296⟩,⟨Z2219,Z6499,Z2219,Z2219⟩,⟨(R u121 Z2943 121),(R Z7350 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4504 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1422,Z5686,Z1422,Z1422⟩,⟨Z2428,Z6824,Z2428,Z2428⟩,⟨(R u128 Z3243 128),Z7522,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z891,(R Z4728 u124 124),Z891,Z891⟩,⟨Z1771,(R Z5860 u124 124),Z1771,Z1771⟩,⟨Z2663,(R Z6998 u47 47),Z2663,Z2663⟩,⟨Z3572,Z7733,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3839,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1157 87),(R (R Z5370 u103 103) u124 124),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2052,Z6304,Z2052,Z2052⟩,⟨(R u53 Z2809 53),(R Z7199 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4322,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1329,(R (R Z5552 u29 29) u93 93),Z1329,Z1329⟩,⟨Z2240,Z6550,Z2240,Z2240⟩,⟨(R u121 Z2981 121),Z7413,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4552 u103 103),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u78 Z1545 78),(R Z5718 u103 103),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6901,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3331,Z7635,Z3331,Z3331⟩⟩,⟨⟨(R Z938 u23 23),(R (R Z5111 u29 29) u93 93),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u4 Z1827 4),Z5998,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2689,(R Z7034 u47 47),Z2689,Z2689⟩,⟨Z3642,(R Z7773 u47 47),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R Z7830 u47 47),(R u65 Z20 65)⟩,⟨(R u4 Z986 4),Z5161,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1874 53),Z6074,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2726 53),Z7084,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3881,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1193 32),(R (R Z5419 u29 29) u93 93),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 Z2095 57),Z6370,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z2894 128),Z7260,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z493,(R (R Z4394 u29 29) u93 93),Z493,Z493⟩,⟨Z1370,(R (R Z5572 u29 29) u93 93),Z1370,Z1370⟩,⟨(R Z2293 u124 124),(R Z6662 u47 47),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3073 u64 64),(R Z7449 u110 110),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),Z4654,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5802,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6935,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3418,(R Z7674 u110 110),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3760,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5192,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1942,Z6142,Z1942,Z1942⟩,⟨(R u117 Z2749 117),(R Z7133 u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u87 Z310 87),(R Z4148 u103 103),(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R u57 Z1250 57),Z5479,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u42 Z2157 42),Z6462,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u57 Z2929 57),Z7297,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4417 u29 29) u93 93),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1393,(R Z5657 u103 103),Z1393,Z1393⟩,⟨(R Z2346 u110 110),(R Z6745 u47 47),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3182 u64 64),(R Z7476 u47 47),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4698 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u42 Z1729 42),Z5838,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2610,Z6971,Z2610,Z2610⟩,⟨Z3503,Z7703,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3801,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1113,(R (R Z5339 u29 29) u93 93),Z1113,Z1113⟩,⟨Z1984,Z6246,Z1984,Z1984⟩,⟨(R u117 Z2781 117),Z7182,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4278,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1305,(R (R Z5530 u29 29) u93 93),Z1305,Z1305⟩,⟨Z2223,Z6514,Z2223,Z2223⟩,⟨(R u57 Z2947 57),Z7365,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4520 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5693,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R Z2448 u103 103),Z6839,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R u128 Z3247 128),(R Z7542 u110 110),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z897,(R Z5077 u103 103),Z897,Z897⟩,⟨Z1787,(R Z5869 u124 124),Z1787,Z1787⟩,⟨Z2668,(R Z7005 u110 110),Z2668,Z2668⟩,⟨Z3585,(R Z7737 u110 110),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3859,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1162 87),Z5386,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2067,Z6314,Z2067,Z2067⟩,⟨(R u117 Z2833 117),(R Z7223 u110 110),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4346,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1335,(R (R (R Z5556 u29 29) u93 93) u124 124),Z1335,Z1335⟩,⟨(R u42 Z2244 42),Z6582,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u57 Z3001 57),Z7425,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4602,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R (R Z5729 u103 103) u124 124),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2485,Z6907,Z2485,Z2485⟩,⟨Z3351,(R Z7640 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u87 Z944 87),(R Z5127 u103 103),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u4 Z1834 4),(R Z6014 u110 110),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2695,Z7045,Z2695,Z2695⟩,⟨Z3671,(R Z7784 u47 47),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3727,(R Z7840 u47 47),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R Z5169 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1891 53),(R Z6088 u110 110),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2735 53),Z7107,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3885,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1205 u23 23),(R (R Z5424 u29 29) u93 93),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u121 Z2126 121),(R Z6390 u47 47),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2901,(R Z7268 u110 110),Z2901,Z2901⟩⟩,⟨⟨Z522,(R (R Z4404 u29 29) u93 93),Z522,Z522⟩,⟨Z1375,(R (R Z5576 u29 29) u93 93),Z1375,Z1375⟩,⟨(R Z2316 u47 47),(R Z6678 u47 47),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R Z3078 u64 64),Z7456,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4668,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5815 u124 124),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2576,Z6941,Z2576,Z2576⟩,⟨Z3427,(R (R Z7682 u47 47) u110 110),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3775,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5323,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1950,Z6162,Z1950,Z1950⟩,⟨Z2753,Z7147,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z339 4),Z4166,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1270 121),Z5499,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,(R Z6478 u110 110),Z2189,Z2189⟩,⟨(R u121 Z2933 121),(R Z7304 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4472 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1400 32),Z5673,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2351,Z6783,Z2351,Z2351⟩,⟨(R u128 Z3199 128),(R (R Z7483 u47 47) u110 110),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z859,Z4704,Z859,Z859⟩,⟨Z1750,Z5843,Z1750,Z1750⟩,⟨Z2623,(R Z6979 u47 47),Z2623,Z2623⟩,⟨Z3547,(R Z7714 u110 110),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3827,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1119,Z5357,Z1119,Z1119⟩,⟨(R Z2003 u47 47),Z6262,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2785 117),Z7188,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4294,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1314,(R (R (R Z5535 u29 29) u93 93) u103 103),Z1314,Z1314⟩,⟨Z2230,(R Z6519 u110 110),Z2230,Z2230⟩,⟨(R u57 Z2951 57),(R Z7389 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4532 u103 103),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1500,Z5697,Z1500,Z1500⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6866 u47 47),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R u128 Z3298 128),(R Z7584 u110 110),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨Z905,Z5093,Z905,Z905⟩,⟨(R Z1813 u103 103),Z5962,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2672,(R Z7013 u47 47),Z2672,Z2672⟩,⟨Z3615,(R Z7744 u110 110),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3863,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1167 87),Z5398,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2072,Z6324,Z2072,Z2072⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7234 u110 110),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4358 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1339,(R (R Z5560 u29 29) u93 93),Z1339,Z1339⟩,⟨(R u42 Z2253 42),Z6606,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u57 Z3011 57),(R Z7431 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4612 u124 124),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u87 Z1597 87),(R Z5736 u103 103),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2489,Z6912,Z2489,Z2489⟩,⟨Z3357,Z7647,Z3357,Z3357⟩⟩,⟨⟨(R u87 Z954 87),Z5134,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u68 Z1848 68),Z6034,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2704,Z7057,Z2704,Z2704⟩,⟨Z3684,(R Z7792 u110 110),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),Z5174,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1914 117),Z6106,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2739 117),Z7120,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3966,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u87 Z1218 87),(R (R (R Z5428 u29 29) u93 93) u124 124),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u42 Z2138 42),Z6422,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u128 Z2905 128),(R Z7275 u47 47),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R Z541 u79 79),(R (R (R Z4409 u29 29) u93 93) u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1379,(R (R Z5580 u29 29) u93 93),Z1379,Z1379⟩,⟨(R Z2321 u47 47),(R (R Z6692 u47 47) u110 110),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7462,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4680,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u65 Z1694 65),Z5823,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,(R Z6956 u47 47),Z2585,Z2585⟩,⟨Z3467,Z7691,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3782,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1088,(R (R Z5331 u29 29) u93 93),Z1088,Z1088⟩,⟨Z1966,Z6206,Z1966,Z1966⟩,⟨(R u53 Z2757 53),(R Z7159 u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4180 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1282 u93 93),(R (R (R Z5521 u29 29) u93 93) u103 103),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2213,Z6494,Z2213,Z2213⟩,⟨(R u121 Z2938 121),Z7338,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4492,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1407 32),Z5681,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u42 Z2359 42),(R Z6789 u110 110),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R Z3233 u64 64),Z7513,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z885,(R Z4721 u124 124),Z885,Z885⟩,⟨(R Z1763 u106 106),(R Z5854 u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2648,(R Z6989 u47 47),Z2648,Z2648⟩,⟨Z3564,(R Z7724 u47 47),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3831,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1126,(R Z5366 u103 103),Z1126,Z1126⟩,⟨Z2034,Z6286,Z2034,Z2034⟩,⟨(R u117 Z2789 117),Z7195,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z387,Z4308,Z387,Z387⟩,⟨Z1325,(R (R (R (R Z5539 u29 29) u93 93) u103 103) u124 124),Z1325,Z1325⟩,⟨Z2236,Z6534,Z2236,Z2236⟩,⟨(R u57 Z2955 57),Z7401,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4540 u103 103),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1518,(R Z5702 u124 124),Z1518,Z1518⟩,⟨Z2467,Z6887,Z2467,Z2467⟩,⟨(R u128 (R (R Z3315 u96 96) u124 124) 128),(R Z7620 u47 47),(R u128 (R (R Z3315 u96 96) u124 124) 128),(R u128 (R (R Z3315 u96 96) u124 124) 128)⟩⟩,⟨⟨Z914,(R (R Z5107 u29 29) u93 93),Z914,Z914⟩,⟨(R Z1817 u103 103),Z5978,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2678,(R Z7024 u47 47),Z2678,Z2678⟩,⟨Z3619,(R Z7756 u47 47),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3873,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1175 87),Z5404,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z2078 u103 103),(R Z6334 u110 110),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2878,Z7242,Z2878,Z2878⟩⟩,⟨⟨Z440,(R (R Z4376 u29 29) u93 93),Z440,Z440⟩,⟨Z1346,(R (R Z5564 u29 29) u93 93),Z1346,Z1346⟩,⟨(R u42 Z2258 42),Z6622,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u57 Z3015 57),Z7438,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4632,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u32 Z1609 32),(R Z5745 u103 103),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u128 Z2499 128),Z6920,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3376,Z7655,Z3376,Z3376⟩⟩,⟨⟨Z967,(R Z5139 u103 103),Z967,Z967⟩,⟨(R u68 Z1857 68),Z6046,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2715,Z7072,Z2715,Z2715⟩,⟨Z3691,(R Z7805 u47 47),Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32931 ok32931)
