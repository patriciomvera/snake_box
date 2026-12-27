import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s38394 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195149) (lf 120960775290900) (lf 90117)) (node (lf 88255274378863047984037892) (lf 1117004866700378188) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139650796044446) (lf 8412679166894570913844) (lf 139650796044446) (lf 139650796044446)) (node (lf 1859747) (lf 124806381305882) (lf 1859747) (lf 1859747))) (node (node (lf 1646745) (lf 3178809) (lf 7674593220167616217120) (lf 1646745)) (node (lf 12550758539) (lf 13690830876) (lf 12550758539) (lf 12550758539)) (node (lf 14564270279) (lf 963872581281824826) (lf 14564270279) (lf 14564270279)) (node (lf 614443) (lf 124809335144496) (lf 614443) (lf 614443))) (node (node (lf 10805715085) (lf 3178857) (lf 7305757426680649449520) (lf 10805715085)) (node (lf 1450033) (lf 112160789856286) (lf 1450033) (lf 1450033)) (node (lf 1071971074416656582) (lf 112156629172300) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 974965) (lf 846753699786293260) (lf 974965) (lf 974965))) (node (node (lf 15944730714125) (lf 11543830572) (lf 15944730714125) (lf 15944730714125)) (node (lf 136901614280873) (lf 98967723868206) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526963769431) (lf 124803965157388) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466164280) (lf 7674566188674247294990) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1138823) (lf 3293461) (lf 6936804516513626652694) (lf 1138823)) (node (lf 56628003266595) (lf 1117012563281772634) (lf 56628003266595) (lf 56628003266595)) (node (lf 55531042021443) (lf 688182) (lf 55531042021443) (lf 55531042021443)) (node (lf 8707908163813707907236) (lf 1022407286104293408) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 80999653353768227677749252) (lf 3195205) (lf 7674701306558673305632) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 981897974504865820) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698520779) (lf 117661569302606) (lf 14698520779) (lf 14698520779)) (node (lf 9224444023323630321834) (lf 1044959920468590648) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 83418980840614172431630340) (lf 3539315) (lf 990896383974686776) (lf 83418980840614172431630340)) (node (lf 12550840499) (lf 8486430102297896402974) (lf 12550840499) (lf 12550840499)) (node (lf 14027448521) (lf 9150548944137946316878) (lf 14027448521) (lf 14027448521)) (node (lf 2023651) (lf 6125039685380314759180) (lf 2023651) (lf 2023651))) (node (node (lf 4228128799) (lf 102263507337270) (lf 4228128799) (lf 4228128799)) (node (lf 105016045559987) (lf 11677728814) (lf 105016045559987) (lf 105016045559987)) (node (lf 12765696388194831515674) (lf 124809334849548) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16711884985) (lf 990910674807488526) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1613957) (lf 3522851) (lf 891800691847462938) (lf 1613957)) (node (lf 3825541159) (lf 1144001175226662940) (lf 3825541159) (lf 3825541159)) (node (lf 1630279) (lf 1144027563506122806) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 1022413883442593828) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81604190059559036492267526) (lf 3260753) (lf 6789194542823244169252) (lf 81604190059559036492267526)) (node (lf 26941189316623) (lf 1144031961552699420) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 119861129461846) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484269) (lf 1044959920737026108) (lf 16980484269) (lf 16980484269))) (node (node (lf 963857191877664902) (lf 3506557) (lf 990906279982137406) (lf 963857191877664902)) (node (lf 103916265447603) (lf 9298194927933650157598) (lf 103916265447603) (lf 103916265447603)) (node (lf 46734814781461) (lf 1035947767908483156) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566549) (lf 7674638245168773726220) (lf 8389566549) (lf 8389566549))) (node (node (lf 104464343359638) (lf 12482723847) (lf 104464343359638) (lf 104464343359638)) (node (lf 33538661785629) (lf 981880382721572910) (lf 33538661785629) (lf 33538661785629)) (node (lf 8523620443) (lf 15233925140) (lf 8523620443) (lf 8523620443)) (node (lf 14020088513050675347516) (lf 828750296124751892) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 335897) (lf 3522863) (lf 972880879511109658) (lf 335897)) (node (lf 15637815465) (lf 1026919677798285340) (lf 15637815465) (lf 15637815465)) (node (lf 8486430125394151096454) (lf 1035953265466703926) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257833) (lf 1022424878693253158) (lf 15638257833) (lf 15638257833))) (node (node (lf 1187857) (lf 3391835) (lf 7231952430489609371686) (lf 1187857)) (node (lf 105015240155303) (lf 94568603549726) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132620) (lf 16912449632) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718383) (lf 1022435876628267088) (lf 17114718383) (lf 17114718383))) (node (node (lf 12416458905) (lf 113258757996572) (lf 12416458905) (lf 12416458905)) (node (lf 65424767508519) (lf 126455380754476) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748167) (lf 8486529212276024311894) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800679) (lf 846754799297921038) (lf 8523800679) (lf 8523800679))) (node (node (lf 2617548835) (lf 14630821978) (lf 2617548835) (lf 2617548835)) (node (lf 1564735) (lf 12080283700) (lf 1564735) (lf 1564735)) (node (lf 8523538463) (lf 127558583386132) (lf 8523538463) (lf 8523538463)) (node (lf 3195139) (lf 120958090608660) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 155655) (lf 3326221) (lf 120956345597974) (lf 155655)) (node (lf 99517413499043) (lf 6443139077) (lf 99517413499043) (lf 99517413499043)) (node (lf 5033730115) (lf 9371927873127721943092) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304280644) (lf 138001326243866) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1006739467) (lf 3359035) (lf 6936768493214165762080) (lf 1006739467)) (node (lf 26941055082509) (lf 14630469660) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012101) (lf 1144016568389992506) (lf 15638012101) (lf 15638012101)) (node (lf 2056429) (lf 1022420481854636088) (lf 2056429) (lf 2056429))) (node (node (lf 14027071633) (lf 3309929) (lf 8560136023695180660784) (lf 14027071633)) (node (lf 11215841098488869093392) (lf 119857371365406) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1071971074416623758) (lf 1144026463994544204) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 974947) (lf 972854491231715340) (lf 974947) (lf 974947))) (node (node (lf 33537319477269) (lf 98964972421172) (lf 33537319477269) (lf 33537319477269)) (node (lf 136351858458776) (lf 981880382318624814) (lf 136351858458776) (lf 136351858458776)) (node (lf 103972048137830297584074776) (lf 1022407284762116108) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712130745) (lf 990883187016384526) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1335435) (lf 3227927) (lf 990895282181341206) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 139647037456480) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55531042086981) (lf 15301640246) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 846764697520144416) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000834017453136398098436) (lf 3342661) (lf 7969876233336327274528) (lf 81000834017453136398098436)) (node (lf 103915460010125) (lf 1117005965339246620) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893197963) (lf 126457662455886) (lf 13893197963) (lf 13893197963)) (node (lf 7315693613) (lf 882808887701962812) (lf 7315693613) (lf 7315693613))) (node (node (lf 84022336846697872777953286) (lf 3424633) (lf 7231979464182001549372) (lf 84022336846697872777953286)) (node (lf 12550824083) (lf 86867861733406) (lf 12550824083) (lf 12550824083)) (node (lf 941365585509941392) (lf 9371927887421373104206) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056403) (lf 7010483400919983849484) (lf 2056403) (lf 2056403))) (node (node (lf 34636696870927) (lf 113258623778870) (lf 34636696870927) (lf 34636696870927)) (node (lf 9224227824150620029098) (lf 139649654702126) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 137453719216330) (lf 124804099424270) (lf 137453719216330) (lf 137453719216330)) (node (lf 1040507) (lf 855766396733407252) (lf 1040507) (lf 1040507)))) (node (node (node (lf 581639) (lf 3260709) (lf 1044923081459761178) (lf 581639)) (node (lf 7046766629) (lf 918828887084204060) (lf 7046766629) (lf 7046766629)) (node (lf 98531217785703672605851654) (lf 139646433132598) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 1022424878559035428) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81605370723245044522893318) (lf 3424597) (lf 8560081973902582349860) (lf 81605370723245044522893318)) (node (lf 25841409253391) (lf 126450683084828) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510062301381) (lf 136353804124246) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927759) (lf 1022435875420307518) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214797335) (lf 3408255) (lf 990910678431367236) (lf 2214797335)) (node (lf 134702591025317) (lf 98967589650476) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308434414017740820) (lf 136347495694420) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852433461) (lf 7010609501709550452748) (lf 7852433461) (lf 7852433461))) (node (node (lf 53328528793629) (lf 102263507550266) (lf 53328528793629) (lf 53328528793629)) (node (lf 11658617006051033448476) (lf 1135002771931267118) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 6510272543) (lf 124806381305876) (lf 6510272543) (lf 6510272543)) (node (lf 16980353213) (lf 972865486348091412) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1187975) (lf 3260721) (lf 120959030247450) (lf 1187975)) (node (lf 3154485291) (lf 442396) (lf 3154485291) (lf 3154485291)) (node (lf 4899528773) (lf 12482936890) (lf 4899528773) (lf 4899528773)) (node (lf 15638241481) (lf 124809335062566) (lf 15638241481) (lf 15638241481))) (node (node (lf 5435957263) (lf 3539291) (lf 990895283255083046) (lf 5435957263)) (node (lf 131403519221903) (lf 8412499010814847860766) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465223) (lf 138553766936676) (lf 5436465223) (lf 5436465223)) (node (lf 1958097) (lf 120960775381080) (lf 1958097) (lf 1958097))) (node (node (lf 50029859676187) (lf 126450682527751) (lf 50029859676187) (lf 50029859676187)) (node (lf 93696104730988573316399126) (lf 8043699245025388494892) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415255) (lf 1144034160576036954) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798647) (lf 6789077437138304417806) (lf 7986798647) (lf 7986798647))) (node (node (lf 11208532131) (lf 1106016) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705583) (lf 125356405981236) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510288929) (lf 846759199962005526) (lf 6510288929) (lf 6510288929)) (node (lf 3326211) (lf 972878680487821332) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 286731) (lf 3260687) (lf 7305631311597431685142) (lf 286731)) (node (lf 125906229502117) (lf 136348368306260) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624713411) (lf 9150620987438333214772) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132933) (lf 124807857881114) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 11476770955) (lf 3506491) (lf 6936804522011184791584) (lf 11476770955)) (node (lf 90673421238059478307651596) (lf 16643981340) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8560262142083443769540) (lf 117661435084876) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2056431) (lf 1022424879901212728) (lf 2056431) (lf 2056431))) (node (node (lf 1812111379) (lf 3539307) (lf 7969930285327948841008) (lf 1812111379)) (node (lf 11879686313) (lf 136350046027806) (lf 11879686313) (lf 11879686313)) (node (lf 12396644407632502292552) (lf 1117004865827766348) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 679987) (lf 720652908340920332) (lf 679987) (lf 679987))) (node (node (lf 18144022454295) (lf 98964972666932) (lf 18144022454295) (lf 18144022454295)) (node (lf 1531963) (lf 7600896323561772761134) (lf 1531963) (lf 1531963)) (node (lf 136354006221000) (lf 846753702403866636) (lf 136354006221000) (lf 136354006221000)) (node (lf 16712114409) (lf 7010591488410552565774) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1597603) (lf 3162395) (lf 7969885235038023893014) (lf 1597603)) (node (lf 783718705347707014) (lf 837756396002066460) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 97926681115943860034904068) (lf 17046683702) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407277777095) (lf 1022424878290599968) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 918813498284261508) (lf 3260743) (lf 990906277968871456) (lf 918813498284261508)) (node (lf 6936768500368374268044) (lf 6443139100) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 14362001492) (lf 1679437) (lf 1679437)) (node (lf 1941733) (lf 936852083230507068) (lf 1941733) (lf 1941733))) (node (node (lf 84023517546408279781031942) (lf 3539321) (lf 990896384243122236) (lf 84023517546408279781031942)) (node (lf 33538930286629) (lf 963857188119035934) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107619411) (lf 9150621001731984375886) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 990879888347234316) (lf 1728691) (lf 1728691))) (node (node (lf 4228112407) (lf 125353251864630) (lf 4228112407) (lf 4228112407)) (node (lf 1126004372998078634) (lf 927837187193028654) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 138553297944780) (lf 846754801915494414) (lf 138553297944780) (lf 138553297944780)) (node (lf 2089211) (lf 101158828064788) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1630343) (lf 3227943) (lf 120957419438106) (lf 1630343)) (node (lf 11342766245) (lf 810743593928343580) (lf 11342766245) (lf 11342766245)) (node (lf 127007083520195) (lf 119853210615862) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500738601) (lf 1022435873675477028) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 96217938911371) (lf 3424599) (lf 7010609514903689986084) (lf 96217938911371)) (node (lf 91276186993368266130636814) (lf 1035953265466703900) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306155323533) (lf 125358956118106) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958119) (lf 1022431477776384068) (lf 1958119) (lf 1958119))) (node (node (lf 3825410069) (lf 3539327) (lf 8560262142076933308496) (lf 3825410069)) (node (lf 1098979476296319140) (lf 102266124582956) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48934106587159) (lf 1144052852273938516) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980549861) (lf 7674701295563557027852) (lf 16980549861) (lf 16980549861))) (node (node (lf 10625756950164884619280) (lf 1135009369605242938) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 139100906021037) (lf 98961684086836) (lf 139100906021037) (lf 139100906021037)) (node (lf 6107619407) (lf 124807186710548) (lf 6107619407) (lf 6107619407)) (node (lf 17114783935) (lf 846766893925957652) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1187973) (lf 3424565) (lf 120960238354458) (lf 1187973)) (node (lf 11745468587) (lf 136347495350300) (lf 11745468587) (lf 11745468587)) (node (lf 5436416069) (lf 125356808634426) (lf 5436416069) (lf 5436416069)) (node (lf 9150634525732254580904) (lf 1022420481317765168) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3288604689) (lf 3514795) (lf 7969930279830390702118) (lf 3288604689)) (node (lf 105015105872015) (lf 8412526032412612132894) (lf 105015105872015) (lf 105015105872015)) (node (lf 5302181903) (lf 139653412798566) (lf 5302181903) (lf 5302181903)) (node (lf 1941713) (lf 127558584336488) (lf 1941713) (lf 1941713))) (node (node (lf 50031738707979) (lf 10603446279) (lf 50031738707979) (lf 50031738707979)) (node (lf 66524279136309) (lf 8043744281021662281772) (lf 66524279136309) (lf 66524279136309)) (node (lf 972895731106496662) (lf 1135032458745249888) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16712130775) (lf 828740400520052750) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013854883) (lf 15436128358) (lf 12013854883) (lf 12013854883)) (node (lf 69823216672799) (lf 139650057355316) (lf 69823216672799) (lf 69823216672799)) (node (lf 1859683) (lf 1022431474689376278) (lf 1859683) (lf 1859683)) (node (lf 3383707) (lf 972880879511109652) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548899) (lf 3178773) (lf 7305658333195195957270) (lf 548899)) (node (lf 8412526040113556504708) (lf 1026938371845161046) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161633475) (lf 1035930175722176566) (lf 14161633475) (lf 14161633475)) (node (lf 128108474179749) (lf 138003205521434) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 909820592747806859) (lf 3277117) (lf 7010609512704666730528) (lf 909820592747806859)) (node (lf 103915460059301) (lf 1026932871938015260) (lf 103915460059301) (lf 103915460059301)) (node (lf 5167996939) (lf 136353133035596) (lf 5167996939) (lf 5167996939)) (node (lf 1859755) (lf 1022435875017654328) (lf 1859755) (lf 1859755))) (node (node (lf 115460667523219) (lf 3391859) (lf 7674692312553558081592) (lf 115460667523219)) (node (lf 3691421747) (lf 9371864810638310735902) (lf 3691421747) (lf 3691421747)) (node (lf 12396644407632502259728) (lf 113256140800078) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007267) (lf 936825693675929612) (lf 2007267) (lf 2007267))) (node (node (lf 18144022421519) (lf 1035926879268028468) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124558541550665754) (lf 113261375242286) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117012018962432152) (lf 1022424876948422668) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905641238713) (lf 7674701296663068655630) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 303109) (lf 3178785) (lf 990910675344359446) (lf 303109)) (node (lf 1035923583015338118) (lf 86867861291036) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412634141899923931268) (lf 1117004865827602486) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608413863) (lf 124809335013408) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1171471) (lf 3490125) (lf 1044956070567280672) (lf 1171471)) (node (lf 8707709974640019669132) (lf 117654187327516) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124497688531386380) (lf 15435874388) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16980484325) (lf 120958896332860) (lf 16980484325) (lf 16980484325))) (node (node (lf 118208171532435) (lf 3391869) (lf 990910677894496316) (lf 118208171532435)) (node (lf 33538661720085) (lf 8486484145493424947230) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569923) (lf 117654187327572) (lf 14698569923) (lf 14698569923)) (node (lf 8121131109) (lf 6936714439023520940044) (lf 8121131109) (lf 8121131109))) (node (node (lf 105014166282383) (lf 138547391594550) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860085) (lf 1116988373153251374) (lf 68723570860085) (lf 68723570860085)) (node (lf 138553297944780) (lf 124809334865934) (lf 138553297944780) (lf 138553297944780)) (node (lf 1711436586065756268) (lf 118753161592852) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 204805) (lf 3375405) (lf 855785088431357978) (lf 204805)) (node (lf 11879653541) (lf 12080021532) (lf 11879653541) (lf 11879653541)) (node (lf 127007486173379) (lf 1144034160575987766) (lf 127007486173379) (lf 127007486173379)) (node (lf 13282196222757233557544) (lf 1022418281623388198) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 7600770206283894702214) (lf 3277145) (lf 6936768496512700645414) (lf 7600770206283894702214)) (node (lf 91277957943849737030778894) (lf 1144040757645852700) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306960629901) (lf 139652607492186) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718439) (lf 1022431477910601798) (lf 17114718439) (lf 17114718439))) (node (node (lf 5973155865) (lf 98965106622492) (lf 5973155865) (lf 5973155865)) (node (lf 31339772796967) (lf 117659287601196) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106488855) (lf 9371927891819419615318) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523817079) (lf 990900779068473356) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805821592) (lf 13825531982) (lf 10805821592) (lf 10805821592)) (node (lf 138551150198964) (lf 102266661453876) (lf 138551150198964) (lf 138551150198964)) (node (lf 6107553823) (lf 124808529051668) (lf 6107553823) (lf 6107553823)) (node (lf 2089209) (lf 828753594659684372) (lf 2089209) (lf 2089209)))) (node (node (node (lf 1253521) (lf 3359031) (lf 6789140497428692369440) (lf 1253521)) (node (lf 11745452195) (lf 927843783054671900) (lf 11745452195) (lf 11745452195)) (node (lf 7047094345) (lf 139650460008506) (lf 7047094345) (lf 7047094345)) (node (lf 909411) (lf 1022424879364341808) (lf 909411) (lf 909411))) (node (node (lf 9731956877) (lf 3506533) (lf 6936804530807277813808) (lf 9731956877)) (node (lf 8781505959783715651750) (lf 1035914782559354910) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858267791) (lf 8043708269816829296716) (lf 114912858267791) (lf 114912858267791)) (node (lf 1908913) (lf 76967558938636) (lf 1908913) (lf 1908913))) (node (node (lf 85232590957989897477251082) (lf 1144001175831429150) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11511025036863824265240) (lf 9371927868729675431980) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1108003719927611542) (lf 124805710831654) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2039929) (lf 6493974567954688507918) (lf 2039929) (lf 2039929))) (node (node (lf 55528894275619) (lf 17046683653) (lf 55528894275619) (lf 55528894275619)) (node (lf 140200551866527) (lf 1026919677798547508) (lf 140200551866527) (lf 140200551866527)) (node (lf 811043) (lf 124805307432986) (lf 811043) (lf 811043)) (node (lf 3260681) (lf 120959030247444) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 720658405899059222) (lf 155653)) (node (lf 88255274414891845003001860) (lf 1144026464598868044) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1144019321196232862) (lf 9150548929844295155764) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1876069) (lf 124806918242330) (lf 1876069) (lf 1876069))) (node (node (lf 1646761) (lf 3227961) (lf 990883188224344096) (lf 1646761)) (node (lf 6862972516324592599178) (lf 13825064988) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638012103) (lf 981886979791339578) (lf 15638012103) (lf 15638012103)) (node (lf 109412288176133264657432618) (lf 138003474677808) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879456909) (lf 3211625) (lf 7674692308155511570480) (lf 11879456909)) (node (lf 26941189365801) (lf 113260301500446) (lf 26941189365801) (lf 26941189365801)) (node (lf 936862535504150670) (lf 1026932871938080844) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 958563) (lf 855760899175251980) (lf 958563) (lf 958563))) (node (node (lf 33537051025429) (lf 1026915281966759980) (lf 33537051025429) (lf 33537051025429)) (node (lf 136901614280857) (lf 9150395804158429397038) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526963769429) (lf 1022399588180606988) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496543863466033208) (lf 7969714093854136991758) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1204359) (lf 3326229) (lf 7010591492808599076886) (lf 1204359)) (node (lf 56628540203047) (lf 1144034161180262490) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734412161093) (lf 14362001462) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003056068993060733092) (lf 1022408385615937568) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 81000833945388945089052676) (lf 3227973) (lf 7969849211738563002400) (lf 81000833945388945089052676)) (node (lf 103915728511117) (lf 113256140750876) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980235) (lf 119860592590926) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 855787289937690684) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840616371656237060) (lf 3252619) (lf 990899682509619256) (lf 83418980840616371656237060)) (node (lf 12148170915) (lf 9298086841542593069086) (lf 12148170915) (lf 12148170915)) (node (lf 14027448465) (lf 9371909873022863589454) (lf 14027448465) (lf 14027448465)) (node (lf 2023635) (lf 6493974566855176880140) (lf 2023635) (lf 2023635))) (node (node (lf 17044242358287) (lf 1089590) (lf 17044242358287) (lf 17044242358287)) (node (lf 105016045559979) (lf 125356003328046) (lf 105016045559979) (lf 105016045559979)) (node (lf 121510733439179) (lf 138003474382860) (lf 121510733439179) (lf 121510733439179)) (node (lf 136904835801273) (lf 1044956069359321102) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 122887) (lf 3178789) (lf 936836688792256538) (lf 122887)) (node (lf 7046766631) (lf 810742494416699420) (lf 7046766631) (lf 7046766631)) (node (lf 47834058006599) (lf 6443139126) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870067985174806694) (lf 1022418281489170468) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81605370651179753903570950) (lf 3342673) (lf 6936768495413189017636) (lf 81605370651179753903570950)) (node (lf 61026184060967) (lf 119853210615836) (lf 61026184060967) (lf 61026184060967)) (node (lf 121509793849541) (lf 14362083414) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906480301) (lf 1022424880303865918) (lf 15906480301) (lf 15906480301))) (node (node (lf 963857191810515078) (lf 3539325) (lf 990910678028714046) (lf 963857191810515078)) (node (lf 101716973740197) (lf 9372062969021915398174) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972254741) (lf 1117012562409111636) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566517) (lf 990888684440387596) (lf 8389566517) (lf 8389566517))) (node (node (lf 104464343359630) (lf 12483354682) (lf 104464343359630) (lf 104464343359630)) (node (lf 68723570810925) (lf 8486484154289517969454) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510305311) (lf 124805307432980) (lf 6510305311) (lf 6510305311)) (node (lf 1711436585663037500) (lf 846764694902669332) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 598041) (lf 3178801) (lf 120958896013338) (lf 598041)) (node (lf 15637881001) (lf 1035926877187244060) (lf 15637881001) (lf 15637881001)) (node (lf 8486466154191170060422) (lf 1144039658134208566) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915977) (lf 1022425978204897318) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1140973581) (lf 3440987) (lf 990893084231794726) (lf 1140973581)) (node (lf 97318524477583) (lf 6641611579735509680158) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854107422429315212) (lf 17046683744) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040714415) (lf 124809335406672) (lf 16040714415) (lf 16040714415))) (node (node (lf 14563942553) (lf 5637373959) (lf 14563942553) (lf 14563942553)) (node (lf 34638307581975) (lf 136350985551916) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748119) (lf 9150611998930776129622) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800663) (lf 120955808677902) (lf 8523800663) (lf 8523800663))) (node (node (lf 2886000675) (lf 786437) (lf 2886000675) (lf 2886000675)) (node (lf 34638576148527) (lf 117659824472116) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523472927) (lf 124804636295190) (lf 8523472927) (lf 8523472927)) (node (lf 3227907) (lf 846777889042399252) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 286727) (lf 3162383) (lf 6789122477532624715798) (lf 286727)) (node (lf 125905692565667) (lf 8926265428) (lf 125905692565667) (lf 125905692565667)) (node (lf 5570601027) (lf 1135006070466150452) (lf 5570601027) (lf 5570601027)) (node (lf 107598678076773038304280612) (lf 124807320944666) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1812045835) (lf 3391803) (lf 7674638256163890004000) (lf 1812045835)) (node (lf 33538393350157) (lf 786460) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564335817) (lf 9372062984415078187066) (lf 14564335817) (lf 14564335817)) (node (lf 1941707) (lf 855785090914435128) (lf 1941707) (lf 1941707))) (node (node (lf 14027202705) (lf 3342697) (lf 990896383437815856) (lf 14027202705)) (node (lf 1369121227842846736) (lf 10603986974) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1071970524325265550) (lf 963882476886474828) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 974899) (lf 120955674460172) (lf 974899) (lf 974899))) (node (node (lf 33537319477261) (lf 12080685108) (lf 33537319477261) (lf 33537319477261)) (node (lf 1116994424494424216) (lf 95663954509870) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 103972048137830297449857048) (lf 1022408384273760268) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 136905775456473) (lf 6936768483318561112078) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1597579) (lf 3277079) (lf 990896381692985366) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 1135043454465704056) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 97926090784102505085681668) (lf 15435874358) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798918) (lf 1022420480244023328) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112711552835723) (lf 3162439) (lf 990899680899006496) (lf 112711552835723)) (node (lf 130304812884133) (lf 1135020364117164060) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698504387) (lf 136353267253326) (lf 14698504387) (lf 14698504387)) (node (lf 8389501005) (lf 1022424880169648188) (lf 8389501005) (lf 8389501005))) (node (node (lf 84023517438318590189256710) (lf 3449251) (lf 7305766440476973973564) (lf 84023517438318590189256710)) (node (lf 837768498751226002) (lf 1026907583170641950) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1728595) (lf 1117005965339394126) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 7305631306099873546252) (lf 2056371) (lf 2056371))) (node (node (lf 2080595983) (lf 8926167094) (lf 2080595983) (lf 2080595983)) (node (lf 1126004373065261234) (lf 9150503890549486485550) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1126020867820241098) (lf 1022405085873045518) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1007707) (lf 972859988789870612) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1171591) (lf 3309861) (lf 120957285203994) (lf 1171591)) (node (lf 3825606697) (lf 1035922479140667420) (lf 3825606697) (lf 3825606697)) (node (lf 98531217821732469624815622) (lf 117654187327542) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498665) (lf 1022425978070679588) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 96217938927759) (lf 3473749) (lf 7231952429390097743908) (lf 96217938927759)) (node (lf 34637770711055) (lf 136347495694364) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323589) (lf 138552827412566) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927727) (lf 138003474792510) (lf 7449927727) (lf 7449927727))) (node (node (lf 3825410071) (lf 3441023) (lf 990906280519008326) (lf 3825410071)) (node (lf 846777897163571364) (lf 11543167020) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12544308436063486509076) (lf 138546787385428) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16980582645) (lf 7674692288364302270476) (lf 16980582645) (lf 16980582645))) (node (node (lf 53328528793617) (lf 963872583764852794) (lf 53328528793617) (lf 53328528793617)) (node (lf 11658900734476825231388) (lf 1144009971320225838) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 8523620431) (lf 101161713991700) (lf 8523620431) (lf 8523620431)) (node (lf 9335178535360133824700) (lf 120957016735764) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1253511) (lf 3309873) (lf 120959432949786) (lf 1253511)) (node (lf 3959791659) (lf 113254932594716) (lf 3959791659) (lf 3959791659)) (node (lf 5436416071) (lf 117660227125306) (lf 5436416071) (lf 5436416071)) (node (lf 136904835899561) (lf 1044959919260631078) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 2214731789) (lf 3162463) (lf 8560136018197622521894) (lf 2214731789)) (node (lf 105015105904807) (lf 9297942726354516951070) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535523106831) (lf 139653278580836) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958065) (lf 124809335472216) (lf 1958065) (lf 1958065))) (node (node (lf 50031738724379) (lf 136347495137287) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515577) (lf 9150503889449974857772) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 9298194960918998990938) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 6936651389728249266190) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476967587) (lf 15301910628) (lf 11476967587) (lf 11476967587)) (node (lf 69823216705567) (lf 126455917625396) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510223393) (lf 1022420479572934678) (lf 6510223393) (lf 6510223393)) (node (lf 3416479) (lf 120958627545108) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548875) (lf 3293455) (lf 7969714098252183502870) (lf 548875)) (node (lf 6641602578041397330052) (lf 138547391594580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161584323) (lf 12482723894) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132901) (lf 124808529051674) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 13624254603) (lf 3522875) (lf 7010591498306157215776) (lf 13624254603)) (node (lf 90673421238057828838834188) (lf 16912449564) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663051) (lf 119860458373196) (lf 1663051) (lf 1663051)) (node (lf 1958091) (lf 1022425979412856888) (lf 1958091) (lf 1958091))) (node (node (lf 1812127763) (lf 3285391) (lf 990906279042613296) (lf 1812127763)) (node (lf 11879686289) (lf 138549069316126) (lf 11879686289) (lf 11879686289)) (node (lf 101553310987325458780586000) (lf 1135019264605683788) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 111830139851395718072385586) (lf 828739301008424972) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18144022454287) (lf 963869285229969460) (lf 18144022454287) (lf 18144022454287)) (node (lf 34638710399003) (lf 7896044228741662457902) (lf 34638710399003) (lf 34638710399003)) (node (lf 119311374549144) (lf 1022420478901846028) (lf 119311374549144) (lf 119311374549144)) (node (lf 16712114393) (lf 7010609502809062080526) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 7158066364012550996100) (lf 3195163) (lf 990900779739562006) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 10603446300) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840311491) (lf 963882476215304246) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777063) (lf 1022425977802244128) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7527046280383705464964) (lf 3293511) (lf 8560226086891635212320) (lf 7527046280383705464964)) (node (lf 8707709976289488486564) (lf 136347495596060) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 42336231399437) (lf 14630469716) (lf 42336231399437) (lf 42336231399437)) (node (lf 2072813) (lf 1022431477239513148) (lf 2072813) (lf 2072813))) (node (node (lf 87421443301523) (lf 3187075) (lf 8560145037491505184828) (lf 87421443301523)) (node (lf 33538930286613) (lf 9150548917749667250206) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698602707) (lf 9298194954321929224270) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056518695862450) (lf 8560009903114404757516) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4228112399) (lf 126452763508790) (lf 4228112399) (lf 4228112399)) (node (lf 1548349) (lf 8486430111093989425198) (lf 1548349) (lf 1548349)) (node (lf 14832845004) (lf 1022420479036063758) (lf 14832845004) (lf 14832845004)) (node (lf 2056411) (lf 103358119755796) (lf 2056411) (lf 2056411)))) (node (node (node (lf 57349) (lf 3260711) (lf 846773490995822618) (lf 57349)) (node (lf 11879653543) (lf 11677319196) (lf 11879653543) (lf 11879653543)) (node (lf 118211393167559) (lf 1026940568519524406) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282128667113555558440) (lf 124809335046180) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 113810124955787) (lf 3178841) (lf 7969840206738331500580) (lf 113810124955787)) (node (lf 91277957943850287122169894) (lf 1117018059967332380) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306960629957) (lf 126458467762266) (lf 130306960629957) (lf 130306960629957)) (node (lf 2089199) (lf 1022435875822960708) (lf 2089199) (lf 2089199))) (node (node (lf 5972893717) (lf 86863432089607) (lf 1044956073788506192) (lf 5972893717)) (node (lf 1098981675319574692) (lf 112161729380396) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5973401671) (lf 981902372954128470) (lf 5973401671) (lf 5973401671)) (node (lf 16980549813) (lf 7969849200743446724620) (lf 16980549813) (lf 16980549813))) (node (node (lf 10625756950164750401552) (lf 13691297868) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 139100905971885) (lf 98962489393204) (lf 139100905971885) (lf 139100905971885)) (node (lf 8523571287) (lf 138001460477972) (lf 8523571287) (lf 8523571287)) (node (lf 17114718399) (lf 882795691481792532) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1253509) (lf 3473717) (lf 120960775290906) (lf 1253509)) (node (lf 11611234467) (lf 138546787041308) (lf 11611234467) (lf 11611234467)) (node (lf 5973286981) (lf 126456320278586) (lf 5973286981) (lf 5973286981)) (node (lf 909421) (lf 846773495223779376) (lf 909421) (lf 909421))) (node (node (lf 5436088337) (lf 3391845) (lf 990906278371524646) (lf 5436088337)) (node (lf 131403384938639) (lf 10603642910) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858300615) (lf 138555109113976) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941681) (lf 138004280344680) (lf 1941681) (lf 1941681))) (node (node (lf 85231410240267290920763402) (lf 10604306462) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 66524279136297) (lf 963864884700430380) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108004270019068054) (lf 1144039658134208608) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17114783975) (lf 846754799297970190) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013887651) (lf 16644087928) (lf 12013887651) (lf 12013887651)) (node (lf 69823216607263) (lf 7600977391653600460852) (lf 69823216607263) (lf 69823216607263)) (node (lf 827491) (lf 1022435872735952918) (lf 827491) (lf 827491)) (node (lf 3178761) (lf 120958896013332) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195157) (lf 990883187553255446) (lf 77978150488493595035746308)) (node (lf 8412526040113757855876) (lf 1035945570965700694) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8338874188302428700867) (lf 1116994970222805046) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134705543946405) (lf 15235514394) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1155085) (lf 3350935) (lf 7674692299359418548256) (lf 1155085)) (node (lf 95119232770189) (lf 1035940071326973980) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107553867) (lf 138552156323916) (lf 6107553867) (lf 6107553867)) (node (lf 2056395) (lf 120958627897400) (lf 2056395) (lf 2056395))) (node (node (lf 46732801187861) (lf 3424627) (lf 7969840217733447778360) (lf 46732801187861)) (node (lf 3959857203) (lf 7896134291938117009438) (lf 3959857203) (lf 3959857203)) (node (lf 12396644407632368042000) (lf 1144027563506171982) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007251) (lf 972854491231764492) (lf 2007251) (lf 2007251))) (node (node (lf 34636831121431) (lf 1116991672560844852) (lf 34636831121431) (lf 34636831121431)) (node (lf 94905178124558541550600218) (lf 11677630510) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136354006106264) (lf 1022425976460066828) (lf 136354006106264) (lf 136354006106264)) (node (lf 136905641107641) (lf 990896381156114446) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 565253) (lf 3211553) (lf 828750296124751898) (lf 565253)) (node (lf 1384489) (lf 1026907583170199580) (lf 1384489) (lf 1384489)) (node (lf 1026930679425286276) (lf 981897974504865846) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407143297191) (lf 138003474546720) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 25840603766799) (lf 3178833) (lf 6789149506826970382372) (lf 25840603766799)) (node (lf 8707709976289488437388) (lf 1026938369496236060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124496039062568972) (lf 16643981396) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906676941) (lf 124809335242812) (lf 15906676941) (lf 15906676941))) (node (node (lf 711652314142883974) (lf 3416479) (lf 7674737351848366751806) (lf 711652314142883974)) (node (lf 93091568025198314593337380) (lf 9371927861033094037534) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698569875) (lf 1026938369496236116) (lf 14698569875) (lf 14698569875)) (node (lf 8121131093) (lf 7010510422517748121612) (lf 8121131093) (lf 8121131093))) (node (node (lf 105014031999119) (lf 139646903238710) (lf 105014031999119) (lf 105014031999119)) (node (lf 33539064438813) (lf 1144009971320127534) (lf 33539064438813) (lf 33539064438813)) (node (lf 16913244364) (lf 138003474399246) (lf 16913244364) (lf 16913244364)) (node (lf 14020088513050675347516) (lf 14764163092) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 204817) (lf 3457325) (lf 120958627545114) (lf 204817)) (node (lf 12416524453) (lf 918833285130780700) (lf 12416524453) (lf 12416524453)) (node (lf 127008023044291) (lf 136347495694390) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638257893) (lf 846767996055027750) (lf 15638257893) (lf 15638257893))) (node (node (lf 7600842263877932630150) (lf 3293529) (lf 990888686185218086) (lf 7600842263877932630150)) (node (lf 97318524510375) (lf 1144050653250650140) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132676) (lf 15301640288) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911055) (lf 1022435875957178438) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805780631) (lf 102263507337244) (lf 10805780631) (lf 10805780631)) (node (lf 34638441930791) (lf 119858310889516) (lf 34638441930791) (lf 34638441930791)) (node (lf 47834326425623) (lf 1117010363385905238) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147495) (lf 7969930265536739541004) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805821584) (lf 1089620) (lf 10805821584) (lf 10805821584)) (node (lf 138551150198956) (lf 7896044232040197341236) (lf 138551150198956) (lf 138551150198956)) (node (lf 8523571231) (lf 124809065988116) (lf 8523571231) (lf 8523571231)) (node (lf 2072825) (lf 936839987327189012) (lf 2072825) (lf 2072825)))) (node (node (node (lf 1384593) (lf 3408183) (lf 6936714450018637217824) (lf 1384593)) (node (lf 12550791339) (lf 981886979388424220) (lf 12550791339) (lf 12550791339)) (node (lf 7047159881) (lf 8043708259921224646714) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 1022425978875985968) (lf 909355) (lf 909355))) (node (node (lf 10805715087) (lf 3359079) (lf 8560118009296671146032) (lf 10805715087)) (node (lf 8781442908838841073806) (lf 102265185058846) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967695) (lf 8486430127586663841868) (lf 131405666967695) (lf 131405666967695)) (node (lf 15638077617) (lf 720652908340871180) (lf 15638077617) (lf 15638077617))) (node (node (lf 18143888236565) (lf 94566925910060) (lf 18143888236565) (lf 18143888236565)) (node (lf 94300641405253634983526424) (lf 1116987273641721900) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1777753) (lf 138001326563388) (lf 1777753) (lf 1777753)) (node (lf 66528440164409) (lf 6789122473134578204686) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 55528894308389) (lf 17046741118) (lf 55528894308389) (lf 55528894308389)) (node (lf 140200551768223) (lf 1116991671688134708) (lf 140200551768223) (lf 140200551768223)) (node (lf 1876195) (lf 137999446966298) (lf 1876195) (lf 1876195)) (node (lf 3293449) (lf 120959432949780) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 548869) (lf 3260685) (lf 846759197344481302) (lf 548869)) (node (lf 88255274414894044227608580) (lf 981897977524863054) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139650795946142) (lf 9371909858729212428340) (lf 139650795946142) (lf 139650795946142)) (node (lf 57731139018789) (lf 103360737280026) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7379454317793767374980) (lf 3277113) (lf 8560036935707285307424) (lf 7379454317793767374980)) (node (lf 1417261) (lf 688156) (lf 1417261) (lf 1417261)) (node (lf 14027399365) (lf 9298140900131284402234) (lf 14027399365) (lf 14027399365)) (node (lf 1958125) (lf 1044959919931719728) (lf 1958125) (lf 1958125))) (node (node (lf 14026940557) (lf 3228009) (lf 7969840213335401267248) (lf 14026940557)) (node (lf 26941189365777) (lf 10603888670) (lf 26941189365777) (lf 26941189365777)) (node (lf 8781587041621250719886) (lf 1035940071327039564) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958547) (lf 882782497342128140) (lf 958547) (lf 958547))) (node (node (lf 33537051025421) (lf 11678031918) (lf 33537051025421) (lf 33537051025421)) (node (lf 101716906541208) (lf 11677384750) (lf 101716906541208) (lf 101716906541208)) (node (lf 103971162662587912732344344) (lf 124803965206540) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16712130793) (lf 990879888481452046) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1335431) (lf 3162391) (lf 990893083158052886) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 136347495694341) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55530505183301) (lf 14630469686) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074083391570215076) (lf 1022413883174158368) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000834017446539126980612) (lf 3260741) (lf 990896382364074016) (lf 81000834017446539126980612)) (node (lf 130304812916909) (lf 1026933971449659420) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893198019) (lf 13825212494) (lf 13893198019) (lf 13893198019)) (node (lf 8389501029) (lf 1022421581634715708) (lf 8389501029) (lf 8389501029))) (node (node (lf 1237015) (lf 3375481) (lf 990906279579484216) (lf 1237015)) (node (lf 12148170899) (lf 9371873817837565493278) (lf 12148170899) (lf 12148170899)) (node (lf 14027432137) (lf 981897974907617358) (lf 14027432137) (lf 14027432137)) (node (lf 2023603) (lf 6789122472035066576908) (lf 2023603) (lf 2023603))) (node (node (lf 34636696870935) (lf 1105974) (lf 34636696870935) (lf 34636696870935)) (node (lf 103916399648939) (lf 136351119769646) (lf 103916399648939) (lf 103916399648939)) (node (lf 1126020867820241098) (lf 1044959917515800588) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 9187586568371679461560) (lf 720658405899026452) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 188423) (lf 3195173) (lf 972865486348091418) (lf 188423)) (node (lf 3288670245) (lf 94561624227868) (lf 3288670245) (lf 3288670245)) (node (lf 56630687948871) (lf 125351037141046) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 846766896543399972) (lf 1908841) (lf 1908841))) (node (node (lf 81605370723237347941498886) (lf 3375445) (lf 7231916400593078714404) (lf 81605370723237347941498886)) (node (lf 34637904994319) (lf 1144034160575987740) (lf 34637904994319) (lf 34637904994319)) (node (lf 112713566560397) (lf 125358687682646) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 1022431477373730878) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 3359103) (lf 990900782826569796) (lf 1253401)) (node (lf 103915996995749) (lf 9372080983420424912926) (lf 103915996995749) (lf 103915996995749)) (node (lf 12544308436063486623812) (lf 125351037239380) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7852564565) (lf 6936804511016068513804) (lf 7852564565) (lf 7852564565))) (node (node (lf 104464276177038) (lf 918836587491065914) (lf 104464276177038) (lf 104464276177038)) (node (lf 68723570810909) (lf 9371927869829187059758) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510272591) (lf 124805575901204) (lf 6510272591) (lf 6510272591)) (node (lf 16980549853) (lf 855771894291628052) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 598057) (lf 3211569) (lf 936853181466918938) (lf 598057)) (node (lf 8560118009301034123428) (lf 1116991671687872540) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8486466157489704943750) (lf 112162668904506) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915945) (lf 1022431475763118118) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2214731791) (lf 3473755) (lf 8560118003799113007142) (lf 2214731791)) (node (lf 105015240155279) (lf 783713200205316126) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898083468) (lf 126459138850916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958121) (lf 138003474939984) (lf 1958121) (lf 1958121))) (node (node (lf 14564139161) (lf 117656804573212) (lf 14564139161) (lf 14564139161)) (node (lf 93696104730989123407855654) (lf 138550008840236) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 9372081014206750490710) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800631) (lf 675618011176157198) (lf 8523800631) (lf 8523800631))) (node (node (lf 3422871587) (lf 1089632) (lf 3422871587) (lf 3422871587)) (node (lf 34638576148511) (lf 119858847760436) (lf 34638576148511) (lf 34638576148511)) (node (lf 12913288357932064948254) (lf 1022405086409916438) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 3260675) (lf 855785088431357972) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 548871) (lf 3211535) (lf 6936696430122569564182) (lf 548871)) (node (lf 125906229436579) (lf 6443139079) (lf 125906229436579) (lf 125906229436579)) (node (lf 5570617411) (lf 1144013269855109172) (lf 5570617411) (lf 5570617411)) (node (lf 107598678058756990325784612) (lf 138001460477978) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1812062219) (lf 3440955) (lf 7969786161343779700768) (lf 1812062219)) (node (lf 33538124849165) (lf 15301640220) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638077641) (lf 113263388508236) (lf 15638077641) (lf 15638077641)) (node (lf 1941675) (lf 1022421581366280248) (lf 1941675) (lf 1941675))) (node (node (lf 1204243) (lf 3359083) (lf 7969876242132420296752) (lf 1204243)) (node (lf 1369121227708629008) (lf 125354929586206) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1712209) (lf 981896875395989580) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 1044912086343385100) (lf 811091) (lf 811091))) (node (node (lf 33537050976269) (lf 918833288956182580) (lf 33537050976269) (lf 33537050976269)) (node (lf 136351858360472) (lf 1035923578652377134) (lf 136351858360472) (lf 136351858360472)) (node (lf 136903762043081) (lf 1022413881831981068) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775456441) (lf 7674638246268285353998) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1335443) (lf 3293463) (lf 990899680227917846) (lf 1335443)) (node (lf 127004935774371) (lf 1144050653720461432) (lf 127004935774371) (lf 127004935774371)) (node (lf 97926681079912863791333380) (lf 16643981366) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 1130506871300915232) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112711552868493) (lf 3211591) (lf 990900780410650656) (lf 112711552868493)) (node (lf 130303739076749) (lf 1144027563506122780) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698504331) (lf 138552290541646) (lf 14698504331) (lf 14698504331)) (node (lf 8389500973) (lf 891816086956720188) (lf 8389500973) (lf 8389500973))) (node (node (lf 84023517546404981246148614) (lf 3473785) (lf 7674701321951836094524) (lf 84023517546404981246148614)) (node (lf 1482805) (lf 1116979577060229150) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 1135020364117311566) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 7674566187574735667212) (lf 1859795) (lf 1859795))) (node (node (lf 4228112411) (lf 117656670355510) (lf 4228112411) (lf 4228112411)) (node (lf 1126004373065261226) (lf 7896134300734210031662) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 137453652033738) (lf 1022408384407977998) (lf 137453652033738) (lf 137453652033738)) (node (lf 1007675) (lf 120956345565204) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1237127) (lf 3162407) (lf 855775192826560538) (lf 1237127)) (node (lf 7046832169) (lf 1116987273641295900) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821735768226848774) (lf 1026938369496236086) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755017) (lf 1022431475628900388) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 113810124972175) (lf 3490133) (lf 7969822192339821985828) (lf 113810124972175)) (node (lf 61027123585063) (lf 138546787385372) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912724033677) (lf 139652339056726) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735119) (lf 1044959920871243838) (lf 8523735119) (lf 8523735119))) (node (node (lf 5972893719) (lf 3473791) (lf 990910678565584966) (lf 5972893719)) (node (lf 9002857885867424759972) (lf 918828887084285996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 139646433230932) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 7969840193544191967244) (lf 16712114405) (lf 16712114405))) (node (node (lf 10625473221738958618640) (lf 1026922978548154426) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 103916399665325) (lf 9150620984139798331438) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510207007) (lf 124806918242324) (lf 6510207007) (lf 6510207007)) (node (lf 2089087) (lf 1044923081459761172) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1384583) (lf 3375413) (lf 120959567183898) (lf 1384583)) (node (lf 3154468899) (lf 119852807667740) (lf 3154468899) (lf 3154468899)) (node (lf 5973286983) (lf 119859250413626) (lf 5973286983) (lf 5973286983)) (node (lf 16712016073) (lf 1022418282294476848) (lf 16712016073) (lf 16712016073))) (node (node (lf 3288473613) (lf 3318163) (lf 990896382766727206) (lf 3288473613)) (node (lf 96218744414351) (lf 810734797969588254) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465167) (lf 136354877866086) (lf 5436465167) (lf 5436465167)) (node (lf 16040730801) (lf 138003475005528) (lf 16040730801) (lf 16040730801))) (node (node (lf 50031738740763) (lf 10603446277) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772813353) (lf 8043708252224643252268) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116066455) (lf 9372063002007264231514) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114800375) (lf 990874390923231246) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013838499) (lf 15301927012) (lf 12013838499) (lf 12013838499)) (node (lf 34638307647519) (lf 136351522422836) (lf 34638307647519) (lf 34638307647519)) (node (lf 53332287299617) (lf 1022424877619511318) (lf 53332287299617) (lf 53332287299617)) (node (lf 3514795) (lf 855787287454646292) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3326223) (lf 990879889018322966) (lf 286739)) (node (lf 8412490009117514285188) (lf 139647037456468) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13624729795) (lf 102261024309302) (lf 13624729795) (lf 13624729795)) (node (lf 134705812644037) (lf 138002668584986) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 11476787339) (lf 3195197) (lf 7969822190140798730272) (lf 11476787339)) (node (lf 103915728511147) (lf 17046683676) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302231115) (lf 13690994764) (lf 5302231115) (lf 5302231115)) (node (lf 1958059) (lf 1022431476971077688) (lf 1958059) (lf 1958059))) (node (node (lf 12013723795) (lf 3482023) (lf 990910677089189936) (lf 12013723795)) (node (lf 797232803100295312) (lf 139648580960286) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12396576851988690042896) (lf 1144026463994642508) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023669) (lf 846753699786342412) (lf 2023669) (lf 2023669))) (node (node (lf 34636831121435) (lf 981883683739484212) (lf 34636831121435) (lf 34636831121435)) (node (lf 33539064487963) (lf 8043618181331607306286) (lf 33539064487963) (lf 33539064487963)) (node (lf 136354006220952) (lf 1022421578413490188) (lf 136354006220952) (lf 136354006220952)) (node (lf 16712114361) (lf 990895281644470286) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 106501) (lf 3244315) (lf 7969930271034297679894) (lf 106501)) (node (lf 1035920284480454790) (lf 927828389891653660) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 125907840344261) (lf 981896874993221686) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805324288199) (lf 1022431475360464928) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 918828891447050372) (lf 3342663) (lf 990910676015448096) (lf 918828891447050372)) (node (lf 8707655931444491223180) (lf 139646433132572) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388872717) (lf 786516) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941709) (lf 972880880249536572) (lf 1941709) (lf 1941709))) (node (node (lf 118207768879251) (lf 3219847) (lf 7969930291925018607676) (lf 118207768879251)) (node (lf 31339638464533) (lf 9371909846634584522782) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134467) (lf 9372062995410194464846) (lf 14430134467) (lf 14430134467)) (node (lf 2007157) (lf 6493992581253686394892) (lf 2007157) (lf 2007157))) (node (node (lf 88521357582479) (lf 126452897726518) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064504365) (lf 9371873826633658515502) (lf 33539064504365) (lf 33539064504365)) (node (lf 16913244378) (lf 1022424877082640398) (lf 16913244378) (lf 16913244378)) (node (lf 2056379) (lf 104457765601300) (lf 2056379) (lf 2056379)))) (node (node (node (lf 139271) (lf 3309863) (lf 120958090608666) (lf 139271)) (node (lf 12416524455) (lf 98959670804508) (lf 12416524455) (lf 12416524455)) (node (lf 127007486189767) (lf 1035947767908483126) (lf 127007486189767) (lf 127007486189767)) (node (lf 108807751456828358694338600) (lf 1044959919126413348) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 113811198828687) (lf 3211609) (lf 7969930278730879074340) (lf 113811198828687)) (node (lf 91277957943850287122169870) (lf 1144039658134208540) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121509793800333) (lf 136354072559706) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958095) (lf 124809335308356) (lf 1958095) (lf 1958095))) (node (node (lf 3825475609) (lf 98964972404764) (lf 1044956074325377112) (lf 3825475609)) (node (lf 1098981675520925860) (lf 113261241024556) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 7986683991) (lf 9150566962934502342742) (lf 7986683991) (lf 7986683991)) (node (lf 16443547829) (lf 990896381021896716) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521290481808) (lf 13691314252) (lf 88521290481808) (lf 88521290481808)) (node (lf 103916332548268) (lf 1026919677798301748) (lf 103916332548268) (lf 103916332548268)) (node (lf 6107619359) (lf 124807723646996) (lf 6107619359) (lf 6107619359)) (node (lf 1148555360443678910) (lf 972867685371379732) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1384581) (lf 3506485) (lf 127558113624090) (lf 1384581)) (node (lf 12550774955) (lf 139646432886812) (lf 12550774955) (lf 12550774955)) (node (lf 7047028805) (lf 136351925076026) (lf 7047028805) (lf 7047028805)) (node (lf 893027) (lf 1130506872374657072) (lf 893027) (lf 893027))) (node (node (lf 5436219409) (lf 3424613) (lf 990910676418101286) (lf 5436219409)) (node (lf 131404458745999) (lf 927828389891850270) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858300559) (lf 139654620758136) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906513073) (lf 6493893502061884063756) (lf 15906513073) (lf 15906513073))) (node (node (lf 85232590831888008332066826) (lf 927828393717252126) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 66524279136281) (lf 9371909854331165917228) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076770979996205891734) (lf 1117019159478976608) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783959) (lf 855761998686928910) (lf 17114783959) (lf 17114783959))) (node (node (lf 8338730055520019054755) (lf 16912523388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105015911243935) (lf 963869282075836468) (lf 105015911243935) (lf 105015911243935)) (node (lf 843875) (lf 124809334931478) (lf 843875) (lf 843875)) (node (lf 3211529) (lf 936853181466918932) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3227925) (lf 6936768487716607623190) (lf 1204357)) (node (lf 1368103) (lf 1035945571099918422) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 13690830902) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229124) (lf 16846127130) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 42332338626571) (lf 3547567) (lf 7969840204539308245024) (lf 42332338626571)) (node (lf 103915460059277) (lf 1117004865827602460) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893214411) (lf 139651667968076) (lf 13893214411) (lf 13893214411)) (node (lf 2056363) (lf 124809335210040) (lf 2056363) (lf 2056363))) (node (node (lf 83417800140907063963435012) (lf 3473779) (lf 990895284463042616) (lf 83417800140907063963435012)) (node (lf 3557187619) (lf 8043708244528061857822) (lf 3557187619) (lf 3557187619)) (node (lf 14027448525) (lf 8043744299713359953998) (lf 14027448525) (lf 14027448525)) (node (lf 2007219) (lf 120955674509324) (lf 2007219) (lf 2007219))) (node (node (lf 2214846487) (lf 1135006071070359604) (lf 2214846487) (lf 2214846487)) (node (lf 94905178115550791936065562) (lf 117659421818926) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1794139) (lf 1022431474018287628) (lf 1794139) (lf 1794139)) (node (lf 16712016089) (lf 990900779202691086) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 1155205) (lf 3244321) (lf 846764694902669338) (lf 1155205)) (node (lf 2751782949) (lf 1035914782559158300) (lf 2751782949) (lf 2751782949)) (node (lf 1026932878448541828) (lf 113256140750902) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266394310) (lf 1044959918857977888) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 43432789811215) (lf 3211601) (lf 990883188492779556) (lf 43432789811215)) (node (lf 1433647) (lf 1035945568885194780) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 16912449620) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676909) (lf 138003474776124) (lf 15906676909) (lf 15906676909))) (node (node (lf 7895918115861830975622) (lf 3441021) (lf 990900782423916606) (lf 7895918115861830975622)) (node (lf 93091568025198314593337364) (lf 1144001175227203614) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972369477) (lf 1035945568885194836) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121131061) (lf 990883186882166796) (lf 8121131061) (lf 8121131061))) (node (node (lf 855771900802154638) (lf 12482723845) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 68723570860077) (lf 8043744282121173909550) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510305367) (lf 1044959917650018318) (lf 6510305367) (lf 6510305367)) (node (lf 1711436586065756220) (lf 127550328356884) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 335889) (lf 3506477) (lf 855787287454646298) (lf 335889)) (node (lf 15637749925) (lf 98961684070428) (lf 15637749925) (lf 15637749925)) (node (lf 127008023109831) (lf 138546787385398) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835916005) (lf 1022420480646676518) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7600842271574581174406) (lf 3342681) (lf 8560081975002093977638) (lf 7600842271574581174406)) (node (lf 105015240155307) (lf 1144052852273938460) (lf 105015240155307) (lf 105015240155307)) (node (lf 8117504253868195217548) (lf 15435874400) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 124809335324742) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416393367) (lf 1089564) (lf 12416393367) (lf 12416393367)) (node (lf 34638441930775) (lf 11543511084) (lf 34638441930775) (lf 34638441930775)) (node (lf 5839052823) (lf 1135024762163822678) (lf 5839052823) (lf 5839052823)) (node (lf 8121147479) (lf 990906276626694156) (lf 8121147479) (lf 8121147479))) (node (node (lf 88521290481808) (lf 1106004) (lf 88521290481808) (lf 88521290481808)) (node (lf 1135011022429913260) (lf 112162266251316) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8523538511) (lf 15235514388) (lf 8523538511) (lf 8523538511)) (node (lf 17047716088) (lf 120957419438100) (lf 17047716088) (lf 17047716088)))) (node (node (node (lf 1646737) (lf 3424567) (lf 990882088712699936) (lf 1646737)) (node (lf 11745452171) (lf 102261024309276) (lf 11745452171) (lf 11745452171)) (node (lf 13490512069) (lf 102261024522298) (lf 13490512069) (lf 13490512069)) (node (lf 811083) (lf 1022431476434206768) (lf 811083) (lf 811083))) (node (node (lf 11879456911) (lf 3424615) (lf 7010609521500759752752) (lf 11879456911)) (node (lf 8781505959783715651726) (lf 7600896314765679738910) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 113813078204559) (lf 9298086866831360507980) (lf 113813078204559) (lf 113813078204559)) (node (lf 1712305) (lf 738667307118788620) (lf 1712305) (lf 1712305))) (node (node (lf 18143888236557) (lf 837764097616855084) (lf 18143888236557) (lf 18143888236557)) (node (lf 11511308765289750265880) (lf 1135001672419639340) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332287348821) (lf 138003205611608) (lf 53332287348821) (lf 53332287348821)) (node (lf 66527500640313) (lf 6936696425724523053070) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 55528894341157) (lf 17046683655) (lf 55528894341157) (lf 55528894341157)) (node (lf 105015844126878) (lf 8043744285419708792884) (lf 105015844126878) (lf 105015844126878)) (node (lf 1892579) (lf 124805575901210) (lf 1892579) (lf 1892579)) (node (lf 3326217) (lf 120959567183892) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90119) (lf 3293453) (lf 855766396733440022) (lf 90119)) (node (lf 95119098552483) (lf 1144027564110495822) (lf 95119098552483) (lf 95119098552483)) (node (lf 4765294659) (lf 981883681256456244) (lf 4765294659) (lf 4765294659)) (node (lf 59930162274341) (lf 124807186710554) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1138699) (lf 3309881) (lf 6789194540624220913696) (lf 1138699)) (node (lf 33538393350181) (lf 14362001436) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564270277) (lf 1116994970223116346) (lf 14564270277) (lf 14564270277)) (node (lf 1941731) (lf 846777891659677752) (lf 1941731) (lf 1941731))) (node (node (lf 11879587985) (lf 3260777) (lf 990895283926171696) (lf 11879587985)) (node (lf 11215841098488869093392) (lf 117658348077086) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1071971074416656526) (lf 1117004865827668044) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 958515) (lf 936825693675880460) (lf 958515) (lf 958515))) (node (node (lf 18143888187405) (lf 11678048302) (lf 18143888187405) (lf 18143888187405)) (node (lf 136351858458792) (lf 927837185984872494) (lf 136351858458792) (lf 136351858458792)) (node (lf 103972048106303450790821912) (lf 1022405085738827788) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16712130777) (lf 6936723447322287325198) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1204363) (lf 3211543) (lf 7010609507207108591638) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 139646433230853) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55531042054213) (lf 786486) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 1022418281220735008) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017453136196747268) (lf 3293509) (lf 7674728328156437577760) (lf 81000834017453136196747268)) (node (lf 130304007577741) (lf 1035941170838618140) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698537163) (lf 125358150811726) (lf 14698537163) (lf 14698537163)) (node (lf 7315693645) (lf 1130507972691607612) (lf 7315693645) (lf 7315693645))) (node (node (lf 47832447049751) (lf 3408249) (lf 990910677626060856) (lf 47832447049751)) (node (lf 12550824099) (lf 963857187447930910) (lf 12550824099) (lf 12550824099)) (node (lf 14027432081) (lf 9150566958536455831630) (lf 14027432081) (lf 14027432081)) (node (lf 2056419) (lf 6936696424625011425292) (lf 2056419) (lf 2056419))) (node (node (lf 2080595991) (lf 112159112134710) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276715) (lf 138550143057966) (lf 105015911276715) (lf 105015911276715)) (node (lf 137453719216338) (lf 1022399588314824718) (lf 137453719216338) (lf 137453719216338)) (node (lf 1024123) (lf 828744798566531092) (lf 1024123) (lf 1024123)))) (node (node (node (lf 319495) (lf 3227941) (lf 120957016735770) (lf 319495)) (node (lf 3825541157) (lf 11543085084) (lf 3825541157) (lf 3825541157)) (node (lf 98530627489893313900199942) (lf 126450682986550) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 1022420480512458788) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81605370723245044590043142) (lf 3391829) (lf 990888686051000356) (lf 81605370723245044590043142)) (node (lf 34637770743847) (lf 125351037239324) (lf 34637770743847) (lf 34637770743847)) (node (lf 121509793849485) (lf 126458199326806) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735143) (lf 972881979761164350) (lf 8523735143) (lf 8523735143))) (node (node (lf 1677910037) (lf 3383707) (lf 7969930296323065118788) (lf 1677910037)) (node (lf 103916265447589) (lf 95669054717996) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308436063486623764) (lf 126450683084884) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852564533) (lf 990893082486964236) (lf 7852564533) (lf 7852564533))) (node (node (lf 1318945) (lf 927843786745823290) (lf 1318945) (lf 1318945)) (node (lf 68723570745373) (lf 1116988373153349678) (lf 68723570745373) (lf 68723570745373)) (node (lf 8523620439) (lf 124805710135316) (lf 8523620439) (lf 8523620439)) (node (lf 16980484317) (lf 936836688792256532) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 79791760605869320014184452) (lf 3244337) (lf 972881979022753818) (lf 79791760605869320014184452)) (node (lf 1400875) (lf 1135006070465789980) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 113262180548666) (lf 1646665) (lf 1646665)) (node (lf 16712016101) (lf 1022435873809694758) (lf 16712016101) (lf 16712016101))) (node (node (lf 3288473615) (lf 3490139) (lf 7010609516003201613862) (lf 3288473615)) (node (lf 131404458762415) (lf 95668115193886) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695823) (lf 136354743648356) (lf 1695823) (lf 1695823)) (node (lf 16040927441) (lf 1044959922079203408) (lf 16040927441) (lf 16040927441))) (node (node (lf 32437673631771) (lf 125351036682247) (lf 32437673631771) (lf 32437673631771)) (node (lf 93696104730989123407855638) (lf 139649520484396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 1135026961187078234) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 5903633721598635327502) (lf 7986798679) (lf 7986798679))) (node (node (lf 87650737709102135901454371) (lf 786439) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 69823216705591) (lf 12080382004) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510288977) (lf 1022413882503069718) (lf 6510288977) (lf 6510288977)) (node (lf 3293443) (lf 882806686598234132) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155659) (lf 3244303) (lf 7010483406417541988374) (lf 155659)) (node (lf 99517413531813) (lf 125353251864660) (lf 99517413531813) (lf 99517413531813)) (node (lf 13356277955) (lf 9150611980239078457396) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 124807723647002) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9597722763) (lf 3473723) (lf 990888685782564896) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 15435874332) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638143177) (lf 13690896460) (lf 15638143177) (lf 15638143177)) (node (lf 1958115) (lf 882806688678707256) (lf 1958115) (lf 1958115))) (node (node (lf 1543675923) (lf 3457387) (lf 990899681972748336) (lf 1543675923)) (node (lf 11879702701) (lf 126454441230366) (lf 11879702701) (lf 11879702701)) (node (lf 53331750412365) (lf 8486484170782192386124) (lf 53331750412365) (lf 53331750412365)) (node (lf 811059) (lf 990874390789013516) (lf 811059) (lf 811059))) (node (node (lf 1302559) (lf 927840488210939956) (lf 1302559) (lf 1302559)) (node (lf 1116994424494424216) (lf 102266258800686) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136903762043033) (lf 1022418279878557708) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775325369) (lf 990888684574605326) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1597587) (lf 3326231) (lf 7674737329858134196246) (lf 1597587)) (node (lf 127005338427555) (lf 810734797835190300) (lf 127005338427555) (lf 127005338427555)) (node (lf 97926681115941660810297348) (lf 16912449590) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563297027211302) (lf 1130507970812559392) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 774698310208405636) (lf 3227975) (lf 7969930276531855818784) (lf 774698310208405636)) (node (lf 130304812884109) (lf 117653516222492) (lf 130304812884109) (lf 130304812884109)) (node (lf 8043708269824413548682) (lf 139651802185806) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315497005) (lf 1022425979681292348) (lf 7315497005) (lf 7315497005))) (node (node (lf 84023517546408279848181766) (lf 3506553) (lf 7969849227131725791292) (lf 84023517546408279848181766)) (node (lf 31339638579221) (lf 8043744273325080887326) (lf 31339638579221) (lf 31339638579221)) (node (lf 6107603027) (lf 1144027563506270286) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 7969714092754625363980) (lf 1859763) (lf 1859763))) (node (node (lf 2080563215) (lf 119855693643830) (lf 2080563215) (lf 2080563215)) (node (lf 1126003273486450858) (lf 8043708253324154880046) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 139103053766861) (lf 1022413881966198798) (lf 139103053766861) (lf 139103053766861)) (node (lf 2072827) (lf 87963077918740) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1368199) (lf 3211559) (lf 936839987327189018) (lf 1368199)) (node (lf 7046897705) (lf 1135001672419213340) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821735768159698950) (lf 1117010363385823286) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500754985) (lf 972867686110003236) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 113811198713999) (lf 3408215) (lf 8560118002699601379364) (lf 113811198713999)) (node (lf 61026049777679) (lf 139646433230876) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510062301325) (lf 14630518874) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735087) (lf 1022425980218163268) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214797333) (lf 3506559) (lf 990910679236673616) (lf 2214797333)) (node (lf 1098981675520925874) (lf 981879282806997036) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 5973401683) (lf 1144040757645852756) (lf 5973401683) (lf 5973401683)) (node (lf 16712114357) (lf 990895281510252556) (lf 16712114357) (lf 16712114357))) (node (node (lf 87046200935750735069642768) (lf 1116994971095728186) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 139100906021045) (lf 12080037940) (lf 139100906021045) (lf 139100906021045)) (node (lf 8523620383) (lf 103360737280020) (lf 8523620383) (lf 8523620383)) (node (lf 14093884496544902529086) (lf 792723697592205332) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1646727) (lf 3391797) (lf 972891874627551258) (lf 1646727)) (node (lf 3959808043) (lf 126450682740764) (lf 3959808043) (lf 3959808043)) (node (lf 7047028807) (lf 12483035194) (lf 7047028807) (lf 7047028807)) (node (lf 16712016041) (lf 846773493613166640) (lf 16712016041) (lf 16712016041))) (node (node (lf 5435957261) (lf 3490145) (lf 990899681301659686) (lf 5435957261)) (node (lf 105015105904783) (lf 98966650126366) (lf 105015105904783) (lf 105015105904783)) (node (lf 43435743043599) (lf 138553901154406) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941737) (lf 1044959922616074328) (lf 1941737) (lf 1941737))) (node (node (lf 50031738707987) (lf 10604290078) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339772813337) (lf 94564443127852) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108004270019068102) (lf 9372081016405773746266) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16712130791) (lf 720654007852548110) (lf 16712130791) (lf 16712130791))) (node (node (lf 11476983971) (lf 15435874309) (lf 11476983971) (lf 11476983971)) (node (lf 69823216672815) (lf 138550545711156) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401054597152) (lf 1022425977131155478) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3547567) (lf 936852081955274772) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3408145) (lf 6936723451720333836310) (lf 548883)) (node (lf 8412526037914533249156) (lf 117656804655190) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161600707) (lf 1026922976333217846) (lf 14161600707) (lf 14161600707)) (node (lf 134705812644005) (lf 124809065988122) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 13624270987) (lf 3244349) (lf 990893083829141536) (lf 13624270987)) (node (lf 97318390292621) (lf 112155823800348) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107537483) (lf 126457528238156) (lf 6107537483) (lf 6107537483)) (node (lf 1859787) (lf 972878681226281016) (lf 1859787) (lf 1859787))) (node (node (lf 14161207443) (lf 3359091) (lf 7010609525898806263864) (lf 14161207443)) (node (lf 1466419) (lf 8486421095098641645598) (lf 1466419) (lf 1466419)) (node (lf 12396644407632502292496) (lf 9150621000632472748108) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056437) (lf 855760899175301132) (lf 2056437) (lf 2056437))) (node (node (lf 2214846491) (lf 1026919680013271092) (lf 2214846491) (lf 2214846491)) (node (lf 94905178124558541550665770) (lf 837765194645454894) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117012018962432152) (lf 1130507969470382092) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905641238745) (lf 7305766415188206534670) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 172037) (lf 3277083) (lf 990906277297782806) (lf 172037)) (node (lf 1035923583082487942) (lf 981871586225405980) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 918844288368394372) (lf 1035940071326974006) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805324288167) (lf 1022435873407041568) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 918828891648401540) (lf 3457357) (lf 8560262115688654241824) (lf 918828891648401540)) (node (lf 8707709976289488486540) (lf 981902372551442460) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124497688531386436) (lf 15301640276) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941677) (lf 1022435875286089788) (lf 1941677) (lf 1941677))) (node (node (lf 118208171548823) (lf 3375485) (lf 990906279847919676) (lf 118208171548823)) (node (lf 64325255864341) (lf 981871586628550686) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 981902372551442516) (lf 14430134419) (lf 14430134419)) (node (lf 8389599349) (lf 6789140486433576091660) (lf 8389599349) (lf 8389599349))) (node (node (lf 105014166282391) (lf 136348368306230) (lf 105014166282391) (lf 105014166282391)) (node (lf 33539064504349) (lf 963865983540953134) (lf 33539064504349) (lf 33539064504349)) (node (lf 138553297944780) (lf 1022431474152505358) (lf 138553297944780) (lf 138553297944780)) (node (lf 2072701) (lf 114354578210836) (lf 2072701) (lf 2072701)))) (node (node (node (lf 204807) (lf 3326247) (lf 846777889042399258) (lf 204807)) (node (lf 15637749927) (lf 837768490630152220) (lf 15637749927) (lf 15637749927)) (node (lf 118211393151171) (lf 1117012562409111606) (lf 118211393151171) (lf 118211393151171)) (node (lf 13282196222757367775272) (lf 1022413883576811558) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 6420178585566483398790) (lf 3227993) (lf 6789194543922755797030) (lf 6420178585566483398790)) (node (lf 91277957943850287122137102) (lf 1117019159478976540) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886822541) (lf 138553095848026) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958063) (lf 1044959921273897028) (lf 1958063) (lf 1958063))) (node (node (lf 5972959257) (lf 98959536390151) (lf 5972959257) (lf 5972959257)) (node (lf 34638441930803) (lf 11543412780) (lf 34638441930803) (lf 34638441930803)) (node (lf 5973401623) (lf 9298140915524447191126) (lf 5973401623) (lf 5973401623)) (node (lf 1135043461982748852) (lf 990899679556829196) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 88521290481808) (lf 13825515598) (lf 88521290481808) (lf 88521290481808)) (node (lf 1135011022429913260) (lf 1116991671687888948) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8523571279) (lf 124807857881108) (lf 8523571279) (lf 8523571279)) (node (lf 2089213) (lf 120957285203988) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1646725) (lf 3522869) (lf 6125057710773940551712) (lf 1646725)) (node (lf 11611234443) (lf 12482723868) (lf 11611234443) (lf 11611234443)) (node (lf 5973352521) (lf 138550948364346) (lf 5973352521) (lf 5973352521)) (node (lf 892971) (lf 1022421580829409328) (lf 892971) (lf 892971))) (node (node (lf 82209907429036952849072140) (lf 3457381) (lf 1044956070969933862) (lf 82209907429036952849072140)) (node (lf 7010555477762724118670) (lf 86867861487646) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405666967751) (lf 139654889193596) (lf 131405666967751) (lf 131405666967751)) (node (lf 1908945) (lf 990869992742436876) (lf 1908945) (lf 1908945))) (node (node (lf 85232590957989897477251090) (lf 981871589245796382) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 66524279119913) (lf 981879283209945132) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108004270018969750) (lf 1144052852273938528) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16577781975) (lf 120955808727054) (lf 16577781975) (lf 16577781975))) (node (node (lf 1351717) (lf 16912539772) (lf 1351717) (lf 1351717)) (node (lf 140200551866543) (lf 98962489638964) (lf 140200551866543) (lf 140200551866543)) (node (lf 811075) (lf 1044959918186889238) (lf 811075) (lf 811075)) (node (lf 3227913) (lf 972881979022753812) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 990888685111476246) (lf 1335429)) (node (lf 56628540153895) (lf 1117010364392734806) (lf 56628540153895) (lf 56628540153895)) (node (lf 55530505150531) (lf 13825065014) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003074085041039229092) (lf 127558583386138) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 42334217805837) (lf 3178821) (lf 990895282852429856) (lf 42334217805837)) (node (lf 103915728511141) (lf 1144026463994478620) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980291) (lf 13825114190) (lf 13758980291) (lf 13758980291)) (node (lf 1663147) (lf 120958628094008) (lf 1663147) (lf 1663147))) (node (node (lf 83418980732527781374738436) (lf 3506547) (lf 8560136028093227171896) (lf 83418980732527781374738436)) (node (lf 3959873587) (lf 927828391100006430) (lf 3959873587) (lf 3959873587)) (node (lf 114912858316945) (lf 963883576398102606) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056439) (lf 1044912086343434252) (lf 2056439) (lf 2056439))) (node (node (lf 2214846479) (lf 1144013270325116980) (lf 2214846479) (lf 2214846479)) (node (lf 94905178124557991190806554) (lf 119858445107246) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6107586587) (lf 1022435872064864268) (lf 6107586587) (lf 6107586587)) (node (lf 16712016057) (lf 990906276760911886) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1351813) (lf 3277089) (lf 855771894291628058) (lf 1351813)) (node (lf 3288670247) (lf 1116979577059786780) (lf 3288670247) (lf 3288670247)) (node (lf 1026932878649892996) (lf 1026933971449659446) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870068535266394278) (lf 1022408385884373028) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 43433863667727) (lf 3244369) (lf 8560036937906308562980) (lf 43433863667727)) (node (lf 34637904994343) (lf 1135024762163740700) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510062301387) (lf 17046683732) (lf 121510062301387) (lf 121510062301387)) (node (lf 16980484301) (lf 1044938474623098940) (lf 16980484301) (lf 16980484301))) (node (node (lf 963853893275631750) (lf 3473789) (lf 7969930293024530235454) (lf 963853893275631750)) (node (lf 93091568025196665124454420) (lf 9371972897029367824414) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972369429) (lf 1117010363385823316) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566565) (lf 6936768482219049484300) (lf 8389566565) (lf 8389566565))) (node (node (lf 87971601760398) (lf 12483338298) (lf 87971601760398) (lf 87971601760398)) (node (lf 68723570860061) (lf 9150548926545760272430) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510305359) (lf 124804636262420) (lf 6510305359) (lf 6510305359)) (node (lf 1711436586065690684) (lf 738678302235164692) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 598033) (lf 3457327) (lf 936852081955274778) (lf 598033)) (node (lf 12416589993) (lf 963869282075574300) (lf 12416589993) (lf 12416589993)) (node (lf 7896134315035445444742) (lf 139646433230902) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712016103) (lf 1022421580158320678) (lf 16712016103) (lf 16712016103))) (node (node (lf 7600842271574514024582) (lf 3359067) (lf 6936804525309719674918) (lf 7600842271574514024582)) (node (lf 97318524510351) (lf 6420241643651337650206) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707800064226900869260) (lf 16643981408) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718415) (lf 1044959921408114758) (lf 17114718415) (lf 17114718415))) (node (node (lf 14563877015) (lf 229383) (lf 14563877015) (lf 14563877015)) (node (lf 31339772698647) (lf 125355869110316) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511405016791359471638) (lf 1144031961552781398) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147447) (lf 990910674673270796) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805772432) (lf 14362386518) (lf 10805772432) (lf 10805772432)) (node (lf 138551150149804) (lf 113261777895476) (lf 138551150149804) (lf 138551150149804)) (node (lf 5839118367) (lf 16846127124) (lf 5839118367) (lf 5839118367)) (node (lf 3162371) (lf 846773490995822612) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1384601) (lf 3522871) (lf 8560027928508030550048) (lf 1384601)) (node (lf 12550758563) (lf 1144016568389681180) (lf 12550758563) (lf 12550758563)) (node (lf 14027399367) (lf 8043744288718243676218) (lf 14027399367) (lf 14027399367)) (node (lf 811051) (lf 1022435874480783408) (lf 811051) (lf 811051))) (node (node (lf 14026940559) (lf 3457383) (lf 7231970450385677025328) (lf 14026940559)) (node (lf 8781505959783715618958) (lf 837756398552432670) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532684431) (lf 9371873843126332932172) (lf 131405532684431) (lf 131405532684431)) (node (lf 1071986469257216176) (lf 828739301008375820) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 33537319477275) (lf 11543814188) (lf 33537319477275) (lf 33537319477275)) (node (lf 11511308765289616048152) (lf 1144008871808598060) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426882133) (lf 1022395190134030348) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872496543863466164312) (lf 7010483402019495477262) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88253503491431971867082756) (lf 17046757502) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139650796044462) (lf 963869282746941492) (lf 139650796044462) (lf 139650796044462)) (node (lf 1859779) (lf 124805710135322) (lf 1859779) (lf 1859779)) (node (lf 3178765) (lf 120960238354452) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p38394 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f0444452af89c6274a907c7a7241e1eea943c543250d4ab62b08732a5571eb413783e3072d4aa601e803f061e09c415a518fa31e1c4a953c1fd1c8d4a9611e8e6aa50b4a1403352a380ce4a1405450bb807e010485d90e50c0a4382950c6d10c7d18762fd874d0cce187247bc91511ed100e3d887b505ca100a94fcafb07e2304a94ec6c70c554a6e3d887b505ca0ffa94cc51903a22304489883e8fef248c3fb8066a49f14649278066a4af019c92b81fea52f23d4495893ca52b0574042529385c208ca933c1d124ce1622948c8d3104b24cc412525f82c2497a48cc93b12321c4a947d28f16a20ee45a4528f877a0f0c5ec528d80ce1fdc4918867061549960e7926510514a2e1b182bf17094a1e943811f2513235440dc93510354a1e239858aa50b498c3fa48d791ae248c941c83d03a54a0643588ed102549fe087812aa4f31ec493c927da4fa16f42df85c11a4549f693e8d2f0ba2357a93ec5d30bae347a93cc7b30f6249e46b4927b9a4a17746a952798f661ec468e92779ab217146944d1d8b8e172c68e527599c649ce66792718ba6330a8d5c7b1235549be0af813aa3ab220c4334d679ace174c6ae4801a3aa200243ec92b10f9246e495891b0e2521be49d886ea4db248c46b526b9072202e499880aa4d3073c933c8d724cb248c41e48bd917a498e49a8800a4c3058c92fc107010949760848084a4b71ecc2da5259918a151a92bc8450fe91fe603387f911b149560ab85ed24a7019c28d924fa49e1fda928c8d7249f248c45f524d865a0e12423c923108d492e0b28084a4930a8c1ed524799d21ab45af5245861e490e36b82fca48314cc20b845ea47f09140ff45a58f661b7c25387d50e46169291ec329064e47ea91dc10703b9234649588d0a32b1eb40b591949127227444948ff922a23fa8f5c7ad07ce47aa91cc7ad063e0f941cb523788ba18f24a2c94511121f3e3d487cf0e160e5a91ad189126d47b62fa91eca4671a5c39685aaa4631abc04f84b8a45f1474282515b891202128acc7b522b20ebc8ad922d864e0ca48fe4831926620c2915c83f24531fe403351598f6a1a7c13f828122b1220e4918882a44f123c042488791da221a912c6390ce11fc63f88858921f243c34149398d6e129c90a47eb8fd624e2911c27b0d41488624e921f81aa141a90ec7b504f60fdc37083a90e4a1f5246fc94711bd486e3da8281075d23be03e808103ad1fb636a90848b2b1fb447745918b2202042ca52198f6a0fe43ea45778f6a0e222b8c5770e4615c290bc6cf0f521d941f787cea42b1b5435052138952129401952118f521ee4907c861241b1ea43b086c70f9d482e13086708c5f17d431752098bfa1b6c22e87770c85481e24e91f68f871aac3a087c2a40b095c128861ea40717f43008232921b1fc44868682a4031a0c49b8947121947fe35b91c305660c3c11948e78fda239a470c93b11c147f625684ab006547ee251849f006523f647e894aa3f317fc3008032916f245445b51f78d8642128fac7a90f9d47ce0f88238a3e3035413d83f505f921868f289448fdf1fbc43048fd925623f28f7c26f05a547b6222862ea3d70c7c1cb51e984de0c7c1cf51e791be47964a3893690bf245442f51e390be24544a651e184621b7411a51df809e08c436e91988ff3244c3fc51dd881e11821aac03f04a207a410b434b86961c741aa51db820e077a8ecc04f04a60b8411840af807a0a8c05751d79036475649a883a82f314cc2d3417782f2003c0bb51d381d607328e8c3210751473e01f827103d6199c10a50b78e4a1cc42b750b3a16642dc23c90aea16711ec23b90b2a36318e424191b08c7717f431d86a0a39b07a410a821323971d541a751c983d208528e3c34f06961d3c3aa825d0ce147160288415093a117a8e1c25304a20aca8e0c1ef050546fe23e847f09b5421e1268249210e0a8483c50858f6a09d4350507f893a1a8283bd077210a08f483f50778486092483b51bd807a0ab426880b2a363013c8d851bb809e095404251b987fa1b8420051b784960de28dac2710d8646ce25086a0a33b467418351b1846a00c423151af80a2120c04251ad8716197410b51ab8f6a10028d4c349070e1d3410b51a7871a0e143a78352a34b0d1c1c251a3a33e02c436182b2a34304040ea519f807a02ba8cec865108b24d4422519984a246628cdc16103b9466602781e90469465e00980070002019c22387f3115724cc45547c18fe224dc3e05195873a1c442d05193a3261f0449b87f11112245c1cb867f0e25464e33a867723231c4c1cb918f923624ac44651758f6645d28c6c0790b25462e371850aa2c714cc3d991630b5a12ac2305189928e22228c3c7a9063e1d941cf916f0f9d12e628784950971076e0ed85aca30b115c019516d8d5e45b28b4c5f30e8e1aa48b4518386420d4a8c0c1c105ca06fa8bfc5fb0c3945f60fb8301051d45ee3d984a10b5545e63d786bf09421f2c38d85aaa2ef1ecc2999175894e16928b9c7b322c545c63a186ad07861eea8b7c949111724ec445516d813e0a4a8b5c31b072d45a60fe860ea2cf202c49988baa2cb160c3c15163894e0e2629985ac870f0e2403f8386a2c31cdc35587baa2bf103c23e874d087545764a38944a2b716ac39883aea2b316ac0edc5390a7600ca0ecc1d900f2076a8abc41508c9) (ReplayFast.packedGroup 6 0x4c4e3a092a2a62310ac44d8066a61f23ec49244358d7610d48bf530d86d60d32985c7eb124d4c2612d838ca60f057409d53058e72191c3c053038d2a0eb2980c25f07094bfe3fa885504494bf617e82ff04f208d297dc27b07514106820855920894be632391e98d4e47a297bd1e70f754bd635687baa5e710a42be852d0e8a1512978c7e110194bbe09692d7904a1fa2967c49d0a014a8e35587b8a53b48d41cd529381fe037293fc10903ad497e39d85830efd48fe3fa886b061947fe29985aaa3d310a430451cf8b021dfa8e6c0fd01b9140e3498502a35b103c23151a98fbe1fa28d2c57f0efd468e02492f0a32b1ed496b5193806a4a8a8c3c25b235945ae3d39192a2c7012c97750878bf64b3a78ac4972329251e02791fe83b71ecc0ed493b84b2473a49ac03f239924ce01e91a29257093c843492984b646a2491c05122c524861f39186923f062478a491d8f5a45aa48bc04524fd24562fa929c9227013c949491184be497a487c039247d242e0ae8384920f0f8c8f4490584b646921cdc7ad073518262f98608823b00dc08e462b8bea18aa100c0390401080e01c820283ff00e40ff442d807610b2215c03b085510be01d842e814b00d405240a7806a029a050c0350141028e01a80a2815300d4054412d808a04b2095c045025504c60228130825f01140974129808a04a2090c0370241030602180c0818b010c06240c38086030a064c0430191031e02180c6844f011c1134229808e08a2112c0470449048e01b8122886300ec218420580720812115c0470455047e01b811e88930124224444b8092112a223c049088d113e024844e889b012422648c79276231a479c93b11e51fee4a387fa91f7251c47d4879928e21e23f2c9130fc9229648988a490a7244c429484992262122402c913100923c6489890690d3244c434481192262042460c913118122c648988b08fc7248c3f148af92462412451c9231145214649188509053248c414481d9246207244ec923115d079e44e81e690ff227443f4877913a21da466c8f1119922e647888b89213245448748f5925624a2438c92b10e1232649588c8915324ac47a489b913622a2476c89b1215237644d88dc9187226c46148b5913622d2475c8ed121121ae476886a90ab23b442a484b91da212a3f0c9350fc1228649a88a0912b24d444a4833926a20ca3efc9330fbd213649988ea908324cc426471392421c4a40bc91f0e251ff648e87128ff7245c389468392221a0a0f3c84103cd03de40b80f680cf1ff403347f58ff6019a3f9c7f500cd1fa63f9806680371fa400d47e58fca006a3f3c7e700351f8e3f1801a8fc31f8400d43978f5a0e5a1cfc7ad073d0e663d68398873b1eb41ce47b98f4e1ee23dfc7a70f7d45863d391608b431eac2d0460b8be6182a306c5f30c19183e2f9860ea5bb014496e52df80a24b7a96dc04b25b5106e2ff841aa4df013493752a18bfa4a82963c51d258d49060289240a48b09c492251f3809e47ca8efc25123bd478602791e0815f040c05752058bf648128eec05123b947c637191f087131ecc1c441798f6605e28e8c7b523a1472612891c8a363095c8d851bd820a46f2118c04f046108ce0278232846b013c11a4239809e08e2231c05108c51196028846488c30144230445f80a2117a8abc05122ad1f563d887d4846f013c11b4215807e08522d4c7b30b51169e3d985a687631ed41d845ad8f6616b22d5c7b30b5545e62d79178816b00f405a40b1807a02c20fac60103e9036e02580da81bf012c06f46438bfa190a09ec04d027904fe026813e828701340a14141809a050206ec04b01b9035e02580d681b3012c06c40b3807a02ca05bc03d016d04ee026813a8c3f17ec30f46238bf6188a320c5fd0c8118fe2fe863e8c7b17f431e4213807e084a10dc03f0435085e01f8216843300fc10c4439808210e221bc041086d10f6020843c8877010421d443f808210fa1d4c7b507510eae3da83aa875b1ed41d643af8f6a0eba8b8c7a722e118862fd86208c4b17ec31247cb8f5e1f2a970c04b25c132163d38c84a5a71e9c96952c1807e4b0230ec6b10c394aa635b92a8a4671ecc9195203809e480a8afc04122bd1f7e3ef801aa5e303d4235924ea5df035c04a92ed812e1a82975c067023a206c3fa441788c617fc20b8732a5cb1ccc08c92e4a5d31a64140827f0e664b9e29a853700654b9634c92e4a50f054c01d9286a5cb1a5c04c91f8a5c7436487c835f20394b8607f84f525b54b7e27992dd882a118296dc09701b14b66025804f05f532163d587ad1909478e8f182d8a5af12842d652d58d5207f414752d38f561ea46b752378ee21b542fe865f246d4b460288570a59f180434c821705694b36855860520f94b2e0b181de88371204243841aa59305ec0c38f1ca58f1b54962c49d0a0d4b0e2c78570a58301b40128216a57f411c80a81a31f093fee7fd906b03023d5a3e0c7a70f8118b62fa86cb0ed218b28f2c6a50e7e09bc1f491e48c5b088c31651e58d9e22263d391e48fe31fc444452bd8e7e1a943ddc7a70f754ade2fe92b6a57709d415a485b922a216a95cc1811bf11ef63d387bca2d709bc8b552b78cbe1dbc95052b5852a1a82959c21d06020b4a8f2c7bb128b47944a252b1a26618148944f279e2a3c9c0c0903c9e2b05ec0c38f148f83)) (q (ReplayFast.packedGroup 6 0x4b400b84468e172fbc5b283b518ed145e36a851d093a141c28b87b50f6218ae1ff80d50801145e36a851d093a141c35a92cf0d420bbc28091d90dfe1e7c13184830a2e19c49f1870b0c564f3c1c3470b8fa20ffa315c6d50a3a1ad424e85010a0e476437f879f04c64b3c350809527e601449e588fd0ae607ac0f9871b070e1b5428e86b5093a140428391d90dfe1e7c1318483259e1a8428b867127c60bbc13386450c560ffc1f087d706d60d4c1d98ced19de1cdc3de893d126e23d48c487810e161d7c1cb8c18a7c7014424e93cb074e0e1c9f487550fa24ba420b45178daa147424e85070d6a4b3c35080950a02476437f848304c61e7c02893cb08b2196c9f280f90876136c9fe851727c54ff60ed8273233d4f8e17783ff0fae16d289ad1350bd642729e4c67323e94a6e18f916aa3b31b5428e849d0a0e140496786b50df2097c07e93d327fa4a6c350827327c647643e8863f27914a6e36a851d25354ff636a851d093a141c967825f27a647dc17287d907fd4fee0898128a7f3039c072908aa7a302340614f7981e603a47bc510d88ee11c488653c7806e00ec01c8fd28a2f42141c68079233d1446288805f0a2d4b3e24e851d0daa17f42fd92cf0f3e098c33884830a014b3e39087270bfa180438c851d0d6a12749e586d50dfe4b3c963804b01fa0b9406981bb0a0223f49e893c6a7ab1b5428352cf893a4b3c9ea8506a7ef11dc77353f58bf617fc26f847d08754f5639087270bfa127407e82e527aa035c8d6808f09bd18ae28e849d0daa18ac28052c59db6399c3148eee880703f4172840322c54a6e94d92c4a7e31fd432cc8eb0cb14fae040808307194f9e03d93e6a7a31ad428e86d50fb21f441c393cf27921bfa9e7d1ad00a2098c24186710eaa4fc2315c0510c4e127435a851d0daa4f449e786ff0c8a098c24186710bf6141c9f587b10fae1f4435083870eaa18ac8d693f1882e0d0c312462ba7e6025417783870eaa0144220849d279615cc47e873127e207ac3ad836b06a60ecc9fa862b0f021cec65e462b925a23fc31586cb174d4fd63ad87370f0224b449388ff0fd618ac33987baa7e705741c653f1812a0e1c3d8849d27960f8438d852b0e624b9c97481eb06a60ecc6168c7519e632ec18f87410ed245aa9f5c51d0daa1ad49e786ff0c4e4f44241826327d219c248ad30b0f7923f697385728ec31d8490688fd12294fa624e85070bf601449e58387071a1d5403c815d27d2115c9f593ef8e4a1cc42b953eba7d61c7c39186a1012a0bbc1ff827f27db046401953eb8ae61ca435082ef25d20ffa9f4c3870eaa46b423184df0c4a00ac108919ea79f4f4412f93cf27cf01e41c653cf8df24f4431386b50a3a1b549e793c984be12743d887d10a0e0b949e993d5235a137c14b808f0d42035c9e493d781020e328d6c47d23594f5612f8051093a4f2c22b8453010a05742b9871b0e621cb49ea93d727cb10ec26f53cf84be147435a849d0daa141c17293d3279e47dc1ff53cf8c4e1c8438c93cea7c71a8416e83ff210a0c529f0c1e103fd4f7e1508214a7bb378419c8e54a7b70eec52c53d9a7b20ed41db8a46a7b32d441e08a76a7af1a84283829727a54f5602885fb0c3e1a8439981eb0a0e025497353d18fb21e7c3ca878927a14f4e17280fd06294f4628e86d50d6a1bfc31393cf893a4f1c1728506a79b0f1452353cb808200f426f53c784be014424e83ff080a1ed49e393c90d4247dc1d383a3062a105c0389380a79317fc39684630a0e06ec2b953c784be01f40408315070a4f1613a83cd26ed4f0e1e393c18d5a1efa9dfc27507594ef638e83aea77715f408d93b98a5a151a9dbc101016d4ed60ad8140a767206c41353b18db61a829d7c0f9016d4eb608d833ca757092491453a98e6e1ef29d3c3c7274b1d0497a53a38d4e4e1a9d0c805103d4e7e13d83b0a73b125c25d539ba45223642c348bd917a02929ccc6ab0f7d4e5e36d877708ba18f23a3c1fd0e8e182a9cac31912354e4e1dc891ca7231d043de538f84e20ada9c6c27105f94e2e13886a0a7131b841fb87d4a70f10a4307538586424ba48e85383a4261a82441c86711060dfa9c0d2e9075d4dfe3bb8732a65f1b6c997537d8eaa45fa9bdc08f00654de635687b8a62b1d0c98a537786420eba9bac2110c3d4dce11182d2a6e31ddc31f536f8bea1da448d536d86420eaa9b5c28107594da61e287430f7948e613583bd24714d9e44b881d02394d963fd8936a45748ac0e653638fee203a9b0c08326bf01fc2cd535d8e6e4a8a9adc69f056d4d6618f8398a6af057c0a053558202137a9a9c6bb04294d4612a8236a69f01ec03f81d6a69b05841c651d5a3aa0c329a5c16707314d26190834ea68f1dd43ea5303a6061f52155c2ab0d414d160ad813aa687206c3f9534184221af4312533f8a5a151299ec27507514cee1908732865f232447a891b0a8e0cbc3c153398d4a1cfc3dc5337812a037a99ac27523a14cce048919ea663082415953238ede4c8a997c45d0a014cb62098436a657099c1cf5329913a22fa991c65d0c8318f432086850dba48149918230a64f19142bd877e90c321843dd5325919a2502991c1e90c3d4c86207845ea63f1eec91a8398a63b1a9c2be87450a5a10a42a284b7263722dc46553198276009c06f531784ae08c298ac3c50f75) (q (ReplayFast.packedGroup 6 0x191c530552d8c0a38c2a95c1490255548e452882aa78f05941c750878f920f4c2fd86012a3a549424595030ef2166c03f82170b2215340b2815f028a548c3608ef11d3a17fc2fd843b278e1a5c2fe8285049e421c27182a31c721474230952b08ea54b4a97d5271d0154b602480451bdd54ae1278ecf1cf20124237952781e248fa843d0870d3214a437e84e7056a02c40478e391d02386c6fa8db901e24762a92d5032a4a549ca94877d0ef20f4c3e483871d3954a63e48ef0aa4f1bdca8e55258f923baa69ec5fb0bfa34f43238d3aaa471b041e9951d210e540c3bc85fb0bfa18040fc92cb03be020403f815b042e19c43e495211dd616042c18d3d17ea34ec3239500aa431c843968572aa3b540c3bc83d30bf617f4360951d03f253fca7992cb03be020403f86710f923bc4a8fceeb0efa3a72a8ec7c92a37544c71c5519951e191c5465517819a141aa8ac5fd0c0208d2a89c5eb1dc5544671c950f9dc617b477555038f92540aa86c6810b41542e2fd860104ba085aa84ce310a8638daa83c5fb0bfe10ea843c07100f60414085908692b323ac3fa495592aa256404255058992121421c550387a21f6c3eb8a91076630b434b872d0bfa33b467a8c7507ce48344a4888b26b205ac2d58cd4aa0339546f083351d4153fe038807303bd53f619a8e52873325244458398a9f738e42f48eeaa9f3390c3028e9083f307e40b0807103bd53de0828528a9eb177458f4d1f8bc6347a93dc25b042d0c763e6927d24f509b67138e21066a370a110c30f07fd07e6a79944483cf09b411081f9063a079aa79c07b020e040484354f180f6077aa77c3e10fa953b63a887caa6eb1d549ba4c818ba617046404c7f98fe171c6415225890648923fcc7f90b0953ae342868d05f953a623684070a86112c2c394e791622362a72c1f1065553461aa94d129c71af48bf541f82be507aa70c15f0ace12042cb522584ae4892a6fc40f0875537625385068ad715ac2b68732a9b720eca6cc81b0239535e41e81d0a9ab180c21d54d384aa08d2a68c1e90425533e081919ea99b0b2c86c54cb864e09fc1d454c98c864c5c31e54c78c4a09748bf54c58206042c26f54c38f121e54399535582124d52376c6f50dda1a82a60c04d00960712a5fd22d297b52ec1d8522d8e6248b2a5dc69f04fe0a040ed54b9820e4b2aa29c26302c2514aa5bc49d0a3a4cbaa5ac25b043552ce35a86fea9631b7c90c54af8f724c2c3bf54ad88ba4e5ca5285790c8649bc12b802d046152ae0ae814091f723ec49b522da45a16b2a54c5330add529e1049182a94b11743bb856ea5071fdc94145778aee1a7c1d854a3883a1822a50c89312a247d2a4fc4a10711527612c8314a937200c050549991e61dfaa4bc32506a521be4378926a92b47d433d8396a92721c447a891b067a14fc3c154918efa15123fec9090ff923e625d88b911f1523e12e821aa91b098c1c6530d894212ac21c460b929a252c47b88f50c161e040fb930ca9171c941d7548984221af415948f391e6249aa43d15d23e9521639187a4a9071d0c1dc87baa6eb1af49ba53858f6a4e12a40c7410f7151fe08a81170f171e5c3c58732a8fb00b4013813511f951ee072819303994ec6231845f238a4ec2a3cc13f28ef045c08a8732a8eb023c07c919f01624ffc06b9473893a1b8ca1f5471888e205645a8814913b03a40518803113a13ac223546f84f208bc36e82f8a8bb51743f4546d8a861396087812089bb139434584dca8d7136426386a0a8d30c8c1c25467864e09fc1d75465823a0de44438820a8c711a4203811f177a10aaa30c84b114d00961318024a8bf18a411348578c52089c22688b510ad41fe21d84370d7641faa2ec825108204a4112818f057a035aa2dc03501de1fa2308c48909ea1a84265c611099610e2a2cc6350aca118aa2bc0eb006a011408787f310365152913c16101f63062012c025003e05949135455830e047aa29c79f071d5146088817b023d07ee0fd842ea89f1d54312544d890618e435a907f08c1512e45a882e8a13150c203842a8a07140c28454498db21f52a15c7f510d60c22421d42b1085511e03f8598802b04a400a8224a88b05840ef54438486464aa20c07d03bd50fe361938a977b226c4114bad975a16f42e28bae975b2ef42df8baca87b0584482543b82024b2aa1cc46f0fed50de345869f056550d636087530f95134626084d10d4150ce0a9810f0ab204b2a18c05b00ba1df41bd542f89f2036aa16c8ff0ff950ae4208226a853043c08f542783da085aa12c617042d508e1288230900f018c02f806503fe212c41088072843047400780a0a743018c02f8011002a4e82a0fc567027d50763d1859aa8371e8c1c553a181424e8408f54198c3210eaa0bc4c9086d50560888181023d504e3bb8572a823196c230540f90962082a06c35f03c208a2a05c40f235a197421d540980f214a2a03c11d276604aaa02c40f086d031604480c4a807044c0ba812b105220d2a00c61508754ffe04780f901b11f3e3d693fd1212223c4a687cea7fb1c2438793e9a3ea45be8b78396a7cb024408280b0a7c7129c2d65185a5ce23f42b7813923094f3e12c8216a797096c10a52cf820e466a8ecc19902924f44089880f105204aa8adc1e1040608a430186270ce13066020915a802f48a4033882b116a) (ReplayFast.packedGroup 6 0x252c30588f711ea246c353860d0efe14f4205842a92272a6c0248913049639c40bf8e0095373abc0bf8e1092270554495817f1ce2244c755492b82aa380470789138076549a136c5fb0bfa09b454d920b02461b0438c81f912262a6c34c872f069e345c15c8103259624aa68bc5fb0c024f3a54dc5fb0d821c640fc891304da1cbc091834f0d321804159935f042d24ae3978719069e389c7158e3d1bf2370c0c1833324ad09b62ff85fb0d821c640fc891312ce048c34c872f0c02020c136892b05660d3c10b492b8916123c04185fb0c022f5471e892b27be2a6a495ce2b1c4e1cbc38c834d1c420cc46fc8dc30306495a136c913091612042478467010617fc2fd86c10e3207e44b381230d2e1cbc30084b109be0d3c10b8bd51c6238cc1368e21080e38f4142892b0c0a0814a30842c97ab0204a204b8381ea039c6db4967890e10ea489c6c10e3207e43e585fb0bfa18042ff828517062f5c21d807d0102020c233848509122f54489843d096213540ef896697ab17fc2fd8b830876020403e812317aa077c7134bd58d8207e438c87cb170617ec2ff843d087616bc03e808109121cbc34c83a903be38dc71e8bd51bf130462fd85ff2ac12f5e34c85fb0bfe558415b4bd58efa25a466a816b18e92eae1fd87d497074f5c09186c10e3207e439785fb0bfa180437c83110dfa0c4c18782331756077c0ad834f042e2e0c7448e991d2237347508e430a8653e419c8bf897071cbc38c834f0bf6303c5c18e511dde3b4c7338df30c0a0d7c5ea4b8398222e0c5eb8e6106be37b2608c77d29e6160c7358df706be2f42607cc0f1ba20cc46e24c0f86660cd47234b838bfa2fec5eb8c111706150c1118dc6975718042fe82330d2e17ec7138e371c6238f471a90b31c46056401d824f0efa011c60793df042e361c26f832d01de12d49148d1717562214111837a981f38ac713872f0bf61c64710834d0662303a9ebc6c10d3207e415981230e321cbc2fd8601069e085c03d807f03be389c7158dc32a120ccc5f053679d6617b475b412382462ac62fe85fb04c64f5c33841238d821a640fc85fd0c02470c0914947899e02c2091c6c10d3207e438c87cb2ac6251c71581230d1e388c55886fd099e041471280b11bf2023c6e18dab05f6060c1608a5295631b040fc871902461a3c3979366928f07e45588946a6cf1bfc1509552a4af17ec2fe953114c92b5e12482431c7d2b4e01d80391c912b4623c84751da12b2e0f09256956325a44b5c96b031205fc6e0496b9ba205ec70349698bf617f4a8c8a90928f1b0434c81f9050a1edc76089470dfa0acca948e1f065a37840c18111029e4d9caa8494783f23b0409186c10d321a3c2fe8601050a1edc37f825f0542251c72a8e6b047a07844b4817f1c3d25a6545955902ca0e3c19681ff108e225c1e541238d8207e434c95630d2e17f4300828505720adc12d95290dfa0c3c19682330246137c1c68a9b028a0594aaa89691bc23b5c7779559156125a6ab28acb01e611e42f68ed31cce367c0238243096a464a091c6010d8207e434c82b904b617f4ab182b7061e08cca94832d0dfa1a5c2fd85ff050a193c25893f50876119c24389672aaa048cab38acb2a96053c32889690bda160c6ce8e6512d6510a4b4c5fd258a399c6cf89692885259e7158e3d1b0e370c71a8e231c6e00d40c680ef0152011c12181532509193e2fd85ff0879048eaaa95671596552c01b814f0246207c40d864f0ca303ac0798d9c8c9f17ec2fe865115a6259c568864f245119463288ad712d6192c91446518c8e19444b487f2959754945655567aab22a2aab2d55f1bb23b446ce8e65029e11d40758047048650863fb87f310062a7640d9420953717ec2fe8e2b1c7a361c6e18e351c62063425a8a9d1536191c54c556382c2077c0838101056d558626a843c9a7b34f469f555f806e00ec6ea5555aaaa364c0c38dd0aaab0624aaa555d804201a4058555b84be0e32aaccee70bda3bbaaabc08f01b5470e8e18234aaab062c6c0555386a60e1a72bce571d0a08fc7354e57849a090c72b55519d8206241e5554faa9a38dc2f38e34aa9b17ac2f48ee0aa97376c2f68dd8aa9351f40425547905604aaaa2ce3102f6383a6dfcdd70ab236fa843c0eb0116421aaa1c07b00f20e3a683c15b1a0b06dc0ea4d039a0e34143238d02aa8304ac9488584aa7f038c9144c0f8c0a303aa9eca81150a10a4546550390160302843c0a11002073a4f3c37114d107e61e986c12a06421c4f381f92a7a53cc3e48e38a9ff11ac3f954f38ef217ec2fe860129fe53cc0ef808100fe085c338950117cd54f684395030bf617f4a9cd53919b907e684385fd03f23372a9dc4852a0d07e64f386c107a607e4a8187792a6a38f484385fb2a73191c66d55358bf617f4131867101020e3aa94c5fb0c0249eaa92c5fb0bfa2b243238ac69563150c55849e793ce421ca8185fb0bfa336c66e86472a51279e84395030ef217ec2fe86c113ce19c424684890f9217ec34b84db19b6325465a84291da9279e130826304765494a81908707a60a1437b89e313ce2f9ca9a953786e2309aa9ace991d2a39b40ab84772a4d5496a8187790bfa17ec2479534aa3b009c0584dfd9c0637f419a8dc0a10f540c3bc85fb0bfa5474a92848b210e54d69af8670aa6713e4230553194c6)))) (q (q (ReplayFast.packedGroup 6 0x8c00e802d005e23f42314929ac0a1e7c49456098c7208d2494d605070608ec00e802d1cea44241248243218643644948213042e538c11a82310d7a09c4b0495d2ac0b08ec7ef934d2c0a4222a6dd4db039d582e49a85572039582615b84c50c755816b019105126a4074030805d0bd2581441c8825126a407408685572b11581e11890d8ac0b074c0e881872b623cfab01c23b2c0305941c655ff80ca08ec2038447089610ac313850f0ce2123488141fb80ca0184a36854303f557f626a8f3f2bf70604ae655f9a1fe57de244843aabeb120c23154e38426538c10b55f383023cfcaf8c1012bdf135405855e7aa4a3cfaaf0c1650f46123c2cb4935847624d487c815d2bc20e12af1c023003a121492e55258962536608080b0926b3f7c829823b005a00bc1208247049e43648619109046a18e4880941921fe24d40af815b220a42240bd855329b124d61279109047600b412090d9046a18e4880802f048e430c7388e750c6e51dca92941921fe101c19686271fbe0194030810d126a44142a18121103222ac2a9844a926b00bc12390c3049e44247388e75047600b412090d9046a18dca3b9525283243fc3a7836b022a24d4142863922023f7c829848f0b2e578caf3817b211157b61c5878f2bd71e6ca3b55e7847600b47388e750a9a536487c95e107161dc4a3b87990e9a442410b8249218553667ef806500c208ec086802d1ce239d41208247049e43648619109046a18e431b8627220251dc203952508960cb4a6c88aca3af04748eb81ccabc7008c00e80852ade03ec0848f3f1f16440c27588bcabc30574af08117047639c473a95e721b208f4af190c2abcf0574af391092bc2045411d8e711cea18dcaee91a6ab7356e47c555e98202467aaf3d5e1022e08ec7388e750492093c86190f902ba578e1a1876f0719578611d802d2bc2442412195daabc30cb47ef806500c208ec08680271ce239d4af194770eaa1d3caf08670abcb03647c555e3822a08ec38a834f02ba1e341c655e180fa120c246848f09124404881910521fe150c090881f114a142425884b52bbf02c479f55dd822e00b4a3b83432849576e11a90d8abb3064c82955d78a86575621b90feaba7103c23e8436aba3133429455cf81de12d405155cd8116028aae5c7752ad157262358446a4cb05240c892650255571e1318084ab8b42240cb8b0aab8703ec0ee55c1910e20b2adfd10309f23e2aadec255070956ee04480e3018556e617890fcab6f51dc09e55b58902117aad9c83b03a556c67388e75031e0664ad7d4751f1556b604780f9016156ae27384f92202101cad4c55d088d569e9ff83f52aad569612e91aeab47065c82955a184c60e3aacfc013014550e60249438ab3b0074011808486870d241a18732ab3711ac2748512953b498c54e559980f2565e03e859aaa871e84aa192caab2b122c0848528ab27104421c559189aa10daac7c7710ede118a988c049080e4c42ac6c343042d562e1318670ab130674a9555878db618faa28c14f28a1561604880930d41560e30c8438ab0313b40cf80c2a8331224a0c557f85960302abec4eb018555ee0d182c1018155e60d193d0aaef01fc0a041f9806e07e2abac03702a611dc0fc5573836a51d2520c4070c521122052c089096a029251bca35146e175c520557181f2467aab7c03d0202021245ec47101d212d404488bd0a2955b627a84fb0d4155ae2348407088e10ac45088acaad31b7c3ea55678e6e1eeaa1ac3d3286913fe27e84ff0d410ba616f82e90d415596233807d113e142425880b0aac715640955551820a130404980b2aa97044419a811c8be309042f85531890618e496e55258c2e0d529d5c039029a011423d93aaaa33047c9448584aa131f243ee54f3848e0d741bc518d80fa4632a3dc02901ad518611e81e1040500164589229000a111aa21c09505be036aa20c1cf23ae047a9fac03b08e648a29ebc485282d3be604680c0923f247c77c817f1e01048e3ed8122a79f097c485535f8bd23bba952d3dd1d814a7e6fb8a5895a31a645685257a4ae31e461883e51629495e94f83e707d62bca905cc6f07ce309a6fbcc0f1c863a2419c8dcc97af03946db4ad7aac60d3a568c2b91a2e0ada54dc33117d125a6455844891330ccc0a8811c912f051c08781288be30d6c1bc440b95a23b5c2388ee687972b5c9528e54872b0ce49f0426d82ae053c6ed41f9a452207c08f412383f20a143db812304da0e5454d889717ae102c0aa85f112d23a1470f824b01e237dc1e58899112a21a441d830728f6073415e8dbd031e42ce07c808f01ad37de1998de097af07e44b5489783f209b44b58123072a102c18888969537048c360871903f21a6439782b9056e24ae1a78d16922700fc01e82b8912f07e41ca826d02460a143db89690bf618047608e1f112e085c72a833114b1225e760872f0bf6180438c832d069a0f2c9ef88991b4a2014306c0eb0c17022c05045f192d23b02205c9691d410e5613681230d821c640fc87cb0d3217ec2fe82850f6e191437b87d70df20acc5eb81f72a1609743388467091e120c1ca8e891d323a5470185ed02fe2a2a1cac72f0d320ebc2f885fb0bfa1c64489840b072a3804125895f1255102e9b38a8a872b0cb41e58a91151a29dc5478a95112e1d6c39c87ad07260e5490688a3129a) (ReplayFast.packedGroup 6 0x44142a1960d0c06185c109961121f2584c30986030a86120c0a38045006e07ec0868027005e39c473a961b0862227c450889b104a23543f9882328da587414d80b12762153409683710b0d587679f82b701de038c1389103285e3e2ab0dc027096202c479f84b52c05584e2a18147008a00dc0fd810d004603843f48067245207e441288dd1136207c218946d2c2e42240c38f3f020a56c488181290bda0dc42c556118c06120c0a38045006e07ec08680232c22019c0fc889b086212c4b0996172c335854844561780f255bc0848f3f096a440ab0ac17b20a5584e0a381fb004e00748d780b102c23cfca2b9088ac23120c00e802f01c246bc0b090892c1f03cc07291031f1613e4a084617ac1a185c3018fdf0cba4404a7490ff0a86051c022803703f6009c00e832d064a0844a36834f103e2294914843101c212c48d780b302c23cfc0759088ac1b197488094e921fe120c7ef8147008a049401b81fb021a00b410b832d064a51b440c881f104a48a4b0691c70c724b8c2ab812cac1b007407091af005a085c241802f1ce239d40b08383211219c407980e50c6a440c7c5834309f214dc22f465d9fbe00bcb05865d220a02f48c355ff81de440a05ec559028e011401b81fb021a009c01684070a86548ca36832d042e180c217889f114222ac41280bd0fe5548e2ac804503f604340138819103e22ac4129229017b111cab180e109ce02f449ac18f2bc91976b0589351fbe051c022803703f600b47388e75091e53a487f84072b721fa432e88ab042e0c94a9191c7069e189c3a7844b0a9a1642adcc1250046007401680e1010a05940b190f925c642241ae823101ca56e232ec407028e0114092803703f600b43f488ab2c1a197411a95ff25c5197624786270cba112c2a68596ac1b04940b292e30cb608d2b05c46929d243fa49acfdf028e00dc49a91050aba123c02281fb021a008c00e812d105648a4070808502c6422407996038dee440aacfd44b0895548e192848f004e008c00e802d0f4657841a4867125ce4dfaa74c02f283124d6016802f126a461ea0c90fe926b50cc413881b028e53a4a368603065a085a1bbc147008a07ec013848d0912440c87f945b2aca3cfa0fdc02d0476019449a901d03f643e4123824f218644241bb8483091e1224880910521fe3f7c8c3832d06da085c30194e886ef07ec87c824121b208ec0168377046953a62a184072866548c2174377805e07ec87c82472186093c884941921fe3f7c12090d9126a407403086270c724404acf9105230e15641bb94e8ab3f00bc0fd90f9048e430c1279109283243fc12090d90c724404203802d0476580c10b865d0c4e16440fd90f9049e442412390c3005a08ec10b86130426090486c8935203a0194030810d00461534225959f116a0adc417905302560644844960582c655bab01c02f03f643e412390c3049e4424a0c90ff1fbe090486c8935203a0cb4192834f238e1c5438d874f0c7244048c391050af21642acfc02d04e208c2494c29b28d602c2319c6330dae08ca10fc6190ce107ee49a901d047600bc494910103f60cb4192821f1fbe567c1a9941921fe461c88281652bff1e8c1c65187880e0194030918728da150c301881f114a10baacfcfdf043e07ec192832d1252440449a901d047600bc1a4959eabf3189c11a559f8eaa57dc87f9187220a05948d351878ab20194030946d0a86206440f88231156229446e85850b0e1de4aff421f847600b488482492186087c10a86b7126a4074494910103f60cb4016918722120924861823b0486436411891e11fbe08d43b7821f042a580c8828271056e4d3484495b1126a4074030810d005e39c473a9563104e441c40d946b28da10f487f421f805a24a48c38715043e4c8e358917e843f442412490c303f608440168929230e08ec12190d9046a1dbc1c6802d125208ec884824321b208d431381fb126a3f7c1969101203a0194030805d021a00bc040807902ca058421b9105211212c42ac821f1e7e061c08e8819103e22ac402959f0895087e013919e83f724a411d802d005e39c473a960503f64424124824321864364109821729c608d411891e10d7a4c8c138838b056e1a8404084c5086d07eeb028929220224d480e8065047600b4017941b220a15640fd86032bf208d486c823d2186506487f84071fbe150c217889f11562094225821f286557e6991838683f724d480e823b005a00bc10b90c3047a436411a86271fbe07ecafc541b82ca506a0fdc40700ca156422588ad103622840fd5605925200b438a91870f320e1a8c3c23b2212090c86c823523c218f2494c23b005a58148c391090492430c494874d0e9e085a494c23b005a461c884824321b208c412490c31252582c109821729c61af4138847d2ba60adc056959cac173f7cb02823b005a461c884824321b208d43b782310492430c49487791ce239d419683430a6e414cb0587a12209582e49a901d00ca0184b05847d08fe43fc881854328da208c46e85e70b15582e49a901d00c2017411d810d005e567422f84e7019e3e2cabc880f103a51b4090811d21fe575c0c0910709aa3cfa8c3c9292c0a1de449a901d00ca018411d801d005a00bc3c684830f46582488290d91fbe08f4861941921fe150cb069187065a51b441188dd2c16161ab06c935004e)) (q (ReplayFast.packedGroup 6 0x18ce3bc81fb021a587a30ac0a506ee1e7c7ef90c321f20d2c19a8a5c85773f7c1bb91c71e7e489c3198797220a054ca2a810d023e207c38a81fb005e2274a0882bb03f255d49fa846d220643fc880861508be147421c42bbab3a44140a980eb01de038c84491031f16056c0b0962305764402a2ac1fb021a119c24695ff03f1504679f922706ee3f7c3198797220a1c54011801d2a9222760868153023e207c8e381fb005e0384aba93f5220643fc30a852708711e5e8e381fb021a008c00e802f091e1e5ca0090ff113a40740a3811f10322094a0880850b2e03842a681f908e2440c3099589211150460a381fb02c6583c844910108d2515a44ec48f238e07ec0868023003a057c04280e1113a07e423494e122012276829808b003a123c011815f010a018c0a78151211243e4309961701f657848818f8b0a9a159c8808407113918ce7ef8e711cea18cc0a3815302a2407488290f928aa51da319cf3f244e0ddc7ef810d00460074017811f2baa038407580ef01c642248818f8b091a184c042910502b6058415d910109f25044b1142bba03a20644128037021a009c016802f1ce239d4ab194330576063c971840701b2035c31982ed2c4b184487f56238046007401784f928fa117aaeacf3f244e0ddc0868fdf238e07ec01781f908ce588c258962508e65752b12cfdf06ee3cfc91396230962471c08681fb03f2119c08f8819104a00bc88295d508ce04340178e711cea11a4238910122065164309947721124074b0695890a9a5782212c4b108ce180c212843921fd588e086811f103e2014051808b20a5504631a8460a44f471c1bb80a521863f7c01b81fb021a008c0179411220a054c2a190ff220e122421b84b10992440c077847724521fcc3fb881f24c622fc08e80a3066a022487c8f8b244e42242f6851aa8230ddc05290c31fbe50448835621a8ee586e2b48596a823123c7388e752c3640740af9410ac3707ec08681472c361de4b0fc7a321f20cd408e961d9042221c1bf561b828e123c01b810d2c264224075961b023a0cb419a90f902ca5682b0dc045091e07ec086802f1032207c41292292c36583c880846908d643fca0b9102ac37584c84485970a9a5622b09c1630b350dde7ef83772c32584c79f818120a5584e0138023020202c4aee91050a8643fcb02c4d5220d57762479604ab5f041426793e51265518e2a195d709aa43fa1bbcfdf06ee58628e5c779070d44362a6952a86ef3f7c1bb80a52186443482942bb88da548a158c2b10d1a0aea886c935203a051c0fd80270046060479f91072ade04048cf80b1099e57cc0b18161050a12c488190ff220a43e4886833528da207c42488a503fe006421549358046414c0bd818121123cfc0ad956e86ef01f42338483091a123c24491012206441487f815306ee40748c3961886ef123c8828153091243fc2419101080e1234881846700fa0434013855906ee22ac41295c92ac6139c2758934a30f00dc0fd80271ce239d482981811e7e55cc0588f8b0962584a052cfdf006e07ec01380231ce239d4052901d20a6472c8c3908902b656bcaee946303023cfc883956f020255cc05884cf2be6120c7c584b1220643fc880961381d24c42aeec15b005e39c473a941921fe150c882947f29d3123c2cd54639fbe029480e95af238e461c844815b239607ec086802700460074a7481f921fe038404291af091a4404881946301de12c4aef55af9ce239d40a98151220a43e4aee94558ad257828e3c02d2c25461e01791871fbe029480e905302f6053c8e581fb021a008c00e802d1ce239d4a2a91c722061234042815f026644142a1961303f203ac07295af1e7d584e02480472202582486c51c7814a40748298fdf01e65844882815f091e471ab08c0f302f6053c0869610a8ab3f7c052901d20a605ec0a791cb021a01f403c80e128aa440c8e391052c23150c2f6960b832e51028e3cfdf029e029480e8e711cea51fc8e581151fbe00dc0fd802d29c2165c880854d0ad20124a3b95dd0fd250948e384e91156189c226545581c201e403e905302f6053c0fd810d1ce239d407f8f8b008607e42a19105282351fc2cd51cb814a4074233960b220253a487f8473220a057c32ec5670b2502967ef81fb021a009c00e802f024a051c32e9101090653a487f80a508e611c488291030c2642248e591af02ca583c416885528223e2c27c846101b6189c31c82bd21b24b8c1155411828e11cc882801d021a11c488184830c2642248e591af2c1e20ac408882700be39c473a86171e7e5044273957920a55046241802d005e118431894110a52085414d84d08c2f022430b51cb833a11c4881805f028e03fc0828f8b1e7e061c04486171076203441381cf01861714ac44617830e017c931881b0146108ca2a461382c60424ace40a58cba4404a7490ff09063f7c0a38045006e07ec011802d005e184ca2c861700f203843f487f7104a200cb08960d211255bc08480fb1e7e440c7c580a5050a084c10a8325239558460138023003a00b47388e750f46578497383430715185e2418147008a00dc0fd801d005a00bc8d7816521f2583c416882b110e48a4adc8617042e0cb41bc560f82c642240b2960d821a04940ce9589025215348d892e28c2f058c84484832c1d184e32e910129d243fc2418fdf005a) (q (ReplayFast.packedGroup 6 0x11ec15d8fdf006e07ec016861522021564b0a9089017a43fc26180e1020203ec08494390fd23cfc7c59103101e22ac27580c5089a0af43149606817b142488280a5221211ec15d8fdf006e101c05e9523218651b4196833521f205841c244c3814a4424284910508f60aec7ef81fb005e130c88195e3090a058487c877d220e1324aeb84390b0e180c32c88da913b133405844c3814a4424284910505763f7c013889d09864d8e79f84d3abde441a261c0a522121424882816121f21df4040804508f60aec7ef803703f60434016802f1ce239d4077945b2452441c41288d9025a161c913835d2bae478411890fd0986134c17586a0913b011423d81fb004e441caf78f3f28b6209448b882f831e075230ad01d014a4424284910508f60aec7ef81fb0c2a11fc23e910321fe150c2ab882e886310c419686030c0a085c861482f808a00dc7388e750bce16143fc88d301de03a4412889c8c2b407402280a522121424882847b05763f7c01b81fb004e008c00e802d0c2a1534b0a908911fa1ddc11a9363105a20ac417888724522374070808502c2489c87c94310efa046c2c3536385763f7c9fa89168c2b40749b1861527eb069c8295363805e117c02280a522121424882847b05763f7c01b81fb004e008c00e882b105e48a446e80e1010a155c9b1910309f23e2c0718f3f0162133c883536388f603cc2f390890b1205843be90f892a7440c319c0e91f15185680e8509220a0aec08685570255142615d80a522123f7c01b81fb021a00b40178e711cea1424844861522021204319910301e611e44a98935030e407479f80452b621fa44058825025604a42a6845f08c6139c36d936304620af40638f8b01aa51d29b1d2e30c7e05943c7859692a702948848633220611e4284908901e61854880848105763f7c01b81fb005e504422f84e727ea40740af90532b3a254c7c580432bb24d8c9e853f5806e07ec07993f4a82303cc2b3901d27eb17ac9fa4953a11203cc7ef803703f603342f595a312a6471a9fac045033a471e914883f039d18ce30a91010902142484480a51fbe009c011801d005e471c31980ff09f2021422f846101b6057c0b285650dba407487c863f05e243f41ae8a688c67142430a91010576029488490891f160394aec8043005e009c7ef91c7090207ec883863308ea505c87f4633806e48aa30ac50921120aec05291091fbe00dc0fd86152206122c319901d02be414cace80e101fe50e47c5880f2bb2456e27893d08c67009c7ef85092112185488191c709160aec052910903f60434011801d005a39c473a819d0c66038407595b901ca021479f81291f160594416882721f2215440d811d065a0cd486191bd04260a6cab69557057a4fd4179915aa7eb122c26885288c6714248448615220606740138fdf0c66471e0c38f3f220e228e08289468c2b228c30a515ba1b218a411548a39ce239d4451901d0272164456bc7930f0e51da451c18f00920294884846f1fbe00dc15d81fb0a12422407987e9104a157448b4633809207ec052910908de0aec7ef80370a1248ac84446158a12422482985eb2b89184e40780c28a1318548808613203a011405291090a12440c23c816305763f7c01b81fb1ce239d42ae84e90c66121c87f8407088e22ac45a87e928b620bc074889d9e7e245c7c5818f28e918ce274855d008a07ec011801d2ade021479f80e101f6516c8cb8f8b101606bcabe46158c26407402280a522121424881847902c60aec0fd8023003a1204ab780851e7e038407d945b1f16202c04481af09da030a309c1630c264404240865c8c27414c05291090a12440c0b182bb1fbe00dc0fd8023003a00bc1a490ff090e24d4ab780851e7e038404594391006028c2588436869301248298479006e07ec1a48f3f0887060404580ef250a573a1a4d05302c600dc0fd8e711cea040427481d72ae6063c7c580e92872203c9e842bb814a44247ef802d028a018c0a7814702a60544844901d220a43e408b905305763cfc0c0808b088643fc26c9101080e0d2488185098916184a26cce711cea12042b383772bd6165a221c02f1ce239d4243837728ee10ec3aa95ec86ef1e3cb0d43499ce239d425a95cf1006228c21686030c0a430c10b83430f1e15a42c842bb9fbe051c80e811502a243e40a99105029e42240318145014a44240138023005a55bc24084870916440487f9103080e13a4a9282bb115a228421686030c0a430c8838217042a536426c834905362b5a15dc40714821124afc90d8814b3f7c01182bb014a053c0a990892bba4412052c2bb06ee02948618fdf0c2a1424882848f0b36008caee9089091e471c01b81fb021a00b40af8165203a43e419a811d1032207c410880b104a210442488872c1a53cc88090fd0c662274adc823124520af41788f8b2bb2031c2218916913b043408e8819104a4224ad881288c674364971915a8a13185415d91c706ee3f7c0fd810d003a00bc3cb811f1032207c42088a50c662274258960521fe11cc9fa8509086210ac88086030032120c8d792250ce24364313822704520af4913908901ca03cc7c5910309f2555a913c15b02c24b8a44ecfdf06ee471c15d802f0f2e5474319c1fb021a038408295752205185615d8377014a430c7ef802f0c2a18cc88287978a8643fc88384892b21) (ReplayFast.packedGroup 6 0x36c29486d70d6a130435082ef0381130e15d9103008a052408681912a5620ac0e58f8b003a020c0fd802f026643fc01d922908d211d4880910909f2198423042bb808a052408681912a5620ac15d882724c6007404181fb005e03cc883843121fe564479f84c3086d10c601d84712451072e0e582bb82f63f7a0e5c10d011a03940a4819123b2500c2df9264826b139c22f4133805e4f5c88340bd89020212052c08d2af9008e233847908d644248808e711cea11c423b90ff220a5004a2c8732803b07ec0868027004600747ef8037014a442415d8509220a11ec05e9053039604cc0ad813522060424af1808521fe11fc2a1910100924c440fc84b10302577a09ac0bd0266056c28491051fbe04d42a190ff0862012402191011f1611f430ac0fb2b3910c60138fdf20a604cc2849105026a150c87f91072be6072c052910908f60aec01b81fb005e1fcc931843100fa0404aeb8f3f098712c4ae644319fbe043401380bd20a604cc2849105026a150c87f91072be60aec052910908f607ec0e580372452207c08e832d0fe6498c01695ef1e7e022c05082850426430c19a890b21f110ae0d4957c826b04cc0e580bd20a602948848509220a11ec15d8fdf006e07ec0868027005a39c473a8135126a060403e8f3f220e5364ab995ef09623e2c87f804324521fcc40f88a10862048209ac0bd0266056c0e580a522121424882847b05763f7c0fd810d004e008c00e81f9023e01240218007001a207c8808f8b100a229407d808508fa43fcae795e7085504ce0e59053014a4424284910505763f7c8448133220604d4b0890fe826b17b4829817b021a582c2f6905302f600dc0fd84c308fa4404a1c883d0269130e88385ed20a605ec01795d728c612c479f808b0146498c41d8135832e073a099cfdf017a414c844817b039602948848509220a11ec15d803703f6043401781331e7e022c30a8485026a1fcc0fc92630986575a09ac023003a00bc024804322023e2c27c80ff08be04d40424615839602948848509220a11ec15d8fdf03f6043487f854312c607e2099cfdf017a414c844817b039602948848509220a11ec15d81fb021a009c011801d020a185487f854303f2012402191011f1611fc27c80850266036230ac10525c5072e05e8509220a3f7c01781cb0a8643fc8838615211203cc07591031e7e1214a31461581c2009c0ad95e32bde18520e5c1cb2202038405e80a522121424882847b05763f7c0868023003a18cc042893502ba43e43be85530b0d18ce05e86330396440405e9053014a4424284910508f60aec7ef8027005a121487f840711823cfcab288ab244e4fd422552278a1244140e589538aa64402460c0e101d6038ca0a90891f1620640da80d91156139c2a984468c6739c473a910301e603bc07490891e7e55cc7c541cb81c202f428491051fbe009c0178659039604d409c959d08fe114c88180d90c6519662a190ff220e11f4ae9946309921856aff8f3e839702f482982bb1fbe04347388e750396047ca289415126a422479f957308fe254a0e5c0e1017a02948848509220a11ec15d8023003a208c46e81cb21fe11f4042815d02b643e4844877d0bd2162a0e5d0530a1244147ef802f03964224b0880e522063e2c269c47f09f2117a0e5c81f118202f40708509220a009c0ad959d08fe440c07780e90bce3cfc7c59525036a4ffc2738510817b02948848509220a11ec15d8fdf03f6043480e8045017a134c87f854303f2155c08f882311ba2064412847b0b0e245c2c287790efa072c87c934d2111134e05e901d014a4424284910505763f7c086855709a6422430a811f103220940ce89168c2b11ec91386590c29489e022803703f6121488180f30bda4a0a32cd10708f600dc0fd802f2bae518c25884c91e7e440c07585ed287222fc28d4615a20e11ec2ab8045006e07ec086802f220211f4ae9946309923cfc88180eb244e17b491490f9103e236408e8589065a472a269c0270c2a3cfc08084d28c2b1964880847d017a407402280a522121424882847b05763f7c01b81fb021a00bc91390f902c2567407080fb0fe607e47c592630c29489e880847d08f600dc0fd810d005e1df42c395d70876180c9139103251313248835227808a03bc9f84587823e4a242c34659817a407402280a522121424882847b05763f7c0fd810d004e00bc32c92272866209c412881b023e441caf78f3f28b6440c24284c92bad489e7ef80a522120aec2849105203a011405e865908f600dc0fd802d27ea4bac79f92271f164b8c88184eb01d21134a08c8b500cd4b8e013889ca44f00b4052910927ea02f480e8509220a11ec15d8fdf021a504486c92e3244e0d8c87e838503720cb49ff811d09ce2064455844ca823029480e8441005a478411a823105e218f487e876f06ba4d3487c52eb805a029488493f5017a4074284910505763f7c9758231282203bc07191031f16578c178816121fa0d7487c5411808a196423d803703f6009c3f488ab104a113448b84e7031e06bcaf252eb817a407402280a522121424882847b05763f7c01b81fb021a4b8c91395e3070a440c19680ef25d54fd631386292bb5196623d803703f60434017807d01c2040407d943903f23cfc7c588030c2b575c04484c38962028a05ed01d008a02948848509220a))))) (q (q (q (ReplayFast.packedGroup 6 0x3cfc25892632bf5072e053910100460ddc7ef803720a6007404181fb021a00bc1159105039643fc15d836104b6094487c90d90efa011c2c386592bae1fcc258910724c657f21b0c1cb21fe0aec1159105014e440401183771fbe00dc829801d010607ec01790c306c21964aeb84b1220e135479f95fb100620743fb954b008e43e412a90d886c3072c87f82bb04564414053910100460ddc7ef801d01060434017811f104623742c285e72206505c88343378d62187a15dcfdf20a6007403d802703024d8a0e5c22b220a029c880802306ee04cc80e8fdf20a604540868e711cea150c15d81390ad6072c86183370c0a1de43a685871656078c0d58f8a839704cc80e82bb027208ac8828fdf0a86029c880802306ee414c00e810d04b643e43be81ca866f08ac8828fdf0a860074861833704aa43e41a5877d066a2fea0e5c58702f6072a19bc645003a099486186050266407415d8139045644147ef8543083a0cdc3228b2b06931ac431043378266407409c9053003a01ec0cb919b21110aee11591051fbe150c20e8645014e440400e8083005e0aec19b92890e2a34fc3be90f904b6430c31186051a750cde11591051fbe007412a825121f2430c1a5877d066a300a15dc02f003a020c053910108be118c36d822b220a19140118377026640747ef810d1ce239d43bc958f0b0e51dc31f80f70e9e09548618bf5066a43e2115c645014e4404099901d1fbe007403f8083005e39c473a84d90ace43e42cb845f08c6563c36d94770c7e457c3a6874f04a243fc8618605066a3002011c133203a007403f80830046442423d865d2209008e0178133203a045c08a80232206017c1bb8fdf20a6007403d81fb021a009c12b825d04c6436486190f9066a079488291d90242207c402884927c2518414284252bf611cc79f90ff099a02ca0f2c133203a045408b8e711cea1e2ca7040a78266407408a8117003a01fc041802f1ce239d4053846d08d211bc88290ff22121e2ca009620814f0ddc099901d1fbe414c00e807b004e029c86c825104ae44240f2817b030242248838f3f2be656bc87f9103230e150c1a4910483cb3f7c00e80a721b2095487c825121860cd41bb9053010607ec017954b1032207c455884903ca111c00c84070406535487f41e58092007403d802709ce13c47c5894701b1078e7ef90531ce239d40c094751e7d029e2cf90f905763e2c1bb8133203a3f7c829801d1ce239d4053825d2186078caa581812c3255cc79f41e3803a029c12e90c303c23f7c2cf90f9066a0aec7c5807b004e01244a380d901ae1b8c15e84e70882020c0fd802f1ce239d440c881f115621044248447044a5184203835b0c0643fc87e843905de12743088500814f167c87c82bb1f16007403d80270092251c06c80d70dc60af4273821d06ee04cc80e8fdf006e01fc0fd810d005a4424132862910ae113400881e5115a22cc45592631036215447587e904560d6c1b0814121fa45cc17781e301ee0474196833706e2195430180a7050a086207bcfdf20a606042618f3e814f42241bb8133203a3f7c00e8083021a00bc7398e6f1ce239d408f907f21fe15042a1842912324414053834901ed167e15d8f8b004e007403d8049128e035c15e80d909ce07ec12d8263218644240f0885683c7012415d8f8b128e009c00e807b01ae414c0cb915b1fbe05ec15e80d909ce0ddc0fd810d1ce639bc5769109272e18a442b8af9089a2ce400881e303ca0d6c1b088ad0b3e206c419811d023e05cc3a4919095db0dac02482bb1f16251c013801d00f6035c8298fdf02f6036437184e706ee07ec0178e711cea0974861834b066a552c5768819103e0d6c455800521fa111c07982ef080e5894881515b82664074abb801c928f0ddc099901d1fbe00dc829801d00fe020c0fd818f027206d4844817b220e251c914883f039e17a42c99104928f422400e807b004e03cc075894722050aee099901d20a602349eb818f22b6039484481b721fa13c416582bb01920064a38515b831e414c02483771fbe00dc0fd87f7101e456a9ebc4f100920ddc7ef8037003a01fc03d81fb0576006422388ab0fd203940eb9088857701241bb8fdf006e414c00e807b03f6009c9eb844d088e18a4203910921fe097413190c321f21e6c91487f5103e212caa582bb03023cfa3cdc01d00f6009c07480e30f354f5e829808d00920ddc7ef8037003a01ec0fd810d004e22b445587e10fd2101c07480e321fe1e6e881889d1e7d0dde099901d1fbe414c00e807f00f6020c0fd80271ce239d4031805b02a6054488290f904aa13641bb825b04c6436488094772186442431481e10f36165c2a6813925d63e2c0d5808d09e2030c40a844ca5d7036406b84e7057a215a913c9590ca904ce00e808302661534913910525c701fc2c9528988be561c23152278aae04ca49ac7152b1e554a460c089118104ce09989352111476600e8083005e150caeb928921fd251e4a38f3e926b0074494c07f29e1230607180a2914b1aec30f466185361a82284c4e92b91130e00e807b004e39c473a919f1252441a15dc33527c20a148cf41cba1124d3c00e4133a0a604340c8952b105622c40e58f8b0576440c261805f0a1256ac09990fe8a1303ac2848f3e8c6713440584509838e049400e807b0106009c7388e7501b2) (ReplayFast.packedGroup 6 0x2422a73c25f0629537e0c6909ea66b0f3499a54d5a97648b41d754c787621a5434f87d5297b1c8c2d644d79fc241540c08f42898b131426b86a0a73f0fdc9cf54ab8bea1da411188a4a94314bc24b85a0a9075614058441188221a82a3ec103016d51c6208843ca8db1dbc31f5465841a00ca8e8c3f523a1188e30f862308fa103c35d8436a8c71d742bf8782a8bf19140fb861ea8b3423c7f0817b20a9489e23c9226a8af3fac82d81811e8d116e028845b00653a7e34985ac9d373a7c74d87faa247449c7f585432245515615b95ad03c5512629785a0a8870adcad6938ca88342dc9378578a8670c9c1d854318f5614bc48c5429871a0d42a12c25506a1508e31294c70425506e35a86d5093a4b1c28090d920fe137a90fc6e3243d505e13d83f50761239624e86b5258e43642704683892e1a0c484889311ca3c52959c6d10dfe4acc950533184e64cc28e8c27b23a15056a55834ea81712842d451fd8e620c948fe85aca80b169c2d4853b095a00caa01c539095616aaa00c4a123ed4ff6aa9834c967300cc0288b38a7f308240fa53f584ea0aca9f0c6470c5919a649b867b0cd14f7e13886b70d414f6e241845e8fdb1adc25387ec90c321848fa5393a90648d49c953d786360edc9a553cd86e21d7c3c04003808a000a9c0c7b52701185e0a78616a743053ca20531188d24c42002c04900094df623f8592a6c70544a3252e98f6a4ba220bc051082d2fee3b28bfa8f1711dc3c5465d88f6197299fc741267d49960899264885703a42154c81811a55ea63fcc8118fd421e0be9086a68301cca3e533b890a5012990c67927f92fd618f8bf496731b6459c401788da005a167c04d059d4c160a8954a814b03a405252ed81d25602520c47514814b7e0a69562872b08f41ca41e78be6079a92ec24328bd492e244940aa3bf0ed49ed51dd87864f328ecc75b2609087e12e821e8f37120c3cd479784ba1e5a265c48d099510962418424a3930974a124121894604828dec0f92b4d464612d958ca30f098ca0d515b8912560a884c2572c11441611e93e095a31a1c568460d82fa1832062c0e30189440e12c93dea20303a49fc4f7981ea3de248bc147122d241e3d68906a1ff039c18590f9aa06218a86cc08f2ae1422607e9442a0ff11f4a6f505381f2555a80ec4872a0d3f7e3b994489ceb1d549a04e7388fa4c8269fc47f25bd34ee0f491de980711f48ee4c01807e47225fdc3e7294247aa5fac26b07ce0e5a59cc77329910dde1928376965750fc26282b495db054ca8c4953861e4e3a4a3c89312861ef2334d189072d10d63348434926b574c31e46738ce619dc9f4492184be492a46ec2590425229648c887b06c9227621b88a50875215e08280b6843f122410f48338aa6179c00b94e70b09005e2a984e9088d000e00b8005000620ac096482f808a05343fb480984264df410a48078e9a187a3fec0fd01b6510c976479b8c7211823cbc619042d1e2e2f384ed0a25197612781590fed196635b86fe8c6b459c28946318d2a1a7c2854611a742201a303c10903bd167e17786a08b17064c77c45878d0a1a541594555882210da2a7c7710af113de08492ca89b31334ae944c381fe036a25bc4b12ba5109631884f708c11026082889c86ef0c8c0194361806208521acc1e928450bfe07f852885ef1b5424e86b50d410ba63558497096d0b3e0ad925c85931ed499d42bb8d6a1274963822b85d203f48b141fb892a12da0f2c47f08c1078e17f869505ed072e35c94ec81ef03dc26d4135927e23dc30741338e6252f2090c0ab013309dc04c411f84de248207bc6c3233e1372064c471080e13a4ad440a7828e50a2011d22911b2162200ece711cea0074041807f02664074053854d0046441456b85968047029c2a683771fbe00dc829801d010607ec017802301924764aeb857d220612c488394631e7e03bcafd880310121fdc46180490a2604d4880402388da008c88040c9814e254c053854d06ee3f7c01b9053003a01fc03d808303f60434017845f09ce032407b8f8b008602340fc87f702f6203c844882f018503de064802f003a020c053854d08be0ddc7ef81fb021a13e488185e701ee047c0fc8823008e237486c858b04aa095c87c877d221103de099901d1fbe414c0bd81e3036a4222064c01d014e1534099901d00fe032488180f301d242247c581b502810326017801d0106029c2a6845f03963cfc099901d0a9e155423186270db60ddc7ef811503f60434013802d1ce239d427984f91f160324884812104b6094407b91bd21f24a2408f86a10efa1c5440f829b069e23c410c86030ca9048605385550a9e0324884801d06ee3f7c0fd810d2186079412a90f90efa0cd4b0e812083cb0074041802f014e1534099901d022a099449a9288819300bc099901d20a606ac0468055003a020c053854d08c6189c22f84e706ee3f7c01b81fb021a39cc7378e711cea095c12e82630c6a436486190f928ee078419a873502421e6c40c881f21fe202c42087df10920324114840928c20b3c16483590c0e1ff20e5c0ef01c656fa053c3771fbe007408680a72202008c0e5910904ba098c0f290c321f2441419a822b0242208c46e85850bce580a115c01d0396442412b90d9008e029c88081e5220a008c1bb8fdf006e414c04181fb005e19643cb95d70fe6)) (q (ReplayFast.packedGroup 6 0x14ccafc968d0d6631bc6138ce307ce1ebc3af89e913ca47d44a688f711fe2a2ca2183b3076e0eec5f38b5d0ea6048ca1a85af192a51545d0956323fa4dfc66e5563984e4be466d95630c59510e1f391f51292222c359831f0f5e4fa45fd8bf51742099c5ae86d727160c3c0bc84a10f92510ab49d68f18de5a34b48cc2719c60f9c18f875f1a4a33742eb8ca524e2239e368877708ba4e5c32186f7043a239c281568fad1a338c58585db199e17842f18cc322e6329297cc73b25f15a363eb95f8ad17095c11b55f98ef257e43ee4577a45a15dab40c7a71232246c4a4893d279157e66708c270e761de4b448591198615fcb458c6f2d1a333c2e896691fbe32943908cdd0dbe2a2cb4095f9127a4a8c9d38c95240e2d72afcc8f52bf20d5ca31568dad1631bc4f289e9297d5a2e613831f2d12330c2968ce10f4e1cec7ef8cdd26de24f4b3b8a8aad131dd4b34568787ca0c7c0b69492a70b1d4c1e79384a8371474a0d561d8a5a5872af1c8f511921cec2a595e30efd586e3fd88c5124a586aa7ac6d50a3a53d483f84daac971afcb2553e987d21b3c13793e88733059c1f5839923e9496639d852d0afe1fec92c568581aa1b8c90f869f05f95a0e96385ba8ef714bc08d873b063605ac1db877b0b421a0433e918f07395a062da9142acff45dcb0785baacfb1a5415b567b8d6e0ad29e4d3c90f714c9e9cb9327294959e635b82b6a53b191c3a351e38ba62cc2473c0b901aa2e841f486cf04de478c8fa4817a53a1ef23bdc31b0e76238c47488e7119221c44498547067a0e743bd867f102d59de1df87bca74b0ef49d2491d87722472b3acce11616336c99c893711be1764a508ca52c1e3252248c43d092159ce07d80d8a8ab0c3ca2a554ba6ea552c10886f9005602c415856718d4e5982b37c69f095612b44898032acdb1d4430f566b8eea1cca891c04122455196aa49464acd31b4c3ea56678b7645dab32c5330f665816b028388acc709f413c81daacc30dac39d88a9270e07dc1a5565f88ba1ddc36d94c8acbb0ec4b2dc7250fa959663688934acaf1acc3e556558cb64e5ab29c45d272e1bdc28149358cb624d48bf48f98d4e10a435987af0dae0c3c9c58271092650dc15b81f7013623e49c34d538bc2354ab28c1012889593e3e49120ac9b09d417b564b8b5e1f2ab08c6d72c21592636a851d0dfd1c4e3d48712ac8f035496356338d9e47d2b08d2332c6616aaa7ac51d2c22549268fcd1f0bc253d268fcd1f1661521ea438936ac8b1fac3de56438f661b5c8da55658f923f5a990c88d26411c4e58f87131236224c990c94b29293496906956512912c7e33f9320928f2c7c4a385e30bb634924a3cd690bb234ba48ec94712392c7e59e8b370bae2c7a911c6d724454f7e36b93deac83121c2cd563f8ae615c429a8460ac7b094c18a55af8ae615c4394872d0a6e14d402895ae97a70c6c5e9563b8f621b848da5639a7f224f2affd5ff0761531e1fc94c691cb147447256378cb61bfab1ac775243158ce29c853b2b5f56bc35055258d6a1474a9252218da61474910560f8a3a583ab18c51d093a137a96bd2d7025558be1fd95689e230634788562da7ce5112b15c45b299158a6a3582b6ab2f4b2c0b19596ac4f058c0ee56258db218f29c5c6c102464e2ab11c487087d569ead3812aac431dd45d55549808200fc3125465a8ca55225d5c6e11755555e2969556a9b705eca6d5491a3d210a4a48561f843a4a828bec6b10dfe45f430f561d8afe586e8d29619abc61512b0bc6d708095856150834aac1f127436a86b50a024b1c83f960f09bd584686c8504ac1f02ac05680d6ac1b0144973856b0231582eac280b4a73b24dc46f94a10a5e24f4464893f116e4e72abac07b0ce14e76aba939cac1303bca105607a3ce4ce2b02d1fd2c071a5c399516b863e1d048b555ff84ea0f7a8fec32323f957f61bb8732abf31d043d395718a5a55c28b5c52d22d557ce1d883ad06420f7aa42c71b290957b623c87f6abd7060479855e7885207eaaf2c6e30a0d578e322841d22fd578613d83f50759577e1909416abbb1dbc31e55db8e3a1c943d255d98d76201a8b5c76b22d5214e429883e8737462446f852f02d60e6aaebc69f05695756112885310554a6e3af929aab9f571449e87bcab93110431755c58ebe0c649fc54db8222053ca6d55bf806e00ec2a455b98eaa4e02ab8c5f52ae156c625385a8ab5f09f413c8032ab57129c90f55a98eaa10d2ad3c7e51055568e3688658ab23027c7a7558d8a8a233440b55898a661ccaa11c0310866508a8d2c73b23490e6e2d086810735518e39d9462aacb1cecab255878dc6129c350558388761372ac0c16b294146963ae91a4aafb05ec82d557b911a55de2d0867d123551561389455288634ec159557583021522ab8c767123555962fa875b2861558e322937496570c8c59555578afe151aa49c7ad11c623a448d88930cfe0e7a9fcc73b2925126e297849b0b412cae13993f88d7b09c420886c304e217ec73a8211165510462fd86bd1cea1044aa55553807e00f41585549a89e552430f554b9cea4dd4aa4c489086d549624e84e0aa471a2c37f51b38d6a46ca74dc33d1d3621b29cac75f272954760cf9092aa331ddc9504291813e1abc148550380fe01e418a54f3820602caa78cff31e9e061c84f54ed8d5e) (q (ReplayFast.packedGroup 6 0x2fec36686c7196a171c65b8cb9193e595465848db90aa212c11391d904010e6657683991d8e59d41d98ec715da0dc41f3831f0ebe4c8443883990d660cf419687130a561ebc1c883d50246563433d88daab1b0c7c1f3867327d22fec8fa8267129a252445b888b26b22e6cb219587150a327c647818109712bb6763958d15da5a3665a96758b8232caac6cec72b1a593e1e98b56ab1b3b1c5f04aed87661d7c1f3831f0e2614ac13588db8f920ecc5fd86cd1d8e16ac2538c9e87330ecc3af83e7063e1c4c99088f510fa21c49f48ec706e24f3419e833b0f060d9c1b28243021e051c23d855103c2161457688db11a62154412822702561b1c1cc4ec79d8e53d63e696a69d8f0eccac683d31d8e53d439d83e70ebe0c7c16a85830e264c84297852d11ea2d6c660877f04d619145fd93970d8e334aabbc16b2aed53d676384a70e760ecc1f3875f063e1f24389852b0b55275664889d513a65a8464b4ec7ab1a0f4c39d83b307ce1d7c18f82d50e2614ac297852d1d8e328ca7a8b5a9d8f0f4c3a987af07661f24b278b5513ae2764650826b17f616ac3638697095a12ac7638ca8ac9f1b345fd826b0b962d52ac6c7af0e760ecc1f3875f063e0b5438993e9163e14bc5f28b812b1a048c9ef84a72c3b172c5ef55b98e761d7c18f87ad10e2246c2968a8724b22f8aac6c39107a955ee22e8578a9eb09ac3668bfaa4b31cec18f9258a8cb0c7c1f386730f7655ecb51542d84e20bea9cad5ad05f54dfe2fa942d0c594a6e2f984292b193b1e1bb937e823f1b3c08f4cdd8e6207d24f2c69d05f9229616a8c2690f31cecb0e441184ea0c5216ac4110ebe22941f0873b05aa0ecc4f283cf15162f9c1b8831902360cf4436887722ba21e44988365279a518c10e864519863b1c1fb87d30fa22e8431f822319b93b1e671920d2a3233724f2c411114a1cec3bc8ce10fba0fe458589e5192a4a8c49b88df151616ec7638ccf02d25282763cb0b24e216a466184a70bbe32924f2c411114a1de43ee83f916161f4c16a83a30f6a27946678a8b0b6a05a470d85d905ee32924f2d1b309421cb42d642d593ca1f5c4f28ec7199e14bc3d584110ebe229439d8ce30d66176c58583f51742598c4a585d7194a0b542d9965703961d4c66d8be70be64e5216ac6d50ebe338c452841107ea2e84b31894d11fe217c36787b507c2127428e929b19b617ec3508267258e02e416a82d90602088c37f865b19b94a6e36a88a508220fd45d0860327c233742fe9207283527967638ccf0822229439d877919c21f741fc83f70fa22c2c54585b502d21754661946513ca5a3464a49e593d2279494d95b919b551963bc8be7070e0dc41e2911ca5371ad45858a8b02d2180cb3a94f50bb23292763c41113d22794a6a48f98eaa5192208c8f90fae104247ccce118de22941f0873b15160efc94d916b0a5e330c9388cce882331bc452840107fe5a9c20883b319c61d7c45283e10e765a4458f8ccf17ce0f4c5458ec716b91046b5387af19c61d7c45283e10e765a4436b8ccf22f223e45458ec716ba09c4208964f17cd3b1e18f8ec691f322948bc8c95063e1d7c1f0873b19b62a2c47c8b5d1d8f0eec135871317f614b47638cc2ad4f1de43ee56a5877e2a2ab51c67310c119e62978678aaf724dc33d918923d553d624e94f4a927524cabd8e8aad431ecc8fe969cad3f1b8c9c5569d8bfa4dfab4dc2111cea1354158569982d62cda31ec6d10eee196c31e525986e2046c1db833c920f09bc18f875f0e7614b448d888d120e0e5c0c19258ad0f1ed41d7872f05ed56e619095b8ad030c7c3d5816d2d0e55ec1cf5487822a050a3e0c7c1072d48e61de87c1247119e6b4086750cf2521c3dc56978d260beab4ac87106755a4e3aa961a88b7116c32155578e76555aabac07d2ae95a3e33e88df28914d962f9936526715a3695191e72941598e1f79632ac3715fc39d961aac9f0edc58f55c5a3fa4dfe299937e963f0dc41f3831f0eb21eb49908b1f2b8957e61dd8bf4aac709ac5fd550d8446223443e8364a9db057ca7454558d661d44b2c5443a8ee050a938c5330b5a49c40bc53858eee14cc2bc856f0c7a4bee09b94e8a4e312842dd51ff82ba04fa7f2d19905f13a6e13894889d1705ac1cfd50d073d239e13583bd274a48d41cb48a5914a239c61389e913ca3a2cb468ce307e20fbc5858ba1245a505a745c7792bf2239c6138e8b079e2f9c1c383712c9d3a2e3bc88e71516309c9b68be7070e0dc408d8fe49a4b0ca41d548a5999e5a346718d25114a49c2692c779199e5a34671852f11ce57e4613875f13d2279439d83ef17422a2c6928e8b07660f3c3e48be7070e0dc408d8e9a9d171acc3d792fb0e3a1cbcb2b9223247a16ca692c31706324bec1e78be6914b333c47395f9184e229418b831917ce0f3c1d548a58ef25a34671852f0f56239cafc8c270ebe27a44f2873b1a4a33743bb938517ce0e1c1b88e8b114a50c410e8927254219149e6518b894216bc8ff4ec9892a53b2763c6cf0d8e1b345d08cdd194a035422e84a72315239eb498ccf18de309cb468ce307ce0c7c3d695f90f5e1d7c4f489e50e761de435988e70b22330c296857f0bba3b1c7648ca51236129c36a894b0d4247d436796631741239eb46968f19c631bc613875f28861b1c3668cdd11ce3292a21d693199e) (ReplayFast.packedGroup 6 0x217649f88b703f51af64ec836705aa1af41c88b15080207641f28167039240fa35ec9d90ebe0d9c0b782d50b0621bc479918b193a1acc5f8885d0cb61af4678485da6ea59b45b381f704d60eec8b6885d117248c48b98cae8d7b1ecc3af86450dca1bdc37c925f125a22dc47f862d175256ac35e8caf24622d9a479d18b193a27ec4ff8ceb17e21d4c47996a119e123ce32392f911e6497a4ecc3671529231632388c491b702d4256838883f7143c0fd416f8e76236c0b78a890fae335c1df9677126e462447d89d7161258845cf4981a46a275a0b7c75f11b61b4c3ba831f02de53bca49416f8ebe1cec29788db05aa27643698a3302de2a0247dc31f07ca4d2a437c73b0ebe0dc492c886f0f05236e1b38cd9093714bc39d83670ebe0c7c3d68a95292605ac1f283e3162a2ea446d8cf705aa05c4471849b2b0232bcb238c9c82e31cec0b8891b0be633aa473c6b30dae1ebc0919435061e09c41e9962891b705ac29787ad2cee24f449b968f12352316985925e90f74ce447d93e0873f4c3c92f41718d721d442c1873b119223d44c0416f8e761d7c29787ad063e4d942c189150eea1534b1087d507c2239c43d85f50cea17dc2fc87b9127a24dc464887d11ea237c8c495bf0a8a236c92f8783073e11d41b9817102de194c47587e690f71d7c39d852f13b2160c18f87ad2862246c3fd887b124e223447188c524be1e0c1cf85450a8e19141ba837302de11d4463811d06d2207c478865304462e045d19375168d2a0636987752c421f5c3ea8ba705aa0f8454085f30bea33a467796550b7e32b2540c5830ebe1cec29789d90a9a0c7c3d694310ff621ec49388c524be1e0c2df85470c8a0dd41b88cad118e4e5c1b4822319dd24563af8371077224543c149d987ca5a024ebc31f255527563fd8927118a2606b0c925e91c333ac94d8c9c918f043ca03439784de0e5a1ccc7772af50d9e463836713020b541cc875f2cc60f9c90688e093030e64b4648e18b9e17042e38b0919a62e7c66080d52ca5231e1cc836707ce1d7c8fa86cd1117328c2e08ca4873353d41cc836722f21ebc1f3875f23ea1b14b3187791116231c25382d50b06171c35988e10bfa1a844c091730b222a1c5ac8b9d19220eec04f827d016a3d324c0c27104e6597c5ce48e186ce222c1f388c705aa171c9069173198d231e1f3875f06ce47d4366920d195217f4a7a839922f232344eb89d911161ebc16a85830b8e32843bb9455194e231c5ef87532b89222e1b383e70ebe47d436686c5241a1de464f8cb9196a173c2e38b05270a32c239cc87d26411c1694b87b88d030c3c32c43678d02252444583670e761ce21b3c8e129ea0d9c3a986811292222c4a588f507321d7c16a96570b82160c3c187050b5e26045f995f916a64e1c5af49818ebe2524445868111c20b542e08705129623d42c1878306d6497c32294f506ce1d4c1cc96571192253435c954910f2578cb36917f041a10741a785450e4a0c9438689808e0b1c1454449818d7217ec3d787ad0b5e51544c0826b2bf22a045438ec922e62a0a4c0c3e7063e291c4c08b610b961b1c5aa8aed2706060c99548e18d0225244458739950a57e45ab4705abf22d6c2e08b5c86cf1a044a4888b0e0a291c1b38b488e0b477c5fa4681a9ea252444588e107320f9c3bc831f0d821a0439a87050e721cec39e87cb150a32dc5f08e8b196616bcb1b93e72a951a0634093cd063e1d7c4a588f5129a23fc1cc87ad05aa170492f864513aa3a6c2f986471236334c2968cc1272e172c65149d58d021d7c9e6894b11ea0b5492f864526ea160c3c194f50ea623241cc831f0f5a592c5f993590be659c4323891b0a5a27529acc31f0b96329c253964f1746047cb3a93e897e72a34b388a808d034f3445293cd0ebe252c47a925f0b0619143c183710d022fa42f986472b722fac9cb961c8d0329642e08be50ebe252c47a925f0c8a160ca7a86c102461ebc4a4888b129a22dc1cc83e7063e1d448bf95e32c961074b3093e90ce647ac9ac8b8104ce1a04ac38bf2acc3060c2e5811f17be2e04253964ea79b5a341428a8506ce2f844a5839907ce1d7c18f87ad196a4f341b59637196e17cc48d85cb0a564f8c64f563784220d2a9e6c8f510fa1d7c1b287830f0208742c0864519624dd4a8c8cb723b232e21b3c94b11ea21f41f3875f063e0dc41b34e9b99a24dd4322865b0df2334c74d862d173d1546139823086cf4f341b3836504861542aa0c5bb2b613b263668ec8a70f1a9c9c354a38da258da9ebc6d10cb645fc26486fea7931bfc26d86452945249649389250fd645749e4538791ea59829c1c6d527052c7e0a6954091b7011c02283688aa3252c47a87831292222c43883b727ae4fa419d8713067a236c2a8882d122d231e21486a70e721d7c1b88b1f0f0624b449388f7118e4e1c19c854aacc3160cb308782ad231cf49e6549382d6524ab3ac18327c614ac2a34bf3830212ec2e58bf2ac9f1ebcb4f54938f5a1cec2979492ab1b0ffc0e146e38dc6563246dc1e111b54e1622e9384ac8709c436b830f05f13b1e36b82fa87330e6476383b3197a1d7c39b946490870784421820295db0c7c9f48b4707ce2fec8fa894904ce222cac3935902d62d6a1cccaed1d8e593c1cc558d81aa0bea1cccec707321cf45f04aed87321ce476383b304d6)))) (q (q (ReplayFast.packedGroup 6 0xb4c0aa80f123a90f2639a92eb049e1914196871525664a84286821d0bde0b4c16c815501e20c340218865247e225423a83c90312152a60bcc4d07c20fa41f788a5189a17043aa8c1719a227b44f594bea48f1cd438d9326989b313445251e7894216b2674d3970dee4cba653d397294a4bec1cc4c4da50a313438a93890722329a626c7551899339636d94ac97eb52848f39312928b1b3c13783e9077e25145fa4c6399d21d546758c630eaa29b467286cb0eb6491c63883e923ea25243f5930aa48f1d546318ce5248e0fbc614524794da1cd43aa875324224f1492351d5a3aa46da975c0370076152a674c8a519d24baa985cbf5151933a63aa8ce8a5d7318c15e8ca78eaa1d4c38a8c710da6486458685c30b9a17246688ca714f63312955c6d324314a7635a8cb898c7318c45252858eaa33a46384ba38eaa2e8a631c75517464a143aa8c3f189b19d46314c3f8b96173c2e385c10eaa1d4c38e8b0d187e05bca0b8c70987f314c61f8c4d22ee0354b4152858eaa1c545d18c2902de4e246384ce982de30a253dd1770b7659fca0d4a6d8eaa1d4c674495994f605bc53644958a1e125498e465792b2195a92cc6df0a0148c62408462a3231dc43d25165891a571a6e5c163010a1204245850295971bfc35987dc92631db43ea492f847a2b2a00ac82910a20052466c0890181232e0a0813b0ee251da43bc4870082012c07e892090e70ca41d8486d893a147426d46758cea21b44ff89fb2316535463c467590da464467b88730cea21d63a996568ceb21cc54a8cbf0ef20e1c33a8bf102363faa439ccd910e633342de8ce290e721b465f8a95232233dc8c58c790ef221cc08d8bf106421d4c1a9834f04b60e349a68165197e336443a85b319c6160c2df8caf0a3a44d243aca95030606246718583208921ce66c875f10e623344978875197e1cec8b28ce290eb233449788cb11fe32fc66c886d231631e43af867510ea327467185bf24be170c6578645162a1b5424e851d272e47446788ba90a02088c36595c890eb12c42d94873997e14bc39d85470b06338a436ccbf0e762a548c88cf7231631e43af877907660f3c1c3867517e20c6408d93ad10da21cc66c87ab0a5e372c3fd4873876632fc8c58c79232233dc1e78bf10e762a5433a8319275a21d44668873116e046c1e88b6710ee3274aab8ccd22e632bc9188ce290ef0ecc65f918b18f2464467b83cf17e21cec54a867506324eb443b89310b5e45ec2999463199948e61118cf0a4471bacac2483388da20ca8f4c6b5282e1cbc91e8cb8a38b45c41e181fd236b5a5449e51b3816a436442b80930a0d46463db96a6a3170d9c0b78cbea2ff4a143064e9b8dae09c41879395056d3a5e24b8908908708f44214e8b8d524a7265cc7b5244532061fc94be97eb1d04b3b4bf38f6646d2576c18729bd2a0635d942293b309fca1949358f6646ca3c5c0e90f1510ae046842a9233039c640491580d64d02483c6b1294523ee3d9969c91d31d149d148e38d6a58c2470c7af2715233e3a291e88e8f1aa43a341ed83da4642462c04728b90cbe39e832e90df090c975467f8d4e23ca33ec31f2a1a275a33ac37117e1188e24585288c3f1dccb12439da1b246b4b18437391c623a448d88930cfe0e7216dc51d0a0105c6356923882df0dcc16d852d02de05c45f1437386e60b6c386873b0f5a0dc41dc95ce85ab0d64311417186e61edc16d852d02e205bc39d875f07222a1cb3b83bf127a24dc47a918913ae23ec5ce8b070dc20fec7ef87d5198e1c5439282d50b06497c35e87830c8a33141b5937507b60d3a24dc1ef04710dce0b782db0a5a187c0b842db82de1cec3af8779063e1eb416d87b726ca126c16a85910b0624541b9873b0f5a246c49e967714b118ee1dc8a5889371cec3af87ad063e0b6c9b287b702de1de416a85910b06126c1b9c5f50cea17dc77487b90b7624f425888c911ea151492f878308ea0dcc21688a711d6194a24dc73b0f5a4d9448d893d2cee1ee43518a872d262a3216dc17102de1de424d82db070e0b542c885831d2e0dc431d42db893605c40b7877905aa16442c182db0fae05c224dc7ad0ebe0c7c39d8919124e05c425d878306e2126c31dc7d717dd126e3d6875f063e0b5431d81710fae126c674463b8f5a1d7c18f873b1232249c0b884bb0efe191c31d86450f060b543eb87ad0ebe0c7c39d8919119e17245498cef16261dccb1284410abe3f7c1ae83fb120e2e9a31dc17102de187e3eb8cca8977160c452449b8d62276216dc6d30f6217cc2fa8ee919d233bc35887550ee6196c49a96250c7e187cad491c527ae18ec16d835882e305bc1b381710a5a33320b8c17102de1cec1b3875f063e1eb46668a95193a15fc43788e117e21ac43aa961b0bea19d433e8cf10cb64dd48bf8b67083a027c2a2931b097505c65768a810d6a1cec1b3875f063e1eb454a886f17e205c467b93652cee2314675417186ce126c66c84a10f662a0454a886f17e227fc4fd86b50ebe0c7c3d687530b5e592c1d982d502e222344eb961117512bb60b7836719992a060b783670afe333243cc879127927663aa89d58b061cec48c89d4918b24f43aa8879919223d443c46bd918a4ce20b7c16f0d7a1f5c93846b98d725522496c075007e01cc1c6834a8d7b1af4b5348f3885207ea45cc65b0c41) (q (ReplayFast.packedGroup 6 0x41fc2da84da912b1d4c6698cd705a61a9439a80bf073e1d745bd857f0c8e52ba40ec9270fd61ee23f1c0bf16f60e7c2e288a48e9f20743f18057023919fe33f80bf16f60e7c4a787150e9e52c445285bd23a91d3e33f839f16f602fc45285bd0b8a328a33fc94f0e3a531c05f8b7b073e1c6c45293e30b8a307c0b78c66873f2dec4a780bf05a61d3c38d8715171a22941cf88950d7a24fc45b8a7b02de23449558c73194e319c33f85bf024e527c63648d191a23e0c5c648d195f202fc1698b7b114a0e7c44a893f116e1af43528b8d15ca0af457e8b1711e6328c4688cd2962f049c6874afd95f202fc5bd88a515fa328c2e68b0895fb2b9415e8755187d2be605f82d316f622941cf87350d7a2b9415e875505d216fc2e18b17187e2c0a53dcaf914f602fc5bd8afd11492be653d80bf16f622942e18af294f70b4c05f8b7b114a0e7c44a893f116e1af45c6874f0e3629ec6538c1f0cfe16fc57c949f184929ee16980bf16f60e7c45286bd18550b6e24e82da873f316c4a78715073e4aac5c8439f85a602fc5bd8ae5114a29ec3af8647073e4f8253dca7b172a02fc5bd88a50ea617345894a7b817e2dec4528b8d15ca0af43a988d1168229ec2e18d6a972b1d4c6564b9196f602fc3a98c80971b02fc57282bd16f61d543a9871b171a2e444528b070b9a2f1c6504b9199822e345bd80bf114a170c5834b8d8e2a253c9558b7b017e2e265c68c6a95cb2dec05f8ae517122e360b78c2297132b944a7871518d64e245ce4ae59f062b9257ecaf30b9a313257cc127186d2b968e78b7b017e2f0c57c8ae5171205bc5ca4ae585a62dec05f88a5112a24f447a86bd0e9e1c6c2df85c315fa2e1c5c68ca715c92bf65bd80bf0ebe05bc5c88c7295f30b4c5bd80bf114a225449e88f50d7a253c39a962123ae0ba42df85c3162e2be43af816f18e6491c57e4af995ea52dc57c51d796f602fc8eacc2502de31b25e1c94f0e2a4e245e14ce583922a225e1c2d316f602fc45286bd129e1b4cb1a8ae70e361c542e685c3175e33945e151cf8ea62e9c4a78b7b017e1d4c38a9389190331dc0b78c2e925f011c4974bc7987e2492590cb230d7a2c8258bc127162d2dee6108c8118d22dec16986a50e6a0c7c5e3826f07c6473c5424e9f9d3e1f525e3cbc7129e1c545d58b9aa39f0efc3e04bc7990231a45bd82d30d4a1cd418f8b0507ca473c5e3931ea39f059c54251a5a46a4af2640d1a5129e1d4c38d8719196a276c4ee86d319022c14a5d89350b7645d42e68c9ea34b253c369875319661c542da91a5296258d464f85d11961469665a8a85160a07640b481c9208d468e9aa9444a31f1d748e749538d6e254a35ec75b0d793e860f582829ab7010c7d048cf9ab6233a695c3bf152934a607e82e32c79323633a8c30944b1734694455f82de3072093cc8f024e02fc60e816f18c9049e3a98c9b144a32747ef812707f20fdc2af8b0111a2176464648d18e361c54672455f87f2049c58085d51921049e64780bf05a63f7c1fc918f19222c0460e81270a5a1d742bf9339127e24f447b88d111ea34ac2af86450882187a8c7cc931f071d4c9384d2b919e46946484c7b87d234aa1ccd397294a53b41cc4c3b98760d9c63d4d758afe2e4e2149313264a4cfa5c8cb91248e2e4a6add297262535263a98cd69a570fbc6094d11a2ba485a63ecc7d06ce310a673c6d50a01321e0ab80f32531316e3a98c2e989b30946119173183d2fd622b8500978f0efc5424b7b8ea632f2512c7cd129f1d3c4a740bf8e9e02fc4a7c7530fb9225635294808ed715f49dc4549877a51920b8d1071f2a0b0487440bf817e1b4c169894f0d4a1d3c39a871502e22c4461687d517560c7c1f08ba504de22520b8c74f19be17340b8874f19aa1d3c38d8548817f05c43a7871b19aa02fc2a4d3e3195502fe3a7817119aa1d4c93887150da615240b8874f19aa486465d8cdf05a61644664857d017e125464c40bf89ce2c4466f87190d6a128449a8cb91522076499b8ba5039202fc7c145498e9e31d20b8c1710e9e16fc66f41718e9e32ec29785490e9e253c3d382d30e6a1c6c38a9339127a05c4a588c2d18ea0c7c9b2936f0ed633b46538cc885d34ce449e88c9127e22dc297842905d2179c2a245498e9e32aa0b8c74f16221d3c4a782d30eaa15245129607197605b439a87190e2e51242e1849318b64f7c0b88b7a944b28942e18d2a944b05b40c78c3f144a2fd42e18c94944b170c6a445498e9e32ec3a7871518c659a42a485c3190d15261fb852f189a063c3a7894f0da60b4c35287550e6a1c6c38a85c3144a34ac5e38c5b187e52b499c8d111aea24fc49e842917ea1b2c3b4822311ee22dc42f88ff1192182417485490a8a06ac31782d70c96054c8d14c638da653ba626c74f0b8617546ad4c3fac1e506a53dc7550ea629ea5d1c52d1745305e95890d0974715f42a24a6d8f520c7c8c791ea929f1d3c3a98cf2929b1d4c38d89258b7645d244ac7c1077e2a42351c14f23ad19de22c94c885a71d3c3aa82d319cd152e3b2946487931b5c49a42d385a61d5465b42d387920b4c5d143c9989a30fc45242d394da313445286cf0eb2305c8fa89490fd65204351867727221cd49bc894f0b2a252c464894d10be160c492878324be093c3228c63065a1c541e4816f25664a84286821d0bde) (ReplayFast.packedGroup 6 0x336424b8c9ca62b17ec6758123278a33dc54a8bf10d4a4c5292ac4170a01494e0408083070939462fd907e9aa305841c2807b288928567288e32826b285480e8a150bf641fc09a4ab1956211ec23c8ee095634fdc7774135826a289e2fe8cf0826b285468d8ab1258a354409a953b24a904d623680491a362ac409a83cb142a17ec2ff9507087a12c45138bd51ca1289e0ab85ed01e6289c929531d8bf617fca8252559dce18a473251a382c2476a728ce230c5238f2725c4b10879354668d8ab1026a0f2c50a85fb0bfe3b7c7318e4b08f6011c01c9507087a01f424284b11db23b7426a8d9b01de511492a8e329a130204a83413584b618042fd8215024607dc50a841d277233dc352873f026a4ce250aca151a120d1ca944d098bf634246754d4f88ea11ec7694d4d82ca1e841c64d09a682346c71f85fd1a122eec3148cf09a3717f430094d29a1334249a085fd0bfe46542dd8a951a36491c6a6847f0a3a11826a6cab11a9a285434786970e5e1a1c37f84df05460f6ca739417263a338a6a6c68f0d2e1a1c29394c50dfd346e34b86872345342650a93410f924652624c4611d9d2eee76786051c9528569d693410e5e17ec38c8a1506a632fc9ac8ceb177639246ea833917e12eee3028a9f9ca2150c6e24a15a75a4d0455886970bf61a1c2fe8601233254a412d832d042a285437e9103061e102c26f8a9f1a9e31245dd8d0904464d2c7324a9f8d2e1a1c26f85fd1a362a7c9c28dc6953f4d64142955f031a2a7c7308ed31da2011c12181532c112a7e2fd8a9e9a3736646cf85431b0128569d693870fb618042fd825b042a4ee4a948383007e2ac434786990e5e1a1c37f82b70136041450a936526b1285650a8d4d010a14946a88a151a121a9499c8085127e148445b8d1aa77317ec6755341a6824eb63d08165071a020c2cd53a38d321cbc1d7534195623bbc76b93411bc14e560918b66a717491c71e5387991a33d29c2d23917512ac63cf8ab0a6cb0ebc695cc791a5633da9acceb71d56150c6e8522fa45e39fa9a5ce61096a362a91cd23918614d062a18cbea67f0574ace9306a65f06e48cd532b98f20f8c6184ad58212511254fcad5156a10a454f52b9891e4c9a6e0d2b9030e05f46e0532784c223a28e7c5fb0c02473a990ce25050e38aa98ec1c916294c6e3cf86fe9a3712e468d530f9b263aac25a8eb2a61708541a382b6915322a449e9170a4ef1cbc2fd8719069a33ac93b8cf6a5734ae46e152fb891e23a2978c07500e20c52975c07d00f623a2959c7210e321bdc3d252b1849603c418652a799c62a5458a81c90bdd49de34c868705662fc493b8b66a53739043028e78a533133421c52978bfa17fc2b384629c7f38fc3028e60a50b056c0ea527787864a9a923d52d1c411c166ee94fd1d3918263828608a47f3b6476784b51b3548be6e485431cf147b60fe8b66a3d71c84396872f0e4e1c640db92e4a3af16f466c51d58bf6180414f91cf84b208528cace530c0a3b528bfc6970bf61a1c2ff848522df138421e513f9c62366470780eb029e45fa850c4e701b935ae6b58cde9f0712344744e9f81d6053c0c381cc9ad722946a64d49820e539a699c8a519bd3446aff83aa94172294505495587860f1c4aa4d0f89761e0a337c66d0cde021267ecb51013e29da67dc7750a662e4a656c6d500a2012c24e922e98b7066485684eb21613136240848b0a012f1ea0194049787197caee4b95807e569222fc481283e159c017845e97270134028857897231c94a204b8da5e2030a5bdd1f90f6602fc3998539294e00ca5a0c5e721412776a6387250e623a7a4edc9db13ba0212591c0b1016e1adcac240bd80a202f2590c6c10f9519ee3a2929a85af300c2b842d185ae19ec1684b178d820f4413a93bd0f951d9e23f84628d931d9c3644afd817e1ecc34b84ad2bf92be63d996030b592bd605f87b30a661dd4b0247138a5a1d8c389457f8a7214ec345857e8cfb1da433e4ae58952034c2854a7b8be61a9490092bc929f24dc3df48e98bfa17ec33848899a2224da383d313252e23a2380c8890e021c1c8b74701a3ea1c04444494d8eca525231fc6430c7e10549ed492784ba085247cd585015d23ce7c990990332409a468c0bf06a60d3c12d934c8d931b248f648958e92046c19f481d8f665622334c6732d4619a43dd47e3817e00fc1a8451f8a3e545a3bfd27d24ed1d5605f8075007e01cca14475382de2bca33fc0bf06a515fe25684a111f10e7e1289424873717ac89f42d58ee61b6416a861e872f196c32082d585aa18fa169d235072d049e1df839a817f049c05f8b7b073e16f445241278fc61dfc3a9871b0eaa24943aa80bf16f60e7c2bf875d05a61d4c39a81270cfe2e4c67d86bd114919fe6998cfd0c8e526497c4127817e2dec1cf857f0cfe0b4c3a9812717262c8c2e488a48eab225405f8b7b073e19fc4a787550e32207445285c915e9225605f8b7b073e19fc4a782d30eaa1d4c38c889511e6207446848f3912a02fc5bd839f0cfe0b4c3a9894d11a322942e48b20912b02fc5bd816f073e15fc33f894f05a61d543a9871b0e3222540938b9327c632b244ac81d232a319a40ecc3f2c76506a3bfc8950c4e0b4c05f8b7b073e15fc6a48b93162e1f8c65186a5129e1d743aa87530e6a207424e87350efe191430f86b50a3a))) (q (ReplayFast.packedGroup 6 0x3b4407a830a95ab39846ff8e79047e057402380370dee3b5c6f58ad50fe6038407880e71c6236d40da81dc95ab053c56a8e309d1b37f43f94dff84be05747308047006e1be46ff8ed71a9a090c76981530fe63a2437e8ed09d1303cc07780e91c6236646da81b5234137f611f82431bfa39e273bc54d0bfa17fc2ab855d1da648c47674e5f831e06bc6da80fd1cbb383c0c88beba33638c2569c04704861fca112c225020e2b4c1af8ded02b6382c0ea4ad397d61be476b877d15a5382e0db81b51d8610346da4beb8df20dac3908719185a52e43d24ad3a9723b4a440c0471c922b4c0f092fe844b0dac1bc822506be37b46ff888097d303940758db51b3206ec172808f01c2035a440c8811c620dac1bc822506b63b0c6ea8e49066a1cbc38c835102a2557c12080470bf617f45c08be917d60b946da80e5245222141bf86f90c8e3b5a6ffcdeb1bfb1be476b4deb88ce353c237892ba52e3b3a440c36b06f208941ad8ec306be37b40838d0686f31cbc38c91d5125508966ea8151048239240f08335044a210444083789bc7119c993840a9b7b0aa486c4dad811e533a6bcc08f015d345e993830b1cf1303e0a7811c94f747548e78eab050a062c05049fd882e3b3a3a3c289060d156e1f38b8e881b17f430082bd059608e4730436f81ca03c46d741e793d61d1c4bf4135826a27f44fc81e707c20dbc206855b175229ec51384ef270e49dc1d9868f0d0e1bfc28687210e321e942bd85fb19ee33ac95e89410b2a4a9a4fec1e707c210342ad8ba9144e30c434786990e5e0be458a83e518f227f41d4455b881a0dbc0f383e11752156c53dc68f0d3217f48cc8d1705f1156e513836f0ab630c40f386990bf61a1c2fe86011af20d6c53d8e471cba470c6074a7b86de29ec51383d89af3289c1b7855b14f604d41ec8e8894f710344cf8ba8881b30c40f383e10d321cbc206436f9862079c1f086990e5e0dbc206c3e3076231e21b7cba903ce0f8434786990bfa0dbc8cc82f9061e473a1b7c36f061e30c40f383e106de4cd463c83e5162a1c6409a93870bf633ac390868f0d321a1c17c82fd056a13bc06887a5203a1bfc45191951de10dbe09a872f0e320d3451381e707c21a641d883da83cf30c40f38ba9081a289c1b789fda3aa04d43978719061e0d441ef49f98bfa1804324c253046910366bc86491b5a27e4200818f1bfa0dbc1d981e70d1e1a642fd85fd0c0233ac63c86a50e7e0c7c20682fb046a13bc11d8e851b7a4c7c04690fe881b35e44fc872f026a31e43248dad08021c8439687190376103457c8cd902d62a524fcca951af2267c58a8ce303b207246ff8df8933f1cbca0b46498c9219146fe8d7906de0ecc0f381350e421a3c2fd86870e3233ac9c392bd0f4a338c4a0857b0dfe165428685ef254e0fd453d46498c8a1cbc09a8de3133e35e40f387210d1e17ec34387191bd633ac9c389fd0f4a19244fc49fd8c8a04d439085fb0e3233ac9c3929b203a1e924fcd01d0dfe13dc923499f8fc6267a324c0f1049a191409a87210bf617f438c8cf119d64e1c4fc89fd13f637ac32487a5251a40740aa94f894f704d42fd85fd1d1a39dc127815501e233c467589f913fa29ea6feca2719ed37ae34c868f25b21cb439785fd0c0217fc8cc82fb05f2100406881bb27d9378e1968a2706de35e46f18dfd1bd637fe390872d0e5e1c6458a8a9502d22be466c4dfd865a289c1b786990e5e0ec41ec4de3865a35e4513836f1bc6382c6f5c3f507b1103670582f10819378e1968d790bf618046fe8deb00fe085c6f14dfd826a1a3c34c85fd05f646646fe4deb826a397c6f58dfe9cbf17f409d8dfd233210326ffc32d0bf6180401380d900f6085c6fe4deb865a35e41b785fb0c02033c6f182190552075c6c28dc11529378e09a8dfc9b5b1a3c34c82f909de3b323e0c26b0f8135e60f38ba8991706ec08c4a278fb64e1a277c5fd0c02095c11a436f83ce289c277836f1d49303e5f891ed19d50dbe34c872f075e04d43978719069e0dba5a1c83903990dbe1b78bf094f71924946436f826a17f41b78e5d233237da1b7c1351d120dc41b7832d0bf618041af8deb168629ec03f8217181d2d0e19681351d121c842fd85fd0c0217fc38c8c0f1c0e542c10b8ec1010618a4757846108c64a5c09c91730f4a2d0c6b6816d191529ee09d818f036e06ec7038e2b1b66039477c880b107225ac0e6455b97e233dc1e28a9489df2a5434c872f09de0ebc63c44ef87220eec9ca8d2a881b37fc6f1835f1c05079e2fe8601057a08e40f383ff270a397a0f3c2bd0d321cbc1d88405081a0ebc2fe8601047217ec67589ff13f64e1c91c8dff152a13bc7118107037236b404681e72a06077a277d1d50bf617fc0be8e691b16558408182a31c7e540c3378e6a881b0af42fe938513f627fc30093a3076617fc53d8033010e13bc0f3c5fd19e21da436589f913fa17ec6758601057a08e46ff8e5f080a063c6bc81351cb2048c9e2931519ee2fc449f893d12861cfc18c81e706de23fc43e836926de18bc089855b081a569a53dc5fd19e21da49d183b30e5a1cbc27793c5262a2fc449e831910fa0da4092811889df17f467887690d964e1c2fd8ceb057a180411c8d790d1e1cb43438b6704d21f6c67b92bd14f624fc42f88ff05b218b4317864509de1bfc65793e30a3a) (q (ReplayFast.packedGroup 6 0x2ec40d868f0d2e047402d8153028e57ec3058ed31bda12c4142848b2b2a4a5c2858d4901aa48ea2c5c01924c6383c0678d9903020c2c2c58e78861703b4185860a8b171034718832d02c24c02206ce0f019e366405d801924c61834185858a819f383c08888810176006440d88c51c6255140a7811d065a54a4724840d019e091412489fd9cf21bec76b440d817617f42ff846700be10344fe8ed71bd611bc6f68ad51d9e20ac230881109ce13e4abc8db4881b041401e8ed31a9e10342368ed702ba3b3c13191ae9103011c44048c581760414a2240cf8176033c2c5c6fd1cf1033e718814f1c1e00dc07887f7101e033c6da858b0582220668d8e60819f00dc718814f01e21fdc41e8e0f2a8a00f405d872d0e5e18042ff804b011e00cc08c815d032e073c2f48ed309162fa205dc019108a00dc396872f0c0217fc05d8d1b1cc2011c06280cf1cf208fc4408e31029e23147618a7b057a0b046da804b17d600f407c808f0066322c06b4beb9102346c73080cf1cf208fc02380bb006e3664185913e97d31e842cd4a7b81764a32462c23f008e0afc9464881a88a033c73c8d1b1cc2006442280c524c6040407d8d991b6a0c2c04480a106a70604707430b8bf61804142828927963922067c0cf234638c2067c0cf1b6a0c2c6cc80890032211468d8e61018a011c05d8ed124c600dc0a78a7b030e3924460823d0fee20f44078353072b030c28781ce86a7064c707430b819e36d412f8019108a346c73080c5008e02ec01b85fb0c02440c0818e49047a0c2c15183151c1e0af404694451c62053c0c987f7101e0302185c6010bf6440c724825f0032206c39787191d560d4c19c8e0f0222060c08e8147121637b20ffc111181d033e00c88451a363984062881b009607fc72480cf1c62053c185803d011e47e40868d791d560ce40c4811c861700dc68d8e610032211406281ff1c9208f405d8047019e38c40a787f7107a1a5c3438d9909be061c18581230b763b52185ce49047a03f412f831527a60af4761888106c637b40ae955b0fb204d41f891d283ff097c00c92630bf61804a94821522060d1c1428d991d5606343058e0e819f03f412f8019108a346c73080c5017639240f0823d019e0c549e98ec3259e00dc0da80d11c1e37b4088814706c62312067ce611c9208f40f0816104be0a1492681fe818b3b442fd860101ea03a40778e791b6a36646bc91031b5a3aac7248285072902ee233830a8033346c41380371cc2011c0628ded028e37f456a87f300323b440778beb1b31006600c8e61018a37b40a38dfd006e011c4138ad50fe603840878be9057a038441388ad091611fc2468ed31d9e3b5c96f85590c52063c05d844d214236d200cce61018a37b40a38dfd006e011c4138ad50fe603840678d9917d600647684beb8e5e17ec30080f501d203cc73c8db51c62097c8818d7902c2469a00cc827018a2b546f68e61109e22b45f4848b08fe12347698ecf1dae156492e86290032112a5f4ce61018a37b40a38dfd006e011c4138ad50fe6043c390872f0e4e17f438c8be91da6548420b8ecf25be063c72f8e7901e22faa5f4ce61018a37b40a38dfd006e011c4138ad50fe639dc0b28917031e397c7058e7895ab37b42fe85ff08ce0c2c20689fd1dae11bc767846108c613e42a68db5035e245a4fec2630f463e0a206c4670e421cbc39385fd0e3227f476940cf9cc203146f681471bfa011c01b840d019d27f6236952113f91036406807d01c21fcc18580ff021236d4718819911990c2e2fd85fd15aa3b42067c0c51bda051c0878827019e063c72e40cf9cee04aa062c80d02ba0c2c761840d019e39e40628be91b3231246da81bb05ca035c013813a97d320341858ec3081a033c73c8be908ce01dc062815d2ab601347308047109e00dc2fd8601220639240f0823d044e19bc76b86291d9e120423f8ed31da2054c74487f2989320341858ec3081a033c73c8be908ce0574aad8e61008e00dc07188cd031e05042c68ed302a63a325f4c0c504be0574026933f010a063c0db81bb007a38c46da8d9917d22332062c5fd0bfe01f407e810b020636d47688d99018a139c2758c48819f0c2c761815d1cc2011c01b868f0d3217f42ff8301047e37fc17d81bb1d4a3abc03e80cf01f603fc2308e311da23b3c0a794fe9d5f05741858ec30d321a3c1808dff05f606ec7528e61047e011c01b85fb0bfa47b4718814f0fe6119c6f58ecd1d5d47b60ae830b1d861a6434783011bfe0bec0dd81dc9d4b0384705c0f103ba38c26ffc30b1d8637fc07080ed01e2039c6cc8e311b6a023c0db80d69bff398411f830b1d86057402380371bfe3a947668e0b0fe53b366f5879f1dad3a961858ec31cc2011c01b85fb0bfa3a943f984671bd63abeac58ed69d4b0574705c14f1a0a38c26ffc15d00f60e3473080370f3e3b5c6f58ad302a61e84769440d86163b0c0ae8e61008e00dc2fd85fd057a103473c823f058236d40dd813b004e035c03e80e101f603fc7188ed1029e1fcc56ac47708163b4c3d1958a881b0c2c761880d04be242c196840d04be1f649f9440d857a04d4202818f1c1606ec7188db51c1e2fa49e885cb29b50c2e0ae8e610616103415f8db51cf203f456a813504be0af41f094e7070a4cd463d4ad58fb2556a185ce6110ca37fc73c823f15aa) (ReplayFast.packedGroup 6 0x3a624b0c0f317ad24664528bf690ef1a642fd86870c02085c10c934f12560ada102c019123208122c5c113163d081610280190bf617fc6d595f72a76162a327c77d19bd162e71e8e3508f2370c4b08d8701de193c2c5815102a6389c43b8e368b17162c71085f11c46011c71e8249007217ec2ff87f324c637e472595fa92c356b426a8e388b1738f42c58e27049e54ec71a84790bf618042ff901d1c6e0564327910323aa473c6c38e2b050a10f483f8df901de12c471981850092464a327c68f0d0e1bfa2c5ce3d2a7638d42fd860104b654a410a832d068e370c80e8e3702a6193c2c584d52b59162e01b8e2b050a11e434c86871b0e0adc077818d153a2b4c2c58e228c9f1a3c34b85fb0d0e180432784e122061962495c6010bfe012c04780330c171cb439781b50231081600c85fd040a139c6019507090a182a48ccbd52a0d231e1f38134918b051c463481b811243fa3c5c4e70b96251a18ec4e70b960c72282c4f11b3508161028019103614143c548c18d1e1a5c283478b8bf641fc7194505803254ec00c85050ecf1d9c00c45058a0a040468481de8a0b02e44628dd71dbe17ec2ff850517aa10e2282cd9b006e1e2c23c86970d1e02e428280e9008617ec2fe84b1118240745538aa510063b6c32581530fed1e2e05c868f0d2e17f43c58ed89037081405c801900821c8434786970bf61a1c2fe87190882206c48c87672a761414773901d154e2a944b0864715521e9437f8bd512212466a9d8e3491033bac2ac8df49037081434b84410d1e02e428685051505081600c82051036304471c48698d4a1cfc907481b9b82361a102c205003202e440d8919110227f434b931d0d1e1414434892a94f701ac0ef486980324c7480e8a7b0302367c4348d9c94f7006498e901d1bb2376c434c4eb10d127f648c901d0e421cb42b7492b9b3606046eb4919a63a231634786970bfa1e2a440c01910364c7470980b91c2213ac708869700324c743478505203a385c390872d0ade21a62a98ca0840b02e400c868f0d2e17f441082050f17141c6014205803220840808205259617ec2ff843d09623bac70d81ab1dba3b8c3c591670149081639787190e421cb457c80190202135410248218bf617fc2429298903745fca8348199a3a0c72304c73f0d4a1822402c8050aa6155c6f748059db615746f947678bf617fcafb46498f9216d2306c2351cd1182e27684f11db115d62409296881b1c84396804d00a215d2205c11302550d4e025937a8617133c2dd4225899e215a102c0b7024616da096c5fd0bfe1d9a067c1b52b85006600c8dd4818b161425d85888033033c0629545025a39e400c8ec3040a3664080868f0d3217f430081df00fe056c11a8ded1cc20be49454019840a3664080812d1cf2006474881510bfa18040ec818f036e06e47078ded1b6a044473b812b1056077c408807f046a24647304205819e0d4c062412d80323a442fe8601025a08943248e60825b033caa280c4819f0064748824b048e39e41bc8e48818b033c76880191d2205441028ded021e0c2c6cc840b023a207c09688490189102e00c8e910bf6180419683350666392475582a904310c2e1028ded021e033c76880191d220544347868701de04b408e832d066a39241bc950b0dfd04b608780451da200647488151006e17f42ff8819103e20949148467081611ac76784630a9a04b41af84ef1cc108160678ed10c160c2c40f820500323a440a880370bf618044028e790c1a39247078111023a0cb419983552a1608647558e611dae0a141548ad31b32498c206460d8616207c00c860d1d21201600c8e9106f23924306d3051c1d182e00c8e9101c203d407480ef01e639e46da8d991c62089404781b51cc20b8c06b430b819e3b44424830b018b03d407480c51cf236d473085f184a6162e1719202861700dc0678ed1040a006474881512452011c73080191d2217ec18583551c920cd44ab430b8e5e17f438c919906a10816233847708d624ac76940cf80323a440a880370e5e17f438c80cf1c1e0444102832d06a204741bc8819103e208473c880b10d2221c1858db50086039c914846706fe1de48cc8e6112320b046f68d171bd63b5a185c0ff1c1e044400c8e9102a20814196811d1042221c397871906a2033c2fe9363233239842f8835f1d8637b40dd830b250a38c2185ce0f022200647488205065a1cbc38c835102a2047440d883b06f2162a102ce0f0222006474881510616047440d883b040a38c437e858b9cf203c40cb81cc840b00647488205044a27e473042058b163924707811100323a440a8830b023a207c4028e79040a3664144840c840b081442b84cf1da908162c58e491c1e044400c8e9102a20c2c08e8821110e207c42480cf0bfa0a1410291051cc2298c30584ef1dad182e00c8e9102a2191c1bf458b8212383c08880191d220544185811d1042221c2fd860106f2085c1aa8e7900fe39848db835f06b637b46828ec2881b022c07680a08617383c00c8e91019e054401b87210e5a1cbc39385fb0bfa18042ff8719066a0ccc7248eab007e0de410b950b258208641aa82a91cf2020c76b82851cc2366407680470c16200c3fb94391bd63b3ca9992e4819f093c12589fc8177048c2dd40198b161034718801924c6383c0678d9903020c2c73c81610222)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a4709431d83ca05d418e8353040236ac07386fd1c490d4e18e817503ca009c4518e38863b05d40f2872d0e5e38d40748dab0232080601e86010bfe0d4a0f2c1e501da080418e9521025a146c73d8de701da39fc2ac80ed003210746e4922f155e0604700451b8dfa0c721e5c7210e321e941e58019083a17ec1af8e631cd638fc2ac877d1ac5141600c85fb153e150c25d8de11b7e18146b143cb9d320d7c733420580321c6439087a50bf617f42828a9f07964b141028eee8a0b1cbc38c83510bf617f46228c4717a2192ca8043cb8032150c25d8dbf189d0c7610081e501da038c077817501c238d46f88db71cfa17c473283cb1d2a0d7c7708df10e421cb418e43cb8be239947708df10e421cb49978ec506c60c762b98557184508060f2820101de05d471a80ed297239f2102c60518c1080607092cb03ca03b407181751b56389440181750df617c450a8e3d1c66012c6f2848b01c2006420e87210e5a17ec2fe85790aba358450d924712420de20f2c20103ca366c6c181751b0e1c8439685fd0bfe08142b9848108c20c746bf80e72972363218ec05102ea361c30085ff0372182c06980d51b2a00cc03a92031b160d8c4d142058e421a3c34b872f0e4e17f42ff8719025a119420b8d9d0a0e487c04184810372480c6cf8d951b16155c2f38363189508060f28d9b02ea361c07087210e5a0804b13857284031c8439787270bfa1c64477841683cb360c390872d08823604087857903ca157400c84070e421cb439787191b0a2be40d3826d166216fc59741e58aba0064203844102ea361c390868f0e5a1cbc38c818f04da14146bf81b90faa2be418e813482eb017c00c80eb01ca081410086511afe1bec2f88da51b16200c6cd84070c5205d46c18d85022606440f2844b289654aa0f2c8030aba366a0f0d59f122d05d607582011b0a08140728d7f0be2362c32886fb1b4a200c6cd862901c20064390868f0d321cbc2fd85fd03ca47546c4860502ea146c6ca83b118e61f544638c6082eb0804075820501ca35fc2f88d8b1b12078400c86510df636946c0811102f6200c6cd8629080e015402f803b004e021c1e58d95032a006c3f288b5106e290422585d102e90f2e00c86fb1b4a36243028d810e5e17ec38c81bb260e363c1a88197066a2bc20f2cd851b0205ec2f88d8b0df6369434c872f0e32364c1d783cb004e07946ca81bb260e0de41a68df7032e28ba0f2c5fd072606546398a310c52034c0f28d9a879717c46c586fb1b4a012c2fe851b1b2a0e4c0ca895b18e628c48fc8629027204b46cd420181e60f2c00c8601040a17ec8818e4d0402181437c8ee6840303cc30082050bf6440c1e58e4d12c217c4732804b007a023c8fc810d1af23acc02d82011092207c4b58dd906720472100c1e100ba080414294ce8453078402f805d10aa212c475822928c20dc432a426d80b6017c136480389f20792325c019083a2eec3148e3e83cb17f42ff81e48a3706ec17280d687971bf4102426d84da04aa1b7d5d5025109b641588b1088d081607880f306de2a9473e808f11463a020e9c23b049a093c12488031cd9028e08881932741006600c901d003217ec2ff95f70146074c1028eef0486346c733420583a6028c28d81d304da090c05180190c964c7410288211cca17b41e548219a36028a401c6990bf61a1c3008e41261654a21e5c06100ba08ec2fd86011a36371c6c583cb2a5208541968285030e2082136c1d300c2017411d80a30032192c98e82050bf61804aac8de104da54a410a832d068e0a14760818910063694410ca9d2b65200e05181d30a3709b42fd8601220610f668d8e5684db346c1e541d38a36200c76d8821040a0064325931d1dc203cc77785fb0bfe09b46ed8037287220f421e84d503a6367a28dc821003217ec2ff8e4b0032192c98e820513fa192c00c931d1562028c4018a83040a055c6078abb17d61fcc033926311862f5c98e851b1c252fae541820502ae2aec03388c317d5303e608801897d7006498e8d9d2b36366a0e9c205030e074a5ebc17d2b992aee01b80351b012a0e68d8a8283f305ec0fc49fd81c22584328808f2bdd200e72880188147006432585fb0bfe200c05189fd2ac236920fcc11103f127f600c864b1006028c39087190f4a081498e85fb0bfe10f426a8d9f1b3a363c3be85ed19bd200e34c85fb0d0e17f4300823b100609341278249048639b47218e59042a47548e14803847617f43008ea1048208d473540a3904208144fe80190c964c7455880a3157608140758035003217ec83f88031dbd2aee102817d1c3d028e10280a3157605f47014abb8032192c98e80a310420814075803513fa2ac47288e931007012494140a39042081407580350e421c643d289fd003217ec2ff864f087a41fc2588edb2872385c401817d0145208610280190c964c74aa6464b803254ec3254801a56623a2054c80101511d9e1318c188147028c0458e168c9700642fd85ff0d0e192c34b916e8c97081400c88210c9603cc771464b8ece3bc42fd801920fe3b747758553040a0064410950f0ece2ac41368bd70bf61cb483f8edd0092377401b8eeb0e4215bc2fd85fd157a192c55d4bd7840a2b5670d817b1bb9192e325864700452b4e23b851324a21612552c0f101d63632541c049008e398a4fec15702aa) (ReplayFast.packedGroup 6 0x1d941e1839913e50f0e90b89490fd6010430e94810d4a27aa1ccc94b11ea1d041b88d0e87170e2c3b28741001a26144f0898b07de0c6433c438b871602fc3b28741001a00fc4c289bf07de58cc8c18949076659121c5c31f07ce1d943a0867913c10cfe1b389f2863b1a3426f400da552003405f851b063a25fc4d1838b067e27d43568399137e1ed419083c3282e25ba1e1c3f10bb6178490889e113be5a744f843998eca15221c5c7450e8227ac02989f486af00f40208429013e230a19ec6a50e8210a49ce400d801a01044c592a9067a18744f5433d867a27d419fc7db00190cf64bf81fd0be6146c18e83c3257a24fc49e893711ee21c48b489a30e921ea43b283190ff6150419f400d863a00344f9873707960cf41ab89ab06ce272441b899122e20f0c0fe8371063246d21abc33d001a0f2c18e89f306ae0e2c4d0826b274a24fc29e8399134d14f647b85f30f5235d446792f91d9226b432289b3272e26a21ccc03d0082238c2dc89a887170d5c19e83cb063a00344f9803d008209ec41b898922e207f449f870711ee269c74589b30bfa1b7449a88e3135e175c4d4435787960034039807100ea01dc1ab895506ae20dc00683cb078e27cc18e836712b50d5e18e87a9001a27cc3ac833d0be60d9c39b92bd127e24f447b853d06ae246c295852d071620dc4e58399138e16e62e58a0a873300f402088e3138a0e6497c8c72871700344f9831d0eb20cf42f987a907960e2c4c5435793e60dac19e800d063a4af449e88c9127e23dc3d48759079617cc1c586ad0e6e00f40208711062e0d5c3f188610d9a263c4719491131914f64f9833d001a0c7495e893d11ea1ea43ac83cb0be60e2c30187370f6e1e048ec878328c6191429e891b062e14fc3f187571332264c47d9397132a175c4c7453f80e601d41c6453d80e6010403a853f0a7a0e347f3438ba2e20f0c1b883192c710cf61e5831d001a27cc39b87590f5201cc02080750c1624f447a877b071616e450789b1132e0dc41e1833d0f0516e601f80410b720d2219ec87106e20c649fc833d0a863a3a2dcc60b127a23d400689f30e6e0c743ac86450f0216e44c5877b93e600fc02088370ef61ac4a27477b941e26c40b789cc8c1700341e586ad13e61cdc3dd83b3125a00344f9873707961ab43dd807300e201d403b895487974aa44bf400d93e60c743ac89f50c160f2c3d4807300e201d403b88211316276c4e9897f118e00344f0895d0ef626fa410c9f50c160c7449683cf07a620844be460b93ea0f2c48a89f312c207f44bb807500e60cb41c781fd00e201dc30589da92ef01cc038803f00ea01dc4ed895d023655924b0c5f3063a25845088a0113361d1449683cf0766273c13588c7144214bc4db876514d9231e35f803d0082231a4b0c961125a262a4b0c96113160f3c4df4961863a0d9c4d1491580a627aa463c4a10b5e138a305c073007e01dc2cd84bb1faa434c19990cc87970f2c02989eb0c1627ca461c7c91ead22064c58837137d182e954897f0a36220441b860a910310a403a8073071a262c01f804103fa432c2dcc37113450f2e5098a2b096201cc03a85b9106e0e2c1e5807300ee166c2dd912286770dc418c833a90ef0114977483786421d52410c36712f5189635886248fcb3f24797818120891f060d38f66867341e419c9090863b0c743a8c7d913f51d3e7e595eb208d1ae636182b48ceb4b3485c46519e023f0c0be8fb28c9705547f4431d93e60c7428d860b937e05bc4d145b9937205bc4e8451b80e601c403a807713b50c7618e851b0f6e4aa49c4921d0e4a1d541ef451b863a1f5c4fa400d87a20032282c6a50d5a260a1e5c9b9133a0dc4515431d937619d451642058d5a1f0202ac5f3121a216496a40538ea21ae2006c2710d82244a005c00b0bb6178c502400b92ea175c4bb400980a600340058009000e015419c818d0e9e526a0f2c035008654fa0d4c1a91df1075e8f0938d046104b614b933281c316ec8f385b4817705d40968de503ca038405d8df101d2369cad690d90a36077a05dc175025a37940f281d7099e02ec9db41d79bea04b618e80e1259607940eb850510ae133c86c860b01c216e418e85fb0c02548409681df010201fc10a9515100208146dc83cb01ce39b2305c1e503ae141442b84cf01c216e418e85fb0c02440c37d89f925965484096820507963a72282c31d01c24b2c30585b903ae079439085fb0c021c64a90812d1dd63b74440864b22061bec3d28ef10a0a34f2325c31d0c16192c2dc81e506a61a1c34c82b3007a1cbc38c834f10ed192e0eb9521025a182c00c81e5054648cc7408eeb1dba039c4408db92b5a12c432585431bb9192e00c8d391a6e16fcab5460b8246079418581d68b730c74070944486a73a040738db883af0c740f280e106a651140eb43538032107434b868709b656b477180e91b71075e18e81e50d2e1cb40eb93b7024616b42dc41d7863a03840ef81d70c0207942fd9103063a146c6d6835302c60204397871906a21c8439687270bfa2be42b98417100a0764a81899f07aa37dc5fe8a5f02d62f6a28dc06b0e5e00f439680ab023247e20ebc31d03ca00f407087210d1e1a5c39787270bfa1c6428d820112564ffc0eb88ef02c6245492a45f18e421cb4397871915f216d228dcb831b5e03a473e43539b52)) (q (ReplayFast.packedGroup 6 0x1acc35049c78a46545a4e2d585016518de31b9198937f1eac74b49bb8d761ed435091f705022a0401949b9806a00e401d80371fae3bf426a8fd28c1f00e401d86a50c1d26de33393749367096c1c2460f8e7e183a48ac1a502960d7448a95c1236d0d260ae81b7069126c611b8239010600c423049af829a054c7d6400d801a47aa495c00d125519be006866e935b003457a49ab801a2dea4d4c00d15f902f600680bc934f00345e349a3801a47a24d0c00d1b95267e0069382933b0034b15445b801a116a4cdc00d29a915de006857693330034b324997801a58324cac00d2b5d264e00694be932300348fe498f801a2ce2167c00d059d0dde0068376924300344904133801a04ca4c6c00d2975262e006922c931300348c24985801a4e0247ec00d11f9260e00692e692ff0034974497d801a4b924bdc00d24c12446006891092f3003491e4977801a45624bac00d242525be00691fa92c300348fc41db801a076a4aec00d2375256e00691ae806700340194085801a02124aac4b51e1d252e8cc82fa925f052c441830c925b1b4cb0b491d8f6259aa48dc72d0e461ca438d9442922b052c094491388ee321a1cbc6d1072d0ba63a282e880e711dc039490b8e622e4247dc039125d1a9e35395e6919b229463e48c78e864712461c6b71d350e7e05f839e814705ec0514801891a20023c5c7cd0f1518fe349863e8a3f127428f467d87c619f208ec14702391d5608887548a7b03fc29e41ff82f607fa004c28d001122e61fc89dc9163038c46648a9817e4d22164c0bf05910d3605f834c869f02fc1a74757817e1d5a44cc0bf2391222635a93c890df11bc4374881817e505215dc6d5057521863a1891c906f1a2cb3748218d62596240bc03b2621201e006848f04c249823fdd2ed0bd649ac2a0411d821e0472209c4132bed004e0d78147021e1574009954680e7179c03947f58fea2c542e68cae8feb173c3f8c5cb1605111e22383c7078a2d223f1c3bf102d1f3e44492a28f731d249dd400b80960144281800a8e971d2c3e541dd85823e8a005c7b900160774a058a0283bb1ee450389791452143c025804d206e3e7c035806900a2077462d47b993d21ee42e789748f73172c4f447a982ae05543c1454f80a20134299854e8017002c5148a230b7e281a3c0c30f21b11dee8c58b108eab060c44c4351817e0d423a8c17b26091c1e93480c48e031e543c494768d931b2425d8cdf0afa2cca364cb29164e160459646a9811e5362341c4e70f16251c2df8b3a8cf300348b2466b890e538483f95d3081e563c2b3915f0cd61aec90292888c17064409540a381ca028a223d1dd14b1004e40888b10186004c22345b9821e4b7a2a4c03501de1fd22a0c19f039d14fe01a80e30fd114f627c80d88a3744f47cd84eb22810df60758bd6825f0df4ae0812e8a0b0b1416090ec89673e3c7c482bf1f350e6607f942e871f039c0768ef687172cf457b83e715fd0d5e0ae88cb017e0e121a4c90b27e602fc4654233817e525a10bc14d0255079e15882b703d6085a03bc6b10cce201a039c1530aae06bc0629291122d01c6006804d252901060c09304807f0d7444b401f8e824bdca24400d80e2007c0068985137e00fc259853e807f268c1ab8041007e0d2c1d991a513ad010600f803f008201cca2789ea80eb275c91a916080e71ac44f54071803e0c84259875480a709a41dd82910fe2275a01ec69f09bd007e4c5805313f601d403984b3071e0034038801f00ee0d5c3d38743130a27cc1a48645007a27ac1cc89db046627c44d1875b00820c641b8937f044643842a08fd8807b27cc1a4864500ea01dc3018671071626fc37c86ef007a25fc45481e6807b00f401f92ba87171dcc28d4349869227ac29e800d003e01d41c5850513e10e2e0068985003e01d43138233071514f60068985003e01d43b9823313e20e2e4d183710715146e352800d130a318c9c94349807e01041a4435786ae27d2282c231254112ce02987508717088c85d43578fae014c4fd433f84461b2202ac7ab0d05014e19f89f500aa1414039803d007e01d402983b3050e0a2c28d87db1dfa262c1c783331e6d014e02989eb0a0a0d5c4c581fd12ee00fc01e8f391fa201cc038895d03be061c83d43578a0a014c4f586a90d660e2c13486cf00e601c401e804100ea01dc28d83cf0f9225744df83e90f9e276c2498357255d0156282805507661524029851b0fb612cc142800d00e600fc03a92f113d60e3c0fe90c106663f3a259c0550766152428d898a80ab0cfc4fa853d0716141413486cf0f521acc0298285001a00f401f804125e2262c4f586a903fa01548618f35218a124c3e484b3255d14f61c585050d9e152428d83cf137e558c4d14505867e14f44fa86b30b7214144bf45b9871614f419f85b913ea146c4c589f306361d649f483b712b916e619f87db13e914f619f853d13e9152619f89f48a7b14f44bf87db07a20ecc4df898b07160c6c9f4875913e514f61d9838b0d9e0f4c1e7897d04de2fec4bd451b8fb624b2282c91304ea26fa1e5c6d117850f0e1de8700867f0cfc28d43998d620e6219fc9a3001a0cfc4c24399807e010445c438b801a261219fc38b242e25243f59313067e274c020861d0e8200f425086b509be1bf43dc93910a0a0eccaa9433f87320cfc4404399a42e) (q (ReplayFast.packedGroup 6 0x3c447d74d7f9e26061c7d84d7994662bec1df8b128107020ca234d6982f605f47864d6384c229024f3ca9113ce2962054c0a923a5141628284b2876f0edc1e28c7681ef02ac05680f685731a1c34c82b89ac33cb40c290429ab30a5c15386a09aaf1a1c34c82b69aa703dc0584d4f9fde05ec82f4d3d8d164d6a622c6852cf92bb66228aed1f953116a78818b03123c2a576caed1e6130266048c449a6f3f34799818120910aae14c82aa97bb060479646619fbe1b847f24363a042445c1b190de855b0ab433043398d16575a198c3391f7e3f041988fc280eb2f645e78bef17da2e0403a8bdc83f3053c0fc4d1f806e00ec01a8f0498f7538ca138c7a981b303468f4c45988a3e940a58fc09a470124022902e98c331f46304c0d81e2303268fcc0d01ea03b47964d1d8a0612046454a1380320ac46c68e711d0a284c7204d1b86ba0d8c8714d17811a202a687c11912c106960d2903c9a0b067c7b24c8b8dbe321e2838503094a118a62dc04518b530160788c0499073f7c37092fc97f72fec6024c09829e30225fdc0f517f531f612682450496318c8674c6198c6318263dc6010e65318e11d94d1166d3186123824f2191316e024804720313136027825301090ce619c8333066a41ea624c0431ed9192e0ac864a988f02249764c4582a2053c0a3900a9483012c5204c3b809e02122cfd1b90b3e0ff2608c35f06f5303e05f83810f49303660680eb01e63d02606cf2301de422a604c15502923e9a5d9c6291765301e02580f9010930168808f791f192ffe12c825f06a12ff65ad85bd16b12d0e0a78b4297f7039c7c04beb80a211f40424bdb804e04fa5ebc25b0cfd2f460a781cc9787013c5e14bc785122d7a508c28914212f0e1bb803303d219fa5a1c153028e404a405c0c310162d0a5cbc14902ae3eaa5c8c6010d0e1cbc40483508143498c00380a0922b044c48a4b8387c20d6c0f18b84936b156c5d4486d8d6a21b2337c7af0f6619bc4da85b51c7528a62e385bd158926d63d987af0b6a26d2511ca2914452dde0af8598936b17ac77246898c520d7c4da466f8cde2ddc3d987b10d361a442f386af1706058c3444b838f661ebc2da8eec8d1331342c9466f96f6476c3d787b10fba2e0c5bd87290e3e2e4c5bb869b0d221a245c886ff0ade197c3378c0326aa1ecc3d785b1172d2eee2e085cb1876349a5cbc5e71dd92e463d886910d121ebc3ee879d0dfd2e2ea5c86fe97071a6c348850701f6077c5bdc7290e3e056c0b18572944b170c5124b798b7e172c66c4b779dca1ebc92d4b759bf2389c6e1834f1c560ccc0c18a58888711c42214b738d0e1a5c26f4b719e5e0614822461b8c3610fa59dc2a129e52ce60db91ab06912cde59b8b39049a08fc8724b39966e435c12190fa966f0904127824b21b92cd68418241212d15ae2b5891a9667093caf6444d8ab24b7ca25844c9663094c1184b2fa6d600ca485c3291215247e328818b123d2cb69ec8a589653060c0c28efa8ca33c9c328400f8582003a593c1970f8105b653b8a3302da2a223e0cb2703561f02593cf6f035e400a0e4caef17ce072452c4b1da31a4b2a009c46b09d2004a58dc1f513052bf636f8bf495ef2a1c57ac5bd15112ade2e08ab6956329a43eb87db1562462c5484af1820a2c8a55dc40f216d2ae609f81bc95630c8453b467982c2042433c43c384d60f0a4a6d18922ba0c7c1f3894c85370a6c557c1eb0425162e08984770b16277e25d89de82b3054c0ab81591f8110ae275842b102a1122552c0372841104e08284852ba107b630c81ed08261cca54fc1630b252a767da903f030e3c5a11ad0a51ff205ec83441f183e208d2092c125257e06440cc8f7695073e0484082c1211528ae3e68a6d14562dda53ecab90ba62b0a536ca6d0b82171c5b84a6d96f216f45ba4a5f830205f47e24a4181fa021251cca2114725a6457f4a21944229f40b48c829443059c0b68ac2941f283c5108b3d1abe17546b44a31a98207140e080fb010928be0f98283004e0caa516c04f04ae0212515c5d316e528a651485c10b8e2ff2514cc070ba62ffa511cc0d181216f46024a219442354c59b4a218bb6478a50dca370bb6178c55043e587de294a1c5c38b07d60f92509c28d142318145af4055877601521f2c3e518bd283e50785cf0b92170c6ac4a0f941e2cec2de8b34941f171c2e08b2e87cb0f9464443e987d2322462f83e317950fa61f48b9707de30521f4c3e907ce2e2a505d47b0461281e3b28364940b17342e48d229033347c2e785cb0b8e2c6a357d27d0d5d1e2e3c585c10b9e2c723bfc08325c51abe40c877f1ad1015613586af00a9280e302847527e1280617792e10d4127f6493834c93f71b54a6e49f98e860ee42a549f5864608524f9c533123927c605f83cf2cad26a625589a893d701e41c2490f86e21d7c3c1486784ba098c1a848638c3a33aa2a8c5c70b82355a008c0e710ce218c423880b121e004406044cd84e2154221bc4cd086d2786082829b0c67561431949df829a1624948821693bb0ebca33872f0652267a2adcc7b0ab62e124edc68b0d26131cac294d886df17ec3a68732802b00dc0a780f10fd1003e11f8015101e0304007801106dd274e08985570c15274627680c6939f070431581be939b11fc27c82fe93971f6466f47e382d61f8a4e4c7af0da2) (ReplayFast.packedGroup 6 0x7ee19e83b319ee1d044318c9d2cce07ea431c01f0d4f336c3fa41fb995e1aac28787bb127e22dc353886303f50cf600f833d1632333c592c5cf16112c6600f833d13ff17042ed433d997e0ecc3ed8cd90af614bc19e8d77167a1d042ec8d2f19b632da19ec5c30679218e20e8862867b14bc2bd8b450e824e4449e88c90a8a16fc19e45db8bb62c2a2aac57b13fd0cf620e8b250c3a336c59f82e91631007e3b8801f067a153c4c58e48867b0cf42aa968c96f31d0c5fb45558fb60cf400f855516f233ac6138ca5192a33848f887410f9e2e82675c01f067a15545bc888b23e233ac3a085c1192630943e78b9e99d7170466b4b7999b6222a2aac4e7067a172c707433d997e1f6c9698b79003e15ec19e86b7079a32bc36a923719b642142aa861d186233645f88c9d19e233ac18c852f0ed219ea19ec7710b1a0ecc1ef82c91a2a4cb430e833c912b1b54a918500867b2a5467b8cd9193a33ac19e88949a2b336c6574b7996f2338a66dc79d197b1ad4b244cb79a2a1aac3dd893d1192151420e84290c3a35ca444c3810109007e3ed8e4b07660f641ed89b7003e32f46348cb70e7e152c610401fa4e20f641ed89b7076616d47218ce11516333c6378cdb0e8205ac35292bd067a383c00f893f192a1b5424988f70a3a2222721ce431c9715ec3ed89ff98f227fc3b883b307b20f6c67b89b719d64af449b91891c961ecc29989a918624f7c4eb8ba89c9724f44648cbf19ee1d046718a950b6a3364297833d0b7e151464e8caf083a21b2724c7931039390e1d985c119ae31b43a0854b1849206e162881a912b4e9c95e8b5e8e23151c38888949c83482c67142e789c2127cac142dd85ba0b9c3504e3f83563dfa5d8cbaf176110ae235842a9a0341947a881811fe92aa666f88a51a0129e68b985b2936b2ab45548a7906ce29aa131c2632c01156e2ad932b136938de04687fa9c6b101c234844a9c6711c447d4e318bd6073a682cfdb02f6413a593c9170256044c7d747c1964e1f040ce8d049c5f43640e24e2790763a7a305c1130c15388e24e92589bdf388c6fd81ad1c5d2b3e3e48aa38b6a527c2dd4a35946a2ab42e78aa29587337c4528cb4928f1e2c56785db15851e2e2e185cf15891a0e34189470f162c922a0c0e50a811fee07987fa801b06e400649138bda244a686d3511bdd192e0a7864a940b173c50249c78daa271a4e8c0e913a1274e0ab89d299f7041ca4e460b8292182a29fc0430a7d08f611e940c812b025468644e5828e139257ec4a515f92e5e0a78b96886f121421b49db8d36276a4e4c5fd13910b6e36a82da935b33ec4d6439581ca0e524cbc02d132d26763bb899c933302fc4cc445b8eee116a711c1970342383253ecddf14fa38ea70bc19f1eed28964a3878b1449371eac28dc69c27163c4654e11a1b20a74ab64e0f99c632942eb8cce9c1701240218f9c9c0703c407991129c033ff483681811eb1318e6d684ed1bd923363ce94e8860f337c4668d6a818f039c0639281060d26c631c89b0978b140c46092ac9653318c5944bb596f238025d7cbb50b9617045d74bb5978a16fc5da4dff9bfe380c55685c11541380e2df85cb158938064458cae9bff2b3c55185d7158537f69d881ef251137ce1ae835b2035371e6e3919e9adf15446b74df18d3e07d44ba4b7f81ca03c47c74a2b945629b45bf4d0d85da4702685d3ff216656b486c849d2c9d131620e801905ea0bbc2624ab79a2a34342e98d0a94fb05ec70e4a2994fa2b3c5148ac094fb29f45148ab69b1b37c46c68fcb02fe3eea6c6cdf1031236326f8cff3213e05ec8314def86b208e4191834c84372cbc10d4ded9ec63bdc0c08f769bd737ac0cb819d201137ae82381a720291c2e947870a9b3336648a54de787b60f6415483509bcb03a40094ddb9402458a6eccdd902ca0d3a6ecc34f261219fa6ccc4f11f3d35fe6bf817d02f63bfa5eecbdd1f6e36648214bdd97ba36640be8f0697bb2f747e34dd784be4f1a6eac3bb077e2d92557caaf0d412d56a85929e892b2d7c5a98b5516ae2d6424a8b5c9b9703bc07a80e91de937260f782309b8f1b0c14e86a09a1f012ca3a808f1a1d30160c081831e9d27d64fa812106ed2fee6028bfa9b3b444c6ce80e71f3d370612090ea9b7f0b948e64d9d9b3a444a6dbc06f00d616626dac72502313656125922a94170a8ca3e491f85e2282a221d097211e092c221474f923e1d3a332d0711ffe05ec85845058cca0212259c505096636548854dafabe60f6a6d6cfff1eba06048384dab8916164a6d4c4a7093a16c26d3cbd917c22f3c0b78bec9b3f0d641a84d9da06e44948798f9f001f052c007403d8d1a00f217ec2fd29d600f26cdd19903e20d426b4cd691f7a061c78f4d9982f6061c78c44db8d0e1a5c26d44e38d0e1a5c2714b2f93ea0d3a4bcd4cb1a4a2cba18ec3ab12f20c741d649f593ea0d2a6cac2cb21b532066408cbc9a1f1cbc3968d0e9b1f09cc0ed4d8d8306411a5bac72f12d62dd26c5c377069d3616037806b0b25360e1a7834b0e5e0ab2007c35f001d360653b8a5314b2218454947538ea62c422aac4870aa931f6191835098c301240229010824b2c9c0929008854b0a9495a4b2998c231f4860824921f5110e7e58f31212e42c482390ab215a05440248442923f4b247dd817d1e15194648f86511652)))) (q (q (ReplayFast.packedGroup 6 0x35643284cd187b20f6c191820906a132de65b9274987b48cc61e4cb795161e4c644918d163a30f43ed8cb70b75322639687211911333e7e08f25030240ea61ec74f187a16a265bccdb195f330c6718ca58bba329264ad6150ca132263978af8801f039c0074c798d221a6c2834b89971243f2628d05d1fda06047a44c4b9e8a3f8c0c09056987b1ecc34586930942520a60bd03d034e403260ac8dd207e06c48014bf99efa06ac81e4bf7972e2d0c7e44755806e4d0c3aa4b73803210745b94bdf8496093488f4bc799ae16f4665421384b6084a5e2c72f239e19fa5dfc25d04352ee638c87210f492ede65e82db2496238a5c4cc1721a22f1c7a44b498d161a4c37f4b458212466a59fc48914592cf623d847722a52cee0a681531f511e66267866f28d51e363cc878d0e652c96622865896431a3434a86fe8f2300d43c889ee91bb069c0d6900e85432cec150802911b928fe0c98a3e95cb1ecc2538d8f130d288e5118ae5199927160818d5913892bfe07980f1222120664c8834e8bbf20646af8b3d0bbe34ba1f8d26b27a10e2e1c58c8915fe0fc460a4af5820a2bd442b4b199ab2436257ad33309a12bb688a85e9211d02a607580a88f233c845768f328f0b1e443c28732901703944054aed8c523caa2c1caed0b0615f45df4aed977216045db49ed8e821cfc3a18bf8938f488ca6749779f420a0c0f9834c90eb1a84ac28fa08e9709546e446bf8d1a0bea0e5c6bf03961c6439786870f961a6475d83af13d91afea7d81ca8aa31d8c3b28c4a8397072c2a886898fb62b0a1dac5c723ad072e0e58977076a19ee66085c119990ed62a881cb12ee1f6c4e390b522722bd40bf9072839715441da81cb0bc631e20e5c1cb0d7e1d2c34441cb8396475c66641cb90ea28ec0e587db0cf528ee2e08cc08cf71d8c4e38a3b0b7a1eb46688be519660c6c33d4a3b8b82324a1dac3b5199a31e45768b6714760eec54a4aed96421c6c8ba8ae58b8a32ba1dad17907692b364e38cb10b06332224ad3d923be2d221dac875159a12546358b5917c60ed451d4495959a12545ec93d91475125656684948cf714b433d449583961f6cb2b871b138e45d424a9139076a17145ef4acd959a2c8256dc5cb19412b3638d917514452b262de8c6c958f3324515cb891961271e2c0857d1975244e1f38a688aa315444bb89128417082c03b4913945615443d98cc319c627b489c909f158e063c2ee8ca51226129c36a89c7226e14745458b2315d92b1e6718c6f16160fac2009130945715444bb8a2a91130e0c4444447888e2a4c5b283c117dd28ae5158a3b156f2adc6ea8b51078e31da55bca77148e0ef45494a7f87060e042934a6d94da17a42f5914e94db42d42f390b08a4f149c2928084947b0204a044a2b8aa225dc5158a3a940709245014a2b8aa2269c13989391a56288e2e585c7194127de139803292731ecc49c49dd841219fa2a8c9f7147a154451189dd0d5e2adc36a8a2b0d5e46ccac88a2893bb1adc13a87b513ba1aba511c551144633845ae83c71515288e2a88e0f13ee1adc3da827513b9154651d89f70aa228a41e283c714464f145364a3f81ca345a51ec9f70f6a1abcb2688e493ef49d44fb85518aa235942de8d6e93ef49d44fb8c6b18da174c63c49f793ee28ee89c85e9213d27de1df8a95077e2a241df85d3150d27b663796a519c1270e51d8a3f0c8e28f2311c0ff0c4515563748554930f1adc90a480390062b6a4b0cc27231631ba3bdc975138d18f6579877b15f50d561aa863d2331220e7fc906903023d52434c24d048a08fc85f480390062ad2431cc3d0bae3142401ca7f02de29d23f8c4e10dd21a82344d3870bb715e42ed85c11849176e8c585e28af3170466a4575aaa2155637886a08a9f11ac23891448a171b5428543f38d1e1a6434381fb056a542c32c4135983e0dc45ef40bb8d2e0e22005c7db00161cb43b88b9300162a8c919800b01761f6409a854f0bb6333a05dcaa30a9e002c00c86990e5e163c2c68779076615340c7879d0f421f647788e9d07e604d423a824f0762386c1f080bb0aaa06dc6ee817b1c7115562fd85fd159a2b244348ac68177006401d80bb1bea01142aa454fa4e2153c3ec85748a9f16d400585fd0f3a1e847788e9d0a9e013402780511bea39a43448edc8a9f002c2da87d9026a1a5c39687710fe2271c2a792cb037e15e471c88032a251fc62e5888a87e73bc474e824f0d1e1a1c1ed83d907e60a1419686ff1d0213dc71c815511064ac22bac00b026a170459245558296044c96b454f8d1e15d409c8ae512c1007e02580510a05002e3ed8555003e163c3b8858d001614cc164854f03f60f7a005c7d90b6a15543da87710fe2007c2c7858d0f261bf4a5c8863001607ec1ef832117fe29045e281250d050e9619483a5133d218e3da8e128fe3155400f858f0b1a52e43f883df062207ec520804d037d1fc62c787710b1a0b241908bff0ac629040df46a78da658d22aac7d90fb615522f1c5c118d9155600f858f0b1a0ecc2aa83db061e0a7c0fd807713ee270c4c391e513d90fce1ed81fb86220c4c042401f8fb207ec65a81fb003e32fc2e78b0483f71f6c0fd433d87e20fcc5c241fb83f60cf400f8ce316161a9cb3385e28d4f007c0fd8b0b19c6336c2f1c5e3194907ee0fd833d003e173c35396670fe1) (q (ReplayFast.packedGroup 6 0x3ee264fc18702f63c6a325c64b215e11cc853464b88ee11c48544589a71a34ec0f141598c9605642c44c9d930626246da8032987b427461e9060991f3fdc0c190668507036c14184fe98bf319c655918b183d162684a815102aa3f22282c50528d9144e23b851324a216222c6c58f0b1a02125dacbb51c1d317602280431ed531461ff81c483cf12540f34c45a13241740bd8fec8a0b198c2824a2ba0a65632431ca2b0bda44d239cc86318bd079e1ff8bce81330adc0f38d3d013209cc39c803c97a72f4c2f38c43a0c23d340c08ff0987b05f47a64be5858a3e1a5e9d05f1fde06047a54bb7976e2f4a511ca231ac205fc0c58f1894473d2c82f817d14452abe0918aae97c309548f04bd39a9e288a5e7c55b18a12f261398982976f2edc0bf81891f6d2ede82181831f8d2de609087d724e22de25c0c23f24512de609086a718161f641c383d90b6a3fcc88e8da702362db25b7cf9516f240a248cc91919bd2d9e63a837118251fe623b87f8826b04d46554b1b9ec205ec7b94adba6a22c6ca61458988ee1622566c5e90bce426a557c2750d82311469e86a0950353347c5412d820604b4a354a7b83023fca51dcd0909b50cc632883311b1a436426382ac93d701ec4f541e78d86079a35dd48f04ba1aec5574a2b9446143453687c90bce4272511d0b10f92426a4f4d1270bce4492303ca3d0c0d02b605687dc928b01a453d450b830240021dbd50323b5048614783b7128a04843ec8cc8824304841db8ca1128a27a445c850a93d30edc5154945876e33340908ada878335040b78c54876f0a3c2e2828f02420edc2de8ca2876f04841e083b7117214c66338cab193e05bc60f450b8b7e33021e0c7d9076f0484511828e824304843eb83b717c6048414783c1076e27a41ef844717da2fbc5e7894527521d7439b850b17b21c8c18f853127c62f924f4c7b117da2fbc5e7875d0e6e142c39089e917b20efc18f93a90a6224dc5f29189094e275c9ef8b8093d322e45e9450b979e52c4b178bd917020efc4eb923527510ede28583c1070e0f7c22383b71992332c61187a726d21d7c18c8371127a3a1c9fc8cb0876f142c22383df07820a3c1db894582420a3c1fc88b929623f7c4a2872113d216da285c3c10a162b1c28583c1076e0a3a4a2c387223a16f450343b7876e0f641c38591159a1fb488d936917c22db2487c5810b5f1cf4487450b824210d636f83f904ea59721e0c7d902430a3c21a8121270e28ec14784350b8e4e1a090c121086a0a3c54e8a810b222b341e085af11c90f0628585c719222f8c1e08b58892b4f6424a8bd88a172d9c5f88c9d07830f0404f8f5f0f923d32090c945051e04845408123094e24e4285827715c92a0621a87dc93f7147436a8275240e2dcc1519686928b4e1c21ac28f16de2edc4a2843514761f6c4fd85c117c927ee5e49369127a170446487b9196510d635a851d195a12743d989fb05b6506c06985fb0e9a10d4540866703b6563c6fe4945976e2dbc14789450243171c51d40ad8a3a1b5424e87db240e00645b9841d024202b42da8d52928b1474ad587350b8e32c45ce8c6b128a1f6c6654be1a64a1ee25dbcb6f051e2f845db8a3a87df0fbc612470da76e1c325f0cbe116dd302e1db8bd9077e2fba5f0c5c7051d2f4e2de8be49793174c66b4bb78fb655025b7c7db16dd2df60bd8f6296f3441c00790e88a17012c028850a8243034c0904b6f97e20a3c67b8ccd26d224f446487b9197d2db65f08cbb06e230825b5d0d9037d2d4e84b957d1fd52ae60da8506953b1b5486c92c7236526fe2fa86cb137d281e5f28c2506e233524f4c6d5258e1d8c90390d891bf1aac5a94859a7824ea49cc8b6a8e1f1b74aee470d816a02dc86c802700f22ae2384ccf9013e2db2381cc250e0632ca1b9c26b0522216446f91891e29015624b805507760dca381c16f19a9157e2af8c9886e71c0c1b944558db6115433195dc8abf157c64745a182ba51e21b9c70d0e121c3c1b985a08fdb32046794531926e237c49e87a70a6255da3d6c30f248a590c9ef95ad23320ce23b7c5570aa640ca3b1c8e3235a0b6a147c28f0e8b1f64561473f8db651b2147ca8b051e338a39cc43300650a3e93a828f0e7212842d6872d0f6a27a4657898d05ed1ce693986892a82329466147358fda1cb49f1463581d218d49e8471387ea1546a608992851f1a2414743738f5a0dca1cec6b5258e0e7416d428f98de15446ae8d770ec6352c6998c5d07ce0c7c6b387b3187a4fa44a687130ce62f2442c87350e921d1436b8c0b1ae217ec03b8667136e07dc5be956304d645f4366916d051e2bd46968d1306022eda2a8cce3077e2a745bc83070aa235bc3a0873f1886351c4db86c716dd154618380bf0aa20efc95b865f0ede08743d28e4106d6309c18f8739140d2de62a883bf1c822de42a58bd30cd135be2a58c2696df558c5b74b798e822de239fc7410e7e35126b2c0e10b4d333e6bf8cce9abf0f6432846618d6e0c3c13886610569104613d84109a5f12fc2aa4a9d953a164268bc32106a12b5656a8e389a2b25ac7154ceb8e9e1f243284cdb8e4a51e265bc3d1277d30f667083bf18dd2a763ec9275151646346c28cb7163a30f43ed8cda94bf2a7452f8f2902f63c0a66dc5bb01c21cb437584a10f6624d44c68cdb07b64ccc3284cdb852a) (ReplayFast.packedGroup 6 0x282c15188e507be1f6c3fc41fb8242008c0fd8107297224a44a28bd5010a04dc5bc8aa30f920bb437586fd0de62dec2b8835508821f6c17586f905c2071418e8315092a0354684431d95a22aec1d542ed8822522c18e42e187c20ffc18782e1092a54646258bd31886193c1764355807a17fc2fe892b118211820fdc1211a82008c5bc812107ea013409b83d503860d5486c95ad03f6114c16d43d580461bcc37583d50f6a00f438c8c890c922dd201ec10300790f5601186f30dd62de409083ff061e0f5446d94cf16ea16d43d7958487eb46040e081bf06aa4364ad689fb07fd0fce18781230ff90d6e1b1835d06b6405a1d5c95315a21ff21d2ca3b11f10d563c0905284731ebc081947d02462c8a01ec12d2905008e01e812102f22de401e80230fb608e405dc3870176515a183c7cb2b2e2cf211cc023007a2de409082390d6604040ef813728762cf43e58571128a1f6c3d78355038a38bc495829d15760c1c82986d719664f7ca988aca86ab1acc08081df026e50ec59e87cb0ae22f540dc8355162e0e8c54e95e90056024c4e4846086ab1f6c35987af07aa0ffc091829d0dae50b49ef83071596520c24f944c8473008c3ed803d16f20e1c5a98a07270e1fe42e08a9d19be2c5c4b04023807a04840bc80228403346c6f9902482e309d4b3c412f97622ebc5e085d7179502b6125881a80e74c5cad18238804705c41ef86b7025e1ed45bc8121004625144948bd500e604dc0db82cf176a55bc68889d907e60e92039cd5117aa24a44a28b790fba00f4090800b0ee20f7c35b8285031e15c459e8573193a1e94398872d0a6a1b9437b865f0cce57dc688941708c2421411b81b909ce0bf46f88d9d0552372c03994571bda347c7fd824b27a211c445e880f1e1e20bc7af4023824205c45bc87dd001600f409783df04ea1adc3a782a90402013401195ad011e03e44d180ad01b5008e01e812115aa002c3a78201009a1ed40e183a107ea344c36a9237258e561456d874f0ef2008c08292b32905008e5a9945914da008c3324331820a18ca100c7b5037e07042b88c9d040213fc8de4171825e519caf0803d16f204846c68929046205c40da81b708ae2ed20b8c03d02422de43ee8d8d125225143b894672bc2327418e84f70f3a1634a1d8b2501f61dec2238c6302e22ec218ec573167a1cc44c243078dd254842688af085fb278c82d412f87b2302c01e8b7902421534883906305fa0c1c898812f1fe60404602412f8a9a063c3ee8d5103be1de488e8145026e092c0979028860f063c0db81b907fe40a47ca82bd0226039c77c880f105204ac10b814b2272550c88e42fd87b2363210dc6e915e902ee50393870b82026666f953717cd00f6090809922e60e2405d803d16f2352c3ed87c91a7a33ac4a28bd50c0e584c4cd821a85d714cc2b885730eee248a0f3c5ed213102ee0908acf007a55745bc812103ce02644cd88db071202ec8b984ab286e276c51588c30f360d5214dc92917aa04044748b2283cf048404c8389095a228c5a440998b6600f669686f70dca1ad45bc812105d625144948bd505362a8c3ed87c92c2600f409c81b5036e02640f383ab04370c1c24a8bd2807b34b4175894512522f5414d812115461f6c3e49613007a15c431c91092d1600c4b23879a83cf0bf418e403da8a61bdc5bc81210ae200f483f89071806591c96381b903cd00f62b886b509be238c01e84a31a7a4b743bb865b0ae623f410d8cdc83cf19c410f84330562079a18ec4df063a34f467c429b9a5a0bac5ea8929128a048437286b528761354ab78aa3026e1ebc3ed87c511d25614a3595e904e60a6c4c1941285d70bac6a0812085db35ac69987611a8d0bae69686e50d6a0484263833104ae13bc55187af0d42372417582ed03850cc62638d2d0dee1b9435a8b790242352c3d787db0f921f145b5804d027204dc1c388cd176e2dd4350958508b60c1c198886311c2125222dd46708b626ea198c7db070e2dd43d78b79060e0ffc2f581c30662369a4ddccbf28ce4ccc4dd957496d7352c2638d2d0dca32c44708b6a9963352c3e487af098e34b437286b516f232c214dc29b0c4a19c2658c1bf0382436465883fe9a972a8c0904d4199d62a8a69dcceb1abd34b6090949f197a344e5bc8bb49a131fe46254cf9892a2f3a67bc7db15452f9615f8be4997f1ed4658ccb127e932d687390fd05823e4a659c1e32c864362566cacd226932c6a8582ac91b7527c46d4b978d6a2d2426f4b43972e2d0a657c29d055e1a8264ec537065204620f3c97903cd115ea608979075a115c3184bfb8ae2014447e4abb88ae034c27f8273193901ce80f8f8f1fc201cc88a43ab87562aec4bc4b3d8e2a1c6c2b94a7b9e9e29ec83144dda23a3fac0c1905a83bb077487b40f789ba25bc07b4a0d8ab6220a504cb3d08f245524f1d0091eee415400790508b1309c42c482b48ff332bc503412f86ba04ba1c2c1370709046e66f88a5141228343fc40238496056407a81210a9a063c0118cb513c62f9c5fd811b08ee40025fdc1d1107a499c6ad87f6804705645fd90971f9642c484790b51f0a092c01b8477004515962b292ac9947328c6cc4caf826a175c9c34ca59f0a420c80a9097001e423a651c4e909da3e725fbc5e721192d0e5a18bf7029a3e92011c0430045327e64f8f0902fa))) (q (ReplayFast.packedGroup 6 0x1a5c39685fd25721bec993954f16e6120c66f88a51a8e2aa42b78501247e34e42228d188147002437e81230516028600485fb0c02440c05086f90e5e19fc0068019083a17f40aa822521b21d846f180a31bee29845318a6512ae191c3aa40a38ec21a6439783af001a097c9e38b2d0145055600485fb0c02440c050872f0cfe048c0aa8df70e0a1d84050c009020617ec3009103001a1c8439782a30f921f741ef83db06a24e24a734009803200ec34c85fb0d0e0eec3e28719056e10cc45182050c66284c21e828716be002423a81d30c0a36246e2830d029e2194050952680130a1c00c8e551bc236949ee82450012053c55284270c211e6e2fd8b5f001a17f45218a4d1496191c9ee471987761a3c343830b0dfd0eee3e286f70bf61a6439786870c021c6415b843316e6249c33f85bb07764a7a38cc72d0bf6180438c89270246038238cc7c50e421cb434c872f0d0e1c641598a9d15f21d842da87d71bfd1dee00692ea8eab3b0471e8ea11caa378470f81751186091c3aa4705801a17ec2fe8a6714ca29845318a5510f60c3c528428d9caa0a346d246498216122c49043798032107434c872f07be36bc5ff837917211036006840c8c671a6434382b3003210742fd88bc843313dc37f42058e5e17ec300820504310eee09183ba814738ac9b380a2881b2f5449488e88777003439785fb0c02249c33f953486f3097c00687210e5a1cbc393871927e64f4c4be42058ff20d3a051c0191c563adc6e88e071b66150c0514155801a0e1a037c72f0cfe00346fb8a5714ba29540b78a64801b01bc0068069259605520fec3bd040901be006840d00a2013403783ba801b05541bc84f7001907e6397834d003210742fd8ebb1d3a3bc47299195153500361bc8155297207e41bc81550f4201bc34c872f0bf61a1c300943b03b224a415b8215069a00340fe437986f22ee40fc806f0e5e19221bcc77b02a900360fc815500de1a64397800d07521f920fcc15506f213dc0fc437983f20de40aa868f0d0e2e2a1bcc79d03f30554390871903f204241bc94450f490de60aa81f90cf224a440041f986f21c8438c81f90f4a468c0aa43798d0e07e434786fe83f3006420e886303f205543cf863316e61e6a0fcc79f2a161f1400c841d09b601bc38281f88573006472386051d810a2e5b985ba83f300642fd8a6114ba10a452d4155905e07e40aa806f06f20ae20fcc1550e5e20bc1a788751c7221d40fc8019083a17ec300828b04320a1441787190f3a2ca403788c3003200ec2fd895f151a2a14213952e851701bc0aa882f253d0a1e143828b1b1105563e285fd0bfe07e4005923100de006401d8e391dba05d402484690f421e7474e8ef1049e0554915818f26ae06746fa486389b6218a461c14f1185236e086813e918705546e6482f8f4207e60fc92b3105d2306120823f1cd922f6710938b26422d7a431c06f10c510f600c85fb1b26391c5088ec083f321d441786fd1c7221d43cf817500de00647758ddd1c3611cc2a1843d12c607e2451c1751c4a03b46c348758fb617c2431c0190bf654f2417d54f00de2a2a3fcc019083a1a1c300825b10111f9634c872f0d0e19fc1598b2c8c930d3c5aa42b99bee1cbc1a78a5883fb0ae400c841d0d2e1a1c26f85fb261e391c54c8a5b03fa29221ddc80512c901be3fc864907761cbc2fd86010f4252e4417834d0fca355c037482f8c92206e01181d88ff30eec0058b1d0c911f96324943b07751f163e485f08f371cbc2fd86010b76048c3e489fc8ef71a3c34394450212041c98d43bb8ef6192400c841d0e421a5c396872f0d0e1c6457c879b1772076401188671002137c2d983ba8f371cbc38c872d0e422be43bd86490d1e17f42ff944500fa01a407d8109118211842b781d90d5e1e0600687d48ef7192439785fb0c020404a228bb903b2008c43383510ef60d3a324c7210e5a1cbc38c8af90ec2192456a430b8616048c112477b855208523b0cd1512d637e40c18dc28777386c6d081811bb90dce1dd83728d670ab443a465baa72337a327c105099e2c8a319d6510e5e17ec3008351055201be494821480db01bc03688e88baf0d6463e823082d309e418a416782d2059c636458d962212ec5824589a766139228cc049008a348c63085ed2061142e1ac8c7d262d13fe3588c0089df02fc66d44959ebe142c839444995de2c441b88af2886755546c38e2b031a370a0d2c46b08924ca428c4195886606540d2900c804300a4010802704ee267a22dc16b16110a9637582a488af15f4627419b96363df20cac19b032a4012219d099204e064482e43f588e650aa1eac4cf29ed0eae12b8dc8831730f45b8818b02fe3c6a1d2d1bf08c10e164bf83b086c72f94540435b81b606fa1aaccf317de0dc4617431d86b60d8c813835f21cd0c1e2e585c11a4d0bb6a75858885c3327c3f241219ad234da05dcd6d0b7e34d2011c0230176468c0908b79004602ec170825f070a0fd43a742eb8f42375a170ccf7070d08e61278dc083f71ebc091803c8177008c170810702420bac11c802305c252e409081fb02f21be45bc8b3d232202ea11cc02305c2041c090823905d704dc0ef42398242008c0fd82e129721be45bc8b3d2322041c37986fd0dd6077c5bd87dd060e0e9411c42e183f61d3c09081fb02f2008c5bc8d8d16a6) (q (ReplayFast.packedGroup 6 0xfc607283f10a8112362468a2c92d7053c0bd8e3685eb00ac20a8d5285df07040df905305de0bd42554965877229da4b1c6b700111a0e512868292c32c0c2df8b0892bf008c52c495780462a524a7c405125a0bea4a6c92706a1177656e8abf0bba2aaa31dc63b152524e60059190926b49042d341f9a33207a48f095dc825b17ec937403d807a04b40fc492b8f4259022c4c589122d248e02692d0923b17ec0a149198dbe58d414740df80462a2a04bd337012e037a339c673129a253a47ec1b714d9118e7ef95cb08c521d643a8b9a91f309dc4fb48e991d23ddc0cb8f8491d3067c0d5904691cb06fc0e083fb01b5238e0aa93190535237e39b94ae91bb1ab446f48cb8ca228ca1b7c6d5190d0a9e996836e82ab0a9c0aa48c3817e4ff2460c6b7088922f66d383b91825228e4ba8bf500652206367801890ef1ab43558b6890eb2e3c5c2816f1749025e04b84428abf157c632433f958229d4556833f15b1008694982f50e65002600480208c9f0024327433180120cc2277c00909dd21b60048d2e854b002415246bb80121aea2b2c0090ac90a0e0048282825b0024096403d801200f2432c009195d086e004821a8b4300242d047ad80121eb2431c009138920ce0048ae48f3300243cc478d80121e321e4c009079120be00489c68f0b00243c2481d8012356240dc00915e915560048554902f002449c48058012261a400c00929851ff60048b188d67002435942dd80120b722bac0090ae91fc600487f08ff3002470847e58012371a3e2c0092b6d1e6e00494828f0300246ed477b8012582a3b0c00928f10ab600482ac85570024155456b801215aa2cfc0090b3d1d560048b388e670024500472f801227ca0f6c00903d91cb600489e0869300241a4435780120d5a380c0090e011c9e004929c8e43002448e471980122c8a383c00911f108ae004822a8e0b002440e47038012232a37dc009133d1bb60048cb88d4300244cb469980122fca34bc00928e51a3e00489348d0f00249ef465b80125002319c0090ff90bde00482f68577002415d42c980120b22308c0092b091836004956c8c030024ab945ff80122b5a1a1c009068517f600486ec8bf70024a3b45f1801251d2271c009287d136e004947e89a30024a3544038012100a255c00909a1116e0049162889b00248fb444580124212221c0090d4110f6004873288670efc63a43e587ca29a220fc70318d90e1605f83210709101e203844a82d706c4805405582d60152206c6d70d010fbe1f78b9e878b00ac01884ab03b50f0e01b942a82cf059c1ddc45b15f50e96548837994ee462c534413d8d621bfa05bd5ad016a02dc3e0802700f204f21a9cb59078e332a186cbc31655066e0cf819a8617129caf2405180a24342175cc17032e0674802415582aa30540ce90068573095c6cd42a78342305214dc29b035a06840d98f6e85370a6c71f903e8537065c0cf8f74851b2a445428a6902de29da145d1f5241a1d945374287931626441ec421989064902102cb13078a2bba0fcc2a728f901ce598807283a7521c44041758a1a28220aac19711b900360a5800c8247347c221411b93ea0d3a051c3211355028610e8b8280db055c38340518072280a027c46d0899006635683c2801b09046084009809e00243478687001a52e410c400d8012013c3bd92ca8013003402880091de2006420e84e309b612c4775804f0d2e1a1c2fe85ff1bba150c0a9886d074a3b7437e80a306a624ac047967280a3006420e80090141003603680091de20064775804f001a37742a180510246368425a8ee302125114a8f811b1565048e0048ef11dd600646ee854302a600342fe85fb0cb611cc027803b020256b49198db90086048c37e94451d020d4ca8f824d1a8616f49cd4123809e0404004868f0bf61a1c30086ff288a440c50581f880db00246ee800900da368400c8123096a1bdc771412380123bac00c854300da368454b811b8302386a036c00d0e4e013c347829a809f013c0048e3902ea01b400685912b324d842a68123010a122c00685fd0bf600249b0811b1de2546c32d41238032002408d8ef108ea00ec2fe8601028a05940af8ddd1d3a37d4087824f10ee0d7c306411b801a4bea051c0090032205c37e824d1d0101b6004800d0bfa17ec03694fb0cb501b603680091de101b60048019083a01b4050c6f709b501b637b800d0012544455485fd0bf617fc71c8eeb1dc605d40ab806d2bea120c912854d264e562c73488c1023501b600480190bf6003466f88a51a8a107c71c8eeb02ae20cc76e4051801a17ec2fe8d02801301444a2800880a30024027c00d00da0144027804d0e421cb42fd85fd172636dc4028a1f142e286450e864726be2852037c5c11511002600480a10be2048c8e786990e5e468c1a887c9075e0764011806e814300242fd80a30be2048c0508155040a284c21e82870e5e048c0e940a18d0e048c34782250141074e102867f10361e6a051c009001a1c8434780a32a121e040ec4155881a0022051c68f0d0e0c2c050c40d0dfd002600480a102aa028c21981d30246473c5e2828b1bee00342fd85fd14c2298c5328a430572191c146428b82462f148e7800d0bf617f437e82eb2a9e196c952891883a7002405086fd0515028e00480a301421f241bc8155801a006420e87210d1e) (ReplayFast.packedGroup 6 0xdd403a80bf026231cc16a89a318d104c62fa86cb0446193448682d90fee126430940058fae020c3ec8003000a071c4e28859126e462409841c7800a01562a6828e800b1f5c0418003000a33844e58055126e46244eb8c6e80ab2374ab3400587f60f843eb80830fb2000c002805510b21fb202ac083000624dc8c489d718ee31ac6329655272e31c432288cf18d10016642818f00aa001463b8c6518ea31cc5a88c6d11ba125c9ae85f50d9609a490040058602139c18f89d704de223c44688911126217c47f887d0b2a250c0e387690d9618b4111867d06d21914127862f05b2052c220846f01ce001444a919703c22214286880b065a0dfc3be85ee83c3275c449894306aa23743df41c799de4ea46764055804616dc1ed8d0d21d2088c1618c7316c2334c02a8c968263275c56441279252070a05cc5eb17ed00fe4ed83770cfe271c7d040038fae30bc3db8003170a1f64616803f051e1edc1fd962f0ee6488405c803f01061b7c61180d5248a304c09383bd1695049e39b80d5248a02fc3db8127127a23d48c795410b7a19149228127127e216c5a78c5510ee09ac3238c53066e45f48cc86fd03c502e601f80b92c5e1c8c6138c2327c616f461241278e6e4bd48b08b4c8173008c3db800314a500fe3db80032c422e1200fcc13077e29a2001cc210fb234cc01f95cb0eea0e5c35287d90106520449e88c900061bdc28e9397003e0b1c8bb80b90d7a31cc1e082e9186d02e661c82e918ad007e1f086a50af612ec4918c1b18724e4c1748bed1332315a001c3970d4a520449b803f2b960f843ba87d901061b7c3d8801f15fa000c25d8c1b27262fb44cc8c57024e29c2001c01f0d4a520449f88f70c1e24f446483e10c061d5c3a082bd0006071c166849d095202e4098843c817314ac2a284291839000e35294811282165449e88c90a9a180c3a0818f0bde02e44b380030c4e4e5c6748ca708ba1914a748da90a56158c2a7860902c6151c210901503c242b2001c60312ce4d84b0095990d4a52044a085950bde007c1f0854d0eae1d0415e84e7031e08dc1668da905a2140c2a781b90376425c59a90ab202a42b4823814b0842044c136800285a312a430184530ac213f433889db134231ec33a42cd803e339c28385610aca034c098c9db062e22f41698c12817302e40988507037205d65518a6c8263180c24e94711b5205d48a440b999d211746d488fd0ae100fe15e83970c061f643ab86a50e82020c36f87b10b22107c1479481127e24f44a088f710be23242ca860f007e1dcc7ef82cd038e17bc05c84a7093a51c46d49149085230d42de8c3281730f8430184e7031e339c283907f017206e40dd90a90c96404c822842902260b4407a8515117e20a409888970ed50b4684682d10df2587a0e3c1c714da36a42f58603031e339c283907f0376451c8379035084e10a4022858b0292209c415926306fa3d6c1b786b50d6e4eba1b7c4430d66435430291510df20eac57f9111170243c2166c7730f62143437b85ef2542187c0e384f309f215546e4807f0ec206fa01fc3970d4a0a3ca40893d119200fc28e8930807f0e5c35287d9051e52044a08595127a232449f841f0b221e9c00f803f14da0b1c2da883307390b1e3a085b1124a14ac2a28175885230e435e8c36807f1f64147841f0c0617cc0e385ef003e1f642c882bd0dbe063c3d88bd512520dbc4f182370ce202149a681b9019e0514ab4872301c2450c87a817513d240e4800803f008e0b1c15f8241059a2094484911528b6124c3fe8f5e883f12ec22b8cde872f020c60987e3057a1f6404186df0f62309c616841f1852129c35884430b4a0f843e888611b4e02fc1cb8c2b0bea1d6c3128389184518964d287410f4e14b44ea8317087a14e429d88f916960ef443c92f48b4b129c36f87b12ad23f7cae585a50e2a1c8c4928763073a26ac15686248fc7309c3f183e12b9616f461147e384de1d043f1498193021ef24f0c3bd05a5272624e89c893b702fc1bb843c88ab1b0c1398442845b597c904845d08aa08b461d8137258527263618442938f1b0c2218277179124c660e8c2325e630823f1c7e314d124660418c76921f298c537890f1579020e48c86df0106008cb1a88b915ed0d4e5f18c2306e23322041c3f929621c9436f89311fbe58d445c9335138e276c8d9828f0b6e27244dd808313c227cc1a989f513ee16f464949f7813e16f45ad49f59eaa3d0c15f8f3c86a70d4c64888590d5624fc5fe8cc704d226fc66049f3973a16f45cf49e3821203341b7408393920fe499a950323b6020a4e4c9db23e203544e449e191721b7cb1a8af7051d020e45c89db07f216dc36f9635051e4cd449886fd139229b406680830629276e1fc93351fbe1b7cb1a839c93930fe47ef86df2c6a22e437e828f0b6e321c68e8bd514d9271e36f963511722f1c14749c58b7a335a4ddc39f046d26ae8d684c91c45267e3a4957092cb302c4b28a9290671adc3d98009106525966058965133d268e6ba8c70933f302c52c40ab8946009c47c80ab0fe11eee9a293b50eea17ea096c12d0ad24d5a169c2d30f75176650d8a37158a176455649978bd22c2a4c3c4c90b65164e0b292530b25162e0a493fa8983155c2f3858a8733023c2608687073124d6ad8893492fb0cb401140cf82b6033a1f7c3ef19b1))))) (q (q (q (ReplayFast.packedGroup 6 0x114c0ec8a5e88a7076458584530be20a6a229c7b50f6612aa0c4d34f11de056c30a934482ff114c0bf81891f6912ae5108e0c893301e44714497922629da051d21b0145124e08c803289070c3c138967a88bb1a5c61f4459952a338c01185c31629115e0e281c101f6036a09ec66702790dce291837288ab0a742554453a07e060c7e2444d8db619da08fcc6f19c6309c08f8ba0838f071cb27444189e6110a219c0ff0f01109e34a868d01fe116a210c405196d107e360938f1a160bea1ebc0b909c5012e02589da878b012c4e343c1809620ca055c04b01550ef602588f88757012c451428780960a1a1cdc04b07890e5e0258818870b012c324437f80960e121bec04b0cf10dde025850481ef012c07b4375809629fa1b9c04b1111072e02581ca86e3012c293436f8096362a08dc04b02350d360258978863b012c3b343058096201a051c04b01450c0e02589a88603012c2bf42e98096264a170c04b134d0b6e025898c85ab012c37d42d38096266a168c04b106d0b360258576858f012c4cc42c380962642156c04b06ed0a4602589208507012cab74133809604ca136c04b131509ae0258c1884cf012c4c4420d809626120f9c04b1305078e025897e83c3012c4bd41db809624420e3c04b12e902e6025896e810b012c0ed4033809600ca035c04b010901563ec80b900aa1ec49c486d30d6a48640b793e708b64b1c0358ac327ce466c3e0896082eb0b842f38bdc82df012c4c6868e82631e642558a6c81a717ac88840b980d601549c486d30faa48643eb87d90f6202e40698131258e42cc3b141318d6a025c2c886b5115207641d187c10d1e110c36485b522ae45348009039216a41cc2ae817b150d034e05c805527121b4c3ea83210f6204c417b80d282630c841d1834e81a71ad436987b10886367c31f40b9809601ac02a86d324321f5c3ec8321017e1ec44bf872f05ee07642da8ac31bd62582035c04b00aa4e2436982c924321f5c3ec8321017e1ad43d8891d022e15ac3dd812d12fe1cbc09d930705b6110c561808100fe01e44548351012e128c4b785d7079a16d48cf820d0c86540c3a7867115da294c0ee88e9138501a62f4839a80ab1f4499a87d72be61f643ba8ac30b2201543e887230fae1ad407082810d3e138453693352bd101563eb87b100d2012c25f886d050209fc02a40698fb21bf428e87730fa21dd439180690d3e0a0413d849b0b56130c56184b3175901a63eb87d1266a57ca026c0b92115012e069806900d60754025804d0f8225ca069c04b009a034a093c6d30885034e4a281be812b0f441d740758eb219a2029c79f291900fe3c695a080131aac42e948080071f5c65687b10dbe127400284550d6e002403a800305b632b4002849d0dbe11343d8845513921a5c35b8009055a0a740298095235a103c3ba803e812b1ec400286b700121a5c36f849d08aa0b6c00182ad13920a74029881d197a120c3ec8e752b16360a041ca91086633ca029c4590466263a001c005093a1b7c22687b11392000c041829d12ca014a041ccad000a127436f87b108aa1adc0048075aa4a01560ed85b48007008c3ec800315220dc452c40538dbe000c24e92c70a3a00143d8869708aa01cc3ec838700a612c40c784e70f9a446401285111176213402a85e4800b1f5c002405383722ae418e4025a23217ac8484005800a4b1c06982db0f620bdc35a92210fb21b7c28f8083050600c40f9805300ea539c9f58cbd08c6009428b40759f420f6c1a6405380a600141ce87730106008c00292212ad20f846c04053800a4b1c06982db0f620bdc35a92210fb21b7c28f80032b9658d4a5b87d707c2025414181f300a60f5c38583870fda21d46d3886116ce31cc11190de80a74b1c0dc82db0a3a02fc2b281751585001603a80050fae2462002c127094e0014a5e962e800b01d400287d71936000c5b28ba700a62a4a093c7d700ea00145b28c9b19ae0dcc5494075800601d418f81e10e6e05bc093956907c207f45ab4127824e000c03a81e10e6e04c418f87b711ba020c3918775038e0f8c55b82d2824f58bcb1083fb01aa049c3b986fd19162f540e141e1800a01d43ec8c9916c60ef41358859127e216c1488a908263272c03a88dd0e6e04c4b10828e8263000c18f8ba116ba0f8c4f040758f6e020c5a887d918ea319446e800500061b7c3d88c6f26ba24fc42f807518d6572cb10877507c22e3c134813103c231cc365937283c31f64653413198ca1c6c2998c6d18d226fc1748c73104231c203acc6526ba24fc42d87b70b7a31b42538b5118ca0f6c55b91b314ee33f41488f3f04ce1bcc22140058fae020c00295cb2ad21c8c03a8c6f18d616f49f18c6c80eb0014ab487232b961f6403a8cc919be16f49f18cd480eb000c18f807511ba00141808737024e04c40f181e11741078e001831f00ea237400295690e46572c0e3813103c30f8c16941c7a7c627ca093c0d5024e320a002c7d701062adc00241318fae020c55b400587f61f5c04187d910ea1f6403a8005158501d63eb80830fb21fb2002c7d701061f64001800513ae224c4a1855f26ba1f0c65d400591ba00143eb808316a20c14134830300ea599c6354075810631943ec8c7526ba24f447a893f10be24dc39b80030ebe27044de87a707f60f840c784e70b02463c3c185af0c8a) (ReplayFast.packedGroup 6 0x3afc12684790ca50186013802d005e373c6bd803f1d0e0dbc125842f0f2e3912023c007002e4d1408a8027005a00bc9da815b1c0a373c6bd881f008e3afc01f8e8706de1e5c72280411b2257c475c403f8a6e1e3401f823306861ddc10f404791b2001c00b93b50a9a373c01b80391cde000475880f500ae093423c805b018a3ad200bcdcf1c0a01b471440079c0a000475880071d6a11dc0c785e7002e3ab402381b51b6213b425b8634808f381400b8ead00023ac40038eb50bce00e47148047037636c44b58dce808f103c23e8eb108ee063c73780f500ae3a8c1a681d1107a49b4062854d1ce65a1423183e8802f000475880071d6a179c23b80570bee005c2a988ab11a60312003ce051b9e00dc0308e29090e057c0c780391cde000475880f500ae05ec0238007011a022c6d88d91180e08ec915846b0cd63ab2023c11100c238a40bd8037090e057c0c780011d62015c2fc85f701ae36c403188390fbe01240238ead1cb6117c33580cd1875035e000896b1d6101860c780011d6200e473785f90bee17d40db81b51c0a3a8c6d8842b058a010c0468ead13a2507c406810d039a1f82000c0391cde12140008e29059e08ec7028061031e06dc0da8ea31b620b14073808d0182203c42388510276396c12a82511d0e39142178dce80c312149a782ce8003000475a815f090a35ec0308065827e17fc5bb406180c200e473780f100023ad40af85f50ad23ae4264892b2c822334b1187931d7e2f7c32089ef00b501860008eb502be159c9be400180c238a40e6800100b3373c0f08e05032e28ca000c0011d7e11ec01c8e6f049a063c06b80611c5203c4242805703523ab420785e900ca153409b806b020a03fc6c88db103ca236402c406580ae134c6e78db103c2010c8e3400180c238a401c8e6f1af601940008e5b01fa3ab40e681a9049609147438e4503d2226431b81ec839b00dc6e741a98092063c0788057245220fc6e7814f83c22f4207ec40f084a132c0a74001847e0002032c18f007239bc0308e2901e2015c6bd806508da3ab42078425099617a40a78e5b01fa04ea0a7d1090c7207bc69f8442827717e42fa814e81af00e473780611c5203c402b85f90bea01ec03f823b01ae063c09d8ebf091a396c2f481d1107221040a7c227057e0b0475181bb1b6104ee0c7823b01e2015c2fc85f308f6000472d825504a23a1c722814f120622bc422883d040625f40e64001831e03c402b85f90bea00046d881bb1d4617a415f822701fb214c0e84001808e17e42fa82c1044e210442887e9101e000406040d7847601fc03d80611c52121401c8e6f0bf217dc09d81411c0a009c08681150a9a373c06b80371d0e0c744ae8ebf1cb611ec02380fd002a36c404687de80c3121401c8e6f00ae17e42fb815b059e042411d8e0500c24ed49a2854d004e043408a8dcf006e035c743831d12ba3afc72d847b008e03f46d880e7011a46a207ec5f90a7a21bc75640d79b9e009c11d85f50be603f475f825d091a391472d833510860af416080d71b6103f66e780270a9a12146bd85f70bea11ec0a78901120622ac422844b085e3ab475c8e450d42132430d40619c0a08ec0ad80391cde17e42fa81b7036a3a8c6d880e7058a06a44078851115e089c72d8255167e3a1c0a78ebe80731bf401c405980ae031201cc0391c520164030854d01fa373c0f0c17b1c09069693694d681fb38a47588eb50bda11dc0798eb51c52015c46b80c480db05ec5454061807238a475880591d6a17b41474059807238a40368e871d6235ec0af848700b23afc1308d6304d636c40818d9100c204fc26d859680c317dc2a685671d5a311c40a850880b3057c07980570bf217dc127847900b2391412c806b1482040c6d88d91008600d4a2d808900b6236c3ef4059849e38146e7842f281e1d4201cc06d1d0e17d42f980fd1d6a121c18281e100c23afc11c82591cb6391401c9357036e06d46e78ea31b620cd41658842807300e42fa85f300b2016c11488b281fb041c0ad806d1d0e3ac402b85f90bea11dc07e8c4d00d6396c11d826104b2011c75f8e45029e00e448088ed11d6019c420854901d2089c6c88db1057a023c0da80d681fb17dc244847d1d7e3ab40a789011156005a036ceb11af617dc2fa815d04be03f418e807117d63afc2438ead00da38a41a4838d1c0a3a8c1ab842b036a36c2036cdcf1d6a3ac42f680f304be01c4233815d0bee17d42718d9100da36c427581a480db17e4047806d028242cc2a682e310de396a036ceb51d6217b4079818f1c0a154c0bd806c89c73ad475885ed030e2a2a07eceb1020e03f40818e291b6236446e7808900ae061c3fd446f88e604b2217c5f90be60cd4101414f8bea17cc3be824f08f61952096c5f70be6150c217406381e638c2030c25303c1016e2b38ead0092015c02c846f282101662fb85f50a9a159c756846f0895015e02b8e29029e373a02bc0571d0e05446e740579c0a016402b8d7b0bf217dc6e78153028e044475a8de900b6018c48087df011a022c6d886011b21016e0a38de902a63ad4088805b00b2015c0308d7b0bf217dc2f9832d017e04b40c781b7036a3a8c6d8808d0fc21f9c406884b035255fc10182bd1cb60d647224063a30e3afc03180610bea17cc8e5865489c3330c2f08ce2895706bc7c844539516)) (q (ReplayFast.packedGroup 6 0x103c00d8d91002a00e4ada854d000237a499d84b10076069c70240478036364400a80071d5200e46bd80ed01c64cec7378db1097a42242fe403b9b9e00046f48917104e498cafd8e04806b011401a4039800237a46e7810f039a005402284e709f236c40718035811206bc01c401b800e3aa400a84370056005400384091d5100560e680151c523ac40008de91c0a044c0c8801b1b62023401d401b9c0a006c043808b1b2203e400380351d51006e00a8e29000237a40c88113000e3aa402280570bf217dc3f0883b0036364407c808f006b57bc75c401b82fa474a00ac0071d52005475a84871d6200046f4804500ae17e42fb81631c0a044c00d8d91006a03bc04587e10fbe1ffc0238db101f601ac11d87f31b9e11ac02495fa808f00046f48113034600ea00dc01528763ad200ac0151c52011c00d40598976144a024c4b12ba63ab2023c18f03b1006e758801b1b9d010600085571bd100ee07480071d5200046f4804500ae17e42fb87e10072209c27384eb02563ab42a68e72807317e42fb8b8c803700046f4810f08ee155c2f389df163d00560008de900723ac42f680f308ee00046f480570aae06940624007800e005475a846f1b9d005e96f944b0035005600385f70be60054758848b007638a40b18017085a12c42cd8eb90fb616ea00bc0151d62122c01d8e2902c60424035823b1b9e11d423480171d7e3ab4427837d172a2114743842f1c8900ee01f80151d62122c01d8e8702ca2fa201dceb90bee17cc00380471b2200ec258842d08ea3afc00a8eb1097e03ac6e781e1000237a408780571af61a8c054832d066a0a1472286e70d7500ee07580151d6200046f48dcf021e00ec02084691d5a27346d886171c4d011e6e780151d620784245803b00ae133c1ea8e0509ce011c02084691d5a273451f8db0808f1b546bd80f101ca39bc6d886f509ea218a020c1e1000237a402280571b2a1bf47374015800e00ec0008de9008a015c2fb85f50be611c421684b51b220054743943b1c5203cc02087790f3a3afc12792268083381400385f70be611c42168dcf096a3644a1d8e290b2205ec0008de901e615342f59264802b17dc2f9800708e210b425a8d91002a50ec714401582ca005475f848f2839005607981650bee17cc0038471085a12d46c88dcf007600046f4804500ae17d432280150ef2489c11d8243049a092472d8e6f1c8a040c05e81f8802b12c40008de9021e011402b85f90bee56b46d881992b3202c40438e050fc205ec41d880d0729001e01d889f114220ec0038e29002a017c23884691d623ab46e780011bd201142fc85f7021e053c3ef818f0332021c29e8db0802b373c01d889b000e38a400a8eb5113e209402080071c52226c41188a7109600046f4805d01e203ac0798e6f1b223ac40f08385023a3a1c1968eb9085e133c1508e44808300046f4803f122e153444b8823008a015c0338e0503fe0cb41b685931d0d00fe0008de9007306447024015913e001c71480151c09006e2ac8e34802b209400089d31bd1001e00380151d6a150c6e74015913e00ec0008de9008a17e42fb801501f604046d88d9101121f7c0878dce802b00547588163114e215400b889f115600ec0008de900360324756401b9136229c0008de9008a015c2fa85f3090202f411d806701d203d46d88e6f1ac6313414882591d7e396c74382291c8900560b188a710aa005c44f88ab11d600046f485f50be60424245806b0b362a7c11d87790a9a195471a8ebf1d5a0df45168014802f00046f485f508e611c423a84691d6a3ac475f8ead02c60424246837d002b2e5472d8e87047a3912003c89b1046227c01d80011bd201142fc85f71b9e043c05384e50fbe0cb40118e051b9e00046bd8181011a36446878db08003373c0038e0502b60004754803b0bf217dc0888015031e06d46d88043011a1f7c3f0889f101a11bc75a8017153e36ac2408eb1014a3ab200bc0011d5217dc01d80071c0a044400a81b51b62010c2fc808d0fbe227c2378eb5003622d42fa854d0ace38d47564015800e056c0008ea900ae17d49da854d002a22b446a8e351d5a159c75a84730a8616142f3927f1d6100560038e0502220004754803b0bf217dc2f988a108de3ad42b38ead009211a43f0842d011a022c2588db10d523642003c007002e38a46bd85eb0bd23ac475a848b02be0192003cdcf002e001c71480011d5217d42a68139026e17ac2f48eb11d6a507c756804908d2101c45586fd119a39bc75f824d0029005e70280011d52005c75a84731c52373c2a1812d177a514200bc15f002e38147148dcf02f604fc0178007031e0004754805700723ab422f848109ce0fc46d881bb01aa3a8c69284630ab500e602b85f70bea11a46d58eb100c613a44b48838802f001c0c78e2900023aa401d85f70bea17cc2a685671d5a01242348407115a22ac4508839085a38146e784b100ae17e42fb811102f61f842a081cf013a36c4ad68d90800f0164714400180023ac400b80070bd638a2003ce05000e373c01c8e6f1af6056c9da9345005e00b40138115008e3afc01f80611d0e0dbc4248797103e391402091a11b21011e00393b5002e373c01b80391cde000475880f5049a016c2f38eb4802f001c0008eb1007239bc2fa85f3002e056c9da9345022a011c478884900c2) (q (ReplayFast.packedGroup 6 0x3b2c70e81ad00b31ecc3da83ba807f01640678a7d001a016486c803f004600ec99a80bf00b60a3c02e90d9019e50d4ad68de719a2045427780b902be017a02ec0cf21b20a74ad6815d0b4204fc02e86930e024fac2cc805fa1b20a742aa8a6c80bb04c43c7859080b7003486c803f00460164067803b00ba4cd4a1a829d1b7a023cad681370272017c03180610e6207cc1a88b2b00b60e04032962105e604c4720406581f2414c116823680c750d439287750ee2156c02d86d707ad0186006803f0046016409b95ad011e017c86c80f90ade012c1cc804280bf436405f82a31b7a56b4361808f01f2158c2b4804b087a127c20d83410fca01ac02f86e504c9017e01882f323e61134829405d80b2033c01d823480b72cac1cf838d1bcd016602b80d50076070400695ad2816436401f8023266a50d404780f9287651146f38cd10e4a2eac5fd86ae80af00ec0e0800d21b200fc0119335286a03e48298057288a379c39295690ab5015e01d81c1001a436401f818f2b5a1b0c8348ecb20561fe48a0943b0982450a027c2ad009627740f94043881e0bd201fc00d21b200ec9df803f0be21ecc0b38e1c807f003486c803b277e363401f804f00861ec42ad8eca809f00346c6803f20a6436401d93bf0dbe01262ad8047a0d244c40c18ff8808756b4829849d21b2008c07c94451b0500fe36b800d2b5a502c86c8023286a00ec9df80f9007e1ec470e8ecb1d7a077c1c98d2b16f631fa01fd0d92b5a1b0c011803f01f20f5c0118325008351141a7403fa6620b8c595403b801a4364ad6808f01f2010401181b903764f1401f83ff001a01040dc8d8d001a00ec02081b92b5a06ec02180d505de131417282f1057a43641428dbd008e012480a817b1f590126011832d0092423c85590b120fa11c407a88fb028e3f2a024c023065a380c0a48049218e444c719910e809305ec011832d047e46748828fd6808f42f486d901b210643bc879824501e201140a484310bd620ac147854d0c15010e0068041037229f2020d1ab0be100ee006808f01f256b470e85f1037206ec01d803f8006239201dc00d1c3a17c40dc9047037640240a4804521b2008c9e2818f2b5a0ffc4e7918105e2131417790551c064144595906b01ee41c411f810d0bd610c4147882b221900e627d8733084e183200dd2e10aa9004638f87290ae5003e876820120560d7c890400d801a1d3c07d80cf001e004402081b90036220a009cf3d03023f72008cfad03023c3a007c74f03b21d3c06780fb001a003c9658495135e3eb4089818f025220b44438023065a511426094571b5a46dc37e84d6801f1d3c067800d01f6060496584951e1e01040c781b900460cb4a2284c11b5a1bf401c400d8e9e03ec78e8fbb001e07540da9009001a015a007cfbb1e3a1d3c0ad8163201212540ec800d82a6026c3a780fb001e063453d8181031e008c44b832d105a155c4438589009e0584a2b84bb236e0dec0069055048e4144825829f1a51003e04d874f0302003c07d80111106004c804801b86ba5114a2b40138136003c067874e80231d3c0dc8048801f011c04d874f030237b4008800f0036402400995bb0076125427b8c628077060404d874f001e004400d90090aae060404d874f001e004400d900902c2063453d8905209637b40718047122e20ac9d5805320e9006e0db801a8027051c04d800f1bda038c0218047101e20a448b80130aae1252009c09b0e9e063453d8181006e13dc6d692cb020e4f9c26b87a3007657b483a400f81361d3c0088ded0302515c0098d072012003c407803f00af4b2c24a400f813600443a7805700460604a2b80131a0e40241af90511bda02240718047018256ec15e8c630bae003c129905480af026c020403f83020d7c82880e30086011c04d80371052197448b85b9007e41d2009c09b0e9e04246d6810700f6515c0a880111bda02240718043008e060401b81d9004606dc631900905fa030c0098d9b101e3804599863920e9004604d8ded008e1d3c0c088830022515c1ae900902b6013c08380ad09ad013e04d81df0e9d004604d8883008e063453d874f0302511404d874f01c6041c4f584d7065a0d1c162904b048a0a24008830880931d3c07d934f03aa466c0ad945720120d7c1ae9051123e220a023c09b031e01060ec874e807f38042a691b080771d3c125824528ae50f4825400f81361d3c27b8495035e060400790510112038c04d8147007620ac4128811018256ec15e84e706b2412c12293ab0a7e41d423689b11c0100ee2ab8916801f038c04d818d14f61d3c0c0823f0582003ca2b8161035e22c4409886b120a1d1c825400f835e003a01ccf0f1e863c747aa89151e8d00d60ab80f300b22b4a00dc75500f6466a00cca6f14ea29143638018802b07ac14c8926800f097430c836128310006000803f1c5207640c78001800237a46e7810f00363ad40208217104e001c75480150bea00d4273804f1d5a00e426c8d90806b17dc2fc80011bd2373c08781cd008a1f840038ea9002a12142098d9101123ae46d884c905fd006e00a801b006a36c40038ea90c46132475c401b80763ab400d8d91000237a46e7810f039a01142fc85f70bea139c2ae844f115a1f840458e04806b00046f481cd1b9e043c00d8d9100763ab407184f1006900ee02380071d52) (ReplayFast.packedGroup 6 0x69e2d18302834b037c52c41a381be0722033d5b10f921f6c03391730b21019e3ed8066824f4f941984067824e56c40d181d900ce1b543d7864f0ca1049e03387d701be296402c83a480cf45cc0338127034607646858650824f068c0ec87d701be296451981d305a610040aa40678fb60c2c0d187d7080a076409380670349049e0d18ac303b2129c0938506834b01a454541a38fb6068a0afc15f0ec1068e0d1803f95861f5c01f41a381be067e4af83cf05a5067606f800917e20fac5ec4199ad121f72079c0f31f3213c489d418d87c60c7c13787ef10fe0b648f7836506d2039c125892e81bf037c3eb87db19ea337c1968a91004606320c9c4e10b92173c6664191886a001206fc7d70326037c1968191004601be0378a8a83270cb44ab819081bf0cb40c8802301be0de40bc87c905a5037e06f832d0322008c54a8191065a008c2e38a8681bf0cb406f81918ef22b0c3eb8c8d031b173c004408791ea21c4b48945f010d062e22c8cd8830f00b40138084830b408c0ce909282fb06fc8c0863282e312542f38dac82db3d442f38f5282cf3fdc2f38ff482cb1dc4163416386c632d20abc1550011054e01189e682a312cc0078b86829f067c81d41498356065c7bd4147801a3e1209fc00d1c2e411a09dd5e9276e00a49a98610826f0c042d4412d8f8204b2076c6d70dfe196427f80ec825b06fc519412b817e0d0421e41298cc6020403e86dd0e1e0ddc228822f0065049e0948127237201a2093c7af14da1f2409385f107c20a6c0044129825204ac4968068825700243ed93870dae0cf2094c69514da1f243e983ac824f062c2f38a22800f076401189f103b2008c190804123a20b4c3e383af278a1a7c14085b32bd2137c3ed88c3000e33ec590411d8d222792088c4ad0065043682690e7030a3cea05dccdf060e02ea083c739177631642df8c4081ff095c4ad406380c60d3a07ec5c50b7a2a8207ccba9170a1d948fa86cd17322e842e385c1173a45cc5cf40ad8dca1bbc221405980b222a2032c7b525c203fc37680ac80b3043407c8111020e072c07e87dd0de21bdc37e86e906421ed433f825b00b201941699467130e2022088c32100830424020410d821a1f449b6410d85a604341fc936c821b0c84086868d075d043608380bf0f6a22a4086815d0f89043645487d700aa16c43da86d3168a59a421981250011041e19080bf020e1dd41064107915203f4083838d06422f5a083c0f906421ba437b86f1115219fc08383af02ba01fc13a827f04f61d2c404937105ad041e05f86f101fa1f7408387ca82171ed416a82810065041e28e8a7881fb03f41c188a881fb03f41c088a8820b0ed433d40fd864202fc07e8771041903f619080fd021610441d740fd864219fc16987d906e21f6c07c810500d61214290861d01f9041608485b7039503f637487b505a603f410a871902e103f6018802903d612bc2aa40f986420d3c3d083211bb103de080879a81d7125c54a406787ca2a5201fd3870bb64e1c01f85c7158d00fe9c385cb22e6317a004cb0b001200fc58387d901f900fe0048b0b007e041c584403f80ce00fc07c966680cf00243ec87f51615002601f8b01161603e45898b1126ba24fc45b8b050d5603dc58184b9128216542c6850f0bde03ac0048429161a108c20e893d11ea21c4464874112e225b4358810524be1e0c3d48645049e4c8c310922b017e07dc03381870e222bba082cb110ebe2bca07bc03f16022c140048429161a2c4407b8b07021a1d6cb2a8b0e81ef041458585bd01ee2c22086cb11161603e401f8b0116264d7449e88f5160a497c3228105001210a4586841d0b1a1e9c9cb8b0f01ee4c8c2fa8b09017e14bc1978aee820b03e43ee4009807e2c0458580f916262c449ae893d11921634582874100122e8c2a28b03160e14bcb338b0881f32c2c07c8b070fae03f62e38b1481f303f48b980f881fb1f5c58a85c1161100fe0868b0b0fea04148b98105094203f43da86d50a3a230439392c7187e00fc1ce410d820a12841c48b0b020a043458185c5160d04363ec80f6820b04143ec8111161104160828b05161203f4086811193fe2c52086cb0b1622015457786d30eea1cec29787ab27121f54579844915ce0f8418c94ab161e16fca5b8b02820f17043ec8b14820b2c2c58485bd160d03f607e8afb160a1f643a940fd960a03f45898741162a2bec6bc854b15e503f63ed863c81f32c0c3eb8b150b962c2a07bc7d7094e1ecc5888b130e6e2c148b98b070d921d742d683c10e362b8458586ad26f2237c49e864511922e8c20e9323161a35d458082bb197903ce27684e91f2d03c636182e681df0a9c21f40ed8d0a1afa074cfe11fba0b047b140e582c226ca071c5bb0395035e0e1829b161503363d8812680d301a45a090a2819312ac81140c588ca1242061c01320a103060228c48817b0f9c18f87650ce502c61c58452815b037436a845a806b17b401a40a98d8207ea02ec7af00b9029e0bf8c44814b1bcc417409d8dd215d204dc00d1bd902260b3816c810f1cf419d406d8e520f12033c023040901963da8aae80c71cac27740618ee2163c04081372c7d017e1588b8880bb1b041f9405b90ca360a02cc72d1035003e100800e807f1ac411589068077003470e8dbb03b238ec0c98058801b003401f85f10076)))) (q (q (ReplayFast.packedGroup 6 0x4f4a5a80710e6216b2038c0070fb21e243ca87a10e0a07d4ade816101c5017e003807700a20f2436b896524a6005c3ec87b30f121e7c195880101de14e4054861d0066110c93d86f300be1004ad580d124820bec1e594d280bf490c068808f24ae017a028c00700ee259492980170fb21ecc3c487950f421e7c3bc83ff0ab644b4899912f08ee020487e80f5049a01c419588010e0a14e42d09027008a0534069868f0cb204f421c821300a244a2069c6d50da22f8492090e7225618a44f7865680e344cc896925313d600c4014807101a61b5436880db26a211847c990e702c644ac2758bb281a71a3c09e80b3087252d402f4071805244cc87e824d225a03d4897847724a627ac14286b70cb2205c15982070da2036c072919900e231745a18fed02c60f0a040c0070fb20ffc4b287a10ab644bc00b912d00ee494c4f587b30ef24c0437586f303b6539c0ae84431fda426440b9027095a0b4408785ed01b6082c479930d161644a4011928680ef27ac00b879f1642097c040807704e605a2040c007002e1e7c590930102ba051492981db0d3e1a544b287d90f661e8429d880101020ffc2ad8a2f032a44b4897905d21320a1440e85ed210e3d22040c69f0d1a0b7416f8195037a2c2c92b807da25a079c897407784be27ac3d9832b100214e41de803304fa0c5200bc0e10dd21bc403e808101ba037c0c787950f121ecc06985a108861bf43ec87a10f3e03cc29d853900ee07ac0f78279113a4a241ff855b225244cc897902721ce417489586290226005a03bc3bd0066084c13e809100ee22741ff855b00bd03ce04085ac81c31ba437880810f66110c140827f0109037e00380de81bb001c37886e90102037406fc965088a111a06ec7a10fb22d1406e9257080244bc84c80b1132d037600380d30fb22d143ca87890f66168437886e90102110c37e836b088a1bb4140827f00ca084c202874b00ee34940b180330a72200418b819515c62ba456f88c715d5034e040838881770cac2008115032a232a040c07d094e12844f5852880fb1e243ec87a108fe52a43d0807d0102149400381df01c502c605d80d31bde0a6c0c785f102aa194406e80b103a645cc4a340bb817606840d6903c817742640cb905c816303746f7829b031e17c432885d905a602ec05840dd9bde0a6c0c785f10ca20a6c0c780e101be1b8424c80dc81bf1f543ba80de81c3572c06fca870b922a2a069cdef0536063c2f88651000e18ec22393bf14ed02ee0c781ae815f001c05782a3012236ba054c4190a76044204ac007156d00065618da706360ee43d38749272224f4464899f0f72000404a89f922d626041f085bd100602ec66a80a90fa902ee37086d9179902a6391877327c61714698409587724e4449e88c90f7229c2000c0071b4e1d241dc9391127a23243b587b90a5a1e9c18d899f11ea15342c8857d0eba16f419794631afa000477483350b8e393c2dd880312b2243c1ee84a10db20aaa044c00707bd01ce7c28b7d1eed01be0038c6b077e332a01fc00701c100e63e08008805f057438140078fae00e40178a2700de1de456185cb007e222c54e8ceb144e01bc039803903b2008c0038779158600fc2f1407380de0224039806e81131de42e08ac280e70d9c039406f80de1f6c3eb8cf4800f001c01c40418082349c2de8d2080df1f6c66f803f0af1001e1e78006809b01342f480d280731f5c54a803f00dd008601c802080e700fc612405d87fe28c2027c1c102ad00be3ed802f158600fc3eb8104808317142df8d54805f00bc027802f034a010402e8073011207642009257014d022601f8329064e10840e3868280e70764020805d0ca21b043d7807304ea0ca419383ad121624b42228611082a00ca039c05d03b219440048d0b0d82010438e87cb03b21c9401787af05361f043e983fd0bf602a413894e5083d01761e881d9005e1f243eb819d080208d2020c7d7005e0104027c0df12bd0106020802f03b210040d19257007e022481f404184ea0252017c7d7005e010401783d30f5e00fca1a85b305765a6c22e4041807e1a0a017c3d3286a1b043d787db00ba4f140e4844311c209dc13987d7005e1acc32788c3064a0eac829958d1252067a017d435007e00bc020851d0b65010602e802f0f5e1b040e4844304e609dc47093c50fae0ffc3ed83ab02720c940e083d311a100be3d786c100ba0724221827711c24f143eb83ff07a6013c37e84c305620d6401787250082070a027c7af0d8201740e4844304e609dc47093c50fae1f6c1e98073005e1ddc1ff855b08ae15a42b6804f151626d403481b501e5013e1ff855b007e02ea017c7af0d8201740e4844304e609dc0f988e1278a1f5c1ff855b0fb60f4c05f803f009e10f40178ab1133a02ee08680bb020e04bc8c5822318e5072634a93c500ba1f6c1e987af0fae1a1c4028555015a1bac1ff8b250b0e414c10781c3033f2f54a1d828311a2056c9f7405da78a0172033c0b90b65017634987db286a0f4c0cf87250eea019c24e84c711ce34f41ff805d11a2070a0ddd5ad2b19067ea1a803f033e00fc3d783d3286a013c24f85b2833f128c2d94067a86a16cc01fc7db00ce0e4401f40678392037c0cf806718ce172c344419f833e06ea0e4c7d7144d06ee3ed8ac300ce1f5c3fa41af8b9a28d20d4ca050bbd) (q (ReplayFast.packedGroup 6 0x2060408a950b8e2a2a040c7d90519006654587d90102006453a85cb14d500663ec80bb0146020400c80eb151629dc06889f9017a29644a489b70fd64ce4546401981d6006453b40bda41a172c5534081814602ec3ec80eb14ee020400cc095003202f454a408181461f640408a8b018a1bdc33787d90102028c062879d0dee294c1388817061e1b5c54586970f5a01c420086e32332120c38c810114d903165298271102e0c3c35b82850dae03ac2068cbd00e20314198860d1296120a062c4e71d963bcc74184010c5609340c780c71b75028e3ec808114a6197c0518271018a4e5c40b8a28818b0f2c3ec808114a6197c051840d1bfe11fc13886b70dae0312068c7d9152903163d992410d0e0cc4181805112a5028e3ec80bb152a025453b80bd14d1020605d8081050a1de453b8a6901460ee407186cf0eca485c4a8818d043a088c95b8a8e8147275c449894312a24e4490b8ab4810303ac53b80950102028c53a88811489028e4eb889312a2485c54a40818102034c06886cf2ac5027e03b85a8810f4e24026c76d1586013404380e7010e027c02640878146013404380c48147013405185810eda1dd406b80fd018a22e41fc81910e1a01c42c88f5f0b8a16f438440fd809a039c04f40d7809a035c04f80d7009a039e45c819101f9035e02680c500aa008a062c5c90011028e026876d014622e40c88cd50ba232aa051c76d009a2c442ea8cd50fa20ba204fc5c91465021e1fc9335004501360268775198501363ba8725009a4e7c5ce404d809a1dd40518b590d5a1db466487370ee6331c611871504d203141d992f5127e24f442d88ff0c5a4f843228cc50d620cdc04381f717c60a4c02a8c91013e2a1a062c77518461dcc6638223057a028c5ac804d0e4a1f441d4849b018a002445c8191198216fc65040c587da439c1e38a86814701343ba876d19921dcc6638c230e4a1c540518b9d0d6e03143e8933c818b0ecc1e68be3150e4da449e887b010e3312051c7750f620fdc99a8a87004649142f88660809b1dd403e404b802e1e92022c0e7028d00be017876f207100be3b7855d2299007681b89552059005e3ec8017003a012c3d987890f4200bc0958347079a14ec29c83bd102e01340d386870aaa01141ff855b00d2414c06b404d8a7214ec1de85330d6e1ecc2d48693051e29b437e83312cf500be02580170f121e8401781cb0a660c0c2d5402f802e0074025838107061ecc3c487a1034e061c343804d07fe156c01780a300d20dc403b40a38ab60ffc0bf8a8a809b0c84051402f87fe156c84c912f0bd22a2c2ad83ff21323fb40bd811e803b013403b80170f121ecc0d3804b070216743ca87a10f3e1f641ba80c50a2e04b40c782c70252168402f8b4307220b24393816f05a614e436886eb037e0d1c11b8465237a57644dc8519172e303421d846702ea00bc00e412d88021c9c2024129858e0a3a062c2e900be0384147405f81ba0254566405d8a420dca026c7a10f2a1e2400b804b0fb21ecc02681790b520b0c2d395b10e9e16840e5869f095a02a4545812d068e03cc53684c305e207d2026c7b30f3e029410d8b490b5100b6014802d0619012e0ec804b002e0e0c3cf944523b60424590404b809a16a43ec84a1094e181c025879f1691012e00b8789009a500c3d982e10052012c18084a1094e1e541c1838128d21c142d0802d0f421e7c0ed86fd018a04a46a48457278a0882026c789002e069c2d6879f0f2a1e2400b8383009a1ecc29985a105a60e043ec807707922f5402e404d8f6604ac1a391db2ca214e4a22807717aa042444e8b96802f354400b402f981a0134434922a802f005c02f802f02c604cc4f585330a7647fc1f08731282e22e401183b30112257c529814d2b6216a4256835a829b14cc2d1873511821b14368814d0e861ef449f893711fe4574145833e82c7017c3d9826d1001007662d8b4320ee1fa4412883102ee00748014007800e06620abc00712c9053600385dc8273001c1aa412f800e4922041c0070105045600382868223001c551410f800e5502086c00719a1041e0038d6481eb001c6f340f3800e36ba077c007190103960038d8081c7001c69540e1800e49c206fc0070fb9037600383da81b3001c5d340d3800e293a068c00714e502ee0038a928167001c2da4081800e2b7203ec007199501de00385ba80e3001c2db402f8f2a1e243d9805f002e01c41d08705005e00240ec800707be1f0403b85bb0cb61f4c39a81a880ef16a4ad884ad13d60362038c2e900bf001c1ec801680a3001c1ec4045854a59ea019c329006500768208b26802f0b4c3d9878900a21e543cf80170f421f6403b853b10021de42fd801d008a2d240c34045800e1ecc2fd802d12ca494c37586f303b6110c05d84a702f900764f587b3003a1bac3478718803b001c013802d12ca27ac5a4801d00be0ffc2ad912d226644bc8138fed08ee03d41268b3b008a00dc9f8860324f624ca02fc7b307921a1c059405180ee27ac00b879f00a21b5c1e4805f005201c434080b280e3001c040805f00a201dc4b280170fb21e8403e895307921b5c00b813d28de0be4a5a825503e201c203ed25303b61944075807d1515020602886d724a6005c3ec87b3080256ac04086f303b64f3c0be408180be01dc02883c90dae005c3cf8b490cb2) (ReplayFast.packedGroup 6 0x2a7c06f80170586041c1cb83510e46521405180150159013e28d81508013013c5438a8b0b8e0022027c04f01c22a22027ca8b0b82002600480f90519002654a8a8b000a2bdc54a800515122a2c35385c3001100eeada8219290900d605e88d0804b037c002c01b000a034c3ec8ac3020e14cc3ec85310b8a2b1a002c3c10009006600c80770036009402781c501f600d43d985510942001c03982c30076001ca22834f06a2037415482ab0dd2340201dc551000e0b0c012828f00e6013c0e280fb0a1a059c2f39067191e0604a22912f01ea05b201ac0b3003100960888019806a5a2406f803500320094004877106fe008c4ec83910a9a0714027902b20d2044c02a8f55011605cc41a88290816085c0a5803b22850156815800900461dc42a6808f17f63fe402a800b118a44841999130803300d43b88025001207140068018807701548904035804a002401a81c5001a00240698072806b009400481c5001a28a4004855100e500960c7801b803602cc012803503b200243a785f111d1009600d8024806b1ec400d8683006a1ec400d8009128e147401d40358f621a6c34887b500ae006c3378a8b1472385450786830a9a139c63c85010ace38640c48dfb006a12c401dc0710075015e00d800903b202cc6f5401b80ae16b4299891b00ba0b4c02b81d90012013c04f801b0259017602b81d900121f042d685330b521ecc03980e701c5015e070805d03b2019402b84a70d261a2c1cd87b30012013c3e085f11b7e025c1788075022a01f49cf80df16921e142d18a6d051d01f6256800701ba2cac054849280eb0bac169938f012901960ec84a700ba038400487c1231a4b6a02bc4a725c2015a02ec05d022e041a02ec0e10285015e2508a3d001249fc3e080e10281014603b874e8073135c441945701360b1406e810d0142075c061402187f60bb2000c03300424f141c38001001201440ec803880a309d49e28001070e00840288009019e015c0d681a12075015e13a93c500020e1c0108051019e0024849819720b10146004805100ae0174a8e8f9080bb06cc0d08f7a80af21cc9a24051819206cc0d88f68807306140d0816a804300cc9e28387000200240ec80390f6a17c40048051278a0e1c13a8a8b03b2170c06f892d0d6e033404380210806025c19c84a7094a127427e8b4919ca01c48ad812280a34f141c380010f6a008c0ec8009199e17c401cc149029e3dc2019c0d301bd00be01780df0f621bc428e8033269a3534028800903220fec02b84f90ae200e202bd34d037d01460c780210f8100ce01780df0de200cc0698929001201943e0403384aa01fc017838701be1f443d885210de21bf4374803300a20ff401080c50b362652028c7b1000a258c59593ad04cd00ce01780df0de21ec428e803309ea167c06a803980e601dc02b4033925200e2017c02f0f6a0174003402f80ba001c02e86f10dd21f643c487a10f2a1e7c00b8075006609d413f827b04261d2c19b873f005e0e9c028804e805f09ec290851d082e18c403280710162062c0178c9100fa27b43e78c2280671ba437885230a421bf428e860d088600cc0b081bf001201dc0924033894a12a401987d912ba0ec44a79445037d01d69f7857103c61102028c5232889001e028810f02ae03f400480071c12065c7164007821e03f400481570176001c03a85f1033502ee0878d3b000d01d600380fd0012038c5fc4007800e03f4012c0091516170c544400781f229dc52c831b00e61ecc08780bb0e860ee403a86d31516001c02883e101ca07f452383870002254c88e864f004901d653b8a5901fa02ec1dc874301f20c6c0048a9515220fac03a410f81fa076207cc0f900e503f6011895f02ae29dc039810f2c42294c07e8a68821f008c05d8a7712be2a544fc8a6881fb02ec3a1898081f31dc400c40d99b1a1d3c22a82af024d02663cf8b208003054c07c844901320364000835322e6173409a40d98132112406c85c906a5036606c86d301321124299816f0b9a04d403b917481f3281c22485c3013100065b681391b4e00045b340d981b2054c22493870b9e337a06cd38716da22940a985cf089102c65d080b10fb22ea406c893722ba03e41f080fd173a0b342e083ee81b30364529802327864f145a340fd81621f645d485d30aa22e7a075c6d501d502c605880d3175103ae0b7810e81631f3406f4033864e00ca00dc7d30cb6006c04440818d860202055c1370b4d020601580aa80d71ad43f84039837e00e2026c0b103821f6436987d50e4a01340ae93e7070e4fac5eb806a809b1b4c3ea872501624d1c026834f010101360269302816302c400440e7807e063c059853b0222039c0a1815481cf063c03b803f0e5202cc250859f00ee1b0c06e40e38be2194206bc86521b1034e02692aa81a3090412590da818f1e8c131405580aa5112062c69f2d2d02f614f8350816f463405e40a38e9a199c025406382b6018a040c02300e501b629b80b900d901ce0408a8680ab1e849f3401b817e063c3da832103b2015405980a300e637ac3c5804d123a23a402681d90f6a1c840f18563003629b2039c18f03b201ca051c0b3151601ce0068073035604fa02ac0a301c2063c0ec93c5016e01540c940b7831e01dc05b874e81472a2c2e780a2817b1dfc18a40a395162a544d685c9150d))) (q (ReplayFast.packedGroup 6 0x6c01193c5061e004c06687d90da61ec418880030946127c0be82ad27e602f464a40178ab60ffc11a4013801e0884023855b015e029a007c001001e00c4013801b01ba03cc3da87d900261d3c059807709420152009c0310036003c06e80230642005c0b280b3282e0edc01384d7009a026c160800101e606dc0dc818f003a00a43cf850b002500a605f8b4912720dd40178606803b003c00080f3003603743da80310046005c0b281b90fb215549ea8bb4802f003c000801b01ba1ed401180bf00622c7400b803f01661c8c2d180ad0095005e018801b051e008c00780dd0642505c1db800101e606dc0dc892917aa1f6402680270052005c075839b126a02aca0585d70c0e10ec02e80e9013636b47008de5003900a6018828f0fb20412013c01b0062003c011803d006e1f649db81012bd2594435a802b0052009c04980dd1252077c1909417021616a42eb92b700c21aba01bc04500621f6401b40458046003c081812f0642505c0484037807a008c05f803121b2003c000945900b20af406e87b50642016c0058771059201f429a804500be2d4c1a8919102b2175c1259419043619b432f86ef0dca02b407486650ef6127496e80371946153c7058a6d249d017e01e800f004600c402d800b00c629b402d803d02f22a74707405ba1b2016c02f81be80c70dd442b405f8062008c1c1800f01ba1ed401e80bf0b422f6c54e8723016a45ec357405b80620a3c011800f00b2037419087b5057a00f405f818f21b20d441ac805b00be29b43c3815e80bf03a417e817b1949016e000809c80b3008c007804d81ba577c058403d801e00c401e82250046436400080dd06421f64a0b80b1016601dc07080eb002a1a3c14786d113760134541810301210136682807f044632a42e58cf0807b008c9db95e92ca21354014861d01ba24a410a8d1680674d342eb801380260bf2018c033001f00040188d8d0ca2089400780df158619bc00286d309a201c2007c031001e363400b80b2801f00c432890d91b1a0894000800f26ee0d3c1a5872b007a1f6405280ed07fe156c053403d8cce2efa018c00f125200c401e8101287651141a78b2f0cce576a01ec0310fb224a4000800f26ee025453d80630dae00f41a78b2f0e561ac433384432bb652e427b805e807b468ca2280170f3e0424a598070806324a4000800f26ee025406f962d11a21ec400286d306962cbc192832302761ac453d80670885003e011801a80031a7434a80010062003c0268d8d0ca200f440d9333164204f403d879f00362cbc011404d801e0224007803100021a7c06e827f05020c8402680590e9e021405940598d2a1a74346881b0e0e2c82007c0310d3e1a5434e88c10d0e003c14e874f008e0014059404787fe156c52f400f8d3e1a5446080070062000434e8d8d0ca20a5c02d864f001d00c6000869f0d2a1a743ec8031118209cc13b868707fe156c0428047006209cc34f8277010a000434e86870fb21a54460855b07fe0a7405988828063000400d892917aa008c3ec86950d1a00c406e808704fe09ec19082e9076e013437f82cf00d20712026c79f0cce2532018c0010036008c018806f0fb2013403188a900b20262031c3ff012a2f3a026c01b00461a7caef827d04f20254042808e8063468c1db94b9069e0d2c49d95da804b51143cf81090cb1007e1ba800f8f3e1962000c69f0d2a1a740188025009a022c0008687000e156c002962d12524d1c02d84cd012e018c0598a7b001e020c00f80ee812f0004003869f0d2a1a74155965b06a1022e019808a81232ffc18a408b80360134018802311a21c9434a87d501bd01be0809332809b00c4026806f0ca243640e1801a80df0134019c0dd0066006a026c031004a1a7c34a869d000209dc34380070ab6001400d81c32cd2013406b872505561d3c1a8807127ce000c06d403181be0014045806f0062001414e80b30e9d01be045801b0046037c1fd8745031e001434f86950d3a06dc0dc962d1252016c266806f05560a541a880b32b2e4fbc24a84d701360bf42c182c1002501be34e869f0036008c34a808b2c5a016c0db80df01a61d1400288d1016629ec041959727de01bc2c084948117037c00d80d307f6008c00280dd012a022c047c0b314f5022e06e933301224f9c4bb408787460ffc13880dc804b1a7c34a869d01be009400d966901a6008c39280dd053a0aac52f962d06a1009601280478166011a03fcc1f0b9630c203ec867181d01165bf804480eb1a74348811d05f215bc06580fe80e70844078406981660032018c0b31b1900b6018802c80cb594407a405580aa03741d1855500ee02cc00a8bdc80ab008c1e6805480bf1e745a4405d9922171c2e28cfe80af002400d8397004500ee02a8094802b006c0048023002a128400287b30a1a037c00b803b0aa20384147805d00d2017c343855a8077001406f80090046059400280df002e002401180150942143402b879d0f0e00ec02ec6b509420b0c1cd839701ea037426f89b712cd00ee3bf828f0ef21ad40048023017e12843d9850d0e264f140b780eb059202dc2eb815f037e0e6c368803b20a62cdc6048c5b181a137c090896708f217ac301879127e1015e14780df002e1ecc02b82db015a5214083405780be015634383fe802b002425080050f66527c0ec8bd50046) (q (ReplayFast.packedGroup 5 0x5224080828320a608c4a22815b0236137424f8b6f019a00ec0244013800e003400780810022000417b800303b2008c9e2892917aa002c35b801b0bae043400981010506414c032815b064a0ab405c80cd0aaa0ffc2ad8043009d004e007800303b2008c9e28001001a004400d810d1252002c2eb800705ee02fc5ea86b900d6515c1a2869300261f6456180170fa206e421e806d00e6565c5d680410dee125426b877d03b9006e1a396510d71004600181d90046003c8d1800d278a2f5400386b700021bac04086f90dfa110c9ba849f05ce04bc1b7400d8006003c35b80010022003415b91a300ae01c400d401982b60062006c0770022003c00181d90046063c494800b050a003404d80130fb258b42eb9457002e06dc00d84d700660bf4068838f0582023487c83088037000c00987d9158652e437e8170802f000c0ec80130fb258b4006800f00464f14494966900721c9401a4013801e000c0ec8023278a002c1ff8a0c8023003c00181d900464f144948bd50016001c35b828301ee56b40ad86d318a1002e003800f0d0e000c0ec8bd51252008c9e280110946127c156800b050601940b0834e8017000c0ec8023000e003c34380110946127c15686d70d32000417b830f0d6e0ad4005820903be0f5c0ad81190e4601b45d586ae8023000c0ec802300021b5c007830f17aa001c34386b701ee59e415a83470422564c00592cb03be05140ad807728ae347c007830f057a0a1400684951ff6135c1c780c104960fd2005c00f0d6e0c3c00082b500060764003868701f6042476380211692466432f80de800f000c3da872b0f66001c0388e1d1bbe060c0c08ebd00ca368a003c7b5000e1ec439586910006003c00d8013061e591c06f8025069e49e4394871f0e2e002c49c801116f606dc03a40138f621cac3da80030ab60ffc6e98e0d0306060475380651b2d000e0018729007e29f4001c01d00a2003c00d801d003e1adc00080170886004c00180230e320cc4ad6807916923b1c06f80530cbe0ae200fc01d0026003c00d8023278a06ec02340178026003c00d8023278a1b5c03b8016803b004c007801b00464f1400082f7003a1b5c5158046803b004c001800f0036008c9e286b70002110c251849f055a00746c6874f01ea007c06f401d80021a3c05940138006003c35b80010f62001436987d9019a2b0c00980b30036008c251849f055a003c9e280011b1a1d3c06c813101ea031c5a44013801e1f6456180010d6e033436980050f62000c038874f01b21c645a48a6d00f253a2001c00f0036008c9e28313061e004c3d880050da6000c03887190e9d000e000800f0d6e) (ReplayFast.packedGroup 2 0x4800101660034007800303b2008c9e28bd500161adc002949f09420ffc2ad8a9f000e4d5400c81de800f003c00181d900464f1400580050ab60ffc000800d002a13542648d0080030034a0580110002001c00682f7001e000c0ec8023278a063c4948bd500161adc00982b7005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38394 : (runProg 6 (evenMask 217) (s38394,get4 s38394 0) p38394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z232 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h32 h46 h47 h64 h74 h77 h78 h91 h96 h106 h111 h112 h120 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38394 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3373,(R (R Z7163 u46 46) u74 74),(R u1 Z4 1)⟩,⟨Z887,Z4502,Z887,Z887⟩,⟨(R (R Z1602 u91 91) u96 96),Z5384,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6246 u77 77),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z172 68),Z3581,Z7417,(R u68 Z172 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1853 68),(R Z5552 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2735 53),(R Z6478 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3793,Z7645,(R u68 Z371 68)⟩,⟨Z1182,(R (R Z4979 u32 32) u96 96),Z1182,Z1182⟩,⟨(R Z2024 u111 111),(R (R Z5665 u106 106) u112 112),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2914 57),(R Z6738 u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z657,(R (R Z4140 u32 32) u96 96),Z657,Z657⟩,⟨Z1435,(R (R Z5195 u32 32) u96 96),Z1435,Z1435⟩,⟨Z2248,(R Z5958 u74 74),Z2248,Z2248⟩,⟨(R Z3074 u64 64),Z6940,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3418,Z7238,(R u65 Z24 65)⟩,⟨Z930,Z4638,Z930,Z930⟩,⟨Z1720,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1720,Z1720⟩,⟨Z2609,Z6294,Z2609,Z2609⟩⟩,⟨⟨Z249,Z3633,Z7455,Z249⟩,⟨Z1114,(R Z4851 u78 78),Z1114,Z1114⟩,⟨(R u117 Z1905 117),(R (R Z5599 u32 32) u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2752 117),Z6526,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z464,Z3841,(R Z7701 u46 46),Z464⟩,⟨(R u121 Z1268 121),Z5007,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u120 Z2062 120),Z5722,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2936 121),Z6780,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u47 Z715 47),(R Z4314 u91 91),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1474,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1474,Z1474⟩,⟨(R Z2320 u46 46),(R Z6014 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 Z3097 128),(R Z7027 u46 46),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3486,(R Z7300 u77 77),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z978 4),(R Z4750 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1765,(R Z5463 u91 91),Z1765,Z1765⟩,⟨Z2663,Z6354,Z2663,Z2663⟩⟩,⟨⟨Z302,Z3692,Z7501,Z302⟩,⟨Z1135,(R Z4875 u78 78),Z1135,Z1135⟩,⟨Z1954,(R (R Z5617 u32 32) u96 96),Z1954,Z1954⟩,⟨(R u117 Z2788 117),Z6562,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z544 u91 91),Z3878,(R Z7783 u46 46),(R Z544 u91 91)⟩,⟨Z1315,Z5049,Z1315,Z1315⟩,⟨Z2145,(R Z5763 u106 106),Z2145,Z2145⟩,⟨(R u57 Z2952 57),Z6823,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z754 u77 77) u111 111),(R (R Z4371 u32 32) u96 96),(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨Z1517,(R Z5285 u112 112),Z1517,Z1517⟩,⟨(R u47 Z2404 47),(R (R Z6106 u74 74) u77 77),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R Z3183 u46 46),(R Z7071 u74 74),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3543,(R Z7357 u77 77),(R u4 Z155 4)⟩,⟨(R u68 Z1015 68),(R Z4793 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1814,(R Z5494 u91 91),Z1814,Z1814⟩,⟨(R u120 Z2699 120),Z6418,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z334,Z3735,Z7580,Z334⟩,⟨Z1160,(R (R Z4908 u32 32) u96 96),Z1160,Z1160⟩,⟨Z1974,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1974,Z1974⟩,⟨(R u117 Z2847 117),Z6654,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4008 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1350,(R (R Z5122 u32 32) u96 96),Z1350,Z1350⟩,⟨Z2217,Z5802,Z2217,Z2217⟩,⟨(R u57 Z3010 57),(R Z6891 u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4438 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1553,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1553,Z1553⟩,⟨(R u47 Z2420 47),(R Z6162 u74 74),(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3319,(R (R Z7114 u46 46) u74 74),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3380,(R (R Z7184 u46 46) u77 77),(R u1 Z9 1)⟩,⟨Z895,(R (R Z4561 u106 106) u112 112),Z895,Z895⟩,⟨(R u1 Z1666 1),Z5396,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2581,(R Z6256 u77 77),Z2581,Z2581⟩⟩,⟨⟨(R u1 Z176 1),Z3589,Z7424,(R u1 Z176 1)⟩,⟨Z1088,(R (R (R Z4830 u32 32) u78 78) u96 96),Z1088,Z1088⟩,⟨(R u68 Z1860 68),(R Z5571 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2739 117),Z6494,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3799,Z7650,(R u68 Z378 68)⟩,⟨(R Z1205 u56 56),(R (R Z4983 u32 32) u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2028 u111 111),(R Z5671 u106 106),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2920 57),(R Z6743 u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z664,(R Z4254 u91 91),Z664,Z664⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z5214 u91 91),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2267,Z5974,Z2267,Z2267⟩,⟨(R u128 Z3085 128),(R Z6967 u46 46),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3425,(R Z7253 u46 46),(R u65 Z29 65)⟩,⟨Z941,(R Z4672 u112 112),Z941,Z941⟩,⟨Z1729,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1729,Z1729⟩,⟨Z2623,Z6309,Z2623,Z2623⟩⟩,⟨⟨Z254,Z3641,Z7463,Z254⟩,⟨Z1119,(R Z4856 u78 78),Z1119,Z1119⟩,⟨(R u117 Z1913 117),(R (R Z5603 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2760 53),Z6537,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z514,Z3860,Z7733,Z514⟩,⟨(R u121 Z1280 121),(R (R Z5014 u106 106) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2078 u112 112),Z5731,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2940 121),Z6784,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z719,(R Z4326 u91 91),Z719,Z719⟩,⟨Z1495,(R (R Z5246 u32 32) u96 96),Z1495,Z1495⟩,⟨(R (R Z2345 u77 77) u111 111),(R Z6038 u77 77),(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7044 u74 74),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3493,(R Z7305 u77 77),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z986 4),(R Z4756 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1788,(R (R Z5472 u91 91) u106 106),Z1788,Z1788⟩,⟨Z2669,Z6370,Z2669,Z2669⟩⟩,⟨⟨Z307,Z3710,Z7510,Z307⟩,⟨Z1141,(R (R Z4884 u78 78) u112 112),Z1141,Z1141⟩,⟨Z1961,(R (R Z5622 u32 32) u96 96),Z1961,Z1961⟩,⟨(R u53 Z2818 53),Z6582,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3882,(R Z7808 u46 46),(R u4 Z551 4)⟩,⟨Z1329,(R (R Z5075 u32 32) u96 96),Z1329,Z1329⟩,⟨(R Z2161 u46 46),(R (R Z5771 u106 106) u112 112),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2956 57),Z6839,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z762,(R Z4382 u106 106),Z762,Z762⟩,⟨(R Z1521 u32 32),(R Z5296 u112 112),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u47 Z2408 47),(R Z6122 u74 74),(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨(R u128 Z3200 128),(R Z7077 u74 74),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3548,(R (R Z7366 u46 46) u77 77),(R u68 Z160 68)⟩,⟨(R u53 Z1027 53),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1822 4),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2704 120),(R Z6434 u46 46),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u4 Z341 4),Z3741,(R Z7593 u46 46),(R u4 Z341 4)⟩,⟨Z1165,Z4931,Z1165,Z1165⟩,⟨(R u47 Z1982 47),(R (R Z5641 u32 32) u96 96),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u128 (R u120 Z2893 120) 128),(R Z6673 u46 46),(R u128 (R u120 Z2893 120) 128),(R u128 (R u120 Z2893 120) 128)⟩⟩,⟨⟨Z603,(R Z4031 u78 78),Z603,Z603⟩,⟨Z1367,Z5130,Z1367,Z1367⟩,⟨Z2225,(R Z5822 u112 112),Z2225,Z2225⟩,⟨(R u57 Z3014 57),Z6906,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1568,(R (R Z5346 u32 32) u96 96),Z1568,Z1568⟩,⟨(R u47 Z2461 47),Z6193,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3327,(R Z7123 u74 74),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3386,Z7195,(R u1 Z13 1)⟩,⟨Z908,(R Z4578 u106 106),Z908,Z908⟩,⟨(R u65 Z1692 65),Z5409,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2598,(R Z6266 u77 77),Z2598,Z2598⟩⟩,⟨⟨(R u65 Z207 65),Z3595,Z7434,(R u65 Z207 65)⟩,⟨Z1100,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1100,Z1100⟩,⟨Z1865,(R (R Z5589 u32 32) u96 96),Z1865,Z1865⟩,⟨(R u117 Z2743 117),Z6502,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3809,Z7673,(R u1 Z392 1)⟩,⟨(R u120 Z1221 120),(R (R Z4988 u32 32) u96 96),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2051 u56 56),(R Z5690 u112 112),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 Z2928 57),(R Z6764 u77 77),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z706,(R Z4274 u106 106),Z706,Z706⟩,⟨Z1447,Z5224,Z1447,Z1447⟩,⟨(R (R Z2289 u106 106) u112 112),Z5989,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u128 Z3089 128),Z6983,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3441,Z7273,(R u65 Z33 65)⟩,⟨(R Z964 u91 91),(R Z4737 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1738,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1738,Z1738⟩,⟨Z2645,Z6318,Z2645,Z2645⟩⟩,⟨⟨(R Z276 u78 78),Z3647,(R Z7475 u46 46),(R Z276 u78 78)⟩,⟨Z1123,(R (R (R Z4861 u78 78) u106 106) u112 112),Z1123,Z1123⟩,⟨Z1924,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1924,Z1924⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6545,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z519,Z3864,(R Z7737 u46 46),Z519⟩,⟨Z1299,(R Z5022 u112 112),Z1299,Z1299⟩,⟨(R u57 Z2095 57),Z5744,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2944 121),(R Z6789 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u47 Z724 47),(R Z4346 u91 91),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R Z1499 u77 77),(R Z5261 u112 112),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6061,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7057 u74 74) u77 77),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3501,(R (R Z7328 u46 46) u77 77),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z999 68),(R Z4768 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1794,(R (R Z5481 u91 91) u112 112),Z1794,Z1794⟩,⟨Z2681,Z6382,Z2681,Z2681⟩⟩,⟨⟨Z321,Z3719,Z7522,Z321⟩,⟨Z1150,(R Z4889 u78 78),Z1150,Z1150⟩,⟨Z1966,(R (R Z5626 u32 32) u96 96),Z1966,Z1966⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6606,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z560 4),Z3886,Z7835,(R u4 Z560 4)⟩,⟨(R Z1338 u74 74),(R (R Z5102 u32 32) u96 96),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2193,(R Z5788 u106 106),Z2193,Z2193⟩,⟨(R u121 Z2977 121),Z6850,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z783 u32 32),Z4414,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1535,(R (R Z5317 u91 91) u106 106),Z1535,Z1535⟩,⟨(R u47 Z2412 47),(R Z6130 u74 74),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨(R u128 Z3244 128),(R Z7085 u74 74),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3566,(R (R Z7384 u46 46) u77 77),(R u68 Z164 68)⟩,⟨(R u117 Z1053 117),(R (R Z4810 u78 78) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1831 4),(R (R Z5515 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2716,Z6454,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z351 4),Z3763,Z7618,(R u4 Z351 4)⟩,⟨Z1172,Z4946,Z1172,Z1172⟩,⟨(R u47 Z1995 47),(R (R Z5646 u32 32) u96 96),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u128 (R u120 Z2899 120) 128),(R Z6694 u46 46),(R u128 (R u120 Z2899 120) 128),(R u128 (R u120 Z2899 120) 128)⟩⟩,⟨⟨Z619,(R (R Z4071 u32 32) u96 96),Z619,Z619⟩,⟨Z1398,Z5157,Z1398,Z1398⟩,⟨(R Z2237 u111 111),(R Z5841 u112 112),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z3028 121),(R Z6921 u77 77),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4450 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1572,(R (R Z5351 u32 32) u96 96),Z1572,Z1572⟩,⟨Z2507,Z6210,Z2507,Z2507⟩,⟨Z3341,(R Z7132 u74 74),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3412,Z7220,(R u1 Z17 1)⟩,⟨Z915,Z4600,Z915,Z915⟩,⟨(R u65 Z1703 65),(R Z5426 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2602,(R Z6276 u77 77),Z2602,Z2602⟩⟩,⟨⟨(R Z225 u77 77),Z3602,Z7444,(R Z225 u77 77)⟩,⟨Z1107,(R Z4843 u78 78),Z1107,Z1107⟩,⟨(R u53 Z1881 53),(R (R Z5595 u32 32) u96 96),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2748 117),Z6514,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z436 u74 74) u77 77),Z3835,Z7691,(R (R Z436 u74 74) u77 77)⟩,⟨(R u57 Z1239 57),Z5001,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2055 u56 56),(R (R Z5710 u106 106) u112 112),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2932 121),(R Z6773 u77 77),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z710,Z4294,Z710,Z710⟩,⟨Z1470,(R (R Z5236 u32 32) u96 96),Z1470,Z1470⟩,⟨(R Z2293 u112 112),Z5998,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3093,Z7003,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3469,(R Z7283 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z969 u91 91),(R (R Z4744 u78 78) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1761,(R Z5451 u91 91),Z1761,Z1761⟩,⟨Z2649,(R Z6334 u46 46),Z2649,Z2649⟩⟩,⟨⟨Z281,Z3677,(R Z7484 u46 46),Z281⟩,⟨Z1127,(R (R Z4869 u78 78) u112 112),Z1127,Z1127⟩,⟨(R Z1948 u46 46),(R (R (R Z5612 u32 32) u96 96) u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2784 117),(R Z6553 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z532,Z3874,(R Z7759 u46 46),Z532⟩,⟨Z1305,Z5031,Z1305,Z1305⟩,⟨(R u121 Z2126 121),(R (R Z5754 u106 106) u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2948 57),Z6796,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z739,(R Z4362 u91 91),Z739,Z739⟩,⟨Z1507,(R Z5274 u106 106),Z1507,Z1507⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6086 u46 46),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7063 u74 74) u77 77),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3527,(R Z7344 u77 77),(R u4 Z149 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1803,(R Z5487 u91 91),Z1803,Z1803⟩,⟨(R Z2692 u56 56),Z6406,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z329,Z3729,Z7568,Z329⟩,⟨Z1155,(R Z4897 u78 78),Z1155,Z1155⟩,⟨Z1970,(R (R Z5631 u32 32) u96 96),Z1970,Z1970⟩,⟨(R u117 Z2843 117),Z6630,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z3988 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1343,(R (R Z5118 u32 32) u96 96),Z1343,Z1343⟩,⟨Z2198,Z5795,Z2198,Z2198⟩,⟨(R u57 Z3000 57),(R Z6865 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z4428 u32 32) u96 96),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5327 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u47 Z2416 47),(R Z6146 u74 74),(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨(R u128 (R u120 Z3295 120) 128),(R Z7096 u74 74),(R u128 (R u120 Z3295 120) 128),(R u128 (R u120 Z3295 120) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3572,Z7400,(R u68 Z168 68)⟩,⟨(R u117 Z1062 117),(R Z4815 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1837 4),(R (R Z5520 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2726 53),Z6462,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3782,Z7633,(R u68 Z361 68)⟩,⟨Z1177,(R Z4961 u91 91),Z1177,Z1177⟩,⟨Z2010,Z5655,Z2010,Z2010⟩,⟨(R u128 (R u120 Z2903 120) 128),(R (R Z6732 u74 74) u77 77),(R u128 (R u120 Z2903 120) 128),(R u128 (R u120 Z2903 120) 128)⟩⟩,⟨⟨Z623,Z4120,Z623,Z623⟩,⟨(R Z1415 u32 32),Z5171,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2241 u111 111),Z5903,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3052,Z6934,Z3052,Z3052⟩⟩,⟨⟨Z873,(R (R Z4465 u32 32) u96 96),Z873,Z873⟩,⟨Z1595,(R Z5376 u106 106),Z1595,Z1595⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6234 u77 77),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3355,(R (R Z7141 u46 46) u74 74),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,(R Z7173 u77 77),(R u1 Z5 1)⟩,⟨Z888,Z4512,Z888,Z888⟩,⟨(R Z1603 u96 96),Z5387,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2560,(R Z6250 u77 77),Z2560,Z2560⟩⟩,⟨⟨(R u68 Z173 68),Z3583,(R Z7419 u46 46),(R u68 Z173 68)⟩,⟨Z1070,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1070,Z1070⟩,⟨(R u68 Z1854 68),(R Z5559 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2736 53),(R Z6480 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3794,Z7646,(R u68 Z372 68)⟩,⟨Z1183,(R (R Z4980 u32 32) u96 96),Z1183,Z1183⟩,⟨(R Z2025 u111 111),(R Z5666 u106 106),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2916 57),(R Z6739 u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z658,Z4166,Z658,Z658⟩,⟨Z1436,Z5205,Z1436,Z1436⟩,⟨Z2254,Z5962,Z2254,Z2254⟩,⟨(R Z3075 u64 64),Z6941,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3420,Z7239,(R u65 Z25 65)⟩,⟨Z935,Z4648,Z935,Z935⟩,⟨Z1723,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1723,Z1723⟩,⟨Z2610,Z6298,Z2610,Z2610⟩⟩,⟨⟨Z250,Z3635,Z7456,Z250⟩,⟨Z1116,(R (R Z4852 u78 78) u112 112),Z1116,Z1116⟩,⟨(R u117 Z1907 117),(R (R Z5600 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2753,Z6533,Z2753,Z2753⟩⟩,⟨⟨Z466,Z3854,(R Z7708 u46 46),Z466⟩,⟨(R u121 Z1270 121),Z5010,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u120 Z2066 120),Z5724,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2937 121),Z6781,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z716,(R (R (R Z4318 u32 32) u91 91) u96 96),Z716,Z716⟩,⟨Z1475,(R (R Z5241 u32 32) u96 96),Z1475,Z1475⟩,⟨Z2326,(R Z6016 u46 46),Z2326,Z2326⟩,⟨Z3098,(R Z7032 u46 46),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3488,(R Z7301 u77 77),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z980 4),(R Z4752 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1770,(R (R (R Z5466 u91 91) u106 106) u112 112),Z1770,Z1770⟩,⟨Z2665,Z6358,Z2665,Z2665⟩⟩,⟨⟨Z303,Z3696,Z7502,Z303⟩,⟨Z1136,(R (R Z4876 u78 78) u112 112),Z1136,Z1136⟩,⟨Z1955,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1955,Z1955⟩,⟨(R u117 Z2789 117),Z6570,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z545 u91 91),Z3879,(R Z7787 u46 46),(R Z545 u91 91)⟩,⟨Z1316,Z5055,Z1316,Z1316⟩,⟨Z2151,(R Z5765 u106 106),Z2151,Z2151⟩,⟨(R u57 Z2953 57),(R Z6825 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z755 u77 77) u111 111),(R (R Z4372 u32 32) u96 96),(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨Z1518,Z5287,Z1518,Z1518⟩,⟨(R u47 Z2405 47),(R Z6110 u74 74),(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7072 u74 74),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3545,(R (R Z7358 u46 46) u77 77),(R u4 Z156 4)⟩,⟨(R u68 Z1016 68),(R Z4794 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1815,(R Z5498 u91 91),Z1815,Z1815⟩,⟨Z2700,Z6422,Z2700,Z2700⟩⟩,⟨⟨(R u4 Z335 4),Z3737,(R Z7584 u46 46),(R u4 Z335 4)⟩,⟨Z1161,Z4921,Z1161,Z1161⟩,⟨Z1975,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1975,Z1975⟩,⟨(R u117 Z2848 117),(R Z6658 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4011 u78 78) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1358,(R (R Z5124 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2219,Z5804,Z2219,Z2219⟩,⟨(R u57 Z3011 57),(R (R Z6897 u46 46) u74 74),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1564,(R (R Z5343 u32 32) u96 96),Z1564,Z1564⟩,⟨(R u47 Z2421 47),(R Z6170 u77 77),(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3321,(R Z7118 u74 74),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3382,Z7191,(R u1 Z10 1)⟩,⟨Z897,(R (R Z4562 u106 106) u112 112),Z897,Z897⟩,⟨(R u1 Z1668 1),(R Z5401 u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2582,(R Z6258 u77 77),Z2582,Z2582⟩⟩,⟨⟨(R u1 Z180 1),Z3591,Z7428,(R u1 Z180 1)⟩,⟨Z1090,(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),Z1090,Z1090⟩,⟨(R u68 Z1862 68),Z5585,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2740 117),Z6497,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3800,(R Z7656 u46 46),(R u68 Z379 68)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R (R Z4984 u32 32) u96 96) u112 112),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R Z2029 u111 111),(R Z5673 u112 112),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2922 57),(R (R Z6744 u46 46) u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z666,(R (R Z4262 u32 32) u96 96),Z666,Z666⟩,⟨(R Z1444 u91 91),(R (R Z5215 u91 91) u112 112),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2268,Z5978,Z2268,Z2268⟩,⟨Z3086,Z6972,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3427,(R Z7261 u46 46),(R u65 Z30 65)⟩,⟨Z942,Z4722,Z942,Z942⟩,⟨Z1734,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1734,Z1734⟩,⟨Z2634,Z6310,Z2634,Z2634⟩⟩,⟨⟨Z264,Z3642,(R Z7464 u46 46),Z264⟩,⟨Z1120,(R Z4857 u78 78),Z1120,Z1120⟩,⟨(R u117 Z1914 117),(R (R Z5605 u32 32) u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2761 53),Z6538,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z515,Z3861,Z7734,Z515⟩,⟨(R Z1282 u91 91),(R Z5015 u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2083,(R Z5735 u112 112),Z2083,Z2083⟩,⟨(R u121 Z2941 121),Z6786,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u47 Z720 47),(R (R Z4330 u91 91) u106 106),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R Z1496 u77 77),Z5255,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R Z2346 u77 77),Z6042,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7048 u74 74),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3495,(R (R Z7316 u46 46) u77 77),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z987 4),(R Z4763 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1789,(R (R Z5474 u91 91) u112 112),Z1789,Z1789⟩,⟨Z2670,Z6374,Z2670,Z2670⟩⟩,⟨⟨Z315,Z3712,Z7514,Z315⟩,⟨Z1146,(R (R Z4886 u78 78) u112 112),Z1146,Z1146⟩,⟨Z1962,(R (R Z5623 u32 32) u96 96),Z1962,Z1962⟩,⟨(R u53 Z2819 53),(R Z6588 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3883,(R Z7819 u46 46),(R u4 Z554 4)⟩,⟨(R Z1335 u74 74),(R (R (R Z5089 u32 32) u91 91) u96 96),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R Z2162 u46 46),(R (R Z5772 u106 106) u112 112),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2973 121),Z6842,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z767,Z4386,Z767,Z767⟩,⟨(R Z1526 u32 32),(R Z5297 u112 112),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u47 Z2409 47),(R Z6125 u74 74),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3209,(R (R Z7078 u46 46) u74 74),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3550,(R (R Z7373 u46 46) u77 77),(R u68 Z161 68)⟩,⟨(R u53 Z1032 53),(R (R Z4802 u78 78) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1825 4),(R (R Z5512 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2707,Z6442,Z2707,Z2707⟩⟩,⟨⟨(R u4 Z345 4),Z3750,Z7595,(R u4 Z345 4)⟩,⟨Z1166,Z4935,Z1166,Z1166⟩,⟨Z1984,(R (R Z5642 u32 32) u96 96),Z1984,Z1984⟩,⟨(R u128 (R u120 Z2894 120) 128),(R Z6674 u46 46),(R u128 (R u120 Z2894 120) 128),(R u128 (R u120 Z2894 120) 128)⟩⟩,⟨⟨Z609,(R Z4039 u78 78),Z609,Z609⟩,⟨Z1394,Z5135,Z1394,Z1394⟩,⟨Z2230,Z5830,Z2230,Z2230⟩,⟨(R u57 Z3015 57),Z6907,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4446 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1569,(R (R Z5347 u32 32) u96 96),Z1569,Z1569⟩,⟨(R u47 Z2463 47),Z6194,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3331,(R (R Z7124 u46 46) u74 74),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3388,Z7197,(R u1 Z14 1)⟩,⟨Z911,(R Z4582 u106 106),Z911,Z911⟩,⟨(R u65 Z1694 65),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2599,(R Z6270 u77 77),Z2599,Z2599⟩⟩,⟨⟨(R u65 Z208 65),Z3596,Z7435,(R u65 Z208 65)⟩,⟨Z1101,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1101,Z1101⟩,⟨Z1871,(R (R Z5590 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u117 Z2744 117),Z6506,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3823,(R Z7674 u46 46),(R u1 Z398 1)⟩,⟨(R u120 Z1224 120),(R (R Z4989 u32 32) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2052,(R Z5691 u112 112),Z2052,Z2052⟩,⟨(R u57 Z2929 57),(R Z6768 u77 77),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z707,Z4278,Z707,Z707⟩,⟨Z1450,Z5226,Z1450,Z1450⟩,⟨(R (R Z2290 u106 106) u112 112),Z5990,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u128 Z3090 128),Z6992,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3443,(R Z7274 u46 46),(R u65 Z34 65)⟩,⟨Z966,(R (R (R Z4738 u32 32) u78 78) u96 96),Z966,Z966⟩,⟨Z1744,(R Z5445 u91 91),Z1744,Z1744⟩,⟨Z2646,Z6322,Z2646,Z2646⟩⟩,⟨⟨Z277,Z3649,Z7477,Z277⟩,⟨Z1124,(R (R Z4865 u78 78) u106 106),Z1124,Z1124⟩,⟨Z1931,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1931,Z1931⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6546,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z520,Z3866,Z7739,Z520⟩,⟨Z1300,Z5026,Z1300,Z1300⟩,⟨(R u121 Z2121 121),Z5745,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2945 121),Z6791,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u47 Z725 47),(R Z4350 u91 91),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1500,Z5263,Z1500,Z1500⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z6062,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7058 u74 74) u77 77),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3503,(R Z7333 u77 77),(R u4 Z143 4)⟩,⟨(R u68 Z1002 68),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1796,(R Z5482 u91 91),Z1796,Z1796⟩,⟨(R Z2689 u56 56),(R Z6386 u46 46),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z322,Z3725,Z7526,Z322⟩,⟨Z1151,(R Z4891 u78 78),Z1151,Z1151⟩,⟨Z1967,(R (R Z5627 u32 32) u96 96),Z1967,Z1967⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6610,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u4 Z561 4),(R Z3975 u78 78),(R Z7838 u46 46),(R u4 Z561 4)⟩,⟨(R Z1339 u74 74),(R (R Z5115 u32 32) u96 96),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u47 Z2194 47),(R Z5789 u112 112),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2979 121),Z6851,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4422 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1544,(R (R Z5320 u91 91) u112 112),Z1544,Z1544⟩,⟨(R u47 Z2413 47),(R Z6136 u74 74),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R u128 Z3246 128),(R Z7087 u74 74),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3568,(R (R Z7388 u46 46) u77 77),(R u68 Z165 68)⟩,⟨(R u117 Z1056 117),(R (R Z4811 u78 78) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1833 4),(R (R Z5516 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2721 53),Z6455,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3776,(R Z7619 u46 46),(R u4 Z352 4)⟩,⟨Z1174,(R (R (R Z4953 u32 32) u91 91) u96 96),Z1174,Z1174⟩,⟨Z2004,(R (R Z5650 u32 32) u96 96),Z2004,Z2004⟩,⟨(R u128 (R u120 Z2900 120) 128),(R Z6696 u46 46),(R u128 (R u120 Z2900 120) 128),(R u128 (R u120 Z2900 120) 128)⟩⟩,⟨⟨Z620,(R (R Z4072 u32 32) u96 96),Z620,Z620⟩,⟨Z1403,(R Z5158 u112 112),Z1403,Z1403⟩,⟨(R Z2238 u111 111),(R Z5842 u112 112),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z3036 121),(R Z6922 u77 77),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4458 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1573,Z5352,Z1573,Z1573⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6214,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3351,(R (R Z7133 u46 46) u74 74),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3413,(R Z7223 u46 46),(R u1 Z18 1)⟩,⟨Z916,Z4602,Z916,Z916⟩,⟨Z1706,(R Z5428 u91 91),Z1706,Z1706⟩,⟨Z2606,(R (R Z6278 u46 46) u77 77),Z2606,Z2606⟩⟩,⟨⟨Z228,Z3613,Z7447,Z228⟩,⟨Z1108,(R Z4844 u78 78),Z1108,Z1108⟩,⟨(R u53 Z1885 53),(R (R Z5596 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2749 117),(R Z6517 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z459,Z3837,Z7692,Z459⟩,⟨(R u57 Z1242 57),Z5003,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2056 u56 56),(R Z5716 u106 106),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2933 121),(R Z6774 u77 77),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z711,Z4302,Z711,Z711⟩,⟨Z1471,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1471,Z1471⟩,⟨(R (R Z2294 u106 106) u112 112),Z6002,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3094,(R Z7005 u46 46),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3470,(R Z7296 u77 77),(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,(R Z4745 u78 78),Z970,Z970⟩,⟨(R Z1762 u106 106),(R Z5456 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2658,(R Z6336 u46 46),Z2658,Z2658⟩⟩,⟨⟨Z289,Z3689,Z7490,Z289⟩,⟨Z1128,(R Z4870 u78 78),Z1128,Z1128⟩,⟨(R Z1949 u46 46),(R (R (R Z5614 u32 32) u96 96) u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2785 117),(R Z6554 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z540 u91 91),Z3875,Z7776,(R Z540 u91 91)⟩,⟨Z1310,Z5035,Z1310,Z1310⟩,⟨(R u121 Z2128 121),(R Z5755 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2949 57),Z6809,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z748,(R Z4366 u91 91),Z748,Z748⟩,⟨Z1508,(R Z5276 u106 106),Z1508,Z1508⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z6088 u46 46),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨(R Z3180 u64 64),(R (R (R Z7064 u46 46) u74 74) u77 77),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3531,(R (R Z7349 u46 46) u77 77),(R u4 Z152 4)⟩,⟨(R u68 Z1010 68),(R Z4787 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1805,(R (R Z5491 u91 91) u112 112),Z1805,Z1805⟩,⟨(R u120 Z2693 120),Z6409,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z330,Z3730,(R Z7574 u46 46),Z330⟩,⟨Z1156,(R Z4902 u78 78),Z1156,Z1156⟩,⟨Z1971,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1971,Z1971⟩,⟨(R u117 Z2844 117),Z6634,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z3994 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1346,(R (R Z5119 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2204,(R Z5799 u112 112),Z2204,Z2204⟩,⟨(R u57 Z3001 57),Z6869,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z4430 u32 32) u96 96) u106 106),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5331,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u47 Z2417 47),(R Z6150 u74 74),(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨(R u128 (R u120 Z3301 120) 128),(R Z7101 u74 74),(R u128 (R u120 Z3301 120) 128),(R u128 (R u120 Z3301 120) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3574,Z7401,(R u68 Z169 68)⟩,⟨(R u117 Z1064 117),(R Z4818 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1838 4),Z5534,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),Z6466,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3784,Z7641,(R u68 Z365 68)⟩,⟨Z1178,(R (R Z4966 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2013,Z5658,Z2013,Z2013⟩,⟨(R u120 Z2904 120),(R Z6733 u74 74),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z653,(R Z4130 u91 91),Z653,Z653⟩,⟨Z1418,(R Z5175 u112 112),Z1418,Z1418⟩,⟨Z2242,Z5914,Z2242,Z2242⟩,⟨Z3062,Z6935,Z3062,Z3062⟩⟩,⟨⟨Z879,(R (R Z4466 u32 32) u96 96),Z879,Z879⟩,⟨Z1599,(R Z5379 u106 106),Z1599,Z1599⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6236 u77 77),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3357,(R (R Z7148 u46 46) u74 74),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3376,(R Z7178 u77 77),(R u1 Z7 1)⟩,⟨Z890,Z4524,Z890,Z890⟩,⟨(R (R Z1604 u91 91) u96 96),Z5389,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2576,(R Z6253 u77 77),Z2576,Z2576⟩⟩,⟨⟨(R u68 Z174 68),Z3585,Z7421,(R u68 Z174 68)⟩,⟨Z1076,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z1076,Z1076⟩,⟨(R u68 Z1857 68),Z5564,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2737 117),Z6486,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3795,Z7647,(R u68 Z373 68)⟩,⟨Z1185,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1185,Z1185⟩,⟨Z2026,(R Z5667 u106 106),Z2026,Z2026⟩,⟨(R u57 Z2917 57),(R Z6740 u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z660,(R (R Z4202 u32 32) u96 96),Z660,Z660⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5209 u32 32) u91 91) u96 96),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2264,(R Z5966 u77 77),Z2264,Z2264⟩,⟨(R u128 Z3083 128),(R Z6942 u46 46),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3422,(R Z7244 u46 46),(R u65 Z26 65)⟩,⟨Z938,(R Z4661 u112 112),Z938,Z938⟩,⟨Z1724,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1724,Z1724⟩,⟨Z2611,Z6302,Z2611,Z2611⟩⟩,⟨⟨Z251,Z3637,(R Z7457 u46 46),Z251⟩,⟨Z1117,(R Z4853 u78 78),Z1117,Z1117⟩,⟨(R u117 Z1909 117),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2758 53),Z6534,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z493,Z3858,(R Z7719 u46 46),Z493⟩,⟨(R u121 Z1271 121),Z5011,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u120 Z2068 120),(R Z5725 u112 112),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2938 121),Z6782,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z717,(R (R (R Z4320 u32 32) u91 91) u96 96),Z717,Z717⟩,⟨Z1478,(R (R Z5244 u32 32) u96 96),Z1478,Z1478⟩,⟨(R Z2342 u111 111),Z6022,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3102,(R Z7038 u74 74),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3489,(R Z7302 u77 77),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4753 u78 78) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1782,(R (R Z5467 u91 91) u106 106),Z1782,Z1782⟩,⟨Z2666,Z6361,Z2666,Z2666⟩⟩,⟨⟨Z304,Z3707,Z7504,Z304⟩,⟨Z1137,(R Z4882 u78 78),Z1137,Z1137⟩,⟨Z1957,(R (R Z5619 u32 32) u96 96),Z1957,Z1957⟩,⟨Z2806,Z6578,Z2806,Z2806⟩⟩,⟨⟨Z546,Z3880,(R Z7799 u46 46),Z546⟩,⟨Z1319,Z5056,Z1319,Z1319⟩,⟨(R Z2157 u46 46),(R (R Z5768 u106 106) u112 112),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2954 57),Z6829,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z757 u77 77) u111 111),Z4374,(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨Z1519,Z5291,Z1519,Z1519⟩,⟨(R u47 Z2406 47),(R Z6114 u74 74),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R u128 Z3196 128),(R Z7073 u74 74),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3546,(R Z7364 u77 77),(R u4 Z157 4)⟩,⟨Z1018,(R Z4796 u78 78),Z1018,Z1018⟩,⟨Z1817,(R (R Z5509 u32 32) u96 96),Z1817,Z1817⟩,⟨Z2701,Z6426,Z2701,Z2701⟩⟩,⟨⟨(R u4 Z339 4),Z3738,Z7586,(R u4 Z339 4)⟩,⟨Z1163,(R Z4922 u91 91),Z1163,Z1163⟩,⟨Z1976,(R (R Z5638 u32 32) u96 96),Z1976,Z1976⟩,⟨(R u128 (R u120 Z2890 120) 128),(R Z6660 u46 46),(R u128 (R u120 Z2890 120) 128),(R u128 (R u120 Z2890 120) 128)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4016 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1363,(R (R Z5125 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2223,Z5816,Z2223,Z2223⟩,⟨(R u57 Z3012 57),(R Z6901 u77 77),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1565,(R (R Z5344 u32 32) u96 96),Z1565,Z1565⟩,⟨(R u47 Z2426 47),Z6174,(R u47 Z2426 47),(R u47 Z2426 47)⟩,⟨Z3323,(R Z7119 u74 74),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3384,Z7192,(R u1 Z11 1)⟩,⟨Z899,(R (R Z4563 u106 106) u112 112),Z899,Z899⟩,⟨(R u1 Z1674 1),(R Z5402 u112 112),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2584,(R Z6260 u77 77),Z2584,Z2584⟩⟩,⟨⟨(R u1 Z186 1),Z3593,Z7429,(R u1 Z186 1)⟩,⟨Z1093,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1093,Z1093⟩,⟨(R u68 Z1863 68),(R (R Z5587 u32 32) u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2741 117),Z6498,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z387,Z3801,Z7662,Z387⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z4985 u32 32) u96 96),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2030,(R Z5680 u112 112),Z2030,Z2030⟩,⟨(R u57 Z2926 57),(R Z6746 u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z669,Z4266,Z669,Z669⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5217 u91 91),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2276,Z5982,Z2276,Z2276⟩,⟨Z3087,Z6976,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3428,(R Z7268 u46 46),(R u65 Z31 65)⟩,⟨Z947,Z4726,Z947,Z947⟩,⟨Z1735,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1735,Z1735⟩,⟨Z2635,Z6312,Z2635,Z2635⟩⟩,⟨⟨Z270,Z3644,(R Z7470 u46 46),Z270⟩,⟨Z1121,(R Z4858 u78 78),Z1121,Z1121⟩,⟨(R u117 Z1917 117),(R (R Z5606 u32 32) u96 96),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2762 53),Z6541,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z517,Z3862,Z7735,Z517⟩,⟨Z1288,(R Z5018 u106 106),Z1288,Z1288⟩,⟨(R u57 Z2086 57),(R Z5736 u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2942 121),Z6787,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u47 Z721 47),(R Z4334 u91 91),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R Z1497 u77 77),Z5259,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R (R Z2347 u77 77) u111 111),Z6050,(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7049 u46 46) u74 74),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3498,(R Z7323 u77 77),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z989 4),(R Z4765 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1790,(R Z5475 u91 91),Z1790,Z1790⟩,⟨Z2674,Z6378,Z2674,Z2674⟩⟩,⟨⟨Z316,Z3713,Z7517,Z316⟩,⟨Z1147,(R (R Z4887 u78 78) u112 112),Z1147,Z1147⟩,⟨Z1963,(R (R Z5624 u32 32) u96 96),Z1963,Z1963⟩,⟨(R u53 Z2820 53),Z6594,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3884,(R Z7823 u46 46),(R u4 Z555 4)⟩,⟨Z1336,(R Z5090 u91 91),Z1336,Z1336⟩,⟨Z2189,(R (R Z5773 u106 106) u112 112),Z2189,Z2189⟩,⟨(R u121 Z2974 121),Z6843,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z779 u32 32),Z4398,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1531,Z5304,Z1531,Z1531⟩,⟨(R u47 Z2410 47),(R Z6126 u74 74),(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3211,(R Z7080 u74 74),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3563,(R (R Z7379 u46 46) u77 77),(R u68 Z162 68)⟩,⟨(R u53 Z1036 53),(R (R Z4805 u78 78) u91 91),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1827 4),(R (R Z5513 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2709 120),Z6450,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u4 Z346 4),Z3756,(R Z7601 u46 46),(R u4 Z346 4)⟩,⟨Z1167,(R Z4937 u91 91),Z1167,Z1167⟩,⟨(R u47 Z1986 47),(R (R Z5644 u32 32) u96 96),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u120 Z2895 120),(R Z6676 u46 46),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z615,(R (R Z4069 u32 32) u96 96),Z615,Z615⟩,⟨Z1396,Z5140,Z1396,Z1396⟩,⟨Z2235,Z5836,Z2235,Z2235⟩,⟨(R u121 Z3026 121),(R Z6913 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4448 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1570,(R (R Z5349 u32 32) u96 96),Z1570,Z1570⟩,⟨Z2472,Z6202,Z2472,Z2472⟩,⟨Z3337,(R Z7128 u74 74),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3390,(R Z7198 u46 46),(R u1 Z15 1)⟩,⟨Z913,(R Z4588 u106 106),Z913,Z913⟩,⟨(R u65 Z1698 65),(R (R Z5424 u91 91) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2600,(R Z6272 u77 77),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z213 65),Z3599,Z7439,(R u65 Z213 65)⟩,⟨Z1104,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1104,Z1104⟩,⟨(R u53 Z1874 53),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2745 117),Z6510,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3830,(R Z7678 u46 46),(R u65 Z427 65)⟩,⟨(R Z1229 u96 96),(R (R Z4990 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2053 u56 56),(R Z5692 u112 112),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2930 121),(R Z6769 u77 77),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z708,Z4282,Z708,Z708⟩,⟨Z1453,Z5227,Z1453,Z1453⟩,⟨(R (R Z2291 u106 106) u112 112),Z5994,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u128 Z3091 128),(R Z6997 u46 46),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3445,Z7278,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z967 u91 91),(R Z4740 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1750,(R Z5446 u91 91),Z1750,Z1750⟩,⟨Z2647,Z6326,Z2647,Z2647⟩⟩,⟨⟨(R Z279 u78 78),Z3651,(R Z7479 u46 46),(R Z279 u78 78)⟩,⟨Z1125,(R (R Z4867 u78 78) u106 106),Z1125,Z1125⟩,⟨Z1937,(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),Z1937,Z1937⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6549,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z523,Z3868,Z7754,Z523⟩,⟨Z1302,Z5028,Z1302,Z1302⟩,⟨(R u121 Z2123 121),Z5751,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2946,Z6794,Z2946,Z2946⟩⟩,⟨⟨Z736,(R Z4352 u91 91),Z736,Z736⟩,⟨Z1505,Z5267,Z1505,Z1505⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z6070,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7059 u74 74) u77 77),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3505,(R (R Z7339 u46 46) u77 77),(R u4 Z144 4)⟩,⟨(R u68 Z1004 68),(R (R Z4784 u78 78) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1797,(R Z5483 u91 91),Z1797,Z1797⟩,⟨Z2690,Z6394,Z2690,Z2690⟩⟩,⟨⟨Z327,Z3726,Z7552,Z327⟩,⟨Z1153,(R Z4893 u78 78),Z1153,Z1153⟩,⟨Z1968,(R (R Z5629 u32 32) u96 96),Z1968,Z1968⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6614 u46 46),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u4 Z563 4),(R Z3986 u78 78),(R Z7844 u46 46),(R u4 Z563 4)⟩,⟨(R Z1340 u74 74),(R (R Z5116 u32 32) u96 96),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u47 Z2195 47),Z5793,(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R u121 Z2981 121),(R Z6852 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4424 u32 32) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5321 u91 91),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u47 Z2414 47),(R Z6138 u74 74),(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨(R Z3263 u111 111),(R Z7090 u74 74),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3569,(R (R Z7393 u46 46) u77 77),(R u68 Z166 68)⟩,⟨(R u117 Z1058 117),(R (R Z4812 u78 78) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1834 4),(R (R Z5518 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2722 53),Z6456,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3778,(R Z7623 u46 46),(R u4 Z353 4)⟩,⟨Z1175,(R Z4955 u91 91),Z1175,Z1175⟩,⟨Z2007,(R (R Z5651 u32 32) u96 96),Z2007,Z2007⟩,⟨(R u120 Z2901 120),Z6719,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z621,Z4080,Z621,Z621⟩,⟨Z1404,Z5164,Z1404,Z1404⟩,⟨Z2239,(R Z5844 u112 112),Z2239,Z2239⟩,⟨(R u121 Z3037 121),(R Z6923 u77 77),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z859,(R (R Z4462 u32 32) u96 96),Z859,Z859⟩,⟨Z1593,(R Z5373 u106 106),Z1593,Z1593⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6218 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3352,(R Z7139 u74 74),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3415,Z7228,(R u65 Z21 65)⟩,⟨Z917,Z4604,Z917,Z917⟩,⟨Z1712,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1712,Z1712⟩,⟨Z2607,(R (R Z6280 u46 46) u77 77),Z2607,Z2607⟩⟩,⟨⟨Z232,Z3620,Z7448,Z232⟩,⟨Z1110,(R Z4846 u78 78),Z1110,Z1110⟩,⟨(R u117 Z1900 117),(R (R Z5597 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2750 117),(R Z6518 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z461,Z3839,(R Z7693 u46 46),Z461⟩,⟨(R u57 Z1244 57),Z5004,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u120 Z2059 120),Z5717,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2934 121),(R (R Z6775 u46 46) u77 77),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u47 Z712 47),Z4306,(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1472,(R (R Z5238 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2295,Z6006,Z2295,Z2295⟩,⟨(R u128 Z3095 128),(R Z7018 u46 46),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3471,(R Z7297 u77 77),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),(R Z4746 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1763 u106 106),(R (R Z5457 u91 91) u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2660,Z6342,Z2660,Z2660⟩⟩,⟨⟨Z290,Z3690,(R Z7497 u46 46),Z290⟩,⟨Z1129,(R Z4871 u78 78),Z1129,Z1129⟩,⟨Z1951,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1951,Z1951⟩,⟨(R u117 Z2786 117),(R Z6556 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z541,Z3876,(R Z7778 u46 46),Z541⟩,⟨Z1311,(R Z5041 u112 112),Z1311,Z1311⟩,⟨Z2138,(R Z5756 u106 106),Z2138,Z2138⟩,⟨(R u57 Z2950 57),(R Z6814 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z752 u77 77),(R (R Z4369 u32 32) u96 96),(R Z752 u77 77),(R Z752 u77 77)⟩,⟨Z1509,Z5277,Z1509,Z1509⟩,⟨(R u47 Z2402 47),Z6094,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7066 u74 74) u77 77),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3533,(R Z7353 u77 77),(R u4 Z153 4)⟩,⟨(R u68 Z1012 68),(R (R Z4789 u78 78) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1808,(R (R Z5492 u91 91) u112 112),Z1808,Z1808⟩,⟨Z2694,Z6410,Z2694,Z2694⟩⟩,⟨⟨Z332,Z3732,Z7576,Z332⟩,⟨Z1157,(R Z4903 u78 78),Z1157,Z1157⟩,⟨Z1972,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1972,Z1972⟩,⟨(R u117 Z2845 117),(R Z6638 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1347,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1347,Z1347⟩,⟨(R u47 Z2207 47),(R Z5800 u112 112),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z3002 57),(R Z6870 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R (R Z4432 u32 32) u96 96) u106 106),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1551 u78 78),(R (R Z5340 u32 32) u96 96),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u47 Z2418 47),(R (R Z6154 u46 46) u74 74),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨(R u128 (R (R Z3313 u96 96) u112 112) 128),(R (R Z7103 u46 46) u74 74),(R u128 (R (R Z3313 u96 96) u112 112) 128),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3575,(R Z7407 u46 46),(R u68 Z170 68)⟩,⟨(R u117 Z1065 117),(R (R Z4819 u78 78) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1848 68),(R (R Z5544 u106 106) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2731 53),Z6470,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3787,Z7643,(R u68 Z366 68)⟩,⟨Z1179,Z4968,Z1179,Z1179⟩,⟨Z2016,Z5661,Z2016,Z2016⟩,⟨(R u128 (R u120 Z2905 120) 128),(R Z6734 u74 74),(R u128 (R u120 Z2905 120) 128),(R u128 (R u120 Z2905 120) 128)⟩⟩,⟨⟨Z654,Z4134,Z654,Z654⟩,⟨(R Z1419 u32 32),(R Z5176 u112 112),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2243,Z5934,Z2243,Z2243⟩,⟨Z3072,Z6936,Z3072,Z3072⟩⟩,⟨⟨Z882,(R (R Z4467 u32 32) u96 96),Z882,Z882⟩,⟨(R (R Z1600 u91 91) u96 96),Z5382,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6238 u77 77),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3359,(R (R Z7154 u46 46) u74 74),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3378,(R Z7179 u77 77),(R u1 Z8 1)⟩,⟨Z891,Z4552,Z891,Z891⟩,⟨(R u1 Z1663 1),(R Z5390 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2579,(R Z6254 u77 77),Z2579,Z2579⟩⟩,⟨⟨Z175,Z3586,Z7423,Z175⟩,⟨Z1087,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1087,Z1087⟩,⟨(R u68 Z1859 68),(R Z5569 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2738 117),Z6493,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3797,(R Z7648 u46 46),(R u68 Z377 68)⟩,⟨(R Z1203 u32 32),(R (R Z4982 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2027 u111 111),(R Z5669 u106 106),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2918 57),(R Z6742 u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z663,(R (R Z4204 u32 32) u96 96),Z663,Z663⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z5211 u91 91),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2266,Z5970,Z2266,Z2266⟩,⟨(R u128 Z3084 128),Z6961,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3424,Z7248,(R u65 Z28 65)⟩,⟨Z940,(R Z4669 u112 112),Z940,Z940⟩,⟨Z1726,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1726,Z1726⟩,⟨Z2613,Z6306,Z2613,Z2613⟩⟩,⟨⟨Z253,Z3639,Z7462,Z253⟩,⟨Z1118,(R Z4854 u78 78),Z1118,Z1118⟩,⟨(R u117 Z1911 117),(R (R Z5602 u32 32) u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2759 53),Z6536,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z512,Z3859,(R Z7723 u46 46),Z512⟩,⟨(R u121 Z1279 121),(R Z5012 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 Z2072 120),Z5729,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2939 121),Z6783,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u47 Z718 47),(R Z4322 u91 91),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1484,(R (R Z5245 u32 32) u96 96),Z1484,Z1484⟩,⟨(R (R Z2344 u77 77) u111 111),Z6034,(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7042 u74 74),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3491,(R (R Z7303 u46 46) u77 77),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z984 4),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1787,(R (R Z5468 u91 91) u106 106),Z1787,Z1787⟩,⟨Z2668,Z6362,Z2668,Z2668⟩⟩,⟨⟨Z306,Z3708,(R Z7508 u46 46),Z306⟩,⟨Z1140,(R (R Z4883 u78 78) u112 112),Z1140,Z1140⟩,⟨Z1959,(R (R Z5620 u32 32) u96 96),Z1959,Z1959⟩,⟨(R u53 Z2817 53),Z6581,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3881,Z7803,(R u4 Z548 4)⟩,⟨Z1325,(R (R Z5060 u32 32) u96 96),Z1325,Z1325⟩,⟨(R Z2159 u46 46),(R (R Z5769 u106 106) u112 112),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2955 57),(R Z6835 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z758,Z4378,Z758,Z758⟩,⟨Z1520,(R Z5295 u112 112),Z1520,Z1520⟩,⟨(R u47 Z2407 47),(R Z6118 u74 74),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R u128 Z3198 128),(R Z7076 u74 74),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3547,(R Z7365 u77 77),(R u4 Z158 4)⟩,⟨Z1023,(R Z4797 u78 78),Z1023,Z1023⟩,⟨Z1818,(R (R Z5510 u32 32) u96 96),Z1818,Z1818⟩,⟨(R u120 Z2703 120),Z6430,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u4 Z340 4),Z3739,Z7588,(R u4 Z340 4)⟩,⟨Z1164,(R (R Z4924 u32 32) u96 96),Z1164,Z1164⟩,⟨Z1977,(R (R Z5640 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u120 Z2891 120),Z6666,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z602,(R Z4027 u78 78),Z602,Z602⟩,⟨Z1364,(R (R Z5126 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2224,(R Z5821 u112 112),Z2224,Z2224⟩,⟨(R u57 Z3013 57),Z6902,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z833,(R (R (R Z4443 u32 32) u96 96) u112 112),Z833,Z833⟩,⟨Z1566,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1566,Z1566⟩,⟨(R u47 Z2459 47),Z6186,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3325,(R Z7120 u74 74),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3385,Z7193,(R u1 Z12 1)⟩,⟨Z901,(R Z4566 u106 106),Z901,Z901⟩,⟨(R u65 Z1689 65),Z5405,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,(R Z6262 u77 77),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z202 65),Z3594,(R Z7430 u46 46),(R u65 Z202 65)⟩,⟨Z1098,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1098,Z1098⟩,⟨(R u68 Z1864 68),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2742 117),Z6501,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3806,(R Z7663 u46 46),(R u1 Z389 1)⟩,⟨(R u120 Z1212 120),(R (R Z4986 u32 32) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2032,Z5682,Z2032,Z2032⟩,⟨(R u57 Z2927 57),(R Z6760 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z705,Z4270,Z705,Z705⟩,⟨(R Z1446 u96 96),(R (R Z5222 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2278,Z5986,Z2278,Z2278⟩,⟨Z3088,(R Z6978 u46 46),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3430,Z7272,(R u65 Z32 65)⟩,⟨Z956,(R Z4735 u78 78),Z956,Z956⟩,⟨Z1736,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1736,Z1736⟩,⟨Z2639,Z6316,Z2639,Z2639⟩⟩,⟨⟨(R Z275 u78 78),Z3645,Z7474,(R Z275 u78 78)⟩,⟨Z1122,(R (R Z4859 u78 78) u106 106),Z1122,Z1122⟩,⟨Z1919,(R (R Z5607 u32 32) u96 96),Z1919,Z1919⟩,⟨(R u53 Z2763 53),Z6542,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z518,Z3863,Z7736,Z518⟩,⟨Z1291,Z5021,Z1291,Z1291⟩,⟨(R u57 Z2089 57),(R Z5737 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2943 121),Z6788,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u47 Z723 47),(R Z4338 u91 91),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R Z1498 u77 77),Z5260,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2382,Z6054,Z2382,Z2382⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7053 u74 74) u77 77),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3500,(R Z7326 u77 77),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z990 4),(R Z4766 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1791,(R Z5478 u91 91),Z1791,Z1791⟩,⟨Z2675,Z6381,Z2675,Z2675⟩⟩,⟨⟨Z317,Z3718,Z7520,Z317⟩,⟨Z1148,(R (R Z4888 u78 78) u112 112),Z1148,Z1148⟩,⟨Z1965,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1965,Z1965⟩,⟨(R u53 Z2821 53),Z6602,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3885,(R Z7833 u46 46),(R u4 Z557 4)⟩,⟨(R Z1337 u74 74),(R Z5094 u91 91),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u47 Z2190 47),(R Z5782 u106 106),(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨(R u121 Z2976 121),(R Z6844 u46 46),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z780,Z4410,Z780,Z780⟩,⟨Z1533,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1533,Z1533⟩,⟨(R u47 Z2411 47),(R Z6129 u74 74),(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨(R Z3233 u64 64),(R Z7083 u74 74),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3564,(R Z7383 u77 77),(R u68 Z163 68)⟩,⟨(R u53 Z1038 53),(R (R Z4808 u78 78) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1828 4),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2710 120),Z6453,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u4 Z347 4),Z3762,(R Z7608 u46 46),(R u4 Z347 4)⟩,⟨Z1169,(R (R Z4939 u32 32) u96 96),Z1169,Z1169⟩,⟨Z1990,(R (R Z5645 u32 32) u96 96),Z1990,Z1990⟩,⟨(R u128 (R u120 Z2896 120) 128),Z6682,(R u128 (R u120 Z2896 120) 128),(R u128 (R u120 Z2896 120) 128)⟩⟩,⟨⟨Z618,(R (R Z4070 u32 32) u96 96),Z618,Z618⟩,⟨Z1397,(R (R Z5150 u106 106) u112 112),Z1397,Z1397⟩,⟨(R Z2236 u111 111),Z5837,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z3027 121),(R Z6917 u77 77),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4449 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1571,(R (R Z5350 u32 32) u96 96),Z1571,Z1571⟩,⟨(R (R Z2480 u46 46) u64 64),Z6206,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3339,(R Z7131 u74 74),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3393,Z7217,(R u1 Z16 1)⟩,⟨Z914,(R Z4596 u112 112),Z914,Z914⟩,⟨(R u65 Z1700 65),(R Z5425 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2601,(R Z6274 u77 77),Z2601,Z2601⟩⟩,⟨⟨(R u65 Z214 65),Z3601,(R Z7440 u46 46),(R u65 Z214 65)⟩,⟨Z1105,(R (R Z4839 u78 78) u106 106),Z1105,Z1105⟩,⟨(R u53 Z1879 53),(R (R Z5593 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2747 117),Z6513,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3833,Z7688,(R u65 Z428 65)⟩,⟨Z1235,Z4997,Z1235,Z1235⟩,⟨(R Z2054 u56 56),Z5699,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2931 121),(R Z6770 u77 77),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u47 Z709 47),Z4290,(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1469,(R Z5228 u112 112),Z1469,Z1469⟩,⟨(R Z2292 u106 106),Z5996,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3092,Z7002,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3446,(R Z7279 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z968 u91 91),(R Z4743 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1760 u106 106),(R Z5449 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2648,Z6330,Z2648,Z2648⟩⟩,⟨⟨(R Z280 u78 78),Z3675,Z7481,(R Z280 u78 78)⟩,⟨Z1126,(R Z4868 u78 78),Z1126,Z1126⟩,⟨(R Z1945 u46 46),(R (R (R Z5611 u32 32) u96 96) u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6550,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z526,Z3873,(R Z7755 u46 46),Z526⟩,⟨Z1304,(R Z5029 u112 112),Z1304,Z1304⟩,⟨(R u121 Z2125 121),(R Z5753 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2947 57),Z6795,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z737,(R Z4358 u91 91),Z737,Z737⟩,⟨Z1506,(R Z5268 u106 106),Z1506,Z1506⟩,⟨(R (R Z2398 u78 78) u112 112),Z6078,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3158,(R (R Z7062 u74 74) u77 77),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3506,(R Z7343 u77 77),(R u4 Z145 4)⟩,⟨(R u68 Z1006 68),(R Z4785 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1802,(R Z5485 u91 91),Z1802,Z1802⟩,⟨(R Z2691 u56 56),Z6402,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z328,Z3727,Z7567,Z328⟩,⟨Z1154,(R Z4895 u78 78),Z1154,Z1154⟩,⟨Z1969,(R (R Z5630 u32 32) u96 96),Z1969,Z1969⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6622,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u4 Z564 4),(R Z3987 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1342,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1342,Z1342⟩,⟨(R u47 Z2196 47),Z5794,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R Z2998 u106 106),(R Z6859 u46 46),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4426 u32 32) u96 96),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R Z1548 u96 96),(R Z5324 u91 91),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u47 Z2415 47),(R Z6142 u74 74),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨(R u128 (R u120 Z3292 120) 128),(R (R Z7091 u46 46) u74 74),(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3570,Z7398,(R u68 Z167 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1836 4),(R (R Z5519 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2725 53),Z6458,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z358,Z3780,(R Z7628 u46 46),Z358⟩,⟨Z1176,(R (R Z4959 u91 91) u112 112),Z1176,Z1176⟩,⟨Z2009,(R (R Z5652 u32 32) u96 96),Z2009,Z2009⟩,⟨(R u128 (R u120 Z2902 120) 128),(R Z6727 u46 46),(R u128 (R u120 Z2902 120) 128),(R u128 (R u120 Z2902 120) 128)⟩⟩,⟨⟨Z622,Z4092,Z622,Z622⟩,⟨Z1409,(R Z5165 u112 112),Z1409,Z1409⟩,⟨(R Z2240 u111 111),(R Z5852 u112 112),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z3039 121),(R (R Z6928 u46 46) u77 77),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z864,(R (R Z4464 u32 32) u96 96),Z864,Z864⟩,⟨Z1594,(R (R Z5375 u106 106) u112 112),Z1594,Z1594⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6226,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3353,(R Z7140 u74 74),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,(R Z7234 u46 46),(R u65 Z22 65)⟩,⟨Z926,Z4612,Z926,Z926⟩,⟨Z1718,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1718,Z1718⟩,⟨Z2608,(R Z6286 u77 77),Z2608,Z2608⟩⟩,⟨⟨Z248,Z3632,(R Z7449 u46 46),Z248⟩,⟨Z1113,(R Z4848 u78 78),Z1113,Z1113⟩,⟨(R u117 Z1903 117),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2751 117),(R Z6519 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z462,Z3840,Z7695,Z462⟩,⟨(R u57 Z1248 57),(R Z5005 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2060,(R Z5718 u112 112),Z2060,Z2060⟩,⟨(R u121 Z2935 121),(R Z6777 u77 77),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u47 Z714 47),Z4310,(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1473,(R (R Z5239 u32 32) u96 96),Z1473,Z1473⟩,⟨(R u47 Z2308 47),Z6010,(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨(R u128 Z3096 128),(R Z7023 u46 46),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3472,(R Z7298 u77 77),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z976 4),(R Z4748 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1764 u106 106),(R Z5458 u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2661,Z6350,Z2661,Z2661⟩⟩,⟨⟨Z301,Z3691,Z7499,Z301⟩,⟨Z1134,(R Z4874 u78 78),Z1134,Z1134⟩,⟨Z1952,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1952,Z1952⟩,⟨(R u117 Z2787 117),Z6561,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z543 u91 91),Z3877,Z7782,(R Z543 u91 91)⟩,⟨Z1313,Z5046,Z1313,Z1313⟩,⟨Z2140,(R Z5758 u106 106),Z2140,Z2140⟩,⟨(R u57 Z2951 57),Z6819,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z753 u77 77) u111 111),(R (R Z4370 u32 32) u96 96),(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨Z1510,Z5282,Z1510,Z1510⟩,⟨(R u47 Z2403 47),(R Z6102 u74 74),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7068 u74 74),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3540,(R Z7356 u77 77),(R u4 Z154 4)⟩,⟨(R u68 Z1013 68),(R Z4790 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1813,(R (R Z5493 u91 91) u112 112),Z1813,Z1813⟩,⟨(R u120 Z2697 120),Z6414,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z333,Z3733,Z7578,Z333⟩,⟨Z1158,Z4904,Z1158,Z1158⟩,⟨Z1973,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1973,Z1973⟩,⟨(R u117 Z2846 117),Z6646,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1349,(R (R Z5121 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2213,(R Z5801 u112 112),Z2213,Z2213⟩,⟨(R u57 Z3003 57),(R Z6874 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4434 u32 32) u96 96),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5341 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u47 Z2419 47),(R (R Z6156 u46 46) u74 74),(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3317,(R Z7108 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3579,Z7409,(R u68 Z171 68)⟩,⟨(R u117 Z1067 117),(R Z4825 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1851 68),Z5551,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2732 53),Z6474,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3789,Z7644,(R u68 Z367 68)⟩,⟨Z1180,(R Z4972 u112 112),Z1180,Z1180⟩,⟨Z2022,Z5662,Z2022,Z2022⟩,⟨(R u120 Z2908 120),(R Z6737 u74 74),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z655,(R (R Z4138 u32 32) u96 96),Z655,Z655⟩,⟨(R Z1420 u32 32),(R Z5177 u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2245,Z5954,Z2245,Z2245⟩,⟨(R Z3073 u64 64),Z6937,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z885,(R (R Z4468 u32 32) u96 96),Z885,Z885⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5383 u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6242 u77 77),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3372,(R (R Z7159 u46 46) u74 74),Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38394 ok38394)
