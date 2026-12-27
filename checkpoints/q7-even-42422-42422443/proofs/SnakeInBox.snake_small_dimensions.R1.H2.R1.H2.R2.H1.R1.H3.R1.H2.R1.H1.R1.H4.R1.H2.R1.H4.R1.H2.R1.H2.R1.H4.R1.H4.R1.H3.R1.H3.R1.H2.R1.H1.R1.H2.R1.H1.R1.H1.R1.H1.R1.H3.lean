import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s29591 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391851) (lf 90117) (lf 90117)) (node (lf 103915728511117) (lf 15034122336) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 127558583386204) (lf 114912724082829) (lf 114912724082829)) (node (lf 974965) (lf 1044923081460252704) (lf 974965) (lf 974965))) (node (node (lf 95668115988618) (lf 11544018988) (lf 95668115988618) (lf 95668115988618)) (node (lf 12282388643) (lf 119860995424346) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038389123694614) (lf 720654007852498958) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1007675) (lf 7969930285327948841008) (lf 1007675) (lf 1007675))) (node (node (lf 12550627467) (lf 918828890037256236) (lf 12550627467) (lf 12550627467)) (node (lf 11511308765289616048152) (lf 1022424877082640398) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332555800657) (lf 936845484885409812) (lf 53332555800657) (lf 53332555800657)) (node (lf 3244303) (lf 1153040265822011472) (lf 3244303) (lf 3244303))) (node (node (lf 125355869642914) (lf 1144013269855240244) (lf 125355869642914) (lf 125355869642914)) (node (lf 5570601027) (lf 1044959919126413348) (lf 5570601027) (lf 5570601027)) (node (lf 893027) (lf 1153035863883120662) (lf 893027) (lf 893027)) (lf 3195197))) (node (node (node (lf 106501) (lf 3408249) (lf 106501) (lf 106501)) (node (lf 34637904994343) (lf 125358956118106) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071971074081079438) (lf 972854491231715340) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2023603) (lf 8560145024297365651492) (lf 2023603) (lf 2023603))) (node (node (lf 3422773267) (lf 17046945918) (lf 3422773267) (lf 3422773267)) (node (lf 101716973740197) (lf 981902374027870294) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426882073) (lf 7305658328797149446158) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445872513900345131196) (lf 8560136028093227171896) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 103364831690892) (lf 125356003328046) (lf 103364831690892) (lf 103364831690892)) (node (lf 9224227824150620029082) (lf 127558583386132) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214162190496) (lf 936857579513495572) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3244315)) (node (node (lf 100067236438178) (lf 139650191573046) (lf 100067236438178) (lf 100067236438178)) (node (lf 15369609413) (lf 124806381682736) (lf 15369609413) (lf 15369609413)) (node (lf 1941675) (lf 792718202986954778) (lf 1941675) (lf 1941675)) (lf 3342663))) (node (node (node (lf 1138699) (lf 3441023) (lf 1138699) (lf 1138699)) (node (lf 105015105872015) (lf 139653278580836) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839151171) (lf 7674584201973245181964) (lf 5839151171) (lf 5839151171)) (node (lf 16980549845) (lf 936839988267057190) (lf 16980549845) (lf 16980549845))) (node (node (lf 100615985488019) (lf 1144037461258649696) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772698647) (lf 9298185957018279116896) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232909905947) (lf 7969930266636251168782) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153061709118619838) (lf 1153049060304551992) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 855771900802154638) (lf 100067638165556) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12685107373) (lf 1022408385213284378) (lf 12685107373) (lf 12685107373)) (node (lf 107598678076771388835266596) (lf 8559982887014198624278) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457325)) (node (node (lf 3154485291) (lf 117660227125306) (lf 3154485291) (lf 3154485291)) (node (lf 1630405) (lf 882808887701962812) (lf 1630405) (lf 1630405)) (node (lf 7315693613) (lf 6789194540624220913696) (lf 7315693613) (lf 7315693613)) (lf 3359067))) (node (node (node (lf 1155085) (lf 1736709) (lf 1155085) (lf 1155085)) (node (lf 11879694508) (lf 116561923735628) (lf 11879694508) (lf 11879694508)) (node (lf 1098997070630109380) (lf 8560145011103226118156) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7986667575) (lf 828759094768107568) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825475609) (lf 8486322023603420708908) (lf 3825475609) (lf 3825475609)) (node (lf 135801968320663) (lf 1022407284762116108) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057741) (lf 792721498568917012) (lf 68725987057741) (lf 68725987057741)) (node (lf 3547567) (lf 140750239793214) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 8486421107193269551156) (lf 11476983971) (lf 11476983971)) (node (lf 140200551866551) (lf 1022435873407041568) (lf 140200551866551) (lf 140200551866551)) (node (lf 9076870068535266394278) (lf 1153018271696814102) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522869)) (node (node (lf 26941055131661) (lf 8265123232001670463546) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698520779) (lf 1022435875822960708) (lf 14698520779) (lf 14698520779)) (node (lf 7449927727) (lf 7674701306558673305632) (lf 7449927727) (lf 7449927727)) (lf 3514795)))) (node (node (node (node (lf 286727) (lf 3375473) (lf 286727) (lf 286727)) (node (lf 130304812884133) (lf 1736824) (lf 130304812884133) (lf 130304812884133)) (node (lf 936861435992506508) (lf 17181925470) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974947) (lf 1153049058693939232) (lf 974947) (lf 974947))) (node (node (lf 5435957263) (lf 12215107638) (lf 5435957263) (lf 5435957263)) (node (lf 6863008549520194945170) (lf 1035951073825439840) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441649815) (lf 78071499751438) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056379) (lf 1153035865627951152) (lf 2056379) (lf 2056379))) (node (node (lf 120407194820755) (lf 1035922480349102124) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515700) (lf 124805575901204) (lf 1515700) (lf 1515700)) (node (lf 12986944728738600517712) (lf 140749299908628) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195157) (lf 1044949469739335760) (lf 3195157) (lf 3195157))) (node (node (lf 1368103) (lf 837769593765707830) (lf 1368103) (lf 1368103)) (node (lf 14161600707) (lf 1022425978204897318) (lf 14161600707) (lf 14161600707)) (node (lf 909411) (lf 1044917583902130198) (lf 909411) (lf 909411)) (lf 3350935))) (node (node (node (lf 122887) (lf 3187075) (lf 122887) (lf 122887)) (node (lf 91276186993368266130636814) (lf 138553095848026) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1712209) (lf 7674521151578461880332) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 6789194543922755797030) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 123159530684512) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 1144031961552912470) (lf 134702591025317) (lf 134702591025317)) (node (lf 1549304248956297240) (lf 7010555459613533536270) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 2089087) (lf 1153029269094957112) (lf 2089087) (lf 2089087))) (node (node (lf 88521357615247) (lf 138550143057966) (lf 88521357615247) (lf 88521357615247)) (node (lf 1548349) (lf 1022407285433204758) (lf 1548349) (lf 1548349)) (node (lf 811075) (lf 114355518177300) (lf 811075) (lf 811075)) (lf 3244321)) (node (node (lf 1035927981531652258) (lf 8486466144289054965814) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1630279) (lf 846777891659677752) (lf 1630279) (lf 1630279)) (node (lf 1859787) (lf 1153022670011826202) (lf 1859787) (lf 1859787)) (lf 3211601))) (node (node (node (lf 2885902347) (lf 1294341) (lf 2885902347) (lf 2885902347)) (node (lf 8781442908838841073806) (lf 139653412798566) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430150867) (lf 6789194529629104635916) (lf 14430150867) (lf 14430150867)) (node (lf 16443416757) (lf 1153040263003439142) (lf 16443416757) (lf 16443416757))) (node (node (lf 100066162565266) (lf 95669054717996) (lf 100066162565266) (lf 100066162565266)) (node (lf 93696104730989123407855638) (lf 1035953266674679908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 1153040261392826382) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304291885280) (lf 7969930291925018607676) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1297089471455625232) (lf 117659824472116) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 139100905971885) (lf 1022424877887946778) (lf 139100905971885) (lf 139100905971885)) (node (lf 9003074085041039229124) (lf 7674566193072293806102) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3440943)) (node (node (lf 11745468587) (lf 126456320278586) (lf 11745468587) (lf 11745468587)) (node (lf 1712325) (lf 936852083230507068) (lf 1712325) (lf 1712325)) (node (lf 16980484325) (lf 792721501521838112) (lf 16980484325) (lf 16980484325)) (lf 3490139))) (node (node (node (lf 11610988683) (lf 14630469637) (lf 11610988683) (lf 11610988683)) (node (lf 1466419) (lf 8486511192379956658252) (lf 1466419) (lf 1466419)) (node (lf 134154714497220) (lf 936825694481678348) (lf 134154714497220) (lf 134154714497220)) (node (lf 16577781975) (lf 1153024870511509552) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738707987) (lf 117659287601196) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076626847213796245654) (lf 792710508485935116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701911) (lf 87967104499732) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227913) (lf 1153035866970128452) (lf 3227913) (lf 3227913))) (node (node (lf 1351717) (lf 116560313057332) (lf 1351717) (lf 1351717)) (node (lf 105015642808479) (lf 1044959918857977888) (lf 105015642808479) (lf 105015642808479)) (node (lf 62129454243941) (lf 7674692293861860409366) (lf 62129454243941) (lf 62129454243941)) (lf 3178809)) (node (node (lf 33538124849165) (lf 14228750412) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663115) (lf 140752723673156) (lf 1663115) (lf 1663115)) (node (lf 16040911023) (lf 7674737335355692335136) (lf 16040911023) (lf 16040911023)) (lf 3457381)))) (node (node (node (node (lf 548875) (lf 3482023) (lf 548875) (lf 548875)) (node (lf 8707709976289488486564) (lf 123159664394326) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027415751) (lf 6493893502061884063756) (lf 14027415751) (lf 14027415751)) (node (lf 811059) (lf 792723700545093668) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 14362591318) (lf 3288604689) (lf 3288604689)) (node (lf 33538930286629) (lf 125358553628772) (lf 33538930286629) (lf 33538930286629)) (node (lf 972895731106496662) (lf 8559964868217642598414) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14020088513050675347516) (lf 1153040263674527792) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8043618172539877081226) (lf 819750797209681966) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 94905178124558541550665770) (lf 103360737280020) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709622460577) (lf 1044936275599491092) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326229) (lf 1044953867785830488) (lf 3326229) (lf 3326229))) (node (node (lf 88859811084653856798556166) (lf 117659958689846) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1459208065340948484) (lf 1044959919260631078) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 811083) (lf 1153009475872096282) (lf 811083) (lf 811083)) (lf 3260741))) (node (node (node (lf 139271) (lf 3416479) (lf 139271) (lf 139271)) (node (lf 91277957943849737030778894) (lf 15033303136) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1513262256791060496) (lf 6493974566855176880140) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 2007157) (lf 8560118003799113007142) (lf 2007157) (lf 2007157))) (node (node (lf 1243006692703223812) (lf 1026938373388664918) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1098979476296319140) (lf 9371954915616207143002) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101272277) (lf 792711606051405838) (lf 15101272277) (lf 15101272277)) (node (lf 14093884496544902529086) (lf 8560226100085774745656) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 105014166282383) (lf 116559910469678) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570810925) (lf 1022424877619511318) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859779) (lf 140751984590868) (lf 1859779) (lf 1859779)) (lf 3309861)) (node (node (lf 7046766631) (lf 1008906379606097974) (lf 7046766631) (lf 7046766631)) (node (lf 1468229559387742214) (lf 101161714286648) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 9224444023323630321834) (lf 8560226083593100328986) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424599))) (node (node (node (lf 11476770955) (lf 11677319173) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 16912449656) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 792710506405560332) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 140748629196838) (lf 8121147495) (lf 8121147495))) (node (node (lf 963870386419851410) (lf 98967589650476) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 101717107957911) (lf 1144040757646000230) (lf 101717107957911) (lf 101717107957911)) (node (lf 137453652033738) (lf 792716001010696212) (lf 137453652033738) (lf 137453652033738)) (node (lf 17249059040) (lf 1153040264479834172) (lf 17249059040) (lf 17249059040))) (node (node (lf 15100813471) (lf 126455917625396) (lf 15100813471) (lf 15100813471)) (node (lf 1564735) (lf 1044959918455324698) (lf 1564735) (lf 1564735)) (node (lf 9003074083391570215076) (lf 7674584207470803320854) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211569)) (node (node (lf 11745452195) (lf 139650460008506) (lf 11745452195) (lf 11745452195)) (node (lf 1908945) (lf 103360737558588) (lf 1908945) (lf 1908945)) (node (lf 16980484269) (lf 7674674284960909033504) (lf 16980484269) (lf 16980484269)) (lf 3244383))) (node (node (node (lf 1171471) (lf 15435874309) (lf 1171471) (lf 1171471)) (node (lf 3959873587) (lf 1035940072535146572) (lf 3959873587) (lf 3959873587)) (node (lf 48934106587159) (lf 972854491500707852) (lf 48934106587159) (lf 48934106587159)) (node (lf 66527500640313) (lf 8560145030894435418160) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1270064576834265106) (lf 126455380754476) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 66524279136309) (lf 1022424876948422668) (lf 66524279136309) (lf 66524279136309)) (node (lf 1576329145255452758) (lf 882795691481792532) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3178765) (lf 7969930297422576746566) (lf 3178765) (lf 3178765))) (node (node (lf 88255274378863047984037892) (lf 963869283820683316) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 860289795624386718) (lf 1022418281489170468) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 66527500754985) (lf 8560145016600784257046) (lf 66527500754985) (lf 66527500754985)) (lf 3309881)) (node (node (lf 97318390292645) (lf 125358016593996) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132727140421) (lf 124808529150032) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129856913457) (lf 936836689597956128) (lf 62129856913457) (lf 62129856913457)) (lf 3408231)))) (node (node (node (node (lf 1335435) (lf 3473779) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488437388) (lf 14362280022) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13624729743) (lf 792710503452540940) (lf 13624729743) (lf 13624729743)) (node (lf 2007251) (lf 8560118002699601379364) (lf 2007251) (lf 2007251))) (node (node (lf 1543675923) (lf 15436333158) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 1135033564162654310) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108003719927611542) (lf 7674566188674247294990) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304224719037) (lf 140749300285488) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12684894349) (lf 14228504622) (lf 12684894349) (lf 12684894349)) (node (lf 94905178124557991190806554) (lf 124808529051668) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709555343520) (lf 140750105313300) (lf 123709555343520) (lf 123709555343520)) (node (lf 3277079) (lf 127550328914012) (lf 3277079) (lf 3277079))) (node (node (lf 100617059360931) (lf 126456051843126) (lf 100617059360931) (lf 100617059360931)) (node (lf 117111747289283) (lf 1022425978875985968) (lf 117111747289283) (lf 117111747289283)) (node (lf 1958125) (lf 8560036932408750424090) (lf 1958125) (lf 1958125)) (lf 3211591))) (node (node (node (lf 204817) (lf 3539325) (lf 204817) (lf 204817)) (node (lf 131403519221927) (lf 126459138850916) (lf 131403519221927) (lf 131403519221927)) (node (lf 1843409) (lf 720652912367501324) (lf 1843409) (lf 1843409)) (node (lf 8389566565) (lf 8560145025396877279270) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237015) (lf 119857371545690) (lf 1237015) (lf 1237015)) (node (lf 31339772796967) (lf 1135026961187274842) (lf 31339772796967) (lf 31339772796967)) (node (lf 52233044189211) (lf 1153022669206519822) (lf 52233044189211) (lf 52233044189211)) (node (lf 141304358953151) (lf 1044936275599786040) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 105014031999119) (lf 981880383795314734) (lf 105014031999119) (lf 105014031999119)) (node (lf 1423205656064065580) (lf 1044959918186889238) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 64328208785445) (lf 17180639252) (lf 64328208785445) (lf 64328208785445)) (lf 3309863)) (node (node (lf 3825606697) (lf 1035927977907241014) (lf 3825606697) (lf 3825606697)) (node (lf 14430036163) (lf 1130531062167699512) (lf 14430036163) (lf 14430036163)) (node (lf 7584194637) (lf 8560027928508030550048) (lf 7584194637) (lf 7584194637)) (lf 3227993))) (node (node (node (lf 13624270987) (lf 963870381587218437) (lf 13624270987) (lf 13624270987)) (node (lf 62125695672361) (lf 981901280690257996) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569875) (lf 8560117989505461846028) (lf 14698569875) (lf 14698569875)) (node (lf 8523800663) (lf 7305739412282139934768) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893719) (lf 7527091331768779194412) (lf 5972893719) (lf 5972893719)) (node (lf 135802102669463) (lf 1022395190134030348) (lf 135802102669463) (lf 135802102669463)) (node (lf 1126020317460381850) (lf 140747554865172) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260675) (lf 7969930293024530235454) (lf 3260675) (lf 3260675))) (node (node (lf 2885984291) (lf 139650057355316) (lf 2885984291) (lf 2885984291)) (node (lf 69823216672815) (lf 846764697520144416) (lf 69823216672815) (lf 69823216672815)) (node (lf 108203214782563847118798886) (lf 6789194535126662774806) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375413)) (node (node (lf 12550758539) (lf 116560715776058) (lf 12550758539) (lf 12550758539)) (node (lf 6107521091) (lf 1022424880303865918) (lf 6107521091) (lf 6107521091)) (node (lf 7584211047) (lf 1153022670414479392) (lf 7584211047) (lf 7584211047)) (lf 3408225))) (node (node (node (lf 96217938911371) (lf 16912449543) (lf 96217938911371) (lf 96217938911371)) (node (lf 12550840499) (lf 1135024768069632086) (lf 12550840499) (lf 12550840499)) (node (lf 52232641470535) (lf 1044912086343974924) (lf 52232641470535) (lf 52232641470535)) (node (lf 13872496543862660726840) (lf 882802290296651824) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12550660251) (lf 139649520484396) (lf 12550660251) (lf 12550660251)) (node (lf 66524279119897) (lf 1044912086344032268) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332690051105) (lf 1044926379994693652) (lf 53332690051105) (lf 53332690051105)) (node (lf 3293453) (lf 1153049061244076102) (lf 3293453) (lf 3293453))) (node (node (lf 125905692565667) (lf 1026919678603984948) (lf 125905692565667) (lf 125905692565667)) (node (lf 1144019320927797406) (lf 1022424878559035428) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 13282196222757368004648) (lf 7969930271034297679894) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3440955)) (node (node (lf 103915460059277) (lf 138552156323916) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939109294114947140) (lf 140754334384208) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13577312605488510992432) (lf 972865486616985632) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3178857))))) (node (node (node (node (node (lf 548869) (lf 3441003) (lf 548869) (lf 548869)) (node (lf 130304812916909) (lf 15302557796) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724033677) (lf 17180680284) (lf 114912724033677) (lf 114912724033677)) (node (lf 958563) (lf 140748226527264) (lf 958563) (lf 958563))) (node (node (lf 1140973581) (lf 11678236718) (lf 1140973581) (lf 1140973581)) (node (lf 12282388627) (lf 119860995489882) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748167) (lf 792711602964168718) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072827) (lf 936845485690978352) (lf 2072827) (lf 2072827))) (node (node (lf 14698111115) (lf 1008900882047959084) (lf 14698111115) (lf 14698111115)) (node (lf 12416630964) (lf 1022431474152505358) (lf 12416630964) (lf 12416630964)) (node (lf 53332555800609) (lf 972874282441244692) (lf 53332555800609) (lf 53332555800609)) (node (lf 3260687) (lf 114355518275664) (lf 3260687) (lf 3260687))) (node (node (lf 125356406513826) (lf 102266795671606) (lf 125356406513826) (lf 125356406513826)) (node (lf 13356277955) (lf 846767996055027750) (lf 13356277955) (lf 13356277955)) (node (lf 1007725) (lf 8560262110191096102934) (lf 1007725) (lf 1007725)) (lf 3277117))) (node (node (node (lf 172037) (lf 3424633) (lf 172037) (lf 172037)) (node (lf 26941189316623) (lf 126458467762266) (lf 26941189316623) (lf 26941189316623)) (node (lf 130855844003982) (lf 1044912086343385100) (lf 130855844003982) (lf 130855844003982)) (node (lf 2056419) (lf 8560226089090658467876) (lf 2056419) (lf 2056419))) (node (node (lf 5570256915) (lf 981896879556739148) (lf 5570256915) (lf 5570256915)) (node (lf 103915996995749) (lf 8486511197877514797142) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526963769369) (lf 8560036925811680657422) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153060609606975676) (lf 1153024871048380472) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12617728140) (lf 126455514972206) (lf 12617728140) (lf 12617728140)) (node (lf 9224227824150619963546) (lf 138004279394324) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1859683) (lf 1044943972181000212) (lf 1859683) (lf 1859683)) (lf 3277083)) (node (node (lf 126455515504802) (lf 8486421108292781178934) (lf 126455515504802) (lf 126455515504802)) (node (lf 15369674949) (lf 1044959919931719728) (lf 15369674949) (lf 15369674949)) (node (lf 1958115) (lf 8560081968405024210970) (lf 1958115) (lf 1958115)) (lf 3375437))) (node (node (node (lf 1006739467) (lf 3473791) (lf 1006739467) (lf 1006739467)) (node (lf 131403384938639) (lf 15435956326) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839151123) (lf 8560027917512914272268) (lf 5839151123) (lf 5839151123)) (node (lf 16980549813) (lf 8560226090190170095654) (lf 16980549813) (lf 16980549813))) (node (node (lf 118208171532435) (lf 1035953269224816740) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424767508503) (lf 1035951067114553440) (lf 65424767508503) (lf 65424767508503)) (node (lf 52232909840411) (lf 936826793993306126) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153061709118554302) (lf 1153025970828460092) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 855771350710796430) (lf 102266661453876) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139100906021037) (lf 1022413882771505178) (lf 139100906021037) (lf 139100906021037)) (node (lf 134705812644005) (lf 1153006177068728342) (lf 134705812644005) (lf 134705812644005)) (lf 3522861)) (node (node (lf 3959791659) (lf 119859250413626) (lf 3959791659) (lf 3959791659)) (node (lf 1712327) (lf 1022424880169648188) (lf 1712327) (lf 1712327)) (node (lf 8389501005) (lf 7231916398394055458848) (lf 8389501005) (lf 8389501005)) (lf 3391835))) (node (node (node (lf 9887652990688889487364) (lf 1736711) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879694508) (lf 1135023668021133388) (lf 11879694508) (lf 11879694508)) (node (lf 118761551708356) (lf 882782499087351820) (lf 118761551708356) (lf 118761551708356)) (node (lf 17114783975) (lf 8560118009296671146032) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972959257) (lf 102266124582956) (lf 5972959257) (lf 5972959257)) (node (lf 7010591510958326464662) (lf 1022408384273760268) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1567305453124927564) (lf 828750296124751892) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 3383707) (lf 1153049060707205182) (lf 3383707) (lf 3383707))) (node (node (lf 12013854883) (lf 918833287546896436) (lf 12013854883) (lf 12013854883)) (node (lf 105015911243935) (lf 87967574753312) (lf 105015911243935) (lf 105015911243935)) (node (lf 9076843046387410583718) (lf 7674674279463350894614) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408183)) (node (node (lf 33538393350181) (lf 1008908578629353530) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980235) (lf 124807723843652) (lf 13758980235) (lf 13758980235)) (node (lf 8523735087) (lf 8560145022098342395936) (lf 8523735087) (lf 8523735087)) (lf 3375461)))) (node (node (node (node (lf 548871) (lf 3408241) (lf 548871) (lf 548871)) (node (lf 130303739076749) (lf 16913170556) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027697804) (lf 140753059471464) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974931) (lf 6789194542823244169252) (lf 974931) (lf 974931))) (node (node (lf 2214731789) (lf 12483543098) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 1135030265627770976) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 1044913185855012878) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072701) (lf 972874282710007856) (lf 2072701) (lf 2072701))) (node (node (lf 102815008776331) (lf 98967723868206) (lf 102815008776331) (lf 102815008776331)) (node (lf 1531963) (lf 124805710135316) (lf 1531963) (lf 1531963)) (node (lf 12986944728738600517664) (lf 936849882931986452) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227925) (lf 140751447769168) (lf 3227925) (lf 3227925))) (node (node (lf 56628003282983) (lf 837769594302578742) (lf 56628003282983) (lf 56628003282983)) (node (lf 14161633475) (lf 1022431475763118118) (lf 14161633475) (lf 14161633475)) (node (lf 1007727) (lf 1153049058022850582) (lf 1007727) (lf 1007727)) (lf 3547567))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (node (lf 91277957943850287122169894) (lf 139652607492186) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192781) (lf 8559964867118130970636) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859763) (lf 792724800056721446) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 14228373616) (lf 12013756563) (lf 12013756563)) (node (lf 846777897163571364) (lf 8412724223781565628506) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 123709622509781) (lf 7674638246268285353998) (lf 123709622509781) (lf 123709622509781)) (node (lf 69826975096895) (lf 7969930289725995352120) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 105014166282395) (lf 139649654702126) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064504365) (lf 1022408384944848918) (lf 33539064504365) (lf 33539064504365)) (node (lf 811043) (lf 1044949469739221012) (lf 811043) (lf 811043)) (lf 3277089)) (node (node (lf 2751782949) (lf 963870383869182006) (lf 2751782949) (lf 2751782949)) (node (lf 56630687883331) (lf 1022420481854636088) (lf 56630687883331) (lf 56630687883331)) (node (lf 1859755) (lf 1153024869035114522) (lf 1859755) (lf 1859755)) (lf 3244369))) (node (node (node (lf 5033385995) (lf 1294343) (lf 5033385995) (lf 5033385995)) (node (lf 8781505959783715651726) (lf 983152) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698586323) (lf 7231916387398939181068) (lf 14698586323) (lf 14698586323)) (node (lf 1135041811574325428) (lf 1044926379995136038) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 117658348609682) (lf 783720900679024684) (lf 117658348609682) (lf 117658348609682)) (node (lf 93696104703966975552176150) (lf 9298194966416557129828) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 104576584825608357357895706) (lf 140747018567694) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249059068) (lf 8560226102284798001212) (lf 17249059068) (lf 17249059068))) (node (node (lf 158336117121048) (lf 119858847760436) (lf 158336117121048) (lf 158336117121048)) (node (lf 16980091061) (lf 1022425977399590938) (lf 16980091061) (lf 16980091061)) (node (lf 9003074085041039229092) (lf 7969714098252183502870) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457327)) (node (node (lf 11611234467) (lf 12483166266) (lf 11611234467) (lf 11611234467)) (node (lf 1777861) (lf 1022431477239513148) (lf 1777861) (lf 1777861)) (node (lf 15906676941) (lf 792721501656055840) (lf 15906676941) (lf 15906676941)) (lf 3277149))) (node (node (node (lf 13758472331) (lf 14630469639) (lf 13758472331) (lf 13758472331)) (node (lf 3691421747) (lf 1008918474234003532) (lf 3691421747) (lf 3691421747)) (node (lf 134154915848388) (lf 936825694615896076) (lf 134154915848388) (lf 134154915848388)) (node (lf 16577781943) (lf 7969849220534656024624) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738707979) (lf 119858310889516) (lf 50031738707979) (lf 50031738707979)) (node (lf 9076653869361651826838) (lf 1130500272888872972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364451415) (lf 1044923081459761172) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260681) (lf 107758448508996) (lf 3260681) (lf 3260681))) (node (node (lf 55528894308389) (lf 116560313122868) (lf 55528894308389) (lf 55528894308389)) (node (lf 140200551833775) (lf 1130531060557086752) (lf 140200551833775) (lf 140200551833775)) (node (lf 66527500755045) (lf 8560136009401529499670) (lf 66527500755045) (lf 66527500755045)) (lf 3211577)) (node (node (lf 90673421238059478307651620) (lf 117661435084876) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504387) (lf 124807858061382) (lf 14698504387) (lf 14698504387)) (node (lf 2089199) (lf 891800693324169248) (lf 2089199) (lf 2089199)) (lf 3506533)))) (node (node (node (node (lf 286739) (lf 3359091) (lf 286739) (lf 286739)) (node (lf 8707655931444491223180) (lf 125358687682646) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027415695) (lf 7674485122781442850828) (lf 14027415695) (lf 14027415695)) (node (lf 111830139851395718072385586) (lf 8560081973902582349860) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436088337) (lf 14631026778) (lf 5436088337) (lf 5436088337)) (node (lf 33538930286613) (lf 1135032464651026532) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108004270019068054) (lf 1153003977508569102) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 14020088513050675216444) (lf 96763332231216) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10805797005) (lf 102266258800686) (lf 10805797005) (lf 10805797005)) (node (lf 94905178124558541550665754) (lf 124807186710548) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345441441) (lf 140749836845076) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162391) (lf 140751984623704) (lf 3162391) (lf 3162391))) (node (node (lf 88859811120682653817520134) (lf 119858981978166) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1459221259480481796) (lf 140752723427366) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 811051) (lf 6493992588950267789338) (lf 811051) (lf 811051)) (lf 3293509))) (node (node (node (lf 204807) (lf 3441021) (lf 204807) (lf 204807)) (node (lf 105015240155307) (lf 15033368672) (lf 105015240155307) (lf 105015240155307)) (node (lf 1513271053890756624) (lf 6789122472035066576908) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 8389599349) (lf 8560136018197622521894) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182836929063844724740) (lf 1144031963700510806) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1098981675319574692) (lf 8486529214475047567450) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 123159866687700) (lf 8560081961807954444302) (lf 123159866687700) (lf 123159866687700)) (node (lf 14093884496544902398014) (lf 1153035866164822072) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 87421577519247) (lf 8265105211006091182126) (lf 87421577519247) (lf 87421577519247)) (node (lf 1423171021246464044) (lf 1022425977131155478) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1859747) (lf 127550328897556) (lf 1859747) (lf 1859747)) (lf 3162407)) (node (node (lf 3288670245) (lf 8486529194683838267446) (lf 3288670245) (lf 3288670245)) (node (lf 12027736550504384708614) (lf 101163324899384) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941613) (lf 1153035864151556122) (lf 1941613) (lf 1941613)) (lf 3490135))) (node (node (node (lf 13624254603) (lf 11677319175) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688749) (lf 17046683768) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134467) (lf 792710506539778060) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 1153049059096592422) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910037) (lf 954862088592195628) (lf 1677910037) (lf 1677910037)) (node (lf 105015777091735) (lf 1144052852273938552) (lf 105015777091735) (lf 105015777091735)) (node (lf 137453652033690) (lf 828744798566531092) (lf 137453652033690) (lf 137453652033690)) (node (lf 17249042656) (lf 140750105575484) (lf 17249042656) (lf 17249042656))) (node (node (lf 15033704606) (lf 12080513076) (lf 15033704606) (lf 15033704606)) (node (lf 34638576148527) (lf 140747823931418) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892455) (lf 8560027923010472411158) (lf 1892455) (lf 1892455)) (lf 3244337)) (node (node (lf 12550791339) (lf 954875283671449658) (lf 12550791339) (lf 12550791339)) (node (lf 1908953) (lf 1044938474623098940) (lf 1908953) (lf 1908953)) (node (lf 15906480301) (lf 7969822190140798730272) (lf 15906480301) (lf 15906480301)) (lf 3277151))) (node (node (node (lf 1215980696489771014) (lf 983045) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 3959840803) (lf 1135019264605880396) (lf 3959840803) (lf 3959840803)) (node (lf 52232775721031) (lf 8560262104693537964044) (lf 52232775721031) (lf 52232775721031)) (node (lf 13872496543863466164312) (lf 1153025970023153712) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1270064576834265098) (lf 11543642156) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 66524279136297) (lf 1022425976460066828) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843297) (lf 936838887815544852) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 936857580318883910) (lf 3195149) (lf 3195149))) (node (node (lf 88255274414891845003001860) (lf 8265123228703135580212) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1144019321196298414) (lf 846766896543399972) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 66528037642341) (lf 7674728322658879438870) (lf 66528037642341) (lf 66528037642341)) (lf 3326265)) (node (node (lf 97318390292621) (lf 126457528238156) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 1044959922079203408) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722695729) (lf 936836689732173856) (lf 62129722695729) (lf 62129722695729)) (lf 3424615)))) (node (node (node (node (lf 1335443) (lf 3539315) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 138552827412566) (lf 1433647) (lf 1433647)) (node (lf 16040648847) (lf 828739301008375820) (lf 16040648847) (lf 16040648847)) (node (lf 2007219) (lf 7674692301558441803812) (lf 2007219) (lf 2007219))) (node (node (lf 1812111379) (lf 1294448) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593337364) (lf 14228062320) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777753) (lf 7969714093854136991758) (lf 1777753) (lf 1777753)) (node (lf 141304224653501) (lf 1153049059767681072) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103364831690892) (lf 117659421818926) (lf 103364831690892) (lf 103364831690892)) (node (lf 105016045559987) (lf 138002668584980) (lf 105016045559987) (lf 105016045559987)) (node (lf 140752589619360) (lf 936853181466918932) (lf 140752589619360) (lf 140752589619360)) (node (lf 3293463) (lf 17180639324) (lf 3293463) (lf 3293463))) (node (node (lf 127005338427555) (lf 12214730806) (lf 127005338427555) (lf 127005338427555)) (node (lf 125907840311491) (lf 1022431476434206768) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941731) (lf 6789194537325686030362) (lf 1941731) (lf 1941731)) (lf 3227975))) (node (node (node (lf 335889) (lf 3359103) (lf 335889) (lf 335889)) (node (lf 105015240155279) (lf 15301738596) (lf 105015240155279) (lf 105015240155279)) (node (lf 15101206733) (lf 8560009903114404757516) (lf 15101206733) (lf 15101206733)) (node (lf 8389566517) (lf 8560181054193896308774) (lf 8389566517) (lf 8389566517))) (node (node (lf 10256632912558071889926) (lf 1135026963469008986) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 31339772796951) (lf 9372081016405773746266) (lf 31339772796951) (lf 31339772796951)) (node (lf 51133398278219) (lf 1153024868229808142) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304358887615) (lf 140749837140024) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 720663361889681550) (lf 981880384332185646) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 103916399665325) (lf 140747555495958) (lf 103916399665325) (lf 103916399665325)) (node (lf 107598678076773038304280644) (lf 140753058463764) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326247)) (node (node (lf 7046832169) (lf 1135007169977974838) (lf 7046832169) (lf 7046832169)) (node (lf 15503777987) (lf 140749837197368) (lf 15503777987) (lf 15503777987)) (node (lf 7584194605) (lf 6494001599448057430048) (lf 7584194605) (lf 7584194605)) (lf 3277145))) (node (node (node (lf 11476885643) (lf 12482723845) (lf 11476885643) (lf 11476885643)) (node (lf 62125695672337) (lf 1008922878454530124) (lf 62125695672337) (lf 62125695672337)) (node (lf 8043744303020015894674) (lf 1153022669072302092) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523800631) (lf 7674674293757002055728) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214797333) (lf 7896026213243641315372) (lf 2214797333) (lf 2214797333)) (node (lf 100617327796375) (lf 124803965157388) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555817037) (lf 792718200033984532) (lf 53332555817037) (lf 53332555817037)) (node (lf 3326211) (lf 8560226103384309628990) (lf 3326211) (lf 3326211))) (node (node (lf 11208532131) (lf 8043699249423435006004) (lf 11208532131) (lf 11208532131)) (node (lf 1432179320012849198) (lf 1022424878290599968) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 108203214782563297027211302) (lf 7674638250666331865110) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391797)) (node (node (lf 6862972516324592599178) (lf 1135023666813173818) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107521035) (lf 1044959920871243838) (lf 6107521035) (lf 6107521035)) (node (lf 8523751535) (lf 7674692299359418548256) (lf 8523751535) (lf 8523751535)) (lf 3440993))) (node (node (node (lf 10671480971) (lf 17046683653) (lf 10671480971) (lf 10671480971)) (node (lf 12148170915) (lf 1008926177526284378) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 140746884349964) (lf 52232641372183) (lf 52232641372183)) (node (lf 1024123) (lf 1153029268558086192) (lf 1024123) (lf 1024123))) (node (node (lf 14698143899) (lf 8043699245025388494892) (lf 14698143899) (lf 14698143899)) (node (lf 11511025036863824265240) (lf 1044959917515800588) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690018385) (lf 828759092217905172) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326221) (lf 972891874896052304) (lf 3326221) (lf 3326221))) (node (node (lf 125906229436579) (lf 9298185932829023305780) (lf 125906229436579) (lf 125906229436579)) (node (lf 1597507) (lf 1022425978070679588) (lf 1597507) (lf 1597507)) (node (lf 15638257893) (lf 936831192039817238) (lf 15638257893) (lf 15638257893)) (lf 3473723)) (node (node (lf 103915728511141) (lf 139651667968076) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344237589254090412032012) (lf 1044959922616074328) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13577312605488510795824) (lf 972865486751203360) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3211625))))) (node (node (node (node (node (lf 90119) (lf 3457387) (lf 90119) (lf 90119)) (node (lf 130304007577741) (lf 15436775526) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 17181925468) (lf 130306155323533) (lf 130306155323533)) (node (lf 958547) (lf 1044923081460269088) (lf 958547) (lf 958547))) (node (node (lf 2214731791) (lf 116559910780974) (lf 2214731791) (lf 2214731791)) (node (lf 12550824099) (lf 1135026967092887642) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 828740400520003598) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089211) (lf 936845485825196080) (lf 2089211) (lf 2089211))) (node (node (lf 14698373275) (lf 8486529189186280128556) (lf 14698373275) (lf 14698373275)) (node (lf 12416630964) (lf 124804636262420) (lf 12416630964) (lf 12416630964)) (node (lf 53332555735073) (lf 96763197653012) (lf 53332555735073) (lf 53332555735073)) (node (lf 3293455) (lf 1044949469739319376) (lf 3293455) (lf 3293455))) (node (node (lf 1026919682631049378) (lf 8043618185729653817398) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13624713411) (lf 1022420480646676518) (lf 13624713411) (lf 13624713411)) (node (lf 893003) (lf 1153040261929697302) (lf 893003) (lf 893003)) (lf 3309885))) (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (node (lf 34637904994319) (lf 14630649946) (lf 34637904994319) (lf 34637904994319)) (node (lf 130855843971214) (lf 140746883760140) (lf 130855843971214) (lf 130855843971214)) (node (lf 2056403) (lf 1153035864822644772) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 1008918477321011276) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447589) (lf 1008923971792142422) (lf 103916265447589) (lf 103916265447589)) (node (lf 1549291054346977304) (lf 1153012773601722382) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 1153060609606910140) (lf 8560145035292481929272) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12617777292) (lf 11677859886) (lf 12617777292) (lf 12617777292)) (node (lf 9224218816401005428890) (lf 17181925396) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 827491) (lf 972891874627551252) (lf 827491) (lf 827491)) (lf 3178785)) (node (node (lf 126456052375714) (lf 981901279213862966) (lf 126456052375714) (lf 126456052375714)) (node (lf 125908377247941) (lf 140752723509296) (lf 125908377247941) (lf 125908377247941)) (node (lf 1958091) (lf 1153018271965249562) (lf 1958091) (lf 1958091)) (lf 3457357))) (node (node (node (lf 1812045835) (lf 3506559) (lf 1812045835) (lf 1812045835)) (node (lf 7010555477762724118670) (lf 15436021862) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107586627) (lf 6494001588452941152268) (lf 6107586627) (lf 6107586627)) (node (lf 16443547861) (lf 1153035864956862502) (lf 16443547861) (lf 16443547861))) (node (node (lf 118209782145171) (lf 125354929750116) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307581975) (lf 9298194964217533874272) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 8560226076996030562318) (lf 50033349713947) (lf 50033349713947)) (node (lf 1148555360443678910) (lf 1153029269363392572) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1318945) (lf 112162266251316) (lf 1318945) (lf 1318945)) (node (lf 16980091067) (lf 846761398985261082) (lf 16980091067) (lf 16980091067)) (node (lf 128108474179749) (lf 6493974572352735019030) (lf 128108474179749) (lf 128108474179749)) (lf 3359023)) (node (node (lf 3020251147) (lf 123157785346106) (lf 3020251147) (lf 3020251147)) (node (lf 1777863) (lf 891816086956720188) (lf 1777863) (lf 1777863)) (node (lf 8389500973) (lf 7674638256163890004000) (lf 8389500973) (lf 8389500973)) (lf 3440987))) (node (node (node (lf 9887797105876965343236) (lf 14362001413) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1450158) (lf 8265123241897275113548) (lf 1450158) (lf 1450158)) (node (lf 134154915848402) (lf 1153029266142167052) (lf 134154915848402) (lf 134154915848402)) (node (lf 17114783959) (lf 1153022671488221232) (lf 17114783959) (lf 17114783959))) (node (node (lf 5973155865) (lf 112161729380396) (lf 5973155865) (lf 5973155865)) (node (lf 9076653869361651925158) (lf 792710506875322380) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034775) (lf 936836688792256532) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178761) (lf 936856480941473860) (lf 3178761) (lf 3178761))) (node (node (lf 12013887651) (lf 918833288083767348) (lf 12013887651) (lf 12013887651)) (node (lf 140200551866543) (lf 124805307924512) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870067985174806694) (lf 8560117995003019984918) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424567)) (node (node (lf 26941055082509) (lf 8486529196882861523002) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663171) (lf 124807723860036) (lf 1663171) (lf 1663171)) (node (lf 17114718439) (lf 7674728328156437577760) (lf 17114718439) (lf 17114718439)) (lf 3391845)))) (node (node (node (node (lf 155659) (lf 3441009) (lf 155659) (lf 155659)) (node (lf 130304812884109) (lf 17047388286) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062962225558880396) (lf 140754334580840) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974899) (lf 6936768495413189017636) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 13691502668) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286643) (lf 1035953272848695396) (lf 33538930286643) (lf 33538930286643)) (node (lf 118211661586583) (lf 6493929531958414721038) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366109) (lf 972874282844225584) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 120407194820747) (lf 100067235512366) (lf 120407194820747) (lf 120407194820747)) (node (lf 34638710399003) (lf 124806381305876) (lf 34638710399003) (lf 34638710399003)) (node (lf 12986944728738600452128) (lf 972878680487821332) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3277077) (lf 1153049061915164752) (lf 3277077) (lf 3277077))) (node (node (lf 56628540203047) (lf 112162400469046) (lf 56628540203047) (lf 56628540203047)) (node (lf 8338874188302428700867) (lf 1022435873809694758) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909387) (lf 7674566195271317061658) (lf 909387) (lf 909387)) (lf 3195205))) (node (node (node (lf 319495) (lf 3375485) (lf 319495) (lf 319495)) (node (lf 91277957943850287122169870) (lf 125359358771296) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843418129) (lf 6493947545257412608012) (lf 62127843418129) (lf 62127843418129)) (node (lf 1728691) (lf 8560081975002093977638) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 981902377114878038) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 8486511200076538052698) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384981) (lf 7969786151448175050766) (lf 14564384981) (lf 14564384981)) (node (lf 69826438225983) (lf 936849883737489464) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88521357582479) (lf 963886880167477294) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860085) (lf 1022413882503069718) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876195) (lf 140751447654420) (lf 1876195) (lf 1876195)) (lf 3195173)) (node (node (lf 3288670247) (lf 8265123229802647207990) (lf 3288670247) (lf 3288670247)) (node (lf 1468220762288046086) (lf 1022424879901212728) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 2056395) (lf 8560145018799807512602) (lf 2056395) (lf 2056395)) (lf 3260753))) (node (node (node (lf 9597722763) (lf 11543085061) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715618958) (lf 16912449648) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916739) (lf 7674638245168773726220) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 140748629180454) (lf 2023543) (lf 2023543))) (node (node (lf 117659959222418) (lf 783720901215895596) (lf 117659959222418) (lf 117659959222418)) (node (lf 93696104730988573316399126) (lf 1135032458745413732) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584816600607743361050) (lf 1153049057485979662) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141304291885280) (lf 1153035866433257532) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 158336117121040) (lf 123157382692916) (lf 158336117121040) (lf 158336117121040)) (node (lf 16980091053) (lf 84669039869978) (lf 16980091053) (lf 16980091053)) (node (lf 8707908163813707907236) (lf 8560009908611962896406) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3522863)) (node (node (lf 12550774955) (lf 12483231802) (lf 12550774955) (lf 12550774955)) (node (lf 1908933) (lf 972880880249536572) (lf 1908933) (lf 1908933)) (node (lf 15906676909) (lf 8560081971703559094304) (lf 15906676909) (lf 15906676909)) (lf 3342685))) (node (node (node (lf 13758734477) (lf 15033171973) (lf 13758734477) (lf 13758734477)) (node (lf 3959857203) (lf 8486529206778466173004) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 8560226075896518934540) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 855780692398161968) (lf 16577650871) (lf 16577650871))) (node (node (lf 1270046982567772170) (lf 123156845821996) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9076653868811560468630) (lf 846753702403866636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1576312652513886294) (lf 140748226035732) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3293449) (lf 140750642446404) (lf 3293449) (lf 3293449))) (node (node (lf 55528894341157) (lf 1144030865665278004) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200551833759) (lf 140748226584608) (lf 140200551833759) (lf 140200551833759)) (node (lf 66528037642343) (lf 1153024868766679062) (lf 66528037642343) (lf 66528037642343)) (lf 3227961)) (node (node (lf 90673421238059478307651596) (lf 119860458373196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698504331) (lf 124807858077766) (lf 14698504331) (lf 14698504331)) (node (lf 17114718383) (lf 8560181050895361425440) (lf 17114718383) (lf 17114718383)) (lf 3539301)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488486540) (lf 126458199326806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027382927) (lf 720652908340871180) (lf 14027382927) (lf 14027382927)) (node (lf 2023669) (lf 1153018272636338212) (lf 2023669) (lf 2023669))) (node (node (lf 5436219409) (lf 15033679968) (lf 5436219409) (lf 5436219409)) (node (lf 31339638464533) (lf 126458065191014) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 6493947546356924235790) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020088513050138345532) (lf 1044931877553274928) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12684894363) (lf 954865387261345838) (lf 12684894363) (lf 12684894363)) (node (lf 94905178124558541550600218) (lf 124807723646996) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 141302345375905) (lf 936852081955274772) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211543) (lf 140751984640088) (lf 3211543) (lf 3211543))) (node (node (lf 88859811120685952419553286) (lf 123157516910646) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1459221259950268420) (lf 846773493613166640) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 614443) (lf 8560027925209495666714) (lf 614443) (lf 614443)) (lf 3342661))) (node (node (node (lf 335879) (lf 3473789) (lf 335879) (lf 335879)) (node (lf 105015240155303) (lf 138553498501216) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712333) (lf 7674566187574735667212) (lf 1712333) (lf 1712333)) (node (lf 8121131109) (lf 1153024869840420902) (lf 8121131109) (lf 8121131109))) (node (node (lf 1243022085866012676) (lf 1008926173902405722) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1098981675520925860) (lf 9298185953719744233562) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1794139) (lf 1153018271159943182) (lf 1794139) (lf 1794139)) (node (lf 14093884496544365527102) (lf 1153040264211398712) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 105014032031895) (lf 963865985822670894) (lf 105014032031895) (lf 105014032031895)) (node (lf 1423205656064114740) (lf 124804636835862) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1876069) (lf 17180622868) (lf 1876069) (lf 1876069)) (lf 3211559)) (node (node (lf 3825541157) (lf 1026920778115612726) (lf 3825541157) (lf 3825541157)) (node (lf 1761479) (lf 101161714303032) (lf 1761479) (lf 1761479)) (node (lf 7584194661) (lf 1153049058291286042) (lf 7584194661) (lf 7584194661)) (lf 3178841))) (node (node (node (lf 10403045515) (lf 12080021509) (lf 10403045515) (lf 10403045515)) (node (lf 62125695688745) (lf 139654889193596) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134419) (lf 8560081960708442816524) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 6936804530807277813808) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214797335) (lf 6863008545114027376684) (lf 2214797335) (lf 2214797335)) (node (lf 135802505339063) (lf 138001326563388) (lf 135802505339063) (lf 135802505339063)) (node (lf 137453651968154) (lf 936831191234035732) (lf 137453651968154) (lf 137453651968154)) (node (lf 3162371) (lf 140750105591868) (lf 3162371) (lf 3162371))) (node (node (lf 1335331) (lf 12080578612) (lf 1335331) (lf 1335331)) (node (lf 69823216705591) (lf 1022413883174158368) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273252903) (lf 7305658333195195957270) (lf 57731273252903) (lf 57731273252903)) (lf 3260721)) (node (node (lf 11745452171) (lf 963886880972783674) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 1044959920737026108) (lf 1663051) (lf 1663051)) (node (lf 1135037413527748780) (lf 828750298540867616) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3318163))) (node (node (node (lf 9961448974183116652550) (lf 983047) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3959840787) (lf 981902380738756694) (lf 3959840787) (lf 3959840787)) (node (lf 52232775720983) (lf 1153040261258608652) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496543863466164280) (lf 7674728336952530599984) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10671579283) (lf 11543707692) (lf 10671579283) (lf 10671579283)) (node (lf 66524279136281) (lf 1022431474018287628) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332690051161) (lf 1044925280483049492) (lf 53332690051161) (lf 53332690051161)) (node (lf 3244301) (lf 936857580453101638) (lf 3244301) (lf 3244301))) (node (node (lf 88255274414894044227608580) (lf 981883682330198068) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1144019321196298398) (lf 1022420480512458788) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 66527500738601) (lf 7674737329858134196246) (lf 66527500738601) (lf 66527500738601)) (lf 3359035)) (node (node (lf 103915460059301) (lf 13691125836) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132727140365) (lf 1130531063778312272) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129454063665) (lf 8560226086891635212320) (lf 62129454063665) (lf 62129454063665)) (lf 3457383)))) (node (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 26941189349415) (lf 139652339056726) (lf 26941189349415) (lf 26941189349415)) (node (lf 130855844004038) (lf 882782497342128140) (lf 130855844004038) (lf 130855844004038)) (node (lf 2023651) (lf 8560136017098110894116) (lf 2023651) (lf 2023651))) (node (node (lf 5570207763) (lf 1294456) (lf 5570207763) (lf 5570207763)) (node (lf 93091568007182266614972436) (lf 138552693194872) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526963769431) (lf 8560009904213916385294) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104664527037) (lf 7674692312553558081592) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10738679948) (lf 119858445107246) (lf 10738679948) (lf 10738679948)) (node (lf 105016045559963) (lf 124809065988116) (lf 105016045559963) (lf 105016045559963)) (node (lf 140752589553824) (lf 1044939574134423572) (lf 140752589553824) (lf 140752589553824)) (node (lf 3326231) (lf 140753058463836) (lf 3326231) (lf 3326231))) (node (node (lf 127005875298467) (lf 12214796342) (lf 127005875298467) (lf 127005875298467)) (node (lf 125908377182403) (lf 96763667775536) (lf 125908377182403) (lf 125908377182403)) (node (lf 2056429) (lf 7674638252865355120666) (lf 2056429) (lf 2056429)) (lf 3260743))) (node (node (node (lf 335897) (lf 3383707) (lf 335897) (lf 335897)) (node (lf 131404458762415) (lf 15301804132) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728595) (lf 1153009474932572172) (lf 1728595) (lf 1728595)) (node (lf 7852564533) (lf 1153030367398641702) (lf 7852564533) (lf 7852564533))) (node (node (lf 10256777027746147745798) (lf 1144034162723766362) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638441930791) (lf 8486529217773582450784) (lf 34638441930791) (lf 34638441930791)) (node (lf 51133398278171) (lf 8560145012202737745934) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153061709118619886) (lf 1044936275599802424) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 855771900802187414) (lf 1008901981559586862) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12685107381) (lf 140754333909014) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076773038304280612) (lf 6493947550754970746902) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375405)) (node (node (lf 7046897705) (lf 112162668904506) (lf 7046897705) (lf 7046897705)) (node (lf 127008023044291) (lf 140754334187576) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389501029) (lf 7674593220167616217120) (lf 8389501029) (lf 8389501029)) (lf 3293529))) (node (node (node (lf 13624369291) (lf 12482723847) (lf 13624369291) (lf 13624369291)) (node (lf 11215841098488869093392) (lf 1026937276964044876) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307530437) (lf 7674692288364302270476) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798679) (lf 7969822198936891752496) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825410069) (lf 8043600165833586163756) (lf 3825410069) (lf 3825410069)) (node (lf 105015642742935) (lf 1022399588180606988) (lf 105015642742935) (lf 105015642742935)) (node (lf 68725987057755) (lf 936833390257324052) (lf 68725987057755) (lf 68725987057755)) (node (lf 3416479) (lf 1153035866567475262) (lf 3416479) (lf 3416479))) (node (node (lf 11476967587) (lf 8265060178308352278580) (lf 11476967587) (lf 11476967587)) (node (lf 105015911309487) (lf 1022431475360464928) (lf 105015911309487) (lf 105015911309487)) (node (lf 131407277777063) (lf 7969786155846221561878) (lf 131407277777063) (lf 131407277777063)) (lf 3424565)) (node (node (lf 1417261) (lf 1144030866067931194) (lf 1417261) (lf 1417261)) (node (lf 1679563) (lf 1022425980218163268) (lf 1679563) (lf 1679563)) (node (lf 7584210991) (lf 8560136014899087638560) (lf 7584210991) (lf 7584210991)) (lf 3473761))) (node (node (node (lf 11745222795) (lf 17046683655) (lf 11745222795) (lf 11745222795)) (node (lf 12148170899) (lf 1026940576035799130) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 1044912086343991308) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1040507) (lf 7674737344151785357360) (lf 1040507) (lf 1040507))) (node (node (lf 12550627475) (lf 8265060173910305767468) (lf 12550627475) (lf 12550627475)) (node (lf 11511308765289750364184) (lf 1022413881966198798) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 53332690018337) (lf 846773490995822612) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162383) (lf 972891875030270032) (lf 3162383) (lf 3162383))) (node (node (lf 125906229502117) (lf 9371972909123995729972) (lf 125906229502117) (lf 125906229502117)) (node (lf 4765294659) (lf 1022431475628900388) (lf 4765294659) (lf 4765294659)) (node (lf 15638249700) (lf 936831192174034966) (lf 15638249700) (lf 15638249700)) (lf 3506491)) (node (node (lf 97318390243469) (lf 14363033686) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 140754334449752) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577312605488242360368) (lf 1153040262600785952) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3342697))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (node (lf 103915460010125) (lf 1736816) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062963875027697860) (lf 127558583386206) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 958515) (lf 140748226543648) (lf 958515) (lf 958515))) (node (node (lf 3288473615) (lf 12080889908) (lf 3288473615) (lf 3288473615)) (node (lf 12550824083) (lf 1026943874570682464) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 936826793187508238) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056411) (lf 8560226095687728234544) (lf 2056411) (lf 2056411))) (node (node (lf 102815008776339) (lf 1026915280557473836) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515702) (lf 124805307432980) (lf 1515702) (lf 1515702)) (node (lf 53332287299617) (lf 96763331870740) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178773) (lf 140751447752784) (lf 3178773) (lf 3178773))) (node (node (lf 125356406571173) (lf 8264979114614571089974) (lf 125356406571173) (lf 125356406571173)) (node (lf 13624729795) (lf 1022424878693253158) (lf 13624729795) (lf 13624729795)) (node (lf 892971) (lf 1044917583902113814) (lf 892971) (lf 892971)) (lf 3309887))) (node (node (node (lf 565253) (lf 3473785) (lf 565253) (lf 565253)) (node (lf 34637770711055) (lf 14630715482) (lf 34637770711055) (lf 34637770711055)) (node (lf 130855441318030) (lf 6493929530858903093260) (lf 130855441318030) (lf 130855441318030)) (node (lf 2056371) (lf 1153049058962374692) (lf 2056371) (lf 2056371))) (node (node (lf 12013723795) (lf 1135019266887614540) (lf 12013723795) (lf 12013723795)) (node (lf 134702859493557) (lf 8486529212276024311894) (lf 134702859493557) (lf 134702859493557)) (node (lf 1549304248486510616) (lf 6789194530728616263694) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1139548161054703804) (lf 8560172056890246201400) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88521357615255) (lf 11677925422) (lf 88521357615255) (lf 88521357615255)) (node (lf 9224227823600260169882) (lf 1022401787874983958) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843875) (lf 114355383959572) (lf 843875) (lf 843875)) (lf 3211553)) (node (node (lf 126456052433063) (lf 1035944474742407222) (lf 126456052433063) (lf 126456052433063)) (node (lf 1026937276964839618) (lf 140754334122032) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1958059) (lf 8560117997202043240474) (lf 1958059) (lf 1958059)) (lf 3490125))) (node (node (node (lf 1812062219) (lf 3539327) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715651750) (lf 138553901154406) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586579) (lf 8560036924712169029644) (lf 6107586579) (lf 6107586579)) (node (lf 16443547829) (lf 8560262118987189125158) (lf 16443547829) (lf 16443547829))) (node (node (lf 118209782210711) (lf 126454441377894) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730989123407855654) (lf 1144037459111051360) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961290) (lf 1153035863346249742) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304359002337) (lf 1153030368875036732) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 158331889188880) (lf 14228553780) (lf 158331889188880) (lf 158331889188880)) (node (lf 12685058221) (lf 1022421579353014298) (lf 12685058221) (lf 12685058221)) (node (lf 134705543946405) (lf 6789122477532624715798) (lf 134705543946405) (lf 134705543946405)) (lf 3408175)) (node (node (lf 3959808043) (lf 125356808634426) (lf 3959808043) (lf 3959808043)) (node (lf 1908935) (lf 1022425979681292348) (lf 1908935) (lf 1908935)) (node (lf 7315497005) (lf 7969786161343779700768) (lf 7315497005) (lf 7315497005)) (lf 3473755))) (node (node (node (lf 9887797121270329483268) (lf 14362001415) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1450156) (lf 8412724216084984234060) (lf 1450156) (lf 1450156)) (node (lf 1098997070630109380) (lf 7969930265536739541004) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17114783927) (lf 7010609521500759752752) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269787) (lf 14228488236) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925142) (lf 1022413881831981068) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701915) (lf 972865486348091412) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211529) (lf 8560226106682844512324) (lf 3211529) (lf 3211529))) (node (node (lf 8338730055520019054755) (lf 9298077846437966217268) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200551866527) (lf 87967574769696) (lf 140200551866527) (lf 140200551866527)) (node (lf 1908841) (lf 1153022669743390742) (lf 1908841) (lf 1908841)) (lf 3522871)) (node (node (lf 33538393350157) (lf 1144016568390189114) (lf 33538393350157) (lf 33538393350157)) (node (lf 1794251) (lf 1044959921273897028) (lf 1794251) (lf 1794251)) (node (lf 1958119) (lf 8560172043696106668064) (lf 1958119) (lf 1958119)) (lf 3424613)))) (node (node (node (node (lf 286731) (lf 3457393) (lf 286731) (lf 286731)) (node (lf 6936768500368374268044) (lf 119861129461846) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062963875027648652) (lf 639588114242846732) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 811091) (lf 7674638258362913259556) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 1736862) (lf 5435957261) (lf 5435957261)) (node (lf 31339638579237) (lf 125358553563236) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108004270019068102) (lf 7674521152677973508110) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 14020088513050675347548) (lf 8560262124484747264048) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 120409073901723) (lf 8486322024702932336686) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576115739) (lf 124806918242324) (lf 34638576115739) (lf 34638576115739)) (node (lf 141302345441489) (lf 101161244229652) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293461) (lf 118753564786776) (lf 3293461) (lf 3293461))) (node (node (lf 88858040197222780681601030) (lf 14228570166) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1613893) (lf 124805710594086) (lf 1613893) (lf 1613893)) (node (lf 909355) (lf 8560009910810986151962) (lf 909355) (lf 909355)) (lf 3227973))) (node (node (node (lf 581639) (lf 3391869) (lf 581639) (lf 581639)) (node (lf 91277957943850287122137102) (lf 126458870415456) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62128917192721) (lf 7674539165976971395084) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224480056518695862450) (lf 1153018272770555942) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 945853788618670227) (lf 1008923974879150166) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1098981675520925874) (lf 1008926170815397978) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 15101272279) (lf 792711605917188110) (lf 15101272279) (lf 15101272279)) (node (lf 14093884496544902529118) (lf 936849883871707192) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 105014166282391) (lf 116559910404142) (lf 105014166282391) (lf 105014166282391)) (node (lf 68723570860077) (lf 846759199962005526) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892579) (lf 1044953867785797652) (lf 1892579) (lf 1892579)) (lf 3260709)) (node (node (lf 3825541159) (lf 8486511180285328752694) (lf 3825541159) (lf 3825541159)) (node (lf 1468229558381068294) (lf 1130517868027969592) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 1663147) (lf 7969930273233320935450) (lf 1663147) (lf 1663147)) (lf 3342673))) (node (node (node (lf 10403029131) (lf 11543085063) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 17046683760) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 7969786150348663422988) (lf 14295916691) (lf 14295916691)) (node (lf 8523817079) (lf 1044926379995152422) (lf 8523817079) (lf 8523817079))) (node (node (lf 117659959279767) (lf 6715425585324827770924) (lf 117659959279767) (lf 117659959279767)) (node (lf 105015777091763) (lf 1135033558257041510) (lf 105015777091763) (lf 105015777091763)) (node (lf 104576584825607806998102042) (lf 720658405899026452) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304291885280) (lf 8560262131081817030716) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1297089471455625232) (lf 125356405981236) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1135011022429913260) (lf 124804905287706) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9003056068993060733092) (lf 1153009475603660822) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3178801)) (node (node (lf 11611234443) (lf 138550948364346) (lf 11611234443) (lf 11611234443)) (node (lf 1777873) (lf 103360737542204) (lf 1777873) (lf 1777873)) (node (lf 16980484301) (lf 1153018272367902752) (lf 16980484301) (lf 16980484301)) (lf 3162463))) (node (node (node (lf 112161729912970) (lf 15033171975) (lf 112161729912970) (lf 112161729912970)) (node (lf 3557187619) (lf 1035940071998275660) (lf 3557187619) (lf 3557187619)) (node (lf 48934106587207) (lf 1153035863212032012) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077753) (lf 855780692532379696) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1270064574753816586) (lf 125355869110316) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1515577) (lf 1022421578413490188) (lf 1515577) (lf 1515577)) (node (lf 1576329145255452762) (lf 828752495148040212) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3326217) (lf 1153049061109858372) (lf 3326217) (lf 3326217))) (node (node (lf 88253503491431971867082756) (lf 8412679166894570913844) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200551768223) (lf 1022408385884373028) (lf 140200551768223) (lf 140200551768223)) (node (lf 62129454243881) (lf 7674701301061115166742) (lf 62129454243881) (lf 62129454243881)) (lf 3277113)) (node (node (lf 90673421238057828838834188) (lf 123158993305676) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679437) (lf 1044959921408114758) (lf 1679437) (lf 1679437)) (node (lf 1958063) (lf 7969930276531855818784) (lf 1958063) (lf 1958063)) (lf 3359079)))) (node (node (node (node (lf 1204363) (lf 3424627) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 14362214486) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730767) (lf 738667307118788620) (lf 16040730767) (lf 16040730767)) (node (lf 2007267) (lf 7674674287159932289060) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 15302115428) (lf 1204243) (lf 1204243)) (node (lf 33538661720085) (lf 126458065256550) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108004270018969750) (lf 6493974567954688507918) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 114852565098911132447113276) (lf 140749300269104) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12684845197) (lf 112161863598126) (lf 12684845197) (lf 12684845197)) (node (lf 94905178115550791936065562) (lf 124807857881108) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 140752589619408) (lf 1044938474622779412) (lf 140752589619408) (lf 140752589619408)) (node (lf 3227927) (lf 1153049062452035672) (lf 3227927) (lf 3227927))) (node (node (lf 88859811120685952352403462) (lf 125356540198966) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295802051) (lf 1022424879364341808) (lf 14295802051) (lf 14295802051)) (node (lf 109412288176133264657432618) (lf 6494001596149522546714) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3162439))) (node (node (node (lf 204805) (lf 3506557) (lf 204805) (lf 204805)) (node (lf 97318524477583) (lf 139653010145376) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101206733) (lf 7969714092754625363980) (lf 15101206733) (lf 15101206733)) (node (lf 8121131061) (lf 7969849215037097885734) (lf 8121131061) (lf 8121131061))) (node (node (lf 1243022086067363844) (lf 1026940572411920474) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1499191) (lf 1144034160576168026) (lf 1499191) (lf 1499191)) (node (lf 52233044189259) (lf 8560117990604973473806) (lf 52233044189259) (lf 52233044189259)) (node (lf 115457101795695841518534718) (lf 101161378742328) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 105014032031887) (lf 8265123225404600696878) (lf 105014032031887) (lf 105014032031887)) (node (lf 1423205656064114732) (lf 124804636852246) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 57731139018789) (lf 127550328913940) (lf 57731139018789) (lf 57731139018789)) (lf 3227943)) (node (node (lf 7046766629) (lf 1035927977370370102) (lf 7046766629) (lf 7046766629)) (node (lf 15503909063) (lf 1044959920468590648) (lf 15503909063) (lf 15503909063)) (node (lf 8389533805) (lf 7674584212968361459744) (lf 8389533805) (lf 8389533805)) (lf 3211609))) (node (node (node (lf 11476787339) (lf 12080021511) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688721) (lf 963886882180743244) (lf 62125695688721) (lf 62125695688721)) (node (lf 14698569923) (lf 1153018271025725452) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 7010591507102250238000) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825410071) (lf 100067101294636) (lf 3825410071) (lf 3825410071)) (node (lf 101717107859607) (lf 127558583541864) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126020317460381850) (lf 1044917583901540372) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195139) (lf 1153049060572987452) (lf 3195139) (lf 3195139))) (node (node (lf 2617548835) (lf 138550545711156) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705583) (lf 828750299010629664) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798918) (lf 8560036930209727168534) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309873)) (node (node (lf 12550758563) (lf 981901279482298426) (lf 12550758563) (lf 12550758563)) (node (lf 6107537483) (lf 140754334220348) (lf 6107537483) (lf 6107537483)) (node (lf 1957999) (lf 8560118000500578123808) (lf 1957999) (lf 1957999)) (lf 3375457))) (node (node (node (lf 1215997189231337478) (lf 16912449541) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 12282405043) (lf 117661972168790) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 76972122931212) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466033208) (lf 882802290162434096) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10671579275) (lf 138550008840236) (lf 10671579275) (lf 10671579275)) (node (lf 66524279119913) (lf 124803965763596) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332690051153) (lf 936839987327189012) (lf 53332690051153) (lf 53332690051153)) (node (lf 3260685) (lf 1153035867104346182) (lf 3260685) (lf 3260685))) (node (node (lf 99517413499043) (lf 1008905280094470196) (lf 99517413499043) (lf 99517413499043)) (node (lf 1144019321196232862) (lf 1022421580024102948) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66528037642281) (lf 8560181045397803286550) (lf 66528037642281) (lf 66528037642281)) (lf 3391803)) (node (node (lf 95119232770189) (lf 13691191372) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132458639373) (lf 140752723771472) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577312605488510992464) (lf 1153035864554209312) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3539303)))) (node (node (node (node (lf 106663500726410) (lf 3375481) (lf 106663500726410) (lf 106663500726410)) (node (lf 26941189349391) (lf 123159932829786) (lf 26941189349391) (lf 26941189349391)) (node (lf 114362766901390) (lf 936825693675880460) (lf 114362766901390) (lf 114362766901390)) (node (lf 2023635) (lf 1153024869706203172) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 16912728188) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025196665124454420) (lf 139652204839032) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287348761) (lf 1153009475066789902) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153060609606975724) (lf 846777891189915704) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12617777306) (lf 123156980039726) (lf 12617777306) (lf 12617777306)) (node (lf 9224227824150620029098) (lf 15234482196) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214162190496) (lf 936856480001851412) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3162395) (lf 140753058463838) (lf 3162395) (lf 3162395))) (node (node (lf 127005875364007) (lf 138550679928886) (lf 127005875364007) (lf 127005875364007)) (node (lf 14295867589) (lf 124806381666352) (lf 14295867589) (lf 14295867589)) (node (lf 1941707) (lf 7969786158045244817434) (lf 1941707) (lf 1941707)) (lf 3293511))) (node (node (node (lf 9740061028098951397380) (lf 3408255) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 105015105904783) (lf 138553766936676) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107619411) (lf 6493992581253686394892) (lf 6107619411) (lf 6107619411)) (node (lf 16980549861) (lf 936839988132839462) (lf 16980549861) (lf 16980549861))) (node (node (lf 84023517546404981246148614) (lf 1135030262003892320) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930775) (lf 1026943867859796064) (lf 34638441930775) (lf 34638441930775)) (node (lf 51133398212635) (lf 1153030365788028942) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445881521099734106302) (lf 140749837156408) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 855771900802187406) (lf 1035923579323858990) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 139100906021045) (lf 1022407285701640218) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678058756990325784612) (lf 7674539171474529533974) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3440941)) (node (node (lf 1400875) (lf 14228602938) (lf 1400875) (lf 1400875)) (node (lf 15503909063) (lf 855787289937690684) (lf 15503909063) (lf 15503909063)) (node (lf 7315693645) (lf 8560036935707285307424) (lf 7315693645) (lf 7315693645)) (lf 3342681))) (node (node (node (lf 7453250302387237781643) (lf 13690830855) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124826914795094032) (lf 1035944476218802252) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134704738771141) (lf 1153024868095590412) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986798647) (lf 828759094633889840) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972893717) (lf 8264961094718503436332) (lf 5972893717) (lf 5972893717)) (node (lf 135802505322647) (lf 1022401787203895308) (lf 135802505322647) (lf 135802505322647)) (node (lf 68725718605901) (lf 1044919782924828692) (lf 68725718605901) (lf 68725718605901)) (node (lf 3514795) (lf 1044939574134669374) (lf 3514795) (lf 3514795))) (node (node (lf 12013838499) (lf 8412634130898297126964) (lf 12013838499) (lf 12013838499)) (node (lf 105015911309471) (lf 1130517866417356832) (lf 105015911309471) (lf 105015911309471)) (node (lf 9076870068535266394310) (lf 792716003963699222) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473717)) (node (node (lf 26941055131685) (lf 8265105217603160948794) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980291) (lf 1022431477776384068) (lf 13758980291) (lf 13758980291)) (node (lf 8523735143) (lf 1153024869437767712) (lf 8523735143) (lf 8523735143)) (lf 3490145))) (node (node (node (lf 11745353871) (lf 123159530176517) (lf 11745353871) (lf 11745353871)) (node (lf 12550856883) (lf 1035947775290556506) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151126) (lf 1153049057351761932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007707) (lf 1153030368069730352) (lf 1007707) (lf 1007707))) (node (node (lf 14698111123) (lf 918828889500385324) (lf 14698111123) (lf 14698111123)) (node (lf 11511308765289750265880) (lf 846754801915494414) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332689952801) (lf 891809487940616212) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211535) (lf 8560262142076933308496) (lf 3211535) (lf 3211535))) (node (node (lf 98967590576290) (lf 1035926877858742324) (lf 98967590576290) (lf 98967590576290)) (node (lf 5033730115) (lf 124805576376356) (lf 5033730115) (lf 5033730115)) (node (lf 909421) (lf 8560226081394077073430) (lf 909421) (lf 909421)) (lf 3522875)) (node (node (lf 130304007577765) (lf 14631469146) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114897932) (lf 15234482268) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13577312604388730732592) (lf 87967239208992) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3359083))))))
set_option maxRecDepth 524288 in
private def p29591 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7aa24bc27f06be125a55dc67f0cfa2aea830c5330b56060c109505f87d201ec02f4ff18cf63fc282ecf2b0fc5416e29385e10cbe416a41dc1c706ae20ea82dc18d0ab120ee2f187758cf620ea3b7c0dd0edd1b8e3718774a0b318e42de86918cf61a423a0c8110e813e2e17782aa8d2719ec3494f41838e3d0241dc6911f1620ea82bc4eb0d5d3fc67f88774a0ab120c31750538d02071c1a983108fd30a643afc7e910221d7a828c7e7104a1cfa827c74b0ef5205e412843d102d1d1641e8744a06f40dc01f504d807e40dc033504b90221fa237ec02910521bf403950498d0a1a2411d8376a08f177c2ab46e9903a1ba401f504591060d5c4455023807e408c0b750438c7216f429282b1055e05a4194853d0d2241063f38825106540fe11a81a2a07b1ed4389c8290e25205641888150c2540ee81d88e3065a234281dc32f0662250a375c6eb007d40ae8158716a0731edc384c82b0e1140de81286e695171ca40a74a8589ba137c52d4a63813202f2379ca851516136c53140f381e61bca3b2c8250ec940d631e9033904a205e40b86128eb720c43ad47b9903a1ee2818c725205f20a437e502d8f7240ae40e8728a0531fd43bd50278f52409641586f2a0471cb437346eb8dd602c4403870c8abb00fc2ae87ba9e531ee440e87aa88d71a0c794446388c6186423550138d0e135426985a520250e261c4838308c1408607c8f3b86823cea80fc287050a0f7a80ec6850cc6179435f501b8d020d543ef4f8f8d063e3a3d8c8250f613eae22584d08fff165c2fb8fab0ffd40662ed84eb0cb23f0a3bfc78b0efd1fd640887f49f2b1a041aa8f94907720ec3ba86b18cfa1ac43068310a02f3d7441650158bf2094412350138c3e1b12808c59d0b320db4790500f887e1394263500d8c5616c2805c6570bbe1aba804c5a90c52135a803c399003d40161ee84069ffb0f8422584d69e4f1a247fe83251e4e0a141438fbca0070d1434486410da21a8a38fc8290e3d40063958fff8aba00fa7fec6890b5e075c0ec8f249ff71ca43b6c81d0ed93fe63de87718faa1dc223fc43f08fd3fa62558fe89fef1a241b286c28dc71b8c39e4ff58bb61aba402c8050b2d3fce33286bc905f1a24269862d064d1b7636e882e9f4f19fc1eb85c31f4d3fc6371882d0d213fbe03f84229fdb0e942034feb81f23f627f4c44909253f9e30d862d08c93f9624d84649fc707341a0806d04291f0641e87c08d6b19f435a4fe1877e3c8a7efc6410d453d4e3448f528fbf196c35947c38cf620ec41f86e30dba20b43e18fde8dbf1b7c3ef4fdf899613242c286050d1d3f7605280d09fb719042324f998d1209fc7cc4fd98d1209fc1af83209faf1b3478d4fd5889a113c00f4fd38d120d9c3624fd18d12043c7924fcf9f161d1224bc66d018e0bb2248c4970c3e12427e6c5e30cfa196c1ac86b087cb0fa41f2801e9f9719f4347874d1f9319f432b85df0d61156e293855a9f8f14bc2f383bf0cd215927e2c52f0a66068a7e1cf330d5d200637187ff0b2d1d1e2cb822b100220c43a34fc18b2e20b441e87fe8f931b7c3e44fbf90621f0a7dec3ed07d6007a1efc3e307be007a7accf590f853eee1a185d104213ee63f988409f6f14c4299801e8f4b20443d24fb590861aba7d9c5f91f6320bc418880a9f5f3cac4044fad8b763e6c2fc87451f5720f44044fa987ae19f47d3c83f0dba1f0c41d86e3105a137c3478605098d3e962ed8fa38cfa1ac27d0c52d0c7e17242a54f9f80fe074c1b1824a8e9b3e2c41d46e18dc21d323f9c8250fe53e760e3822a9f370704129822a9e633cc42cb4f9986be0c7a7cbc06d042d3e5613883109f27071c13883188d5f19f43574f91885217da7c7c6410d3d1e8e26383fd0f8220f43d14f8d8f823e2e41e882c8e9720443a54f89834217a47b2476f85fe00fc3b7855d900e1baa11cc55d0472068a7c3c15b03050ad6169830285570aac30d82b49f0b1c24079c82b0e4d03c6079800d01e13e0e04581469f0309e418f4f238cd63c8a7bfc6210c5a123a7becf7d1b8206f46e64f7d837206ec6eb4f7b82b606040bf8647055d3de60ad81809eef1a240e685b09eeb179c1ee85b09ee706b40dd8dbe9ee3082c202806e8ea306e417d400f8366003c00081e302de1d4412e4f6f9c123db62fa8df69ed708041334f69822a0aca3a8c7510e5b20ac3964f67801e00040b785c102e53d960ad81a48f2f20a43cb4f6382a2146a7b0c5810b0e184c1888817104a1de27afc44b1e971a1c7a5410d8bde109a084c109021a007a7aec83d0ee93d6e33e82710cb60c647a186b09e9f3d3c2844f598dba20fa79fc5250c7a170479f4f57818e124a7aac2790565152629685489ea70c84191861b0b421a9a7a8c66d0c5d3d3e79587d69e9b1a1c2288f4b87ce134226cc68709b13d2629683a50aa13d1e31d85c506621a427a2c67d0d661ad4300857f0d213d0e41f877790621dda7a0c26d06213cfe0b685409e7b19f43e087c30dc61b74416883f0d1e15fc3574f3b839a0c8a79cc27f06f13cde33e86b3107e1b743e183d70b8e3cd430784c689b30f9c22884d89e6b19f42f181c10d623cce2cb883f1e6320c44004f2f8c66170c3484f2d84e20c5a795c83d10753ca632086a69e4f135c31683249e4b135c22b8459003d3c8e29785e9033e1592790c6670d89) (ReplayFast.packedGroup 6 0x1c2438a51498bce16c28a3c5e30d6d446e0e9911aa28b06dc7ff51438dee1c328a0c35d227f074c193513d8c9e1aca89dc19f05d944e605280caa26f09ac1645135839a0d0418f51338cce0d8435f513184fe18ba897c6490c5d44b62f38669077e157a895c16d0c7a14f22cac595063144a61968818a24f1944819512583920852891c1c90b6144860458066a23f05b414c510b8b86442a483c5bd0b8a241a88ec17d0565446e19e8f80a2070cf488144cb9eb2132a88cc68f0e9a1aca88bc6690c5d445621b83dd2187179c86151138b22131a883c63b0b8a441a888c5c314d524fe2f1893ea21f05f4155510d82fa152a885c5c511fd44263348560a20f0cc434b51058a4e197c819510384f20c823e1c7c30d6544063248466a1ff159c2b050fd8fce19da87dc6ed105940068008146a1f31ba438050f78c66418287ac5af042943ce2b3854aa1e3162435750ef8c921192876c44908c943ae7c684caa1d3192415750e784f20aba848c3412121439638486e4a1c705f42e68550a1c3041479350df87c242fa86ec5d121b70d3435350d98bde16c286bc3cb08d143562c38318a1a709e431750d18ba601b420750cf8c9e18cc79e50cd907e1b7434750cb8b7a18e43474f53868a3d4a864c1d7218f07647ea50c587c21342861c3bf0839430633185e50d7942fe2e9806d08153cf679e84c70b0a1634347874d0d5d42f6825853aa177159c85cc49b0ce542de3a68690a16b09ec803846886271a4480b8312a1670f14858c3d30abd42be1c790ad88921182855cfbf098d42a61c88795007d429e2e4863f0d3d429631a853aa14719cc850c7ad103d0e862e583a10a91427e40a883ea13b074c127509b85de0ab283ec5c920f9426602a8080a12f1b744105095814a0322849c6350ad619d2848c1cd0649423e3f387c4a11b0cf4192508b8dce1ce40c75089849609340e881a4a10f074c18f50438b96410a842c6e70eaf1d5c12f5083886e1472840c78d072141fe05f87130db541f631f85489fdb10dc1ee85cb1fd941ee2cf869ea0f310dc1ee841ca0ef136c1eb880ea0eb17b47f94f9389b63e4a839c5ed0d8541961368318a0c31384826c5c30d1d411e2e5864520870e942a450198b923e3a807c6331f5b170c26f8f971f1a1a3a7d4c5eb1fe53e6e2e7869e9f2f10fc26f8f9387ae131a7b0c5bd0d2d3d6e24e86729eaf17ac35e4f418f6211f220fc5a5083d3cb62b586729e4b00848264a638cf6410a41ec67d20311e8e33f87a2906314b4830482b84a63eb2414c6871e49160e2c18f60904b16dc7d4482386aa3d6a40ec52720c9206e3368f5690331a047a048138056298a408c527208d203e33f900e900f17747cd48058ba63e5a3f7c3531f251f7e33e87de862b1a0418a453b8a4a14ea2abc5270aad05c6012817082e700940b9416f804a05ba1c8c02707210e4e013839280c70084031406580420192033c02100cd02fe01580be817b00ac05e40bb805602ea059c023016501d6014807480e700a40394077805201da0c8c02d0321064e0168192831f00b40c74197805a065a05bc023016d0e56013839482eb00940ba4195805a065205ac023016902c601180b08fcb1a0479643af805e0eba1d6c02f07590ece01783b2876300bc1d846b38cfa1aca2acc5270ab11f8641887e48ddb20f437647ad907a1fba36cc8070db11e4640387908e5f201c39746f7900e1bda3aac8070ea91c0e40387028f3b201c3d6479b900e1e723c7c81d0f1d1cde40e87368e2f207438b470b903a1c2a3c5c81d0f351d9e3c587668ec31e2c3b047438f161d0a3d9c7e10f651e9e3f087a69007204440247fd9022203a3f3c82510451d76412875c8f9b20943f347898f121f323cac7890f291f563c487fc8f7f1e243df47af8f121eba3d0c7890f411e1e3ea87868f0b1f543c247578faa1d5a39cc7d50e711cc63ea87308daf20ac36b478d90561e323c0c82b0f011b5641486d48f9f20a43e7473390521cca309c81b0c251bbe40c86128ddb204c30945979006165a01fc6ef007d1b9e376803e8dcb1b9c01f46db8dca00fa00ac6db00291b6636c80148daf1b5c00a43118d020c4218cc68106310c4e3408312862f1a0418b468f8cf61a3a34bc67b0d2d1a5633d86949e5f19ec79746b78cfa1ada265c67f0995133e33f84ce898f19fc26344c98cfe1322266c67f099914f6292853c8a7f149429f45418a4a15027f1c5d31fc53cee3448f3aa0431a248104ff78bda3fda7f9c6851fe53f7e3418fde9f7707347dd4f9f8bde3e7a7c0c6891f011b0634286c08d7f1a1435f46c38d0a1b0a35ec6850d791b1634286c49e431a1479044d58d0e1352269c68709a50c9e344832689a31a1c26844d78d0e135a7d5c6871f551a8e34186a282cf14cc0b3438d8a620e322b2c52f0ac9152e296854a8a9f14b42a745638a5e158a2b0c52f0ac1157e297855e863f1a2418f43218d120c82191c68906450c9634483249e8f19ec7a3454d8a5a15322a8c52d0aa11a9e34186a68d4b1a0c35246a18d061a8234fc6830d3d2aee33d8aba9ffb1a1c7fe50098d0e402236ac6d5002941c604880951ba1015e040805700b301642d84e459ca617d4722506f9d363a443388e64a0db2934494825311ed41ae2298455003d41a6092811f20cf013c03750658bbe1562831c5c102da)) (q (ReplayFast.packedGroup 6 0x51a375c0230dd54abe01180df0dd54ab61be8555075d4aae09b90988407080c13144178826105c2d852a98f1a1e62542c5eb0d8929ee20f83dd083a29668d684058bde4a021a4c34908091bce54286f314f6138452c4a85950a1bca20dc419083616c28e7c09b239d4a9e23b80bca54b026c14a80b2a54700741dd81a2a50f06bc943502d829240b425245438a863e1a950c6e70ee20bea94fc02501b200ac8a2529d81364a6e06f80b12072129294cc1ab02ae05ca94bc0d3231f02648c740038f363ffc00183aca52b05247c280b0a527009c7ff5291808e01d2947ca2d0ad228ba5d5c0551f6d2d862d58b6096e32284445835511112c4e4e2835513292c3e5898b7117560a5c5874b03810a2c0a5b0d267042d2d762fa8b5c960f2c1c06f8b60a1b7174430b90da951b15b4546528d85260374059528b81a64a2604c80baa50f0af417d52858ada28e2941c29722ad2c7607180db16394a060268080a4ff022c5bac04500c52c4e5ba8b1305222c225bac293052a2dd293ec2b3060949ee013802516f1408e0ab902295eb022c0498af4a4f31ba437286f5232b1c248ca52778046009c58a5219a43217e293ac719017949ce401877b062d47f65f885f5173d2a5e2da91fc952312e459a4a5f952215a454b4a5d94c2297c2b58a5ca4e3036423a80bd207a1292937c569148949b62b5897ea4d7020c7ff51c5a05e01d2561d1c50e492af69358abd0ae62b0a935c56b0ada2afa934c0d50179499e296853303051326272843f0991499626b8a26a4c73e1c123526183460ba292fc34d24bb18fc353525b820603fc00f52598bd63c82886c5db0c9e3e8a652c647221902ae02e80ab0221324e0158ca5192515762ae84a4a4af16642d0824aa4ab058c14452539f0e493c664c5cd0a9132fe3c887ba994b00bc65f83c5199232e40168ca505ae0c1a928c3e708453326664802f197e0f1c666867110e92a2e3b68a8aa49f056c0bf524d8c823e6a23ec43f08f90c7e14281d7063d492e0d08564a3e718d48f9524987c21352923c3611e41491632d8fa2a48714bc334912ea4831c0c391512f889244ba91ec659087e48f291fd0b70d5d48f626e8f3c9f1b3e34266523b8bd63f4a91cc65309ba127484bc68f212e19ca91bc5570ce60ea424d848ea46b1eb44165233906a1ff42fb5231877e19a424750578cb2415a917c6e9151548b62e68214a45715cc3395229852214f27bac52f1ee944c63449130a30b21043f38672839f072c0e79184a44f1dfc4238fa29e9319147a45225a3e214f2911c0c7092148868f88672a43f09f4159521d9f46163c188521b8cea48663f3880ca42f19a42af521584fe0c7a909c16d0dde412c29e521190061bba907d1591f451fae41086748f4f14ec1fc87a70fd5483613586eca4171a14333920984ee18ba903c5db0b7210ac2fb520583860c42901c567208d48061eb883c9f1f1b1c7c751ff82b606828fec5db0c9e15cc8f18fa2a18f18b48eb90c70649401621b9004a137210c420904b0fce14f433a81692135479e8f38842a3f71f84405516ba2d621028fcc5730a7a47de8f88674a0870e9482191f587a6118a8f9c5730a7547c63f08820a17b42f441351ef9e563e8a412c5db09ce209435751ed84fa0aba8f5c44b21dd47a62b4853aa3cf1ff42fc51e58c760cb43484ffd820a3ff2886c5cd2219478e7d785f6a3c3416c0c687678fee1d9c16651df81960db406651dd844e063a8edc0cd014f02a4053862ea3570f742f791aaa3b31224065440f813202ca204c40f0b3e10228ebc28503ae0c928eac0b323a70bec8e8c7710e1d473e1be80b123520e428e6c5550321472e0bc85cd0a95472604987ab0861471e0028064a38b1c4c05d51c38116008401580990dd547062d085af081510963d0871c883f107c21251bf8bca1b128dec3910f2a1bea8ddc0bb0026063a8dcd1a9016146de22591b581f6134a8d9c3e11f5546c630a861f08c946be2f6836f0d8546b62cc85a5081546ae2e99122a2fb12e48be51a98f2a1c428d3c5f51e3d3ece2db8fb2a34b19ac2f4819f0ac110162e884018c861a9a175c401080a16c2171c2eb0c420b8a8d1c3dd081546863fa86eea33f1c2c380519d815618ba8cdc09901614666020806282bf057c0c15197865204828cac0b3001a018a168c2d905a218ba8c9c09b0161464638187d2a31f204c8c6c71523171c24058517f808645fa8c4d0250dfd461e51b89fb09c229528a5c0b3229602f28c2c27d003d460e0218074a2ff01cc8bf86fea303027c07780bd0e2e1c828bfd02500c945f6022806301de1c7c378517b8c56187417446b18d021824401877b10861ac2304c6090c2245e67d191779e860c427d9cfb30d1d45261f29148a2eb19240c082b28f87137427387c2a2e740ec4ab917191ee0cac4e7516f809a01ba8b6c3dd217d45ae3f38674a19f13ac867447d8ca61274272847c955713a42758aaaa2d315fc7d1516789ca3a328b2c6ed103d458e3068310a2c3021c0428dc4a2bf011c039515d844601da64bc0930112325a678c023004e009467850498476412402b4a9f85a60c1a4b6ca9f0c6e25b28adc0af003d45663f38840a2af055c0b7515583fa0602806c68903a617bc8068324a2a71a2413f8f50a2a3186c192514184fe45028a7c5e7033a15928a6c0b32297) (ReplayFast.packedGroup 6 0x10ea9b0c27b26c146b62f286630ac110ee21d91aca6c3072c9b053ab8b3e16bc10b53a9878210221b5c5ed06d63c829d3c1890ac14e9687183cd19494e8e0568110a23b191c88e511b86c6446a8cec0a52339102e0c6840aa74315b42fc539f9b36398425c8e5ea73b074c191539b8ae62b3a997c5270cbe063499751f98b6a47e29ccc5b50ae647cc8fd85f8a72f1bb43f1539587ba3fba9c9c4c31d254e462cc85a5080d0e161c283a6a00b173c8025305a60a0c929c7c5dd0bf14bfe1ae92fea71b0d8c7c0454f8782153a9c5c56702d2152a9c4c3bd003d125e0d18496a70f3de41338246a70b1eb4404513b8cd644ea9afd35f09a12ece5d98bb10dd9116e1e083c70a910e2e1c5845aa707043c417c82f0b5e13529c0c0c909314dfe07c8322a42b03e419050a1a42a169c790440b8ca217642b68559214219d21efc3df08154df61fa87a8a6f7152c1e68550a6f303e49b8537780fe04fa9bac17f0aa14dce07c9140a6e309fc1af83269fdf17bc7f7536f83a60d8c19350aba0ae10fc27590ab107d4db682587fd0a7a078c2fc536b833e19ac8d282e50ace0bbc33a4f8183a63e029b4c1d10332059a9b3c58f1f454d962de86390a791166316827d1f7a135a22bc3eb24b6134c26a845907da007a1f5c45707d613421f0c3e100da4d8e2e9840ca1d70f5c26f90eb219549f693e82aca6c305dc0b3535f8c5216c29aec27921214d6e2da857320961ff48f983f10bed08460e68210a6b315cc99dd16b221949ce3409272a3cf176c2da910d0ae6479a899d1330b4e4cea9abc56b20b540562f491a5033e159c80a5335905a163c99a516d886e45b29aac63d0ae64cfa862c4512189486e90d85f8a3e3170431e8573267e47c489553538e8620e285bd0b71f454d462db863b0c9e44342b98843108220fc82587e70dba14f433a82910d2144a68f2901722514816136832b24092a362b98a8ca67f0bc432a8674a577149c95d52b581b64ad27fcc0e51ff145262979148a67b19f499f45ad8b5a4cf2866c5b721994ce62db93388f53023c3d444a781be129a001c02f00054a5606d9294a3ab03748ea50438c8a410a3d1c3d70f45489e32d9226a2ff022c8bf44ef808e13ba97dc64f25f54b8e04492e2a69f13e496651c381aa470a8f0c65f23c118262c486089063166c418482b8bba20aa9a1c27126854d062f29340a48b176c922531b81ba4c6a984c34d26114a9606e92a4a69b02248af534b811201ca953c0d9254d4a0e0d59282a693036c05851cd83624732849c651212510061a58400a60f0cfc98351578356455a8f9c5b523e5497e2e4925e96c3166c5b0514f8cd6453a8e2c083230545860449160992f025464b510b8b6e442a483c5b7120d207632b881c9027034c40948118cae20423f7c6810fdd1d3e8e2874e992700a4649525986da49628dfc663237d438e32390e2a68f173c2354f8982b63e229a2c5ef00fe093a913c355244e3e529a1c1c306aa0c429a0c66324954cfe2938f331f914cf6056805d02214cee1b09214a19b4334922531384fa4c4a80fc3df203e03f41925339a16e491299bc34d0d494cd67ae8310a66715fc2c39178a66319ac2b241fd83fa099a997c8150ec60b1a242c2d7090a0332987c501261d4cb604a86daa65719142a753298b9e1a9a993c47307594c9600c806ea64700ac06c86e8a64306c429b815702e1090e0ea824300b115162cf8422884317bc21041838a8a060a98fc09b01be02c23c7c0e50ce212a2005c0270f1e1ba40058390a63b169c2d7842681e703cc7c1531b852a02da37ec149252a1c9400686fca6331d54395531782ca076a02dc05d00b616c298ac22325214c4e13d801ea623170c1eb84df07f14c3e1f88cbf997e0e42869c68921a54c3613d827d07c93dde8488f77049b040407e8fb6848b09342d38244a617149c2ec8800a4bb172492e5309a26a174430d86a6a60f3e0432193058b421a9a981c8470d694c060bc8166a5ff09fc84351e98b6a47a297ec5b723c94bee319923e9047071c41152f98b321b1297bc0ef0e3e1c1a8c6c09923194bd6069919a8f531ea4218519d85a60322056c0ad23394bce1fa92f180864bc27a4c5cb1e914bc6041806483ef07dc2d852ef89ee12e427652ed89f20522971c3f522fd46f61f991bd25c54bae87c8072843302cc38787710601083e10785a1043100fe01f87950725109621283b2a3171c643cd83ac894f129c8c587b6997f32fc25252e986fa0eb2973c47509494b960bf8cc903052b0e5618146a3234b3c05944ef811213dc25c8073232213ba971c08f07e60192970c3f500c94b7e04783f525bb011403252cd81b64b3295fc66515091ea63d587a90f16409495f83aca5b7112c26b52d98ee21c6a944c08307ee45fa8c6c0d3231a4a2296bc08322fd4b560939138a5a7010c0418072a5a3029c06552cf8e121c9c0a352cd81324a52965c3f107213e660e68f98a59304cc89c42d586fa11ec1d642cf85aa0b3c31752c78cce1b02962c44b09a54b0e2f586c2a58311ec94b52bf80220192154c02f0dd10a8615482a10c5d46568129194a3a30374149875123a202da95ec3f700c94aee40a87f10ab54ae62f38560a56f036c8c9405380a2014c2d852b58046053c39387290e121ba400380b09ff312a47fc8300a567089c03a52b18e52))) (q (q (ReplayFast.packedGroup 6 0x18cca3e46098c6e5252228c4510c1218dca4c44518c1218dc31883290caa09c48bc868303864d0c913877f0bae176c2ef884720361cc452184e909ce11447af8975154224e498688b888a325a453b88ab08a22a02398c32926861dfc423901b0386489c2ef85db0c1218dc1a5873092e3290c5188a2509d61c6c50b473192d225fc4bb8f5f12ea13ac4b8871b8892526a304c32906aa09c432a921d0fce182421e871b0c821cc41788fe48e63526438d83290caa0d5413886090386524c91385db0bbe1cc421e8a43144a10fc50b949b895648c2a4cc34b069a2342a49c32903864d0c913877f0bbe211c80d949329322534273894aa933406c38d832904e219548bc8683293213a4273891d1446224c9868a0ea9331c6c194865506aa09c430491790d06287c48f8a2f087e284444a930da4860efc03f930d0219524e19487318caa0d5413894930c111c6e194835504e2195490e87e70eca1d748bc949905e24cfc14d8299292a19dc16482c70362055c24e949b10261c6c0b8c7390e6206448498170a9370ca40e192270bb6281aa4cc34b128d3f967f28676a92f10ac54b5495865219541aa82710c1248743f387650eba0bc414d867705920264238929aa92710f47a5507b877e126226ac4d309aa186483d5491812a1b92a3ec27106aa4ccc348947d28fd07fe1e7851c83e307c40ff85b08dc71b8c0f65367a6ce0c628d0c5272342416aa47c59f09a952363a9825c9047178c411548b8752500c2fd548981ee01e409f53df8ce617dc24d93dea45b07349165487871e519289bc2f1226d52161a286d2a9071344a40c61f0d794f0e34393c2a8ff4ccc85b547d905a163c7ae8f94a22f15b40c6882a88a31a1c88b8450a8f7071c8f751238bde448a228c52f08a1485e2f49216a8e751cc34f547984e20c62a3bc725029547be18890170d2d2db60a68b6ca2d345a42c0858923de1a3a9ddc57327754ce62ed9338a74f179433193a6a6db15cc9b650fb8b6e1a3a1dcc52521f6432a1c6c3b9071951d61ac9418829b03a4075814ca89351248865117a16209ec22c83bd021111462289116a8e7186426854718386489aa37c18d0ef21d94163546d90821ada36cc56d0caa1fcc3f393d1057a19d20a6c6d90299444e419882d20661f04889414d8e56052e0a58039029951ae05380d0a16319a422890b1091d4cb636a932ca8d315b4a33c7ef2052416a866c5db219951962b9922123e5518e1a290e0a6ff074c1a2937ea8c306349e851698cf62054819883f106645a2a2fc56d0aad51763278ff49eb33d6482b545b8bb6415aa0ec67f0d5e2104a0e883ea8b30d4488654579e864432a2ac52f0afa302a828d05120c54f9633593e4a8a705b4895875f053d45e61ab85e3038e45e2147c53d051e19d2a28c5bb0b7223f2a27d0330f8a131a909c64f0cfa14942b992128fd70bbc3f5544d862e512e7ae87e28d43190c1a586a0a89320fc3bb9204a88f17347c34f419e8221022d3c5a7042951162f192faa88706641725169a2d21a3aa20c56b103950fe89690bb246150f62ef855a915f13ac457543b8da63d5aa1cc6d31f5150de13690fb23c950d62da8802a8671b4c80e5431823e04940278110a85f021c98a53c585024f12a16c0fb09b150ae332862ea8530f2420e5427820a0c942d784d6a84b0efc33485e724954cf62ef933ca84720dc82647478a4e17840c68746a8431b44351541f821e4dbaa0ed0331f7e444a304c67d0c11506e1a28feaa03f1a043bb901ea833178c7d1541786d24daaa0acf2b221949260829248a827176c2db90b6a3df47bc41654118c3609a435383290621503e7dc855aa43b1de490e46098c12184c819877f243b210490e46098b261822118c0710461503619e92fea817199436054098b9e0d14352501fa7c220527bbc6651fa50d9613c833d06c920161a38279039a3ddc4028177203d3c861b68f20a29b0264069914ca80f0d1497f53aba75610321b2c365210d483632a920ca80b17942af51238ba2436c89154038852107aa00c66527ed1f763fe87dca7ff18fc2e48550a7fb17742fd411b828a046a9fdc665091d4fe61b39020a7ef17b41b786c4a7eb0db40638140a7e705a415553f18f4a0fe2893c527224d042e9b8810b020e3eda3d5c70b0f550de607c8378a7df03e488153ed8b5218ba9f5c4370a314fa61b4901488b309ec22c53e781f64dd29f2c5e70abd4f8e989862ea7c3164c3088310a7bf10a428c508d84f242329cac43727294f760e9832386c60c8a9edc36326ed4f662b391a4842716bc10953a18bb24e829ebc3d707f9409e8138430a7ab0d0487053d3878210729e8c5d90ada19442ac53cf8b9a1532818d031029145368a680baa79b026c05953cb9f0a05229e4c56d0ca219d2850c36121414f1e1a891bea72712fc9c953b18a4e4ec29b4c28126d14dd61f384d4a2770da489d439b88a218ba00ec01d07364dd29e2c283003d4d7e2f783e708ae07449af53c38bde0f9c2d853c1833e0b929dfc5cf08014ef61c78429080d18362dd816d0ae647e429e860d0fd14eee8f991fba3f617da9dcc36926ed4ede07d9248a76b45bc08e45918b2240ca9d9c561078e15929d8c65d206548662da857324324d5287fc74b0ffa08ac2fc818921fd4ebe1e2841ea75b062417782e4a02703ec809443b80da) (ReplayFast.packedGroup 6 0xf5c26d83fc8fd31704895816d0fd152ae1a694a98ba211aaa53c29d1419521e87784690936521aa51c6d1053a2834a41c641089212ac2325029a0a640a4a30546f84e251bc8295473a9061a7ca3986150b4a1af2a41c5990b3e520aa4ec5991fe552661a98882a92b0bc44ac44d581f6135299bc5d1266d50163319404a8ef15cc94245818b024792a3ac6c7113d153e8ff854ea74b05840d453678d8e29329aac34b29314cfe36390a6a527163c2fb521d80fe04328b4c7d90a11459680b9052a29717642fb510fa19648d49ab50d5871e159c83e50bb922e094c472507b85e2242a829c27120a5406e295852901d603a425c8b678daa51dc5b34a818da2429a53bc52522ca25fa4b8c3171157039c9bb47cb8cea1f0e5208573149d1cc604c914a88a3071c18842f38cd241ea14ec45106aa195414e94751f92406c88682f315022a54455892f09d601fc53b83bf225a0f4420f42f385e611441aa829d20364434301ca3109ce28922c9ca0109ce27fa2a0c6412841114614e8355221a0d267af8a0685e713cc1aa829d1f92406c8868f5f12e10a761a486350c0618c4179829d10861144994925d140623bc4f88a3b0bb63d7c91583d714410d2614e834905e611441aa865504e2164c92e84010b6615044738a03243a281a2a0c83f0eee1a042a088ef03860c64073811f02a2225a2c9c349053a190c22886a928410d26179829d107e1ddc421904b108211441aa865504e20d24320868108d617242c9949511e648144a9459391de48144a7434991ce48144a342f3853a0d2417988410e621f9c2c94731853a114492e46798c323d2a2c9c94714064d5450342f3853a1744228846a853b11441aa865504e20c2c14e8731293a0bcc81d88e70c6621043f38681221e23bc1f088eb26ce23941d290472176118a1f0c64922d10bce2c9829d0c6609c432a835510821d943e58679274a0bcc4308a030b7a5294a518a0685e727fc1f093a513d218cc138865506aa21043b287cb107e1b748308a0305e6281a33cc593053a1cc419689468b270a74319883f0eee210422883550caa09c4340867921aa4d9c949910f13e201b409180e70f860c645168593261a40cc21f8a12a52709c432a83550c6619e4398832d10821d943e5894f10aa16f4a5294a312a5435614e867908a21954138868121aa19248878a2122d3112c86b91eaa21f18cc2de8540a1ab0a7433c8731065a09c432a835510821d943e5883f0dba253c865895325260bca33cc731065a18cc42087e708a20d5432a82710b9a19e4177910f21aa4d9c4a28f49074a01b485c8179081a0f8c7ea50d588a209c432a83550e620cb433c82ef221e1b367af894a8cf3191431988410fce19dc33a849b0ace329482389450b8645a44a585958896119214ec29d141514fe0a8811e853b0a74a53883f08a20d541388a1b087e13ac29f8a350b2a039c08f8151113d16563bb8fbf0b2914fea53829d143613ac43b86cd0c9220fc7df84510caa127483b867913f20bbc82182af147e18b429f48238c8a3322366c2b7060a0a74a5388410caa09c43408a1b12ae10fc27582f10c6e2ed4819429d941611b4a5386cd053a28d49868956853b20fc3bb88410fce1d943ae83550caa09c41788637240a4cfc16482c70cee06c406c84a50f7a1ed43db87130e124bd414e8171104603a405e46cd8d9a192422484ad08c914fe27382710caa0d5442087650f96211436f883f0eee1f9c421904b08a21a042928635206614fc25e90d50a8119e641f8fbf10821f9c33b86790c0a18d42b38f93147e411c4fc46cd8d5213cc36694a709ce0adc182895705e23afaa53ca291ebe282a86fc42b0b7217ea800c5db0bed14fe17793f321be400424d853f071e440286fc6550ce6400433b45418c921494421884120961f9c819843d21de11a424d838f0a814006338850b0a12024c80050b98c8a411c1d28567217211822a0c5410cee05a47c543e1a1be0f241f054a589ce137488c5293a21a21043f38a970a0225fa3e5c02d00560b32179c633219a4434421904b0bb619548f39359152e47cc9ad809505ea0bcc94987cb09c5528e1aa910d10821f9c32a82710d02149431a91e726b22a5c4bf9033012a0bd4179843f0ab9528625884648b2b1654267418382b6060a9b3c5c322d3137c88c904d22d213044168f2b1eba4d9aa4fd49b07aa1342a4ec32f0e6152563f39494a43b18d41aa910d107e1ddc42185db0b764872a4dc6810bc6071c40154998c861a8aa4ac5250c6a205c89154938c6e4cfa800c2f505e64002915c681038616ec4015227885a157290ed36d2685448e8f9897f071e42c624d846092ff18d491549398d06448a423c63526d9175e1c7846888a30ca422887310bae42c4304c97f12ad175e19486090e6211440e19343244e1dfc2eb85df108e406c27484e7127228a2858c32906aa09c432a921d0fce1d943ae917905e218dc99f829b05320b2416381b102e21c3c97a417182ae05c254cc49d0a1124e61f38fab153229e41df90b08c130ca430484510e6228d2304c609292624e47af83290e62114418581dd26860d3c3bf884720364c3451484eb1435524e194873108a225fa304c3290e6218242288956a61b112425590ee92ff0d1c47b49758956146a49cc4510652282c398c6550e6122e687280b28e63)) (q (ReplayFast.packedGroup 6 0x2a5630a8a84951f289c2b98a20951b2a3c54d856b1529297e5468a5ea4ff281c50185731411488e2b6856915993d3ea2e842b1e9d46ee2f5841ca30f0f1420e51658c8211a28a1d0b10a1144d61c78460a203016c9d150e7a2864bd286cc0a500aa044285ec5db2155416e1f3921ca04714241d49402a0371394787500d89d23ff632c8ff49fcb0db49634f7589d63eb22a5c6450a953d5626e90ca9ccf07449e14e5780fe2eec1da922297770f145d9c3cf083d2d5e2558449103525b63638f9a8e6f06ac81147178e2e1cdc8dd41d38682074a45cd0930ad642f23f5c34329511f2e1c784628f87037c04d88b8890f121c20f4613868a4d1a191c0f926dd04160828a5502e2274432a834524ba290431a8a0d0c261904a5588f9149e47e40b4816d1eaa256209fd3b5027d074e0e980f90645184e17787e5292904160b889d10f961fac0828a2b09be27ec8b687cb02e227440828a2b141a137c4fd865511f2184c3e185cb148225b49b2912b02d2256419e82790c920aca4b6c6330f9a412c41988271e8e19d44ac82ef0fc91f0e52787cb02e227443f581051456283426f89fb0c2610dc1ee86330caa101c1c783a5148247cca3287e32096126c3d688270f851fae3458a37230e13745158ffd14190416082937486f344d41bc90908f9718cc0b889d10caa1f2c4fd904d106620b43f38a4f0fd625b417787e5141925b634586cb149e18cc33a93c90ace29248968a1d16ae22823f5c6330caa0adc182949512b219d49e4826b0ace29244b687ea9677023c957496d941a3d7c515843f17651fae8968a1c8fcb0cf432490e68f9718cc3f287cb0c2628323f2c68f0b6e293a3e5c63302e2274432a88351066412c3fa87e7292619cc33a895909360bbc19e87c30b9629049f993648f8705c44e8949312b20cf41ee86890f86074c2f7900d049a16c23e1d49312b205c44e886891256416c5248f75141a4324877475b83a64362309c567208e1f0a2c1c7c9284511c69b2904121950dce1d28462853740dc93f41cf86963f7a0b8c29d02e20a6c319892b06e6073c47c85c5065e4594348437386a60a74506863304e2195480c895920a644a43bc85bd0b06170c3f38a41087a42e44fd41cf853a28340be83470c9205c4495835305361a2c15b830b06e61b2c3e184711dc60bbc15783cd0c5a0f4c880417d868e438c0be911d073a073a238c29d149e283414d87cb14810b2e04c86ea85370a745068a55295623e40b8892b06a60adc1858373149e098c129829b1cce0d2c18294951cad0a6e14e8a0d14aa52ac47c8329065649744ac87eb1481085e1eb880282e3086c14e82710d020c2c32a82b7042e184c34586330d961d6c182949520322eec751834f03ba256450e8a4f25fa20cc3ae87650fce40cc14c829b292619dc221847101be02c42bb82cb02e21c3a3adc6130d161b2c3198217053a09c43408655141a287452785b70eb623e40e1832f0d22228441a8833105a412c3f38f5d06221f944b68a4116ae0afc073829d143a283434586cb0c6609c43408655056e3f9421e844f2066033459d4fe58fce18cc85c89fb203610fc7f2501ba066300c26f8fe589a628aa5abc6330cee126c24e8f63146d25b63f3852523e625fc819838f093610f4880475b8c260a745278a0d0c9207241a3817d14821f2c177875b055d1f2e32486330caa47e40b482b30eb718b44b64613842e0a7413886810caa0adca438305292a529c3e594a311f2256452a8a41149e0cac0e185bb0c6e19042e490a70da213cc7f2843d0c3e184c2938589149217a480d85670cea486c410825b0eee1d6c3f2829b1142026c94a815116ad406e7d0924f0ac1184e31b8613102a1d84410938a9fcb1724341829d143a3f9421f935f14553f96279863703860cac14e887d10f609c434086551fca208440f8777102a2ecc3f288a102a246d480d8a2a9fcb190431b86551fc9528e14e94950caa18d4a5691f911f205b44ac5487853a1fac52a8a4112fb0d2c92e47eba94e192414e82710d02195429285350c6a295452787c30696521c21e862d102a1fac15747cba94e0a74a558a54842f0a7418582b7042e1a2c36594a712fa0c14a4a90191d461f2c1a7829d2032525431982710caa25645208a4f25fa19142e688330eba1f9c9c5c299271619d23e5c29d2032525431986550a6a416441987e70f954066196895892fb085ca5384490c924c3480c94a3065225f42248633053a11a41c788f9146e290452785c5074a1a444fd8f4d106a10ac51587a5262125f6324829d0caa25f482c54a3a61a112434586cb12da528c1f7868b053a23e48c3832f1da5528e14e8a41208627ea80cd4a7053a072480c817d1481406610b94a7089225b614e865512d925f641a883320961f9c4be838f08ce126c4bf8a4e92fb0a748f98a4e92db19243199487149d085e14e82172946295431a8637053a52bc4b6901912f952be1a58fdf294d528e31b829d12b21b4498694a6a8ab14b4a2a401d8b96007291ec4e7247950f632b943c821716ac085512b8b8244aa242c0a9090951ce3639472a13718d484d50b58c3642d28fbc15112e9085e14e91f714a905f62e6834721c605f410b911d073a01a498951f7853a528ca53864108923f7c853834b0bae290414e94950caa52b42b991f723e552b614e8a4e87fb) (ReplayFast.packedGroup 6 0x179c1df9330a5fb036c0a35169923a094c47551539c063c1c27f8f1a9c4b3a2471281e518dd15162cc8544a19f11243209152a12f11247ed42f384fe03e49b782f29ea34f147a8504d887e433a7cac5c30c6615b4919904c9f2718cc84b4f2d8bd60f742134aaf89ba45a47df86dd1f2618149224aa58ca23cb2550c3c5079e10723b7cfef0786487224bc0b3002605ca179c0c706be4dc40eb81d9092e41ac17947678ece13a42758aae8ecf2a942738aa0871b0f741cc838c8b1f1744353422f907e1ddc420875d10861d0482585c1038609b4195863d02da44ac7ca81eb0532507c14f81bb0edd08a6117858f0451156e3b3855a9eb717847ad52a9865e070c1ab92558bc61dd28a8c36326fd0d0e2e88343039a4544353524589be413291bd2a907653ee631d8fac903b3f247dc881ca36b09b431d91ee8c0f181c34843ed82de1a1c2d483ed27c5135e34393ed09ad1ade32b86b6a2ef0674998510f8cbe51ba879c52f0cd20efc2f382f30c5e159406380a724a941661f4807b084d3fc629294349f8314942de8fc120b10ffe7f8831687f70ffc2c283faa147170c26f93d6a10f0d2ca1047758eea421c3039176a10f3e8c3008774a1030d54922504f8b6e1a427c5c5c90da53d6e1a99053031a413c11541d7850a075c1934f3d873a11a278fc69b21e617e254ac43f09d6196479e492f809e007a1cdc687073520ae999947f266a1a42082c105134119267bc93b28a9f198c2f294050a9e1582323d01708a112ee36990c0887715cc2b58a4286cb27240e38922854f01b42e993aa82df0a9c9f9816e854f192430c94a3054e19244df949502de508c9da86490c6218541b293f7111d0d9648c888f0b7a19ec2929259140e263c2ee86550876432c82c84df065e0d9221dc271038e20d4419882d100640cc7ae84c50fdd0d964f4916d11cd0d868608f1e854f4bf4153816f125e0d841a89423276a42042b994950b7a19ec1b285250c9218c44ff8919131e177432a864709be27a421d88e70382094c41585f92436203440582b91e6212ec8194647a84605bc323892f06c219244c7865521020d9448c86bb276a15cca4a833d0c621854865910f106628143f3938b1f1619d2497ca9502dd191e0b786438c2a3d5a153d495125e05bca1193b50c8e190c32486310b7a1b4c500927f24723ea44fe41df8ca63d6a0b7c649054e28320acc1b303be05640b74f9182ba076a4eac651246d269e2b383a9280920462b58810910b3e447f7483b86ae0d644c14805a6ca0bea153d4230c9e4ed429286490c3220eca4a85bd054e20144d388850bc60d5c7d1949f1085269e153864925fa26fa402d1b5054f19244ff9087100a508c153864f276a192431886190c2a13ac4d380c709260bcca1d849b140a0ea42b590a31021269e32489fc925f19244ff48058c92508c9ac8649131e269c33c9423292a4ed42de883b054e193c29286490c360d647e68843108220fc3fa87e70dba4d5c865936d13ae24bc275880513a94db635489ff096e0de479a88e6934f20ec32489189077086c15386491076269c15b89ff09d6510444749a7a84619244d39359853a263a4d3c649137e446c447492f934e0a744e4483b8c9246d4447437fa72a2462153d087054e52349da94950b7a508c324828b0c6224bc97d883b26b20cbc503891906ae0dfa9acc64f0d5e210c2de92fb140e26fc21d936d11cd20eea1194950c92421c153948d125e4ed42de92fb06524e344df94230c9e1abc42087e7210e192414e898f10760da49ac8a04925f4e54497548da84652549da8649291a432c4168f2b28ba281aa46d4950c921864a4684dd294552363248a00a88324644c78e5713f9507e0f7808d03d54d962ba81b526c9505ea0b850d0122022c0f65417812a023c0f65119a72a2472875d0eb0a1e144470350eb9e16144c6f9483b8c62186ca0b42a78c861924505867928464ed42de941f210e193c3248631054e263c4f489bf13fe137c875900f22320c344fe8e5710750a9ea11941f210e193c324898f13d227fc1af8fa726b20a9c49786aea83f508c324829d137e507ca4a9087276a192430d89e913fe43ac7d380e71f9a4dbc48c541fa84652549da829d210e192430d89bf283e043ca20882d1e563f3448c5441a0b20ca4793535ba6b642aa9acd00b26b221029d6c91b1e9a24729acc7e70fe6508c9da861b0c2a51049d69092a3cf126c21485209ff703840a78ffb05f52a5e7a589ec86ff193c3598843209616f488c829d0a4a526c8f39359152e4d6c8f980e503720254005837f2919528e7a589fe907716f441d8918925f176c2f1892ea10f192444742a78c92186c843898f054e2812a4dc64f28ba45644bf50818c92281a1bfd49b05f60dfc840876aa92b19243218a0aa90f1d3435a547d85e60efc861914f018a0f928b1c6b50d66163c8b1543f84a2092aa1ec65b0d6d50ee30c861509314e0630c86152701231e2b488c69e3f15f478f54278ad2452aa11c64914114fce321861528754f0e04d80db232146d630c91b4a783196ca3e53b58c92191c50148058c621864a1f443b8ba610ea153c2a710094e8e89683d324614e2e8ff93b2900b186c30a93c0887710ec40252fd8c36186419e9426a12f19442db856d212d48d62db93d1246a1a3a8b5c18928792a6e327916b28b9)))) (q (q (q (ReplayFast.packedGroup 6 0x18a42cd8617022a044c2068be308d21a9c26886f30e3314545f4471584c21c54384852d0a661c64578804f22aa045c5bc8bc3052e044c93b47198e2a409484287191602010ca5680628e33421438c82610e2a1c248ca80551ed249de5ad80db0166025c7db4f698c56185c7b48308a10b1c6405f82610e2a1c2430e86290072022c04180b316b62c0404b809902522cc40a980cb0a2210542475009822a2d6a130c7190e2a2d2404d80bf0e12098238cc28b06110ad6016927727ae2e1a14dd26716f1098605980df079e2f820d5c709256d02fe38a872d004618a431585330a622f7c05f8b87005a41fc0d58b97035a0ad45ad80db20122f6438c821b04462c048428261009a007ca11808084c3421415a80bf170e06ac5cb81ad005a008c5788261053542160d58b97017e2e1c011802d0e2a1cb483f81ad056a2d6c06d8bdf20122f6438c82231602086c95547198e322f7a804c1ad005a088438cd4bd21091c061fa8066856b06ac5cb87150e5a02fc5c3907f0e1240942d486290b36185c15a8af102262d245aa8be308d2101c804931f29521bca15ac06104c245ec03342618a5a14cc0ee81e503022de20d5c7150e5a02fc5c3907f204a1c64580826115e2010c0d58b5b00c607749ac949516f106ae38c8b0104c22bc402187150e5a02fc5c3907f005a409401180db28fe2de40d592ea84c31c6458087150e5a02fc5c3907f005a008c296853322aa2de40d582b50402045c1308b490436011c08c8b5b01b61ba43808074856b14cc296915516f21c6405f8b870e2a1cb438485a30b5618ac30b8bc305660a5c94181dd2976013c5a4809b0166034c5988261056a093aa5dc5a90b36422e203806e8e331c5439680bf170e41fc384919516f21c645ad80db211601347db8097291a2f0ca59c297016552362d4859b04025232845c0bf170e1c54396907f232a1c645ad80db204a2bc484581dd224245ee8bd8be2a1172de40d582610436422ca57c2b7060d465638a90250a5a14cc933818122aa0a2c0ee8af1232a2dd40698b4917562cc238cc7150e5a02fc5c38b790e322bc4a4ad495178607a4941549595e21c5439680bf170e41fc812811516922f8c8bd92dc8e330464a4a8719178541fe5ef852d0a660254044808f01262e5c5808af116b604648aa949517862de438cc1dd250502fe5ef8fc5017e02540448b97046e2c0205fc0bf27ae0b5c598809901a649dc15b8023295e41fa05fcfc5043602fc38c870329662e5c11b8077160152ce296852f037652ea38ac715296602fe9eb82d7056e02faa5ec52d0a5e17d4a5dc57d17cd52e60968152a9670c1c5c387350c3a168c2968533056e52cc16986c517d22b445f381b12972063c0ab8b790302436c36554b997b2086c1108265172d52de0999098a96b024c0a454b3856e1c5405fcb3101a6026405f94af97ca49ee23a847b17c20f145ee5277805a00ac5c382d71661086610c821b04c9422e0168b7924f6055c845473780ee1c5c380421984322d6c17794b1295e0af45ec8b1516f20a5431586170562037493b802d121608ec58080850e6e52b60ee826684330bbca5894af057a2f641608b31162a2de414a80dd035e529c04b8a63295a0862a58c62b0c2e47f41579266a95f2c5406e81af16f2055c14a818f0e661da417d54ad95a22f9c33894a997c2144c5f454a7856e0b0415e8b3117b204bc064549f82322f0aa4ac5a90b365236203916ea8ff4d640ee8062a8df06bc160818ea89728840b688ea95fb02140488afca88315ac2b48a4aa86b2edc15e8b90a2b702dc01790e4848f16ac2d186290c5614bc29985311eca0924123837500f204e409b915aa3df070c8f75423827202ba9f9d291166740bc392814696572cac59c855516654fb69b68a4ea7c72de494c8b86a7af14bc29981a4a76b2f7429b8b7a8d431a849d55039a07212a29d5c10514a509362d5862b04994dfe0988152a6cb44aca259204a6b314b42998180a2f72bc41fa8bdea07f295480c89d0864b2dbc29b8b86849b093419242e78c3a18ac297853305ce40fc8bd5357852a47529a4c5330a624eaa89ac0911ff52e8e2cd86170d3d1a8635082ef149e14b4297853326fe2e8c2be935714a6436c0c08b8121b623e42978a490ca214b452086350bb216d49bf921b03c60d2c5ea4ba3949e2e8c86d935697472564933937f0a5a290429788f902da15f45c04b558b36185c08c86a695a314b4297857c8d4314b4297857d0d41298e09781528d43293c9a48a4f0d424d6415b852f14c64d945688bb717022fec5aa8ba301ca06d4012887d11f2096c0b692a096ab09442978a4f14c64d9431486171492294c2ec9399226a2832531c6d109e64d643508a4f056e168c2d485130a1e2d54531842296ab14bc5aa936515a22edc5c08bf3174606e404988f902da3fea9d5d25b20114dfe296852f15a229029b6c92b04a623e29b2c52d1481298e531826295a315cc2b48ad0974b17d45d246a18a6614b4350818526b3436c52793578d964d26296852f148229242b4945494c71874315823b046e0b92350c62b0c2e0abc527859b26921a8453151fd8a5a14cc0fd818094c718ac29686171482294c52a857314c52d768fe8c0096ab2da45ae8b54a6930d2c365429b96b62bc45a4808b01b60a6a99ac00d26912eae0528baaa667) (ReplayFast.packedGroup 6 0x14bc5a08b3f164e2d2c95681570f3215543cf86c5064e2d1c4e487390d420d5c8e6413d8a662b9c296915507a201347db809715fa10544f2862b0c2e187431484d703d200ec003838f0b4616ac29784670f321b14193813d0d42020410d88b1064a14dc9da92ad16ee15543cf89c90e720d540ca48b1882a1874314852d116e13ac458890f879e123a3ccc13904760202233c0070a5a14bc5948b2b0a6e2a44559413d80fe14cc573852d22aa0f440268fb7012e2bf420a89e50c56185c30e862909ae07a40a280390b4616ac362813d064e1a840608799162e2e245bd84670e5e1c3405982971ed62f1a233c00708ce4c823ccc04d1f6e025c57381e90a6614b48aa80310072001c1c7837d0f322c2c1928b93121e1c1c3cb83ad08e62aac2878b8c921f07a4299852d22aa2dbc0268fb7012e02cc14b8f6b17091e66003837d0a5e155495689c90f322c345bb835706aa243a586c007004e14b429781570a6e1b5c0758ab293cb18ac30b861d0c52135c57381e90062001c01385ab0a5a14bc5c78b7f169e2cdc5f68c0702ae0df429b8555255a230c559879902721b5c19380eb13c92bf60268fb70c5218ac05c80ae85cf13e40a540bd817200e4003841505ce2fac05e837d23152b9e0488b9f01222b9c57e809317362c340268fb7012e2e8427c814b0e4a1c4c934847b07862e62586cb0d165a0aa45a18bdf17872f0c95b4bdf974213e45cf4bdd8122053a5ecc09b25292f0e384872702952eb69e580b6974b11dc2524b978c7a514a5c3c4311e5212925bcc14f26320972573c09101162b9a581c4770ab922e631a88b8951340c49484a8781262c0a538ca890ad62a1a537c5a30b521072536c52d14da51044f84a6d8a5a14bc5378a710ae629b25b0c3c128512d6e026805502452d2615f918c800f001c598c3c90b4616a49e94b158c5218ac0968129015d2c3e2ee8b018b6a4eea578c3550d4124be160918c91a7034c39848578dee018a165c0d305951c1639c87048e3312e423d91808e2b168c2d484268a63302c5d28bf685cf2ffc5f5847b16690aa605285308537462403142478b52168c2114219a48203ba0d1c30d066902fe2aa89c8800f2c5405f8006830b021c1129290817f02fc5d681b9036a2e5ca588b78800f068c5ef80bf175a03740038b310132091c578818501661c3410c872f012a41fc5cb8b8705ce4f5a0c2c0bf175a14b4299828b052a0a4c5bc8bc3040e0612123c007166202640d18bdf017e2eb406e808f043202cc14582950535086601580bf175a037401190e4800f068c5ef80bf175a037401180070e1a08641238b0100521b94812871516f20a5495280b31692025c15485318a6614c4497471583462f7c10c8023017e2eb406e8247160200a43729025000e1c34299853124ce0a2c05980970136007c5a4804f05532bc48bd92f0848f001c38680bf175a03741238b7917562d2404d80b30516499a123c0070e1a02fc5d692a517562d2210cc0bf175a0254044808f01262e5c5808af116b60864026812d170e08dc040400783462f7c3978007012a022483f8b9716022e1c0f4c2371f89001e01180bf175a03747ff802d170e001c05f8bad0a5a07a47c38b79052a215a0f4c62b0a5e185c14582b123aa0adc7b241a3817e2eb406e862b0a5e185c38a81e91692026c0d1828b056202cca588707172e40bc1238b0123aa0adc7b2942f170d091e0f48b49013602fc5d680dd03460a2c059870f0ee218ac30b82b129621c542d5852f23aa0adc7b28b87250e0b045ec8b3102720aa45ad94a7019e005c53180810a2a423483a8246855307a45a4809b017e2eb40d1828b0c56185c15880dd01661c2439394b111a5068e0f48b49013602fc5d680dd055202cc384872703462d6c38c88d3972e051e04881468e3302fca5881e91692026c5d680dd055202cc38787710e1a1cbc38a852f23aa0c0415b8ad127ae2f9c9f1857324d9068e05f8bad0b5214bc29988d304322e1c0d187190ede054a469d26716f207a45a4809b017e2eb406e82a901661c3437b8b9711a62bc40f2875491a72e5c9338b7903d22d2404d80bf175a037415480b30e1e1dc4386872f11a6078ca4f48d3817e2eb406e9157170e1d4415b93d68eab01140468062855307a45a480bf175a1c5406e80230a5a14cc14a829316f22f0ca5881851f0e081c5cb81dd170e2bc4046802d206e2dd20f4c0bf175a0aa45ad81e9052604545e141e9817e18a431586170eaa2bc45ee8b7905622c3c5e18b6103d211a44694bdd85522d6c3aa80bf0b5614b42cd853329622f740c2811504292f7605f862b0c2e0abc587c2a920111d56154811316b50aa605f8bad01ba0aa4048808b010a2e5c5788b012962045c5d58b0f17ca2cc493d8730855302fc5d680dd0552051a38ac1bd07a22f9a233c1dd04c50aa605f8bad0e521cac3aa826116f20aa41458466855302fc5d694b1172e06e406e80230a5a14cc0c28f8703ba2e1c154825d17ba088c20a8b0088cf02fc5d687270e12037405b42b5904219ca130c7270e124c6a05fcbe90e2a2e5c1308b5b0122036c15a80bf004618a4296852f0c2e0f445f381bb1ffe1eec7b48be108ce2f8c2818a89150e15ac2544f69879e02fa5f4c4f30e2a2e5c1308b5b0122036c15a80bf00460f445f381bb245d098613080bf0b52)) (q (ReplayFast.packedGroup 6 0x225c0c48ca511022d044038fcf209d0b768df90c10bca3c847ad82dd11213d861eb924509be3e3216ed333077e243c22a819d05ba12441f2850f21853cbe2f28f211e5e43027adce7514213cbea3a88949cef39dc79785e51e42139473a88909e5f39dc92c88989cef139c52484e709ca39da794c25303d13a86029806e9cef287473ad333225a0674487906b07d20f44861490f877e19ac487947c9bd70cec13c911c8fbb14243ee85f69897094c9c742178cfe085a605cc0b1bd614046f44c0b8a06141c77943fb8042009c1fd4bed8bbe415a1f6c3eb07d92fae9a981ee87f710ac1fd475181ae0afc5e392d90ea12fa64de832d12892f9e81b875497cb06b4160829323a92c0e06c8b0295372f9454d8e8307e639da54dc3f715352f966288c4d07e2312a5c7c6290bae001a126c24d171d2f8e31c8f6097c3524c5becb7d103d2f7e342942a97ab18a430f86250c3251aa5e5d487209d2f1e06b80ba9757036423b8b86908f17044234b858b822e125a7c02f169d1c5e162871681e3027c0784adf84da2b7a5d0c32d23692e7e33d8fc0877318e41dc4b978b822e5a54cc4db15311d6e344875a83d3070c0f44b9b8c6648d25ccc353221d103e069840e9727026c946407d87d201f25c8c08525210e36229838c971f05bc8694b8d82de47b25c5c16f24150ab60b782ac856705bc15942af82de0aba325c16f0c952e260b7909a970b18dc90943b98cf60ee25c0c67f2225183631b860c8fd318f43f44b7f8c6a51925bec63724192dee31a91f896ef193c99d45ad8b5216b25b7d34b09fe40c2573c3f300161bd4032800500222b9a2a1c16f0a852d4616b80c8969f024c7ff4b4b81a6026423d879b24e92d1e27d8af29687227c5a0c88b065e220259fc6dd0eee09b48f2858706210bb617680a901952ce63198a4a966f517482e91f2966b0d1492e4b2d8a0237ca52cc43720f2296420f4b2b82e2227238bc221035a1c5a158c16f05612c9e13b8b269653079c3aa4b278cda44ba58fc08517b12a260428a888f371c0c3cd807300220eb258cc099254d2c5e06e829505f52c361be83929617009c04980e10dc919a61be92ca89331a2413c9242833701fc2f783632139030e2f78669077e159490e905903360f9483580c3093125ae319863b12d50b1e3f387650caa0bc4a4982c70ace4e9a584c3c908c52c1607280950ab92a66215907709ca1f043eb8a9895fb16ec0e0825303d52bde09a919c95eb00948a2483982de487a3bec115014a049c06492d52132015497f8f4d022101f60ea807d00bd13363be877f0f9220e426685850d292bce06f8475094a40f44094af1857e4a2a371c1c30dc6414a577c16f055e47b431690b495cf009c1f990a895c7414c570d0171e5d2b7e31d832d28f52b7631d90fa95b716dc56cc35322512b5e1a0820e958710fc2664ab38b321af2555c1c71eb52a9e31e911e8097012c75082971a212a6e1fa8e74952709b48bc404b8522012a548c32d13670d5c4d94a8781ca15724f2c65909d248fa4d9c1c724a91dd61978774916f09ac29c474d9fea1d3487d48b18bb617e2165c02b05951e6631c90608e63176c2db923e8e2b0f5c26f90aa85330bc413582988d5b41dc84781de8b7f16fc2ed85730856478ca2e46ab8c163fd2350c4e728b914e629290348a6f127432986768a4718b423444d78c2a187c23444679b6e37d429b8de4884b01fc98e9344872b1a2c36943258c6648e2187c5c523dd0a6e02180830536460a154c07f0bde0da412585af0edd07a6895832b20a10656336816f04ee0e6a0abc5b71f9504f6083828726dd046e010802924d503c606a8ac2817b0a0c05740b38cce3d5a025c2951a2d012689689c88077197c8d040318ae6176c2de864f1fea210c97d8a9b209648a200ac08b010a2b9c01d8af515b20f440f48afb15c610545798555002a2b74003841515e60df456d8af708f610944094015811600ec0428ad91756022c01d8adf15ce021456c81e915c62bd41e88afb082a2bcc2aa80070c3a168c2d5862b0a5a14bc08d91fd15c214dc00a87991f6e2bbc19389c9118603043628af11365005601d808b15ce021456c81e915c62b840ab800715ea0f4457d8adb01361054579837d0062009c02080150f424ab201dcae70126001c1c7803b150e523402681e917962e2c02485330a5a45545be8007071e16a42cd8b19250607748454049812600ec003853315ce14b48aa8b7d150e01347db8097071e523401c872f0e1a2f2ca598b18807700ec1e18714807710542cd8ae70076045c30b86a7000e0e3c31484690b521344154804d1f6e025c0f483d10a6614b48aa80390c3a14bc24c80490166012c5828b1f16122c2c58b85370aaa11ec55340b3817a2cd2025c039000e14b405887070e1a1e5c3c8804b14fa2a4c26f83948097001c1c793b5255a0c92024cb391702301c5908bd517de11ec14b873080772bf40268fb7012e2b9c0f483d10a6614b48aa8031007200ec00380270c3a168c291841513ca04f45f78b3917222d445c08ad706fa1e640ab8b210d8a2f6c35086ab0d5a065405987070e1a1e5c38f86d50e5e0eb402580491ece4a6423c84eb100614e4078830f0ddd065659085330a5a45545c082971ed62f5209ec53315ce14b48aa804d15fa105409e81e9000e18742d185ab0c56) (ReplayFast.packedGroup 6 0x439e1288e2905160d4486b8d651c620884873910f05cb199c13b82e4a21f2edc4868245025a435476050e79d82439636586d106964c340a88b8d0195435e06e91d3016d43560b780c9019e09f4227930d17be1b42869cceb0596353285ac027215142c602380eea13b0fc48e74e2da05e4b4a714ce2d1c5206ec0d68e309c5338b471481b11cc538b60d781bd037238b284dc2d30199423e09780ca85d70bac037508d837a1ba2845d3cd061a1c3c3c28332a10b0f1c83e44cb9cc23abc2fa8ebc85eb139c265843485930bd416480d90ced41fe2b993648e6f088c39b4eed88562392774d0e700c531ee06e86ea98cb3ba47768c7b07e23192776c3f307ea3bb2774cee918de0fdc7834801838e200283ac18d17352b8657083168c0f0cbc0e185c50c0e0c42830c56d13a90fe62dc87fd0f4a0fe486a85f6a0bb0f4428b5051839214b42e685b08eeb070c3ba433b8b8a4aa20bfc33b25fd05760ae817ea07b037c07180e519c540de44888a109d6224a81ac0170182020224bc0dd052a125a818c02324f140b6071902ca013026493444a788ee02642534fe18cf650da6d9c62f02cb05942d8465d8a4a09b4340865d272e2cfa460c163034922be64c8dbd04463712346c68d183e0234680468d811e025460c42898d1a22bc460416582ca076c00b828895173f1c0b09424917b070ca3c48af915e22d2459c1bd01c22a2c180475f954e1d7c79f48ad9b4a36cc2fa8db48d1b1a3445e84e511651a3627484e7115918162e38216847f08fc20985b08b0b1614302868d098d3f2e0a885189f8b18ec19693c09cef071c1ab8314920b159c2b691a512092cc63178b3108c12cfe2b4912a88df194c3f987e7224e155c2378672820f0a1c0838320855b18d43e687e70a7a19d40b482ef05592c0617886550ced20062ee880094ef16e4215914a927f1dbc1b485af07ca06649a248b984da14e2410c19f1ced1f863ee8fd501ee01a409147dda1ae11923d3c4ab14651d3e4ff84df13d109762ef85db127d072e0e59300801f021c0d9822504ba003c3a7471781364d5a377c71725611ab6010808d1ffd17e606c8ba488e3023c96e44358c9e139c3574381865a2cfa192c3190a6a0c9449586c728e6402448e4325863213cc2b986350c9e176c21a891d123219041928917200a0e3c5bf8b0123e64e6404a87e320963cac41390570cea03945c343258bb6193c18c84f30b6a214c4288fcf12361124255871b08c2248c1c788b916fe2c049cc80e50372489a18cc5f907020c9448f85730a6a11c427289190da2220c48d84490bd61ab492c8f77257e199448b890d12260d442e783dd0caa09c43778b7f277a0c62377c49b09fa13d491884930afa04bc70046ad864a247c2b983810d5a246c21a891d110649644868655257e0d9c48982711232112432083510b6a18d41eb842b09b61e9c1c790b1063319fc2b985b50c6a25fc53b8827104213043fe877725260c62356c4e50bf3247421acf5f12310e06192891f0da60e047d48f571236187c2728f4b12390e0649584e709d24eb2192c91f0ae618d429a832512521b4c1b0892b0c9e526c0188ff5093a242c42188411232246c0b7904b0fce11248914325923e15cc2da86350a6a14944298851123219047af891d0cfe11c436883250936128c24e891b089248c49fd89230afa0ea432885d9180e155c5ef87f10fe61fd413487e1101a1bbc8f4853d0bee17e41c08095085606cc8544325923e0c9436985730c6a1f7448d86530d5a2dfc48b838f0b9e0f7421a84068fbb247c19286d3123215cc95f83510fba136c48b934729564efc81847dd923e15cc2da85351f96245c21587dd0a1217643ed89230fce3f144bf4fcb8bd61a142e783dd17fe3c642d88fcb0af90c962b985b508e224a41928fa9123511c629a8471122e493448c45bf8c863e6a238c9210ae616d433f852507ae11c426f89191252073ca558fdf068a242c46489132256070c3f188012616176c49190c1125511c649085730b6a18d442988510b7e24a49228471106a20cc3fe87e71fc24024495864f1f9e4004458867512fe10b40d98a869fc310ac1929001206a246a2dfc9210ae618d47f0891f0d5a246c2df84e7206916fe31a8573123e1ab448d85bf206b3ea44954fe1924215cc7f08f1ca01317ac05990c11f521b0c48689232012246a818c3451192242c9b28912a01324942ec843f0ca619fc49085730c6a14941b0888306ce244c1388a77102a11cc3f885569f9f0f5c2ed8fcf20ad3f8649089250afa430449585db12321c6c7af924d1236247448b905707ae3f3e9ad88429f973f1c1df8e7502c24d027e2c6550ca624347e0ce7512353e362c68589289d3da641d890d06aa244a7b3c9f504a6245a7adc15b08ad1cde0d687369e5f020c81891c49cef179c99883bb00fe0da412781d503a24f1400f80c122751ade1ab91468d6b139c422913d0d6e291435a85e30d6619643ef8927133a3f8450c4b438696254a35bc5df0d6d201e80283c114b117963638ab31f1d0b7692c8e7711320dac33382b70bca46fc790924706a23cbc34582dd112a212c441888b1092071c44e889b0c66194c2db9129100e3d6c8279245168645b44464f5b8bba20d441990ff0fce095412b86750ce62d0607292a0900f222c2db9129110e18cc2b385730ac2))) (q (q (ReplayFast.packedGroup 6 0x6e414581cf01ba435c05b82b70e0e1c24817872717ba35346df82bd1bc61afc6c78bb902720a6c09c93151939073e98684f303720a2c67c8cd719d602440708ffb056e0af468e86bf19be033c0488139039e322a35fc1351fb90cd698684f303720d1c1458f79208e0cd406e90d7016e0adc383870923fe40bc393821b17ba353435f8d8f023a45bc3a8cc9d010e4a4235fc11718763f740998549a38a327219ac1b919ae33ac04880e11ff6053c15b872523fe40bc10d8335023a337c8b78a8919150cd67ee81170266308c8e28c8a820b061414581051bae344404880db05874b3c05b4105a1d20614161833502090bee06b81b905f6435c97a82c10e1236fc3938bdc866b035c0dc862d02de0a2c234822507920cd401190d725ea0b043868dbf1c762d3c721433599d634ac699850505f706e467c8ceb058244d2082c185020a047a0e7c22327e504160c28125051606e40c282c305f6037405b870f0ee20c0438690d7004643a413b862d0c422e343f2816f009e11a41128335212a2bbc09a80fb019a4c341db81cf0d8204121dbc6d30da24be423543359a9a35dc5a783c91afd0bee8748277171a335c0648cf904a204d40998d1d04422eda161c18521d209dc31082ab1f123d94112855e8537021c64e4225824a089408f41058caa05c408289cf1386271441289bc844b18b40b7804f08d20e0c98941858516061468881a90232045462c8da71d72023404d8045016a1c3437b92dd257a0fd475383c91d6106a6874862d0631061614581a9030a0adc13b90e9022a035c0dc90d705f6337c3b4809f0e262f1a0c2c1a90fca06141db834b02320454145822505364bd438787710e1a1bdc1a883470652035c0dc90d706020b0c15d854911c6182434085b70c660c4c348875510662be440b83348a930a2c0dc81a9030a0edc1a58119022a089414d825b05950cd608c834b18fe0b961ba86d28537035c0dc8c2319be34cc04f808d004200ac14d825303ca33d48ff8241191643e48e2429b811a45f469b4225844a4bd438787710e1a1bdc383871f01ae06e486b8301057e0b946d68c6105363b7c04681e525ba38841fa8f651db60cd428a901c876f061487482ab1f1218847b2855f0c5a0f148774335a1ae0c04a1982e4863305bc3ee42259a3a337c04f8750835306e40c2828b03520adc13b82b121d2056c1a381190302435c112429b98c21d546d6422582de2e3c5918cd7184634cc59382e125a204b464583a325c6118c1e78d2a835306143f281a9044a0a6a162cc2b0eaa3502112c11502320d2c0b7822501ba0a2c05b870d0dee0c6477191131b150a6e0b787e5044a037414580b70e1a008c0dc82ab058a47fc1208c910052021c7ff422596422c8c66b812f221d06a60dc8185044a037414580b70e1e1e143b8870d0dee1c1c38f90d706020a6c1a58119022a0b9418c901d1eca0ac4310827b0d7e17b40d443198da64c340a88515019e35fc6158d4125be361a172c1710d9631fc6da8045013603b214dc28b21d20aac162862d1eca35ac14d901d06ea1b4ca5582dfa4ba3de214dc171066a1a2c3658d8a844b09440b78cd71a3a2f6c6458225058a0d1c08c8c230536079467a91ff1ef2495c1d18548858b2e3415580cd1eca47fc1db9216830b061416f8e311a224bd4383902f05160b1475282e51d823af418c81151b4e3ae4651d2c508b10c66874862d06ea054a172c12b0262369ca178cb685bf061416f92f50e1e1dc404c80d704a238a43f2828b23aa0c0415b82bf058238e41728e53030a4bd438787850516328c8748e33063218b41298375072b0e5419c4ca39c9e0d2c08a86d31b324b147258c4782a2116625c88928633393c35d818525ea1c3c3c287e504a20a2c8748e330c5a0c641b883750da61a2c9df94ab08d60ce42d081e7049245bc62343758a2643ba18cc28b02a20dbc09588d30da6247c18c845924ba139451042e5856e0dd40b8810502a2271446984e91c9d0b7e6518cf9030a0944714828b05be0b9468e4ca3830a02e413b82e921d2199c1a586cb1a750b9616080d705160bec3b487330e261f945e38013013e063c66f821b02560dc216fc2c101ae0b7c17d42c5858a453216fc7690e660884a3780130ea106163f281851a22335c651818519ae2c8c59082df05ca439469d4ca399f22c8c590825117b6322c1118bb71a3a04bc06780c919460dd25dbc351057a09144864185a1ce0adc3f28251051606146b28e31176e08841a88bdb196e091404389132932049c6d3809b2522467c05a4bdb825a054c5dcd30d019d061687382b70046094471487e50516037405b87070e1e1c248178785177206145ed8d571ae232f41b88d8b1aae00b4128828b0d764474369868b277e52ac1a5846b1ad6168419c824903ce45bc615511d8a2a52446bf4cbd825604c46a0942f19212f6e88e86851c722f6c88f812d024e32f4a178dac830b1a1415b9435057a355c0c2911f819e0324651c66504fa44ba0c2c12d024e328c0c28d9897730adc3f2911f057a2ee4771cee306e9447e72990e51aad439e1288e290fca0a2c87390d7176d4476097911301920d2c5c65113825e033c98694389dc7054409786d11b152ee66b890e51dc52ede0b78bb717723a946b2812f05be443e1ba80cf0192199405342df825e05bc59382df25a1) (ReplayFast.packedGroup 6 0xa8c28c45498d1a307c6928cd50a92348238fc1850e3d1d4667b8d2519aa34842aac4770aaa285238fcd491bd237bc04c84772535132e66b8d2f19f2348c0d6847710ca132a35fc091012a37d2337c2d70199192605b840f01be360a2f9c4f30309152601084cb80562c0a18fc8ef04a62482189d313003e056c15942fb966601ca126c111063e3f5412641a99916010c611414f9ee6434a082d36100d23f52004c009020a17d40a781a905f63aca130c02f1ffd06a6004828b062609846898ebb0352046408a8c5b1b52023404d8045016a1c3437b92bd07923aa21bac8ed04a6247a189c00904c2344c1458dd91d76061427c8ebe8603140c0c24261829e09820c2c0db016e3e145ee414f82de2e3c00481050bea0944986814f1d662ebc685818502a20dd4289861f1d56132c9688d63053711d494b4185820a17d40048d0b09e60a2c6e89071039d053e98684f302de2e3c004814f02a214542888bbd1a2646c475a8ebf25a22bcc6b3414f89e6002414581850536053c6ec8d13039f036c5d6414f801204140c2829b039e0d2c279828b0a1e47ac0a742bb81be02dc818870d000a215a14dc091011a30ca0a7c1bb05360c040a780db01be374a0a7c021016e1c3438486f70e4e053c6ea8fff000a21e415d886a860300840dd8d0f1a1a338c81e8bdd245e1c9c002887910d6409415dc4df00c90a6e60d92b5186506160e7834709e6045c15d8dd91a2636a458f8cb9086e45ba08dc5f504a231bc7668b2911590026151811b0012061406e828b016e1c3c3b8870d0dee04140dd85f505360c043698f0718de0234356800510de21e4270806486030a2ca55834b08d6497487482ab0b320c043108648853705bc08c829a860351dc180411b82de2e3c004818501ba0a2c05b87110f7e04142fa84f30f1e046c189854909623c022a4c0dd051602dc38887bf09e61e3c0a8930d037617d40b783750a26189430f8c6725a202341658d78862704140c28009023605442fa82510232044c874862d06ea3c1c4568ca31e15046e06e828b016e1c443df84f30f1e0544986816f171e06ec28a851117fa46c487792d10c5a3614874811918ea023416540098012041408d82a306250cd6112812486273db417dc22503510afe1e784628237061406e828b016e1c443c487bf0e1a1bdc383871f001204140dd85f509e64c343c7811b1bde3db46f890eb057e0d2c18986cb023a30d404682fb08ba3794356800525790bee046816f171e06ec2fa8b8b05860af215fc5f521d22e3408f8ddb05f609dc06691d1010e352415f82c1193237846de824125550c4e1a381171b1a026c25c84e307de45bc8588c9885f706ec2fa90e9171a09dc06682bd8596352208dc18501ba0a2c05b87110f7e0414279878f261a00240dd85f5057a047417d90ef186e023406e80b70e1a435c16582b71a962f5408d813319350bee0dd850f187a023486b82cb056e353c161c0a501990af6279828b016e1c443c481bb039e0d1c08b82bb1c0637f46c8809b21d612e427183ef22de324c64f80870dd50aee2878b08830b061408285f503520d2c15186d31a590a8e1e78b08853743a413ec62d0fb909860e7822586961b4a0e7d0e90c5a09820c2c009020a17d414584f3030a051c6738d310a2a34920c2c1bb0ce23fe20a3c1470a22144c696414799ca143c67640098516024407082c3028e04140dd80910fca00240c2834b0da634d427c8d3880130d1c1a5832901c202440a281bb0be60a2c27988b317ba15cc33787270e521cac95a872d039e0474030822515ea00240b9422584fa1ba442e8879044a213a13ec85b10ee2134112c69103862faa0e7c0e109e62f7439390250e560244459867103763fec19485f501ce045c0e786ad04fa001442e887903c201941388ae0839f309460f850f1841051e0488105037643a415581470056089416585f5039d089613b862101c2051414584f3116608942b6922f10e2157c7c48562828f0384048828b0586051a13ec02101c202440dd8bdd0e4e48bc812800500c5051e08285f5171a43a43168277028e073e04881bb039e0612130c16f079211a20e7d0e90c5a05bc23483c91a4e13e4694418581c221bc436922e828f4c3487780cd19b2143c66a4105830a04140a38dd70122344406d828b016e1c24393814f09e60d2c3698ec0828f051c082834b030a0a2c0e782610da63822130c09101ae098404c9190839f051c06b80b9037204141a3834b030a1f940b7828b09e60bec0e78ceb21ae4bd415b82bf05761c1c3878de3205e1dc4180829b1b1e047413e821b04821d4214dc2b70652039c08b8c3b054647fc836829b1b710a8e6f1821b048215220e7c28b030a051c27982fb01ae02e40dc8105068e0d2c3f2816f01222f747fd87250e4e1ca415b82bf057640bc384876d016e0c0468e81cf19be0474151827da3fe0dc4158862d04fa09ec09d8469009a401c8b742a3843609045c88c8a839f347419480e7022e308c0e791ff20da33d414dc5b70c66079418988e2839f086c1208f2f1915051e082834b030a0a2c0e7829b01ba02dc38487270da6051c704429b830a04140e7834b04c31b4c69d41cf851613cc98681cf04fa0a8c14d827701ba03346a68d5304c22f7214dc1b919ae33ac0488ffb056e03320e7c1cf066a0ac20e7d30d09e6)) (q (ReplayFast.packedGroup 6 0x52ac92e806f003209f48ba41e7801e01040c282d900ce046404a828b21de46c423186490c5a1134227870705661c4c1e08301059606b419981e71c8d0cce9458b19056e38ec7c4855f1ec90c061e08d411b0e360c04d8501253635dc2398d8885b3019c6998cdf19ae0b6469785130da21b4c35493bf295645bc64584ef1a6d0b6666f85011a6e068e04f927080cf019c08c85130da21b4c0a98a63277e52ac23583b700de404424580170199061602082a300120a2c6d88d2b013602d438686f7030a31b40468b2916ea3b2c0f282a51c45061614582a31a5601046d8809b016a1c443df800f02323b2c0c28d7f01a6068c043825b2116331476d937f09e6144c77f92e71e11068e1518d2b001e01046d881851afe034c08c8ecb0516026c05a870f0f0a1c3401181a305b234ac87784630c5a113422782b3059606b472181e78626056c1d1806922e9068e01582591ffd061608c8ecb051634ac04d80b50e1e1e1403385130da6298c34581a31db5019e08c90ef2362113c224908f019605441db4041801e0a8c0b7811502262e3c02080670bea06ec6968c6f17f2023402182cb1b01010e96a8127014a010a033c16f171e0a2c63f8d3b011a3c3478e8ed7181a0fd40f380670dea1c2c20780b51b16025c96a812700872c9c0644041801e044c08a82a3029e01042fa80430602144c36986d1277e52ac0c28087011a054c0948c12830b49740dd85f5030a23bc2b98569059624044848c291af60fdca0283c11ae506160dd85f503090c0602180410bea003c0a78113022a0a8c14591eb21de113c1808039010e023412d80b7182631743878b5b02521e14088830b06650c060dd828b06020b2c15dcd79057630a2180c1bb030b0b2c61481e71ad1010e02081bb0bea003c0a78113022a0a8c1288d151a4e307c0f380430a261b4c36893bf2956497447785730ad2240448483f7280a0f0468f40438226307c0108cd50d1a118c69293230dea018c0218c87078204a42a484f302a50106007814f0226045415181850602010428986d3277e52ac1b680950596096477688ec86db35ac6c38c2b07ea079c47240418546003c1808185029e044c08a828b21de1924226844f0e1a1bdc1b6802b01320dec0208c7918e614041ca4041812a3ba4033804107ea0c4c16581ad1c950e5604c8c73253611d463e437b812a09649578c7303ce3b3a1b6c0951ad630ac0f3817a829f4b540a784490d060b92180c185022604540b78bf518da3b2c782814f011a079c6bf92f51dd21c3402086f700ce0fdc77387dd072e0b2c2278313035a390a0c2c113022a0944145868d184634cc68b8d2b03ce0fd403386f90df61e143d7818505b3144c1ca41859a6634bc2808430829f05bc5c792d5024e2c9c86a400f8546003c7b7828b029e06142fa8f07048b13e478541859e1a141478e414f9ede053c2fa81851a59053e7b781851a75003e007814f048a047a150c68523be1ae4053400f801e053c09282458696078e25886d282f730ac3808d86801f053c00482a302de045c0278b8f06020b642fa800f1a9217d467292f50e1a1e443838733037605bc1e283cb0fba0b2c6f48de5089a113c7ea8257161a0c4c0aa8569032236f2007c2a30bea2d7c6ed814f00120a2c57b817b1bc211242458b27054242546db813303c6003c64c417b854617d45af800904a205bc57b80a505864b24337827705a222bc12282b31faa249c0bd857312410b660b78b8f022e0b646a68ceb051652bc8a642d996d637741458af71bc612c416c844909162c9c15090951b7204cc0f1800f19390b6605282c305b21db2180c14f00120a8c1458091060217d40dd837b06da1f9416583c51ae90db608b816f19aa12c41b6855584fa0aca1b6c0d516360244027855519ee1bbc68d86d106da0c1a2aac16f02b6132e7ea87dc86db05bc5c781170d7202b4150844b21420db4a18437b8bea0244027811705460024145837b01b61f9405b83c50e123bcc77a872725d90dee0dd85f502de2e3c1458d151a4e2c6c69484f902961c9439387330e5a0dec224848b0f4e0a842b98cf303c605d21bdcaf71a362c6c05282c3259219bc15b82d1190e33dc7ea815523b90c060278117029e0024151828b06020dec2f984ca86f70244151828b1a56345c6998cd70a0a03545ee87250e4e40bc3c0837b0da61a2c9df94ab067245bc129807719150dee258814e86030244027830106f6132e36993bf295601ba1bdc28b09e6073a180c09102de2e3c6958d33164614140a587250f2e40bc180846d0892122c244862f1a464c4c1bd83ac86030294964866f1916457467c414f85460a2c0a78f6f06021dc469d414f829e04941a587690da5053e15182510516053c2658f6f115a155404885f5278634b22aacf6f01224f0c69d43018bea34b478083011e0d132e0a78769044a047a0a7c2a30516045c02790ef08c6113422783130782053c2fa84cb1ede34b43f28ef68997053c2fa90ef089246c423183c10ac6113c3b482a300120a2c3b687510e3e132c3f28d491b7a15546f747e5804606ec04880db22b5132e6058ef0829f0a8c145814f1a761dc47b7414f85461afc87784492362118c1e0844f0ed20024145876d029e132c3b8c1850ee214142838f108ee33c142818efe899734ac699850509951db684d83b68ed3) (ReplayFast.packedGroup 6 0x315a021c077003202d4091826702de2e3c00482df029e2e9c02142df801201dc133800f003202d409182df02de0a2c180812b05ca0dec1f68338880b020c0478caa86f710141bd8707191a329c654871315e10fb618386d308d64044a10437b87da101219cc37b0dea1c2c97a8d608603054c03b42df82de2e3c62a8aeb18ae010c19a81b1036e311461f82df0da502d603b8267003205bc5c780090516045405a84f3261a054425890ef08c646c431283c125a20c04242870d0dee103c23b8c95195632bc1fa833888ef1c1c389808308ee356c7408b191cf9103e279840e894f340c6808d050a020c0205ac0770032099c05a4485a5ea02dc06f8d5c88ef1c3437b8707205e4bcc8af8da0816b04541a5800908ee003c004828b044a02d223bc6d318ad11c66818cdb19a2068c683440f985a313c62981a3184d0b966808d0507ea0b92202d2f5016e03746ac43ed9c5a1c1a05ac8ad1a12026c05a870d0dee0dea19ac33518310dee65a8e8925e63a5a19cd2f108e232aa19acc11189a309c04482ca80330a8c03b8119066a00640aa433580ee046419c84b121de118c3168334867301dc1338113001e002414586d3115a342404d80b50e0e40bc744934d19690cd61d1839f264a45d215dc2bb0116024c62642bb9862023c6e241818972138a0a3c50f0da501de15d800f00120ce4092811d06f6060419a83cf00ee099c684828b1d12373c6b08093028e103a03bc055067a02949648133091601da130c2611cf906a61658d44828f1c3406d8e9b18ae358401591c315ea06f470a82a51cc901de088844b07da134203acd051a0230646708c83000b0fd48bf40018002051c60a8c8125c633a2000c39509e6052439287270e5240bc8128075000a00040d48077211a321203ac075181e321c9708c88872b038406a8cd286730aec004828b04ce0dec1ca818122de0fbc1e78e891b9e342474b80db016e141419c4181857600241bd839504ce0a2c1e78180872b08941ca4397872e3a4c27f8e82872f141427c8e84872b1b4c9df906886f712c415d436da2c2325c655433391160d5445043019a0a340460c83f506010aee8778449089e003c004828b06660db415d82671b9e3a446848e971d36036c28180b714661c3483785730e5e0a941838e15056e4a64717866f229a35821b6c3330a350ce638591c886670aec112831988721462180cd031a021a346688bab19fd0b9660c92d719050b1644e8573112d0aee231839f20d109f66cd8d9f1b2e336c6ce8d3d185a00b40d780991675088e2ff857f0bf9079e4ce8a5113ee273451389270fde137c26641819b9e3a5c0c081e58a0a3a220c2cf692755060665a8dcf1a1202140e741759cfe34246b092c11d3105664f784df143d046e26e8f1a817f3d9c472406f84a6249a033c513024901660ea8059049101060438c9880130024007c3cd23e90026128828b00120a8c0208067115a003c03785f51a5a31bc04d808d016a1c3437b811b16ea0a94712406f851631fc69d808d013602d438686f716ea2ca40f28e27054a3b5a007c2a30082094403388ad001e0a2c08c806f0bea06ec6968ecd0046026c05a870d017e36040698159078a3bdc130808704b6422c6638edd09624dfa0acc06f0bea019c1518d2d017e36040158023001e04640dd804104a222b4004828b21de118c780862d0f860acc043825704b6331c1e08b5b1dee3f5425383a302ee0c1c4648573120902fe03785f500ce0a8c0208251115a003c08c8ecd0012056454f83c50632440c76e8ef70c3e12141868e450ac602fa0acd0ef08c6113c22480cb025a0f0420f415582de1552037c06f05160a8c0338d3b00820944456809b016a1c343c881551e3a0f141e58ef90cd23bba0aac2a300ce3c32037c28b0546019c69d804104a222b404d80b50e221efc23183c100de3c3478e8f171df2362c28080df174901be004800f023243bc31680670892113c231828b054634ec0208251115a026c05a87070e660334065866f07460adc0968e45020a45d466681ad044605540c7406780ce0614007800900820a8c145812306960d1c15282e508960c0419981230be206ec2fa806f03024bd4386872f01a600ac19482cb0d5a096c6178c6918821824475817502b212fc5cf4181805606ec128868d19ba307c6928cf3004203640f28be680df06ec66a8c291aa202340f282ba80cf003c0b7811904fa05bc0078b8f00ce04640c281bb0bea0104151828b21de118c312862d05660f04162801900de008c06992f50e1a06047648daf1de20984043825b211633040f38ed883034bd438887bf01a61b4c27984a508ee11d477a406f823243bc31682b30032337469283390da500669df94ab24ba01bc00c8180867313cc0d18d28858b003c231811921de18b415983c10c4a05bc5c781bb0bea0104151828b19aa34fc6b48d791aea008c06f931f005e1c3c38486e50f0a021c12d83392116323c3458d6f03cf2d6c0988fd5080a0e8c1cf81770baa3a820c2c1e7030a003c00480410516048c1a582a505ca0c0416283338a261b4a162c0950666192438686f7058a0b2c0d982591b2a1d5462142c5858a30ac0f28d52866702546118d3319ae33d469783f5005606cc0f280d91e490c06227844901960b660a886d283cf003c0b7811903ce09f628986d3277e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc746f98d4908f625ba104c3c109ad07d610481f502b64522304c3dd26c517fe0458c6c800b308c6998c8b000a34aa2d3c59f21e9057e7028c3b1bea38040af8dec8ac716642d342b59faa158a152c637102a0ad200cc2a5003117f66c78df51c0232742778e048be70fc46f691cf1b1d17c60e192728aef15dc47a45ad8b6a18d4912897e8aff0c94490457791ae05c4471406f80de23d22b1c6451e7a007a2aac33111c915462f682488997383472a829519f901de025807719e9003e265800f0a26054a2a4c4db145114ce4b3895b09ba2572291c98d08562652271c9410662235a105d03b22e107de10581f68427167c10944cd8b6e16d451f44cb801e0f2c26b8bbb02622a12234c9cd148a2674493835323c105567308d9b194e13bc72f40e181b603840aa433581b603846854291872a34aa007c00f09620cd41e584cb08920a4423444cb88420a84148c6410da5078e14881e31a2a0a5470d433587960cd223bd3f901f204fa18ec31d19c9113e4a1894112ae25544858ae312890a460f18293052233ca225c5b7246609f21cbd22327362b2a18ecdd1052a36da189c9f9085628d213ec63b209d078e70b8d0b052e3a72014c02f005a00a4650400f80120c24007415f9a9a0fd423b400f8796003c19a414f87a641f2056c3951be9003e258800e8043008c0138021183900d6972815f04f9003e00783cb029e1ae435d81e30d0a00240928421023a0c74369864129561a6c23480ad249e0f3c02d844908960444204803506de0c4c227839688e303e407a834f02f2007a15dc2bb08e1006600c8ccf01ae338a1cac395250a28f2007c0090612003a253c1a71c5111de23d87a8835306ec0d4400b87ee002a007c4b1001d0aee04882ba88e30aec04a808d1869003e1e7800e804b008c0128021182d053e36994ab04cd003e2388477237e15f40f186d32956099c1e5800f295646fc2be84d70d8a17b41cb8375063e0e54242400f894e003c2fa8de5186a3524046814e890b121478484f91e0911de0f186d308ee0d1409244a99106094c44040bf89b602fa1cbc40915360e5c4f7400f9efa0aec0078dc0894f37346f38c3b1a9a1afc0a7448589fe141478c44778da6190435c86bb03c61a140928b8f023a1a6c056805b079611a42258111026e2eea238c4b108e1079e50c8a27087e079a238c64507963e2c2a8444f86ea11368b4844d04a6239447a8a9911d10c4e189837522d211341298eed115d113648d89171532249a207c40f118a15b446144218c2e2e3a1f6c8a507da22d2207c573118d101630d852287db137c45f43b789b6138445d42fb808e0bea1cfc0af1f6d0e562b9926e86f70dac92c928086db112423441e383c617ac1aec3dd1541078e5dd916f2956078a19ccdc90bea380219ac4d715090c4e6e08d451b7624bc670417782ee05fa15ec163003d05de7be817705790c06049922e820b00ac08242e58122024c74342df81220db2159d1bf0bda0dac844417f82fe3392020c04106d90ac60488b78854b036c1ca424d852a435a020c0950081002e00582a5056106ee0dd81b30372093470c414f9efa0acc06b814f079e3742159c02b15ce0ac41e78df08563009c37486f507ee4af400890a882b3056451a400f9862370c6a2800f1b890a9637a91c6835309340d442a3805e00ac6bb427d8a6618ba126d2531c5106a60da81bd1c2505fe67085f519d505de86985f50351055667d85f51a21053e6e085f51bad0416017802d1aa902d605a8d11036e33ba05ac1b5037a33d203bce190526387202ad2d322be30b201ac055026e044200cc0dd01b6034c6a3400f81ae2b9a004c2a3006a003c00c834703ba002414580b521de118c03b862d0892048c15992d502ee0f040aa8105029e129c20284850e1a1bdc8cc8fd4820b00641a380b521de18b4159817702aa118c01a90e900ee04141e08151024646c48f5816f04ca0c1c0bf85ad084105565ad8fd4820b05dc1a3816f0fc2054a05ac4b1006a00641a3816f02a602d40bb87e0816b0d1c0aa407780d20d1c877844d089e0c4c082403580320d1c092806902de05540bb84ca8033006416f8b08803301dc00c80090516099c16f80351a12145c7448e971d22140406f80b70e22054c3df812d094a010e74c84751ac100d616f90ef0892113c31686252362118c8f5826700ee0064007816f171e002405a815125a20c041e083a3006a2d6c09190e901020444126835d060d00d6279828b022a103c2388043090a1c3437b827d054a0ce496e82e5066a0fd401a803d1d2a2bd4708427d8516121438686f705623de4714827d05964b7419a8d5a8673364c6d18d3d253e367a19ac2cb07ea357a180c2df08c600641cf916e816b0b7c8d8807700324dfc05a42e59d0e383c6ad929f1d01010e04780431b390b7e1338077003200240b783c50fba12c430f8153026204b40ba80b5844a0eda021c0450072023c7418d5b1cfa1c647424019854601dc1338019001e002414580b50246010c877844925aa053c16f84051a0634046828c830a020fd481392f285bf002420290ef08924b54007828b090a1c1c388902f0f7e4b4c6568cab196632bc64680df0a020b2c2bb84a8829f306462a8c51189a313c19a84850a02037c2bb90388087006405a812300ee099c0048043261a019c96a8d090672) (ReplayFast.packedGroup 6 0x6941e78077177601fc08e8131025a0f4c05d80bf266e019c10441a5846e069411f811c81c30384242922e847f045c2568bbb025208fc1e783cb08120f4c63280bb00be07ec27c8a5a84c312245d942479ac2234c684423f977604dc11bd2bf0da108d620f824720a9084e34c86d2841b003c368420b8ba6084c20642099cca34247398b491ac1081e99b806d0de507967448da51b9e34240f2809b0403024c94a41ff8a0a52d20fdcf0b234e3a620e5d1fb0a7906a60d48f0318ee0fcc77540e181c20cd20dbcfa51f5e22c20d4c1a918c60fc463541a987ea0fdc772417593e215a44f94141a26243249b84105a5720eec15e40b58b6a16ec47740b3911622044439365112d02be0b48afc80f71a8c3528615156500061e7800080eb247426f89288003000403a851d09660f2c26b8f5680eb01ec00080750166033a03acfe5025e1b0430a815100ea12ca03dc141015e06a405a80011eae01ec0828403086e135c25941058a3a07ec53d407b816a06a405783cf00023d5c30f8f4b0a3a4ebc1e9916f01764cdc03d40af815e06a40a983c514b102be05a8001023202bc7ab80b30c4206ec18240af8352054c2888001020a0f140d480b5023200047ab86210c3e044c05781530a2243049d7916f258606dc12085eb083a0f4c1f288ad021a072c04d81751c8a0e5476b8ec117ca362a0fdc209096502b628e80ad22a60dd20fcc089012a32d20fac08b00c9078e1e08f2c836f17ac1e793af01020fa48c3414180024b0c1e781b680af08fc02b41118c82179430f94a0816b00041e780b5020b09940db9072816b06a41e2800107a60f3c34280b5021a4b0c2f593af01662a8406783070b3e0fa41f380571fee09040828e290282025c04c809b0222350a0a0c141021a078c0f3c08d011e3a220f1c2cb18f6359a0d4c0010352078c0ff84b283c706a40a884b283770c1c15741a980023d5c30f86150fb906961e78131275d05fe0ae85b081af0e5406b417b8a9227e20bbca0b02bf13744ff40878ba607e42d8404185be010200cce830032021c661414791da0cc44a6401980323a0a0a0cc5718fe17d4637410d9a1234ec2fa8d2c81af25144f889bd26ca2392066c74f141502fe37980bb9e0e3a5c2fa8f1c816b0f4c298407b87da0edc45384dd1145019e1ba80bf22d1017e7b78dce8003003c000888e806b312496b8ca68003000405a8137001e01ec0a393ae800302d407c800f00f649642f580010d8a1b4c1e983070c2a1884287826700be419c08b83a1055e061c01a894680bf003c03d86d30a1e019c92c80b50586050403f91bf01f603e4073849b024a01dc194805e816b003c05a850f096502d600084670bd64ebc1ae916e815b0dd483684dd22d101ee36384b280ef0f2c2044075819a02a43ee4021827601ec010862f262e16c2033c513096500d601a81e280bf079c5028a0b0e9e3e4a00ccd7b1d5a38fc66180d7003101761e58024806b0d3c01a85f500ed012e1f1805e806b082c26540258b3616a420340218c5618a41cf4001879e008401283d30001009618383c506f6107a000c00f0966144c1e7800100ce00948d693af04824aac08f4025806a003c1e780210002126c1ca93af14120dec02e802502d2012c155894680cf00d40078001093646fc54283950c42193450482af004a012c4a34035801e12cc28980010bd6047c01a83cf275e04dc447405d8ca6195432889a8806b1b1430a83cb199100962d68a028043000403381ba80330b0439b4005846a0992000c0010b520f14002850f23750016000800f07a600141e7820121b616a4314806d09a21bcc5ae40058002168c30e86c5078a16a41a3883104ca08ec0864001815a045c1e9800104ca00148d68235237d00160dd80ad068e0c2400081fb04ca0dac16183cb279e144c00c850f09e607741ca83c502be099420f8237020a001404985fe800b00949178149016a1c9c81292cd02f635fa000c0010bd62a82000c347061202b400781bb068e144c28782bb07960084109803522721a140bb805d280a46b420c81f5012e00040bf80048003144c00c850f0002086c8ff82b7057613cc0a4817f0e4a01d438985f501763352000c5130a1e0aec000817f89e64a5202ec1bb0a1e144c15d83cb015a003c1a383410042084c01a913903ba0f9c15d8177003201742d7859f004213cc34281110156006c9728615150a05fc7b283711c52086c2a8841b020a0524180872b056209820bfc36b24c100d62d285130a1e3c841618307006a198c8d693f723fd00d627980190d8e03ec2d28f2102ee052439480f5071616bc2cf86851eca05fc32580350d72050420d862482ff16947908f6509e60524394805d0d8e11c41c38624815b0f4c233820d040e08040dd86c70a26143c279800f068e15341e5864b0542198c3338395060e06a467883c50546033400d81a5015a0b940bf922f01c2036c148417f805e00b471d40ad82fe0ce40568dd71bce363c6f680dd21390a8e67882a28543003c2a683cb0d8e192c54286bb054233c4289850f09e60f148598309072a06a4151c019063a0b940a4872905461ba218ec01902fe0c7419c85f31bcd15361e5854c8c4b38a408286e888cf06ec289811c836f06dc13241bb801e12ca0dbc23b275d06a60d481bb1c1606dc7314339867237c218ec4671bd2)) (q (ReplayFast.packedGroup 6 0x23a8c64f241e19da397c72f27551d3638089448def29444ab82f1133d13c627886f70fa51c6638c83c52875125624a873787821182386ca330e1a2532397c64f0cb626720fec64f0cb607f238fc06f14951c6630a86190925097612e8fc90cae503a389c90d20f6249a0fec6571371059e0fe800502cd1c3e31d90cc8b97436c2e5470d85e22652383c9cd05e2260a380c9f705e226322e5c1cd0ba2158c2d385b082ff061c2e5817e8df71b4c96146f78e064b4a2a5c16d0b8207ba05ec0c1017911460b4854a847b0d5c11e84508deb039c1ea92da8ddf290c0c689248dd310fc2728b808d8b139434646bf8c6e2c0235dc67d0bc607047e146b78c9e18cc3a646b1a2d228920e5c5b503950e1e21f83868d5b27d4a2e89f68d47251c50482f1131d1a66a2e8a2728b6517450c431f80de47cc18f469582aa396a334cf6711fd17d62b685f4859b286c9b38957133e28a45238a51087e15b433f852717c109ae0c683590bbe149c13586590cd2205495d876308f60b32346c94b13260bc451346078cb2181a343c661116d08ee33593e525720eec11d466f8c6643ea334c5e306b209ac882946c8c0f196c303464b925620844d046498afe249231fc253123515fe2bf89268c57070c0e388ca8b5b15cc2d642038a4e080a313c1c706ae1ac2084c1091051189620391da8c0f193c4d545ff8c6627622abc651084b17642b693d10aae06241d484248bfb0d544c942a584da0a92147c7e70c6e16d42b9828f0a710b1e13582c68beb51849c281a485734f2415c846e888314a422090328be74e142fb45e58ae644aa2ebced11ada11d476a45318c3a14c22c2c35728ae39da0a0c63b1fc1042e08581408aa31984138903286eb0dd451840ab86ae02ac40c454d8b460f0c2134549938a28dc1ab891e88e32af4519446788ce13d4238443b872a28ec21d8a4a8a63185c31586291661129e2538a568a0f227c4488893111a3ee444344d793a613844ed44cf9102227c1988886899741440e49262833301349408199003d012e0ea804a88e311c474942af84ee0aba259c5b72221129e24e8a60890f221c44f832d1115121642087e71086412c2b98b890c5a448a241c57317110ffe31d826d07fd03c604980f088e33a342818dca82bb493c0ae934488cf3a4c74584fd1b91106e63b8c7109fa30e2079c0f32241103e38580b0880f187c23043f382de48221f6c931093a24b21f1c5b100a63e421dbc5a104910e8631a8674873f25942b58960870f176c7ac84ce863b1494340826d272e3cfa18dc31b0639043e0878f2686bb17441ae437b8d0222e219cc33913f90dc64a5907712890d7636886a48673127450442fd91ce0cbc4df42e585ca0bf219ac7770dba181a18ec31d066a13f427f8efa863b37e46ff84fb1be10c6e18e831a866b3c0c2838f0e86370c6c5968dfa863b13d427c84f71bdd0c6e28185051df90bf67018f1309fa3c6a17dc08505f50b9617282fc8603252c19888ea85fb381c2818f1485db14942da883c85cb13d427c8dfc85c7252c0048a2485bf28d44e2832d12990b2e4ca817113890af6525899b05e2254a15dc8891656222a158d3ab1386264c14e8a2685572b1c4f1829d136108d6243823485472a0c26d8a608543031c1b482e28523210c82582618bae3cfa123d2051e8644f20bdc17b09ba13844f64245939605c44cd423d8efe4c0a11dc19d003d08de1b182628467139c78d4225a40a23aa109c6950b0a1a4a101c67d0cae427c80541fb93960d5c49240ab9e861ada010c0ab0042080c05585a90b360f3c003838f080e50e4296852f0d9e2fdc0fd94548407436c1334165a93a1a7a08ecb13146d02ae0558021069a099a055c4ad01564afc367822502a60f3c0b240ab895a08941e7802104661b3c35d80ab209208ec10140ab879e089411986cf0cca1a1435d82130042054c9288423046a3dac18d80ab023908ce0a9816582ca22a2112c021177601fc13241fba51e10ac0ba4165a2a605941228df682cb13dc2828e06817708cc11e85b080bf40ac804405d89fe0522014c62702c900861e784ad005200840a983d30176017c0fd84f9115100a636892bf00ba0894369834d068a00841a8852f0a5a00a202ecf4d0042054c11b86d1079e1aec10986d30d361a14332834d00420d14880811d00ba3a8211fc085029108363198fb28413024c5b742078bb62f2a0f2c62d05d906962dd8c4a829f06d458b413b82664362086c5dd21fd038631f8f1e817f201417e40318c6e00c2059c5d91f2902b6343935e8053103c0594021895a00a40108bbb0252136408c83d306120f3c1e582250696102405f4029815a008423683d306120f3c145830700be031c1238091005102b601086d306960c2203bcb2511a62cf2014c05f017604340fd84f9039d0086256807702320f3c010802907a602ea014c02101c208fc1e7802900ee1364103807f015a0792014c077023200a2070c077023201dc01481a50b9e0f3c02ec3dd0796101a014c23f04c204ea010c6d3041a0f3c34c869b0d0601dc08c823f0da219949fb8029034a01741ee91bb247617ac043848909060082014c6d10cca4fdc354823f00ee04641e7813b27ea12241e994050796053c25381a700520e542fe80e1090a21fa070c04101c217f20d2c34d22dd01de256823f09b2) (ReplayFast.packedGroup 6 0x16144ab8829a01e255240dc9450dea11244a4844f0b0a054436590828deb16144ab81510dea2564414895512a616dc00785190852113c4a494011036242c4a085f3246225422f9c5dd0ada17cca30444fa36e252c21f81511052254c0078519085216144ab89550c66496421b8941128a137c9228f61057220d407389510f4a46fc851836706de01848cb844e905305447b189750002254a37ac95512a616144ab86330c9e1aa48db894b02a216dc2ed86cb0dea210441f88290fce1b742b99245129e42e44a24829908621043fe87e70bee479c33946f582a2516c4ba89488b0b05444a384b12956254c46885bb107a256433e85db12aa146421486f524ba2cd42c28329128625440e194710a4e15b44a0900116ae202c40489491e623cac1ea945b1f56252a37ac9470962054428c895512a610dc414458592aa251c4a984b1107a25642ed94ab11a216ec92e8b350652250ca3889411042242c41885850a0a1bd44a5483d8d8e3d8a418c32912a623442dd890b04c616142828253272520a64a2894f1ebe1904258894b022225647e790ed1291209632d94a4831306240c68fc7159d05de0bb8a00903335f475782c11c8120562f594811e95029e05380c8900b3ea4000851a8fff0f0ca0246178892190430b47efa1223ce479d47e586562a4a3f0c2f90ab91ab691d83670c420d1490a4485a4ba163c47744438d8e46ba15ac88d27ce27b2055c48513d6196435489f713d2190415a89ef284213a4194834b068a25144de863704da02ac4468917088620844f94443840610f421f8a96856b121415a941b11190ad64f489f5001225144f5848513ee52ac472885f0d0626f4a24835106ae245c446844313e217240a8937702ba17bc02d80f526d20ad2221c26d065619642b9816d03d218345c28b970b5a06e412d8442890b27ac32c86a913ee26340b889bd28c627b427589e90d5227dc0b889bd068a1904a55846b24ba23942d989f113ea1ab424291f112891f0e319864f282514b622485aa89931944296447f8a4a15cc3ff40f18f921b7c3d984c90a161424078847e8f5f3d7c4c947a98cb2415c275843f1e8119ae33592b8859f0b3c18247919e8e41042f2478581121e6a06cc0d9231d1e0690289d08eff0cb44a5477582de49f23b8c0f927b517f62fe89c28edb0d5c48e475b8e2a27022d1c5a313f911562f390c324620efc8bb845507c91c5e32a91368093159c2b680488d4f16e42e388f28cbb3e94a0c89248c7f11249fd463d913222240c688828c5f50544044007800e36ca0bfc00702fd189600386248c53001c73343f3800e0fca0fbc00703ed02ee00380ba85d7001c1754029800e00a2043c007010d015e003805680b3001c02c4627800e4b42311c007164d1876003875a83e3001c0f842d1800e0b4230bc00717bd065600381948c17001c7a84601800e433a1cdc0070735016e003805a8b8b001c8d54243800e090a029c00700a5105e0038416859f001c16740a7800e029a2d8c0070b6116ae003862e8b53063471b45a39412263c15c8a04845b094c116444388864aba2cdc91d06b2264a2c5c5df0ad627522c1c63b0c72253a2a6cf9308e614ba298c63321f620cc3f388350ffa16dc7c98b9b01664e849e4802d035a10b454342b98c6643ec41987e70cf617642b682b9173514be32885d928bd14b6293856d054914568d289c88a2718fc474438789d60e1a1ffc32d07fd14162f18626847b178c11e44678936119a18ec63d0639079630f81e489a314440a9449789be3e9c7fa860107ae182c2c184c6859319541644421854650721f1c63d0cb90a8e2c58f8c820b1884082417b8b8a1dd2012c1b5092d00560da8716800f00943118531000e00542cd86170b560a8c1f186a716aa04540bd815287c71e4400386d285472b445fd861d0c4614c40038bf30a022802012c5a30b522a82003c015000e009430e82a30c52188c298861d004a001c56883e315f60fdc4f443e38c4614c400a8b55004a1dfc30e4025802a001c1c780250a2a14443c842a38a2614442a687c2802b001c1c784d1002a0f3c012401587c6005428284210a5a14bc151876c8a0b10841f184d1002a0f4c5b48505079e2fca282c00707e2141452d43e38842134400a852d0a5e0f4c600876d079e0f8a268c6230a6216ac26842a38ee2136c151934914fa15ac53f42a3a6920a8a268cad10c4614c400a8b690f02280200ac4f30c4614b429784d1174615f43c2850f0a6216ac5b483c317f600546038bef0f4f11cc81647858f52001c1c780250a5e14b42be86230a621e9c3148bf307e227a2314c6230a6216aa268c4d10f5e143c314861729421e123e1ca6d28a91ebe26887a9878a29ba3b8c52d0a5e297230ec52f0a5a15f4600852d0a5e10ea268c52f0a5a15f4311853109e6001c3b887a70b562fec28c8c0707862fbc268837d08e60fbc65f44d1980e16a431484d117f6188c298861d091e2fbc2398a5714ea137c53c47a78a5e14b42be86230a6216ac60047918c4614c43c2d4550b5714b42978a5f0a5a14bc546430f865e0c3a2a6c3f117ed05ee2d485ab20be3edc58a854c82b305ec0ac47819802140c5fd477fa69203323b8cb1d160d0f8e5ff8bf109fe2d920fbc1f707c51db65388a328ed33f5423244a98952226a3b1c887113a0bc444447558042))) (q (q (ReplayFast.packedGroup 6 0x73c4e784dd041a3d7c4e1422189ba1ba210cc65f031a156a106c4d7276e275a0fcc1f9039e00244df4209a7ce27fa100c1cf139d07e60e789cf039e07e44e490c10da649640e791bf06a2260c2c289cd0c760b1c419827d207606848b689c3248a26f20fcc1cf24b217ac1008ff328021b4c4c189cd128615b431985d905e207e420584ab1229080692c8983000217644e6856d128607e62db9493104e1ff42fb84291f9627120f3c32d1731076621287f3101a01fc0ec93a1037e50fa0ecc5270bb215b421287f10fe63cc440683d51109062e2b685dd000216dc31981d9173643ec1068f93005a08840c5883304ae127456f87e710b22d049e441d98c3e185426e8f4b08ca26920a1c27106a6071c2ee94690ada51840c680e723c21fdc05c86e10462050a0e7c1cf06ce076437d85eb20f20f149f541d986ce0b6496141cfa476187c30a81cf03b205443ee8a0083b30d9c23b41cf86ce13cc37d41ab929226441788a1883434f9c243418f8a8616aa079c9470d9a018e24389470b0a0b7c4a18063129250e44ab901909ce255c26e85851fad018e03182df0b0a121a031c95722e61394079894f0c723eb44a285d300da468c214806281e745cc4ab84e5030220a45f4406389ca137425a81a1093e251c0c787d90a1a03cc31c8063129d03ce27284dd096a06844a3818f0fb214340a2849f093607747d6894501e601b420d4063928e139426e843f096a077429a818117d20dc42e187a30f8e3e0c04587a50e4e4c44812878d00c600441c9418180da06020c7cfbf0dba0dc4865806d031d068626e8aaf0a1225143ec806d0dba432c4a3818f929e06061d2860882972e7410b41298ef6210c8b1411789ce1f1c42186ab098d03be3bd877901db1fd43f389d481ab0ca42a040cf8c82059400790ec80fb014c03e40b1868a4c12053c449092902668798fc7121e09ec0d0406b814e122c067405f8c8e1a42025c06b009501561eb8386808718542034013a0da00360098dcf001a02c2009c00d002620c444a400d80aa026438e87bf00be3a440218dcf001a358406a8e970a06129204cc00d01de358202ac00d1ac2017c02a8e9080bf017c02188311b9d017e427800d1ac2342404c80430402373a006cd091d32010c6e7800d00be03b474884fd029503b602188571b9d017e006804325fa373a006c727001a32d40998da5008606ac6e7400d8086373c684805f0e4e1c24392902f266a00349a5884e801b03b46d28043001903b668480431b9e036c17d405f8086373c04292fc80873a640218d6100be3a440768da5079e0f147448e7f079611ec73d82d50f161f449778e9681df204c68440ed9a1204a465a80ed1d1207e402f8e91008635845a583c51cfd03b602f83cf1d21017e021805f1ac100360068dce810700bc013922e80ab11d474c40438026298c00994b9196a342473980430162049c6d28e990136011c02a8e69061a03b439087230e161c0c5c98e6522be00e49e6828b060501566d280470136046462b8e97010612e407787230e060152021c013008602de093815280e7083c2b185a70995010e038801300e6010c13f832103ae0c9c2d085af03b202c40608fd1003e4c741c181191ea63a5c20681588163004c0a940738026054c7398013018e3a649638073142228dc2759375143d01ce0398a1d09ca4dd4515407389d20d5c154891a8087004c44589c5018e3a6496389c109d2274200dc59b1455004e009801b1d22037c684401b8026006c0a88e9700e6369474c84b90086358427980b108da122473f84ed0fa21e2c97483cb1cf502c60398e971b4a3a6425c80431ac2027e06580a909a6224a039c0130086358404f80b11b9e342406f8e910912144403940b1909a004a04fc0431ac2004c96a801b909a373a009c0131d220f3c00d851c80e71df420f401b80263a4425780131d223a642888e890086358474b92d51b4a12e4684809b00e6032c00d8457112501ce0968cb503f2011c10c80728027342424d851b013e126c0218d6109e63a6428b905d1d3602dc236929d094a36943de87b7014a2bdc09387390e1203245a88e73056e38bc0d880b10026063c8ee821b213232d205bc0431ac213cc96a8da5253a11cc1e18e7e813f399404f931f1b4a036405b8293022a39a206cc49b0a35027e73284f30e221efc3c7809f07a23a6a04fc49b0a2d010e0218d091d2e034c0e78da5013e02c4388878901b23a242798e99252e060423d83f1022e39fa0e7c0d91d1213cc0898c5703ce342406980991d2e0fd421887ab0161045e1e08e7a81b33a642888e9100bf11d406c8d088087373c74c851d008632d408b84f30296017c684411788f6217a021ce97010a4d3c684400d9d2e3a4428180e31a12045c65a8085252a010c0068e8904123a6208bc1331d320a6c6b040439d223a5c07c80431a12045c73480f70a0605140e7828b052e385428d8f710d4a0b7a021ce971d22140c0718c5701160524392902f008617e49698cb48bf31ca43dc81331ac217e442fc4151cfd010e74880e31d2e140c04581490e4e409474492f3205a32d4099804290af024c427c3cf1d11213606d8d0890633a6427c8e969037206c23a902c903713fc27e8eaa81fb0a1c07e90908deb3f8c34485c504c916164a3844f903646dc4a586f508922524227895909d6) (ReplayFast.packedGroup 6 0x1a3425b8f3081df2a141a8803b27ee17ac7e98087000e232447188e7268e0ca4814905311e21de416393bf11a1021e47a803b01e64fdc38f8a8506a217ac7e980870b9e1a141ee85b1037e16ec52289cd124e04343bd920501dd03ce0438663148903be9df8954810f23d401d93bf12aa1ab49f38007144e273419580ef06de021a077d3bf12aa17ac34292bf143210fc1f18a3d02fe2822043c9270e3e2aaa003c007010e00ec9fb86630c9a18541b792590bd64f9c35690dd01de262c4c288d50cfe03ca077c087007603bc003940127ee198c326836f24b217ac4ce868127ce03cc46d88dd11c2127454c843f11b213249df88ce81e716ec14b40ef800e021c01d844327ee198c326836f24b217ac3568987146628044d78681295607642dd88de80a31274272907709b61f143e087b10fae408c23e4007a4b2266c01d925901de1b1c4ca803b01de1b1c028800724b217ac4ce890d131a250429185dd0b724f9c4c9867f07ae136c54c8991257e3ddc1a88983038e11fc4cb83f90ef6481446b94ab131d03be02892591f5200040c6899d13224f9c0794051810e496413d4007800e021c0008051007649649db883d140203bc13181e283cf03e47a940ef831643741a6806d078218547968a85026204dc0904087a4b2266a028d2591336021c01d924d0b9e3e3c9a38f5f00a2001c92c85eb0d0a5214a55817f130626444cc899311ae25044cb843f07c5021e9df803a80a317ac01d85cf0d0a0f742d89259237e0d9c07781e72956076c00b805107be103421483a5010d078e48c89910672264c46b84e504a63a32077c03b0cc617ac2e7868507ba16c40b093b2810f0e3c10c40078bd600ec2e7868507ba16c492c8a8b007617ac7bb86650b9e0f7492c868501de014c4c79347089219041c6808703c6001a077c1e700763ea436392bf06a217ac7bb86650b9e1a141ee85b1037e49649a384490c2e10341d28fe70042262452589b7136a504431a944101de17844884219933626744868b0f132d079e92c898e839f15b42979385044503ce182849d1d6a1b1478a405f8d1600ee01d8005140d00ee00281cf24b2272c4cd8a4d04e20884492835301e628ec31c85bd00be0cbc4798f5f144a00ec50b8661087e0ee426e84df146245b44fa403b80761c6c25d40f3807643040028221149a49640e78b391396266c492835304e21b4c4e58a4d1ebe3fb451289f509be170c18780f302fa23ca01dc1cf000a272c92c899b044224941a98271149a290c10c8fa91496285c31981e70076159c21d904702fa442c479832f00bd00ee13886810076519c21f80e7258a28920f3c99b12a60af40f34219a4b2001411081cf139629343698925148617844cd835304e20a4c50b8665095611247f493fb01720ea410c4293949618cc7af8a25124a290c2f0899b0dde0d4c1388681087e4cbc9d8803b057a1d24419856708763e749228fed194a19a2110d1af00fe1b4c110850f275d058e1ee816282ff0f74004818102fd08868d893f683f318dc31a800912f5078e0b793130b55062e036860882ff05fc7a441638ba616c2079d12901e6017a059c661044100160fc81cf0316078c13880050df628d45008a3306a20dbc2db8633123e017c00482de800b05440f181f90d024964402800514a2282c7af800f0012113c514851927d60c1437b842913f216e41eb80b30cc646fc9fb835112520b1c2ee81c70ef2165c8328bb509722ec2059d25914163d7c52882cd148e50042f98928800b00142578000800b00142db925902a2078c0fc81cf0a324fac214829302c60a6c1a3858515b2249c48c891712463d7c03a80b285370d3c00485b705522822149d25906de4fdca00901323620a4a0b1c5b702c60aa4004829b089e2b6448b42a9923217cc502429b8b6e3d7c004844f060a0cb456c82f100ea3a7a149c74f0b45058e4938adb052500162db815103f2078c33193f702c600144938ad9052725540048a0882c7445400093ea800b078c32a866327ee16dc92c815103f2073c0b180010a32001448c891b122e3d7c004891d00ea242c1828713087e2ec40a040058852195433193f7237e16dc92c85eb0bba2b642c2816f001227a4571832905fa4e2c41c83d10ac250142a7800524fe280c10785f700d2203408282ac82c7198c9fb81cf24b250b438d8fc7284a24644ff89e923fe058c56c8ae300c60ca43ba41e3831607e492c899f0b6e078ca0092bf052624320f1d259133a16dc4ca86810bd600044c8865302a214649f58429131a078c1b791bf052f07644cc41e3a4b216dc48681e3133246fc149c3512252250413dc009131d078e4ce80b309be1ebc4c7418da4b226540a88804831707e492c84f30df61b4c1b790c11eae3ea40c6899f121a26740c58998831b13cc3698fa90002430437d836f24b2078c4948a511436291c0c6849d034e39220f1c4f30da63ea40008f570c3e185437d836f06a207e40e7925904f61374270881505ca27fc4f6813103c6118213dc5b7218209ec1b28a05174200244a8427b84f6286483a891a84f716dc138800121820ae44938ad9031a2554118827b087615f4234836108ea3c5a13dcca521c6159c0d383c108d2394423d8e3c84631c7c106c263001907e60e7925903f213cc36990c11f52273c4c189cd041a272415c89c0841b)) (q (ReplayFast.packedGroup 6 0x27fc0f181f70a6a1aa44df886302c221844a3816b221a516c1ab89fd111e395c2bf416b8c6a15cc2da864f1086210482587fd0fce0dec29e9001116225fc1d0843f02d62c120fbc635028a15cc2da85db29560d3421a84e710862cdc82587fd071e14f49038169054e27a20f1d4ab24be280a0edc585110d073e1228a4a837f41ac0c641a3a08a22820c6c66d07e505fe9f3891c82eb178c1ab8435139905864c789bf02e228220aac0ab13f50516a558a06828713cc3b38ab709ca2aa209cc67921b904de1a6835c826b136c1eb842b07f104ae26d8f36821b031c89d40f389d2077c8ac900a81df0d7c8104029806a00a206bc39d003d02660e383fe810f16d4a13406f82a21472033c3d705e9017e320859480a346c423183c1091d010e3279185221900d61e9912c805310e422a401984c64fb40064007806a006492c803b000e4efc15e400780a600d401d85cf00863e3c7af85eb24b200640288a4b07ba001c9df83050052272c5188a251686285c340805e80535004014861680bf1274272843f0d7e2ed45be40538d5a00ea028c03b006a4d1c021c019140d00d602f8035040200d400c86ad139500d601a8019069100d6340830b006a006400386850076010c95f940106a227d45128925140e1a9c31583d70c82185c22487470132290a021c03b0032010c03f8443146228944fa8a1700a2292a021c03b006a00644fa8a250d02006400383d7124a285c353862b04c60d4c3a38a4321821b1c51884db09ca3a4a01ac019007600d47d491af142e19a45038f5f0d62010c08883748087136c2728f1a806b094400c8043006a281a021c36f00fe0aca01ac04300763d7c3638019149649642f5866906ea1ac426d8a1720ee139424e87c50f821ec43eb847d0a1614241d48145085210742cf80348087199422483b5095a123a01ac401060a0af46ea8eb709fe3ab200cc03b00323ea4a008665006a01043208449001e1cdc24740419232094c4734035803200d42f58685008245bc1da9059263a0bac20f4041808200ec00c8fa90d8e50041318665257e00d4021862d00a604c40978bbb0925010e020803b0032500413192bf06a23ea436385eb1eee50b401a92590d0a010c0298131025e1c6403383cf07861242033c545083e08d4200845b078203bc06b81551d05014e029802120d1010e95f83bf225a0f4c1e880530262107a020c03b00323ea4363940104c617ac7bb942d257e4964342837514021904224861701321b1c5198a0108921994354800f0012124c24783050e1a04d407983a9273e073c55640198bd6010c03392510a8a00ec00c91bf06de098c86086c7000200d492c86a9080201040958087089a01bc0868e8309ea3a12086c4fb0a023a4a043c30504c60dd43868694808300ec92c854508020c141b782630d52010418d83750e1a398472d8e5d1b8203cc40d8d5880cf010c01d8019237e0dbc13190c10d8e000401a925922de04c409c813706360dd4090834b060a1c347308e5d1ab2068c6cd404380860062029c4671d163a3427c8dc680870f443ff4019a4b217ac00c836f00fe099c8444019800200d400385eb27ce00645b080530846019c18d8131150a010c043406780a617ac01d8001107a00645b08a010012010c0a18a8480a717ac01d8001107a00645b086ad04c6001c92c868500a628041ba8a330c82002431283050e1a39840868e5c80a700ec000883d27ce00d4033803b27ce098c0008035000e49640b0806f001225f4029857d02ea3a3a0b0c5eb006a000400c8b6127ce098c00384670786109c0988a850086014c253406f860a3a2c7468e5d0d1a136c27289ea803300ec000883d27ce00d400392590bd61a14354859f0b5e0fa4200801905d61044209816100de2a1430a861f079211840434161860a098c1ba870d1cc239746538c491cb211cc278406f84c60584033c06f0a26019c358849d2035058618280ef08ce04bc1e481a702aa357c72f82c11c55055627a8c5319624a2473c40ef860a3a2c72e8cad189e1a3426d92d6803300ec92c8401060a000441e86ad27ce098c01a800701de0d440a1831b026204bc20f83c1210a069c06b88190032019c27a8e8081af10ac06b4143807649641828001107a1ab413180070d520dd4519870d1cc2396c72e80f3021b356423a81a3154624cca3489de81e704e409a815481df00ec000883d27ce00d40038a850c3e03bc8d88a0081df00047ed808793d2014e21585b90552098c000871f00a624ec49a83ed22cd014e38f842b0b7217742fd880b1f7e27fc83b89fc806b00ec01a86650002014c04383dd0ede2462043c3dd00860e943b7857e80a7001c01d8087006a198c077805306a61ab447185f5139103be30a86b91f35014e92c8007007617ac04380350436173c34283dd0b62198c9d28665000218544b680530d5a27140a18a2e80a7086c13180531cde39ac27a8e6c80a7086c2898253093a16a4478403580764fdc2f58685006a15fc0bf8918806b03bc2dd803b27ee098c54283510bd63f4c00380870caa173c34283dd0b6249642ee911704a64f9c9df803500c207dc02981db02c203cc17886372432486c2b385611f4228e2079c94712864d1c19486e2806b0c1412985dd0b7606fc1f791c1085217ec40588090e8a08b403892d7006a2ba46298ae518a2) (ReplayFast.packedGroup 6 0x16ac7ea844916222f3498f8b4525aa013c092402385ae2ea400a8bcd056e005c293852500462f4c33881bd0af21f543b982fe804700e406280c707a22f24011848d08a62f140168089011e2bfc0cc8aec8047008c16b8ba905c20b6c15b8ad50a56149401e403980460b5c5d482e105b60adc56a852b0a4a00e401ec5ab0a862dcc588829502e61cb43b5814e8073186401c802d078e2f1201cc2e115aa0f445e4809301122d6457f812d0c4d00b6011802d079a2f02016c02f002e14a42928027007d008e16b8ba905b62b540c781b5037202a45b98b9502b60f3411c8bc1005a008c7bd402d802a2f3400b852908da0f445e4930f179d008e0f88fbd0715005600a802317060b5c5d481bd0071008e01e80159622008c15b80170a56149c00a8b83005a064c39980c916b201ac57f80850db501ae03580c901a50176049805c81a74b2408f406b856e14ac29380151706064c39d87a10a5201aa064c2b70a56149c00a8b8303261cec3d0852900d60adc2958527002a2e0c0c987350e122c4496a80d3168900560648b11056e0b5c5d482af024e2d6406e83cb25aa2d140c88619002a2dcc0ad83d325c906465a28bcf09a62f4425c89fe81bb14a4293846d09122f141e580dd1781049e16b8ba9055e0b8416d8b11056e2b5429281ff21ae0a545b981270b56151c1e28bc1178a00bc586878d16160f3c5e4412782b618641e983cb25c9032658882b715aa14ac293812716b2064422f845d05a22f3c5d482af031e435c14a8b73045a064c0648b8303062f4a116c7330e4a0b9c5e841ff856e3e1c1268b72832306445e0418f95aa06bc0de81b517062f4c5b982db05c2063a0c8c12716b2005c2948525179e0e4c3c683cf0e4e07fc5e44127824e1e54019816e824f2c4438880d3168a049c0b7c3cb1781049e052812723b22f1496a846d0a52149c06ed2370065034e00b919281930adc56a852b0a4e117c22e82d1175206f40c98b8305b60b842d54097a3262d12035c46d09120ecc5e2403d836200e61e98bd2806714a42928392802f005c5ac80db1621005e00b8033007a00de0939094806706445a28b1101a62cbc06f8bcd0136005c01c803700662b542958529012e05bc035812d15fe011c36b86ff22bd025e1828017802e2f3406f8b10802f005c01ecb2f01a62c4200bc2b7007200f42958527002e049c097812d168a2efc57f8047045a2e0c0c987052565005e15b8037006600f429585290a4e005c57f80c9012e02945a28b11008e037436b8ba90e6a0b5c0c98b8281930adc01e852b0a52149c06591d908da2f141d9879f0e72064c11a4017807a14a429380c9019647642368bc507661e7c39c8017046b2e0c116c2d703232ea406e8b10819300f429585290a4e40d410d8b1101ba2ea416b8b8303221cec3d083af078a2f1200bc52b0a4e06440c9821b056e020400b80c88443225444984dd113d067e2f4819f1e46043412783bd00f24f1210cc0930005084e2b9821182da072a100c5df1e66402a00cc6cf003107f61ec83db0da9061e0c3936880bf12c402f41e7871e3cfa05ac0b5068a3f640f38367275502d61a293dd1fb202d40fe80e5124a4d1c4cd89f5144a2cd402b865b07ae1a9c51d820111e502d605a81fd86a2079a05acfd927ba475c07290c70d52190459a93050c421504235859900ae02d432084b108c20e3c1e0924b03fa3e94421904b0ffa0c7c21d88b08403149479a40e5940e015c0728b35140504d609a811683ef098c020800c81cb03940bcca0d000e223a072c9ff02f203920d4c3dd0c3905e627985db0d52282436884350ae6210c3fe9207281227a2072c5b513fe282432786350ae60394458880d0f9a14f40bc894702da239a0bcc33f04f20ab2072ca090c9e16d4430886311ce0964129825b064a03944a3833f04f23e04241945881cb15cc327816d22562dec2d687e301ca3caca2d855c82d705b45bd81cb0b5a039417b922682cf139c44a416380ae001a0a2c4db140104e631d863312aa0024525413789ba084a098c43f09d6080a090c17926f5015e2e884012956048402b93f9111d048602b834d0ba204e40908265042104860b1805702720d342c7861b06f20d0c07c90990dea4c241a886310c3218540a2813724be4cdc09080fd02d204c40b3850f083d059e1ca848f015616e4a0185db2002072c4048f2b221a3f2456441319f0e186c098416380ae04e41a6858f0c360de492f85d1039a03f434182651f763e1c3359149078e453a09cc121028a176c02b813726120d44a55834d280e04e43038fa310821f9c42187fd20961bd405585b924be24e41c280fd07ca17bc2c786310c3618541a181cd02c6044c0b38fbb02d23e1c12484190aca0e5429e93df1479058e0a285db26120d44a0386071f46210c3fe85b9069a074ca3186830b9609442fd8429206e06a209cc05701fa0d342c7940703a60ed49c041318c2a0c241da80cb05d1015e02b8139024352ac5064057a95626fc1a6858f0c3252aca51925f29561a0c09089e90b8a015a090c1452956280c2da8a090d0205ac500842b07ae2a644fe813102421922098d401111d04862ee81c708fd015e1a685d10d0601b499486150bd6468c0c58a8502c60f0498e8057255604c409041e386a20b1a0b5c6c7266d04e609c94ab141104e609c81452956)))) (q (q (q (ReplayFast.packedGroup 6 0x296088888e80b3227402b88810b76223c320809f112601644468a99112242b41c780a50127033c450405989e6227402b8881111e002444386410d0649349a385cf0da25214194888b0152225c162907f0c1a3ca40f4835105de1d8c44182510cce17b402c846501263f52054d043111d02961eb84db08564fc408b409f9ebe223a04dc89905ba46fc0f18888812f0dac444405983aa0164121824a81270a04a2140918b320eda039c1c9042a1674039408f87ca1872045ca01001228c2044c6c9000502160e1941f03d601943ab86f880cb507c03281ee810720cc3f3883709ca194c24e86bf01e1020612a82571ffd004e131801280ff0d3c8b9800280fb02ec131406b8d02154202ec6811001016e2898a1680a318dc14c404f86d2067a026c6351549011e02d807c807f05443b8403d8f9a0a3a01cc681054900ce2a9825c805b19f413540278c8a0e8c972932a804b4da40df4003804a009c00185d6804f000c6b68ed51a324a5c23d83c51d8d009668c8003252e35b2008c78d0049000e0088d19008e377c0138ed101c6013400186fd1975000e76a80471bbe013468c801117b236ac0138003005a147c5008f5f014a04ec09980d122660a22016c027008e146c013804d16122802008c027009a011c6ef8093011602140088ecd18be32ec500803f0806118a013c04d0006011c6ef8027058634645e18daa804f01340238ddf07960f141e783d31d8a3b1c7668ed7004e00bc049802d009e48ba016c1bd03623a8c16b8e348023024c0358ecc8007004476280031d9a3b540238ddf00663b4427e80e3012611b45c383f11da5000e0198ed1008e377c071846d1daa13f425287b90e52000c7638415047e32ea008c00307823b1a001c0471bbe00cc76880e31daa13f4040846d094a1ed43db8797204a4ba41d68ec5002200e4766802d000628ca016cddf07de100c0fa8c5e800700e4766846d00663b440238ddf01c63b5427e84a50f6a1e5c9748ec507621eec01680030122022c0428e6918be00f465d402d8ae200b201cc46d00663b440238ddf01c63b5427e84a50f6a1e5c1d892e91d8a1eec3ce8093043210cc2b7802c8067011c6ef804f008e377c76a80331d9a13fc04984891d8e02042368039112a011c6ef8ed5026601746d587270e124adc68c4039808e377c65d879b0e5608fa019c0830102011c6ef807f006602440458085007239a462f8cbb006a0f4401e8ed7208611c2019c0471bbe3b5401984891d8e0204236889500a23b4a041c0471bbe3b540198a010103011c257851a80ff011c0278dde80d7024404580851cd2317c65d8437007901460238ddf1daa0524392872b0f9e13b425c8dab02661e6c65d404d808e00e46ef4047809a3b4468c80df00d63b3476a84fb008e11b425287b7204a01446d581130efa317c65d92f31da501ae035815300fe36ac76a8ed30972013476884f5008e136403580c7025e26b4761940b15620d541ac89e1273a24da028ced500a23b4a03fc0b700d7011c0268ed300d636ac0898c5f002e10dc4f483f707923b12035c04701ce13647698c471da9014607384d90972005c4ff4047809a3b5496a8dab008e032c05480511da6134c25c8b0913fd0146028804d0a2d01460a98047a5aa36ac0268ed11daa04b465d80471b56346404d8ed3263e12e497b404d809a05447698ed500a24b546d584b9013d014602681511daa013427985111d9a11b42448ec700a23b4c0898dab09b21162028ced326fa317a026c3cf00a200dc6d5804d09123b1c2368ed51d9a054c0968cbb0f0a1f4c9778ed280a33b4c02680c71daa225427b84d11d99013602680cb025a2eea026c0a925aa36ac76a8153025a04bc060810719763b0c76984d3097217f427783cf1d9900fe026803f010210547638ed500a204b468c92c11ad9014601e800d082a3b1c76a8ddf01220f3c76884fd0f4d00fe1e48ed51d8a00fc6ef81131b564dd476984b9057e27fa01fc03f007a00340268f711c3e06cc76a807f082a3b1c0288895079e13f47684051801a02442798083009f036c68c403fa2de07245eb8416807b45bc5eb81f3040a105a01cced309f23b52019c4f91da500b61e68ed6804b0df41c840238cca3fa200bc44900a1005600b8bc1079200545e6801702dd00565e48b1117a200545a38b2e802f00cc58887950e2200545978017233500565888015004a00dc5a2809b00462f0400b91b9006500965e8802d004a2d62016c02d00722d140998aff00462f045ac801700661e34393823e8073008c5e08b59162200cc8d492b6805b005484a811e804b13e45e7402380460f2c5e6402380462ea429483cd07822f4c5e280390ff21e5c9938bd080470c1c00ac023170600545e0802d03620092016c0151782008c5c182b70a5614a429381930e761e841e083af17890056588801505a62efc0118b83056e005c295852700661e4c3ca87390e22065c10d822715fe52dc04b401580462e0c15b852b0a4e2ea40d781930e6a1e3400a8033178100565d48023170606bc15b852b0a4e064c00a8bcd0e761f5401c8025879a2f4a011c02305ae2ea417082db002a2f3415b8b11055e00943b587fb005a2f0401c8bd30306053c5b940398a4e149433881bd0af100b600a87cb004500965888ba915aa1494384872d004a2dcc0ad8f870c8a) (ReplayFast.packedGroup 6 0x9402880bb02a22d5c0aa85b90136289c0658a1907ae4804282852701c6249a04dc5b90b0a1a043278a9301c224741b488210136288a070c5850c9e2a4c31b85b904da2d5c27983d701c203a4071c82101c503a61eb85b90bb61a04279891b10a621444649057087e13ac02a81c3108203a40759211088214ac5b340e3924628541b488ab00a9038631b826d0bb61a04293813110ce219447481c324564c2c4138809015102b64ff89e9141a28244a385b907ae18dc136805711ce0cac00b85051232395c4fe88210262281202fc0510176009402b804101b6017c4e889cd1386250c4df88e30cfa176c32786370b76005c0a88b571382415c21f8843108200f43fe87e7138e0e9483e856727bd017e05d802500ae036c02f8017096205449f5405f941a28244a388e72892005c1ab837e80833d3402080bb02aa4edc40340419e9a017c1f583ef00820f2c1d3925d0792146408a93748083017c22b946300ae009402880bb27ce3d2c056826303460ddc0f28f5b033a4ffc21d857d008239c2056c05100ae036c05685c9030d02be05780e081b7005c083802501c6014400b80db04ee015c2ed867d001210041a5897d277e26fc4738a0913fe16cc93f8a0313d2070c32782ad0a4a0f5c2cb4107880203eca4740e38176009406fc0091419036e1af9306804b005c06f897d147614949df89f5080216cc2d085990696015c06d80bb149e292c32780510d060544083836901c64e1c50b94890049041e02b88f3124a07ec79a83d727ce2892071ca3b04ee292c327882106d2290c21d938717124da45f684571449037e02b88f301b6272c05d8a4f1496193c028895304da0cac31b9179124a037451280171cae285c0988821148503769f3801681b70144a0d801680a3005c02880a3868a03e429f4051802e1a0c05d80dd0b92497419480df048a015c2bb85bb01b6028c42087e70eba4eac14e84010b0a524c028856708a226fa051d3ab053a51748868351030a0ccc9d5867d0e5e17bc0ec89c90146030c15884eb1381036e06e80db12fa250206dc0e30176037492e832901be091402b89830aee4eaca248b71030a0d442dd945d01b646dc15884eb2906264206dd3ab0cfa1cbc06d89fd28b60822071c0bb01ba497419480df048a015c4c18577275651245b88151030a0d4413681c3107e1ddc4b840dfa75627344ce8a4b0bb651c408340dd81764eac06e89cd133a28f45258355210214942ed8843107e1ddc06f80e3020f015c47a40e3887a48ac45e83d5098a039c93240df81764eac06e89cd149626748408841147a09c433e872f0a722554004816081bb005c05d8057048a02ec06e85730c6a4eac2ed8161096215dc0a880090a321614214821081bb271c0b8899681b7030c2f781d91409034e36580bb0da503460e081c711c5032e02b88f50382070c49391511399016e02d800c819309b431b9032818b00244a540c181f2005a05dc6c70076005a05cc6ef1335028e2f383e70c52416c02383bb0211027e2ed832b04da18dc0b6860d0ae6027c5c281cb05ee2e5c051842f18f502de26d83d70bb604d205ac3d7038609b429286370c9e19f42f89211100613047da40a583860cac2f2809f0fda039c3a1812300c2152a04fc26d0bca070c195944c813717bc0ec409796ae005a049c92b0052243432d865c8053024c7e48923005213a47e04029802e247c0498029123613ac0bf40299f9200a44914093a27a249a046c7770702481449480571191020e046825e80d30e74034801e809f013c0868f2303a20754141938880b3395c48c403781f202d2011c3051d75005e44d8017013e224c44780230962225401b8891000222842ed9057107e3efc83b888d0da2493201bc037002e223c01184b1112a126c04f8893004222749a3888d09b63d3c0494037802e223c01184b1013e224c01b81670125008e00b849b013e223c44f8023006e12ac01a889d04423e4c44c4037800240da011c89f002e027c449888f0046137c110888d09563fb40048001113a225c44380311141008e44f8017013e224c4478023112a12ac4488001113a4134450402389e6227c00b889d0da61adc4508fa90001005e44e8059013e224c052882d006e005c44a86d30442008c4438fa901062242011c009111d005e4478009002e222c02c80a5105a00dc7ae8833113e18cc04f88930cfe221c243826d0046224421f865327621bb444c93c727c1008e00b888b00b20294416803710661d9441a87f5113e16dc44780230c7e02e41d4852f113246fc1a891290e2e025c441401780b202944168037111e002405b8017013e224c44f888d09be221c05288350fea20cc44885070a9a026a05bc88f0012221c02c80a5106a412c37a88810bca0dcc44b40a5913e18cc04f8893111e4914827888d0012121c37a84ce806f228432785db00b21b2c04f8893111e3cac3d6910d28ba0d440b3903708921c6c44c856d0ab214bc1d4848f09223dfc33682bb0a3618f401b913e80b3027c447889d00b2225405288a1016e3caca2e9097206d02de44e8059112a0294450864f0bb6223c00488870c6e015c44085bb0c82027c449884b10921f8c404881f0bca225c59a888b057651241368351034602a444c90151e464dac0ea8389278902a632786370b7615b409893a1279219cc12d82590fc1)) (q (ReplayFast.packedGroup 6 0x2360128057014603740008a0111da287c4e2832b0da228c492690a70bb651444f780b5145900a601280570146193c000802911da27143f2891e8053023404280250146193c06e8029013a270c0ba891280535064014409d811a028c01280dd0eda1a840fd408d804a015c05180dd107e1ddc04e808d09ce270c48e83570151027600088ed138a1524902408d804a028c06e808d013a1db44e1409d811a028c41f8fbf10821f9c3278637013a0d5c48c80ad123641dc21f81df01560dec2b39047124102b6320805711921124148809712410276051802500ae238c48989bf0bc60344320809d08920a4404b89c6813b000401289bf0a820ca402b88e310ba028c41f8fbf10821f9c42187412096193c31b89c100fa12743d4907703be271c0568676811b028c41f87771f7e21043f388430e82412c01280570c9e037431b800101520274046885d11c6244c4e089bf00fa178c068849d0f5241dc0ef8541138e19dc19480ad82da17042ba8f3f05f2507c1be90b4811b1ddc02b8001011902a611289c2813b028c41f877700ae193c000809d011b481404688e701aa2a4a04ec0a310821f9c01280570c9e18dc4718913137e19042248291138e42e409589bc810b009400082cb02c21904042849b093a43b404e40858002009416580a301ba0ac427381610a820ca402b85770c9e005c31b828b01520d4441d8f69015e0bdc178870704da070c0568843108220fc3f387770ce60c5c2b380eb01621d0482581c300ae0a2c00b815d1f42265c292816d0bca170410b8084816319f42c485df2066266421f80c3035502b6000802501460b2c06e80ad056102be00080a3004a0b2c06e82b10c9e18dc33b881f1e5602b635082448153193c31b913d048e210438390fc804b037401240a78cda177c805884301da2102052c66d0a59028e9d580a3143a19b400b80c7141a190425680a68147000406e8a2b146e028c4fd8a99149d028e00086d1249a283204ec9c102e22642007c0010eaa003c7ef409b8732459204bc001150101f64e081df20ee159c823815480f7039402fc001200500de31b92212255005600a89c3004b00dc00b4015802a0774510944b004a01ec346836b00be1ac40f4407b94420cac13687e900bf2a3c51240258b821494513863710d60cac0e1826d0d020c2c1588a2b0136193c012912b03d21fa45cb87e30fda06e417c86ed0e860274a0f86ea804b159c2b58024802b015c4754001800200540548a06802b017c00a85bf000201ec503801509623f7c08c852080f7017c00a807b267e31941e083cd280a10ec7868f1d07ea31fa03dc9f50003000402f801526aa51cc341807b0a36045403e869f0b321af4361861f0cce46c416789ff0d4601e203ec01500be01ec000883d00ae1a0c30a869d0d7a1b042d285ed00fa0292000c05f002a0004321816480bf005402f851d02a2005a03ccebf1b5212e475d405f80be028c00b405f80ae02bc3208a0d012e272c04b80af0c6210a403c805f0bb6271c4e689430426238a04bc0af0c8201e404b84b50162058421b80ac816302bc3208a06815f02a400a8f9b00f2025c25a80e5137e05840568a06815312c458440a589520032050c5db0c5e17da04bc017012e054400a851b096227fa04dc64f065609b48bc891c812f005426a4079802a4d5202fc015214d015613186b10019014607b804b80f2012a020ce5711d100f672b89c0804b469451140158082036c01280510176005407286010fd6015452988f9007a2cd4520403d943a194c515843f0cfe25642b9803d101a0694a03892a80ab005402080e500a2180406d802509e6015450c805f0c2627aa02fc64f01ca1fac474886510ce25242ed805f166a284a02fc6370ae605aa02ac0250bb6005402080e50fd6014418580db056e196402a894b144e21ac43488eb0c6e017c4f68b35151e2884a2585e50b5a2dec0e587e30f9a128417b842d1e5620343738fa5034a1e1c1ad405f8082005430980e480ab0144020801500be039c01285db01ca1fac06d90571086412c02a809b012e27dc47a8fed200a079c51e409b8c26251204bc02500a2010400a805f01ce01542ed9057108210fc32c867d01ca190401e834524ba4ca44f8405f81ca190413f80b0802b010406d802500a202ec279805f002a27444e689c3128626f44df885d10b6176c2dc805711c6005c5ab89c120ae3f3c4218841138e1d043fe87e724ba0ca404b80a9139220844898253015d025e2ed905710821f9c42187fd0fea015427583d70b72193c30880a104de1aec10b8913038a20844e486370ada14bc9e893a1279240041d581ad05f24cb200ac0bb00a2009406d804100be02b402b809b0d3617240708015144e27dc47a8a3d07ae070c17680971431005606d81db0176009406d805701361a6c2e480e10b660144020805f015a190400a88eb090a23947e7809711d100560e1832b014a00544f88a21112e48045ab8a1281c3294c4ac88f9014a290204dc0570176014401280db0082017c0568641096211ac194809b14a625644fd8a2b0c6e09b42dc801702a22d5c50e8653087e1464070842906a20da480f93ed1256202c9fe40e196ae28740a888f90386038409f843f06521a0407380f7062e1da43bc93b1229e2922070c1510786146204dc01708d60ca402b804101b6) (ReplayFast.packedGroup 6 0x27d2097ca31025a017c26e8a95149d04ae0958968825b0d24512412b92c6410c4bc4129a08628ea093c05f0b7a12cc8218abe824b410c8854123a2821fbc04440fb802e03ec01d411980120052013cdeb004d045605e84df09c225ca088d24513fd0256031894a808716dc33d86510ada176431b910d103a055c0db80a116ee010c42081ad0a02025417c828d08de1572086c381107e0cb48b190171e8903ce079810d27aa289a086c10d12aa00e40798341008209447f189f702262b7441a863b0222249c2ee85b7068209446018217043a087c7268ccb25022b5c9168f868227137c8708a2682230d047cc902127f226741a893ab219a137c0878a26821b03cc084c0c126b9041e0ee80f2820b3efc36e81368203051c01e40f789ba0c02079c041046103c602980168057010401540ed8ad229dc7d8879881d72fa405240b589c6027a044c0b50419000600080888033000400c40e9800207e2072c001207d0016000800481c700040d040638002018a070c0010311036e00086f681ab00040bb40d380020b7a068c00102b101d60008074819b000406640cf80020e5a065c001099902f600085328177000418940b780021bca05ac00120d902c60008aba815f000436740ad80022b02055c001147d02a60008876814f000447b40a5800227e2051c00110f1027e000899e813b0004494409b80022b3204bc00114e502360008ab881170004523408580022b12041c001159d01fe00089ba80fb0004569407b8002273a032c00114a9017e0008a4c80b700044ab40578002259a028c0010ba901360008ab4808f000454e40458002282a00fc287003d010600080d2807b000451a403b800228a201cc00114a100d6136867b108220fc81986dd0b0100be01a8318802b000403f40138002286a007c1012121002e000803a800f000436780128003005c0b1800100ae002c473804511a10006000805702f2002c000800f000e00244a480cf0071001e02b8007149d000600780010d061aa401e80410016005450386410a820ca41a5802f1292250c4aa84e7002e05c44a080a504d208f472b890a802b1aa400a40418d5200045008041008b00041a58540807b003c01e85db0b7619f406e8001008e4efc00489ff13d20f5c0a280b70856045c3d287fd07fa437c0f08044808f002c02386a9000200bc4a48947129e139c320854112aa00848578b36808f1aa404b403d800228040048040805f0374005894a8057098c02d401581ba01ea007c001001e022c020400f801e00540058946802b003c00a93bf1412281c54c89e8801f002c06e82e3001600ac017803912a6003c01e8955008e0dcc4a74047893a194c3e58b7e807b002c4a9894515322552017d3bf001225f44fa8a4f147641dc3e28a4b0f621f9c24e804d08fa18d40ef89a7148500ae32c84e50c82002c2368057005e1ad43e4907701564ca49df904306520d144688855129e250c35985c1038600f4094883f1282005c3a0877706220c5413a827301d600ac282933d121620844a8402b89ca10fc3d9802b0f9241dc36f83d9097e07f436b80f1282e1bc424f92dd00ca1b940d981ec805f002c017804712160d5c1ac8943002e506c4a0404786a2002498381fa805f1aa4320846d000200bc0aa90770f92421c32c84e5108a3fd4028402f8bde002c34185cf277e0f740d480471286221c2d8835503a225047ea809b003e03d405e402b805e00ac24040518016254a022cff114050106000800b129900e60058958806f13741194007800e005a012c1050abd002e00b8057001623d40008a3301964f9c513802502c6294c01b805f0a822734194826d047a249c01c8a451042267401ec35526863d0c3ef403980ae002c47a887310ea149c2ef900b108608bc51e90430c0a27da01bc00b141100a63688f1a804b139c0038a528017002c0b180168017015c051864f01ba005c31b828b004a0214014808d0016238c4e184e7137e00f401b89c7104227248058841107e1f9c7df86730cee01f42b382ef1f42493c1504037807200da01ec49d007900e62b3856b0a29002e051808d0052021402b864f01ba005c31b826d001623ac27388e7008223bc292804511d2127421f813100724f6447840458892013c478856b014d010602b800b01ba23ac473826d002e02140148535008a10fc020400b81460234000800b10c61b44503809f214e280a00ac0dd13fd002e0468017010a00a41b480570146037431b828b001600544108a2300a2395c507405181e6159c0ae8fa08017190413680a3011a005c04280290436002c022843d0c1e10fc04e916500a2020a04ec4e7038619f41eb85c71cae20841008a1480a3190434183a50732284c028860a8107395c0554045811a028c2738029010a193c00b86370842080c26d8045103e027404189f3009e02aa041c3a50105027632080a3002e021401483690c9e18dc1b6840502aa4dac8218a388107208451c40458cfa3cac87886ec8017139c19581c304da193c33e86370a4a05b42e0809d0d421abc02286ed05460c743f1873d0eb244ac2a5941f154e15d417c800a808b05b419581c304da18dc21e8447088a02a439f87790fb6152c8318317008a12f40568f3f0ebe1fb417b82f90ec2020c14f840f0ea502b61c791bd228502a63e68260813b149442088170521))) (q (q (ReplayFast.packedGroup 6 0x1844aa80b903be48f42b3895b258a03fc081823b12c2019e2b6802c80c3017c05289bd0cb21acc41f833513de21043f389f70c6614dc91e82ef055e0d1c1f088fa80bf26344de829d13ed015e4a28555014900664aa83310071001e07886d1001e001c02a80190462139c35b404d81721a42021c9b3122d00ce05c8692804f0cb4038400f821200b406080f1001e424413f93aa801f00cc05c86f5001e038c1a08043004d011e21f8591070d010e0e6805e804f27dc08990cd1339003e071800f00ae0d0401980b90f864d44886883f0dba4914870811110d621a45108043004e15ec5114033839a017c030804d27aa015c033808d00fe01a42b3804709d6005c50c902103a601d4070912d06a203cc0198082808f159c32d93d5011a176c07880b10d5e011c42080270136033c45b843f0e362862034c06700fe018432d86f5012e16e400b902103a60d4407981b680cf002c03080570c6e176c0268017204205441a8804101b21d42026c04d00c303c4032404d8dea02941a086f527aa01842dc804d140201b41a8806701760282033c0fd039a1a242b385730ada02b404285cd0c8a472c8a4404d80da10ac2dc83410dea4f54030864f0bb603f41a88fa3292e028442185670ffa437c128806709b602dc0268645104648b48e5806880cf176c1a086f500ae4f54030864f06a23e8c42187fd21be1e940788001039a0fec039807d26f2024c01d80e700cd01f62ed864f1f4621043f387650c6e0c2c0ee83370f0603c41bc809d0146027c13482c9010101ce0e9801680c303c403e808d012e28cc2ed83d709b616e421590ab022e28643d287fd07fa481c86f80610ace0944079922d0ac6024403980cf0482442202bc05b03b6255407886f50682038c87081150cde20b4795910d12b1009e32291cb004d003e37a800f0c6618dc02b400f839a003c02fd379002d003e00586f513d2017c08285730ace1bd44f880fd0c8a041c41191cb001e035a083c05f0dea251413f86f50e020a140828567004d04165bb80e386a201b6810801680bf03c437a89fa800706044a786f500be0104038800280bf16d44aa85730302017c0368329020a429429e838f02d21024105842904a2088c40586dd01c5041619485b50f9a20cc071c69100b50246892820f288e024206fc089002e4dcc07140498092036e020800903ed012606d80b5002e0d8c02486d1023226fa024c01727ce036c00b80b501be0124004801706c64e544de89dd0bb61d6c4e1404986c616dc1a88f4d020a4e5406189bd1392176402081190bfe044441a882d0ffa3cac2fb8fc90092279a082c42900df010403740df81b6005c06f836300f5038e08c804481b7036c004804481bf010404440db816a037c1a880090bb605ec47340b5800a005a049c0410245018e32c84eb0c761cc2029ca2b13863f144c9400b806e002c3b140378ec64eac049868d0d46036c05c8037024e06ac029860700c500de9d580930d1a036c38680af006d024e9f3876280c713ac398802c80a706ac3b180db00c6024c4aa86330b0a1c3491e80532755024e03180db0c76024c37a874d1eea4eac9fc87628127036c19888f505e202d2031c0db00c60cb4383407580ea4fbc03a809327062472049c0f1125600b404e890b01f201d479d88c91e8e20b47958093106618ec0eb945b12360bcc486942512461b64071407581e200b41a8809d012620fc36e8105121609f47a38add0652232437a810f00ea245a082c009123103a61ee843714b24ea4940842307824e42071c1071199007e142801e817304e44b540358c7600d2012c621004902562e6812080e3038c04a405f8c6603a2019c5db1f92210c3fe874b0456161c11480710436522c019404f8c6a162a016c0b9149e281c016899b020a005c096805f05e609fc07c8feb26e6424450b8329124a049452584eb288900b605c8a4f009e005c082815101f200b419e811e805b005c082804f007e00b4027812d00be19ec503892503b6290c2f183590e36285c21f84eb287a210441f86871f7e28ec7cb904313e900b600b8105009e00fc096805f0252285c49281db087e18ec0164129940e013c00b8127808247da082c9cb020a281c027801716ae017c986812713363f140ed41278172293a082c0b9149e0104027801702a2420c50b805f149618cc0968f7513e902e6005801680ef0cc40ed404f802e002c5038129002e01dc525804f149e017c3198449025a02e40828f47248a049c26e868f024a091437a89f4824f0aac48186f514d504164168f2b020a0aac4d880f91f9a4e8c49e819b11824dba082c12d09ce041205cc12d12ee139c05c882d1e56041680593a3148502e6096805f1eaa43dc095404f80ee04a400b812d00be02e4082898109ce013c41f8fa70dba3d5409541058252005c03b80b9149e017c09682f309ce013c41f8105065a272a027c12d1496139c21a900b0bc6290c027892481730bcc02f8127158e25dc4f18a911cae24f203bc0af149604a4224801708da04b402f828b017204bc26e8077055504be0948017015e04bc05c81ce825f1124602818c8173126417980af025a12d419e938d0172069c52786031ca101de0638077031904a600b800b0251049602f8125120d04a650b8a31025a12d40a1805f0252403c525412980be04bc31c8a070252) (ReplayFast.packedGroup 6 0x112c4ca891f10424a3a006c017000a1b4400080110b6e003451b8a010012000c6028a910b8a247a006c017061600140008011001a004e2738028801b00040088a0d001206040264001816a037400680110002005c01080cd13fe218424b83d7217a139c00985928043005c008800100420374006802311d6137c24b83d7217a139c474812711d9008e00480170022000401080dd001a00bc0118033006a137c1eb90bd008200ac01f8118806b010408c803f00a900ce2ed80dd001a00442db80d1006a031431d8032806b004424b83d7217a139c5084033943e2794507402f8002008406e800d00220c041988077092e139c4a640238012005c01080dd008247dc08c80d105e6002c0114001804203740068a2b141a005c47c802f143a0044004895906620002017c01109be23e40048959220e20b47ae87c1106a0f5c83b8ac3146e039c0a8802f007e010c9bb402f8022137c47c85b71256098c9b685dd0382052a010c0dd001a00442db867b001e00bc515887b10fa28344e884df07ae002401389590c7609b434b8833105a1f0400b8021143a10fc83b8ac3276228dc0738a4902a200cc02e806b0c9500860178a0d001e002400889d1004e005c000d3ab089219b45ab80c700020084249402f801e037400885b7005e00d44a589c300a62a4448e81c9002e00442db91e5105a3cac41987e7106a1ff43fa8a91123a18ec2ed836927d2288c29386572016050421e80370cda41845134037941e11e48b59344806b00bc00885db001e00342db84970e2a139c00b8035138225245088fc5152205444c8891b277203d449f4035802216dc007802f001a176c38a8017006a125c27384df006e049c4a68995023a1c3a01bcb571cae28cc06985490f8500d64a389bf13fa3f145488059131d00be00885db01ba003400480cd13fe218424b871509ce164c00b801393fa05440178a050a622822008c017000a010401c8065008a002402d8637002200dc01d884320961ff401a80df0026481c00681810156032c0284013802211b401c85670ada004a01ac03900ca004401b803b10821f9c23680450012016c31b8034806f00440228041007a47dc00b4035813e002ca4993c90ace004e02b808a802300e4022800900b618dc032864f0bb6010405480a30026004401e806110821f9c0278675006e037c007807b00be09b431b864f0cfa10fc02380c9002e039c0a88034809f159c02280390ae602ac008803d0082013c08c8089007e005a027c3a3104500460098039008a002402d863700ca193c020849d09d24034a4d8841107e02ac3f38fbf0c8a14dc02781df006e00342b3856d01be0254008808b258a496c33591a525464f9201dc6a1007603ec26c4061a0ae017e06e803a80af44b400940518012016c29d912b071e062c053404f8012016c31b949b0ce6480c0554029809e0144014815f218a27f2014c4f3005101462db84f30da246cc78d84dd1456176c02892fb144d014626e800900ad013e2db84f30da2013c78d8051001246cc0628a2b0c76176c4f2805781ee1dfc37a89c280a313cc3688f1b02be4edc00b404f89e61b4408d400789e612d426e8006809b137427989d101ca2564520863b04da14942de8be3106a20b482587fd002e00b4368804d1492013c495809900ba130c78d404f905a1f0441a87fd09ba07240618a1d0166203c4d0858d27d10136076808723d20034214838f21a1010e1a88780806b14ac2948b6d16a500ce2958529169a05345b14011802641dc01d400d805a02d44fd802d0022005c07c800d0d52010c368803506a23cec0eb8051006604f40474035806a005a021c011002e003c020803f0067098c019400d802e27a4021835100224084026800d2042099a026c01100860d449f7902100ae037405285b7009a010441691f71e5627aca2d89ec808700444f48645002e00d40078009002e03744f68151002203e405280570086081ca09933909d6193432b89eb021600bc4d14043814a18ec0ed403593d2002405285b700221aa43688035008603bc4f789ed128a263431d88248087004435486d1006a1aa43688011001a08dc0688ee0801b1aa43688011001a3e7c85d403581f220bc9ea8363046e00ce85d800c802300b400889bd014a16dc4f48009004e010a008c01101ba00cc4f584eb13d9004600b82b500be00444de80a51cae00b44f58ffd0cb210fc4f480350012076a019c0171cae017a008c0a5137a27dc319801106ae245c00b805f13d200cc4f780a5247a3d7c4f640339cae27aa008c0a5137a017c027810d056e01b4034895d12aa258489e88431082412c3fa87e700ce128c019895f0b7a0e7c4089093017e4294008876a806701a44de805f00c227ac33680a5009e04344aa913d107e1b744f4864501d6255432780a5017200cc41580bd04d20e6a033c069014a26f4027810d00da25844aa913d10821f9c32780b900ce19ca034c04f00c227ac02f86a9032a01a405b802880d3017c027806113d61aa4034406d80be018473a89ea80d3188c0578c08809f017c03089eb0cda26f40348a011466013c73a8a68809f112405285df1f9205ec4218841107e23f43fa87e70702013c4ae817d14cd01a603089eb09ce005ca1689ec80c3018427584e901ba2992030c9e900be02944de810d0cb21acc4f788410fce)) (q (ReplayFast.packedGroup 4 0x2d400280030002004451580090da245b4475833b2232005a004c0b5000628ac2ed8005002216dc51382b100160a2c1968a9123ca00543e1891d106a005c1a881c90fea1ff49f480088017000c06289fe8013155c511400780820152002c00301ba270a001c001000a003400189c50042005a001c003000e010400b80f905e6002c1828078800f003c06d911b002d000e07884b5000200441ee801900121bd40118437000623a44a48f47105a3cac34c90371fde00aa001c0010dea176c82b84eb108620fc36e8013128e001c00140138dba00447a3801311cd008e008800514220404031894c801300140048a01067a09e400083dd22da10dc01180e9281a06ea011cfef01b500660788005146e00640788a0c803300048b680f111f200440048fed12b229043c88a5280271b74008800122da00247f6800711a223bc01888f4800f004432c800900023fb42c187310bb63d1c4a78847003100160008011002e001437a800704ce3e7a002c017001a0004008800500262742001c00100062342006c001002e0034010c43700dd003600b830b001a008425a80050da204640008011141a164c0144021802e0014368830b001a0464500400d802e001400083dd061612d400885b7001a137406a90bf146e002400181810852176c0138fc51522) (ReplayFast.packedGroup 2 0x168001000a49240028009002e002c07c80f10006000400885b7145623ac2ed80071326196c180894b0c763d1c85b88350036412c0258323027a186c00f801d14422cfc8958a230ace17a4012400b80924fba003c0050006002400b9373000d0026007800581ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29591 : (runProg 6 (evenMask 217) (s29591,get4 s29591 0) p29591).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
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
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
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
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h64 h74 h78 h96 h100 h103 h110 h111 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u100 (R u68 Z163 68) 100)
  have u66 := (R u100 (R u68 Z167 68) 100)
  have u72 := (R u100 (R u68 Z170 68) 100)
  have u76 := (R u100 (R u68 Z172 68) 100)
  have u84 := (R u100 (R u68 Z173 68) 100)
  have u14 := (R u78 Z652 78)
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29591 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3803,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1116,(R (R (R Z5610 u32 32) u42 42) u96 96),Z1116,Z1116⟩,⟨Z1954,(R Z6694 u110 110),Z1954,Z1954⟩,⟨(R u57 Z2914 57),(R Z7484 u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z328 u67 67) u72 72),(R (R (R Z4908 u15 15) u32 32) u96 96),(R (R Z328 u67 67) u72 72),(R (R Z328 u67 67) u72 72)⟩,⟨(R u121 Z1276 121),(R (R Z5764 u42 42) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2215,(R Z6886 u74 74),Z2215,Z2215⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7673,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z5135 u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1420 u32 32),Z6070,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2465,(R Z7112 u74 74),Z2465,Z2465⟩,⟨Z3385,(R Z7836 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R Z5414 u120 120),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u1 Z1668 1),Z6394,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u53 Z2722 53),(R Z7282 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3599⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3859,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1134,(R (R Z5626 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u103 Z2026 103),(R Z6743 u74 74),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u121 Z2938 121),Z7537,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4990 u15 15) u32 32) u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1316,(R Z5792 u120 120),Z1316,Z1316⟩,⟨Z2252,Z6964,Z2252,Z2252⟩,⟨Z3206,Z7695,Z3206,Z3206⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5241 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1496,(R Z6162 u74 74),Z1496,Z1496⟩,⟨(R Z2506 u110 110),(R Z7152 u74 74),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3445⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5442 u32 32) u96 96),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u100 Z1750 100),(R Z6482 u111 111),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u117 Z2741 117),(R Z7339 u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3651⟩⟩,⟨⟨⟨Z175,Z3883,Z175,Z175⟩,⟨Z1172,(R (R Z5642 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u57 Z2097 57),Z6800,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2978 121),(R Z7620 u111 111),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z531,(R Z5041 u15 15),Z531,Z531⟩,⟨Z1349,Z5841,Z1349,Z1349⟩,⟨Z2308,Z7022,Z2308,Z2308⟩,⟨(R Z3260 u111 111),(R Z7732 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z5314 u32 32) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u78 Z1534 78),Z6242,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2585,Z7186,Z2585,Z2585⟩,Z3531⟩,⟨⟨(R u53 Z1027 53),(R (R Z5512 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u100 (R u68 Z1848 68) 100),Z6537,(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨(R u53 Z2760 53),Z7423,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3733⟩⟩,⟨⟨⟨Z228,(R (R (R Z4429 u32 32) u42 42) u96 96),Z228,Z228⟩,⟨(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R Z5669 u42 42) u124 124),(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R (R Z1229 u72 72) u84 84) u96 96)⟩,⟨(R Z2183 u110 110),Z6854,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3015 57),(R Z7640 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z563 4),Z5097,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1387,Z5974,Z1387,Z1387⟩,⟨Z2362,(R Z7070 u74 74),Z2362,Z2362⟩,⟨Z3339,(R (R Z7793 u64 64) u110 110),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z849 65),Z5358,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1592,Z6330,Z1592,Z1592⟩,⟨Z2661,(R Z7237 u64 64),Z2661,Z2661⟩,Z3570⟩,⟨⟨Z1079,Z5559,Z1079,Z1079⟩,⟨(R u117 Z1905 117),Z6610,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2819 53),Z7455,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3826,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1120,(R (R (R (R Z5614 u32 32) u42 42) u96 96) u124 124),Z1120,Z1120⟩,⟨(R Z1972 u110 110),(R (R Z6708 u64 64) u111 111),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2920 57),(R Z7488 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4953 u15 15) u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1282,(R Z5769 u42 42),Z1282,Z1282⟩,⟨Z2224,(R (R Z6897 u74 74) u110 110),Z2224,Z2224⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7677 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z638,(R Z5184 u124 124),Z638,Z638⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R Z6114 u74 74),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R Z2475 u64 64),(R (R Z7117 u64 64) u74 74),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3413,(R Z7840 u111 111),Z3413,Z3413⟩⟩,⟨⟨Z917,(R Z5427 u120 120),Z917,Z917⟩,⟨(R u65 Z1700 65),Z6422,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2726 53),(R Z7290 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3866,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1150,(R (R Z5630 u32 32) u96 96),Z1150,Z1150⟩,⟨Z2030,Z6758,Z2030,Z2030⟩,⟨(R u121 Z2942 121),Z7567,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5014 u15 15) u42 42),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1329,(R Z5813 u120 120),Z1329,Z1329⟩,⟨(R (R Z2268 u36 36) u42 42),Z6973,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3211,(R Z7711 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z733,(R (R Z5245 u32 32) u96 96),Z733,Z733⟩,⟨Z1500,Z6178,Z1500,Z1500⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7160 u74 74) u111 111),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3471⟩,⟨⟨(R Z969 u67 67),Z5476,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1765,Z6493,Z1765,Z1765⟩,⟨(R u117 Z2747 117),(R Z7352 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z192 1),(R (R (R Z4069 u15 15) u32 32) u96 96),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1178,(R (R Z5646 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u121 Z2112 121),Z6818,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2982 121),(R Z7626 u64 64),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z5060 u32 32) u96 96),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1364,(R Z5854 u124 124),Z1364,Z1364⟩,⟨Z2318,(R Z7030 u64 64),Z2318,Z2318⟩,⟨(R (R Z3311 u120 120) u124 124),Z7754,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z5343 u32 32) u96 96),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1544,Z6262,Z1544,Z1544⟩,⟨Z2607,Z7196,Z2607,Z2607⟩,Z3539⟩,⟨⟨(R u117 Z1053 117),(R (R Z5516 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u100 (R u68 Z1857 68) 100),Z6545,(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,⟨(R u117 Z2784 117),(R Z7430 u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u78 Z262 78),(R (R Z4437 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1235,Z5688,Z1235,Z1235⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6870 u110 110),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u121 Z3039 121),(R Z7651 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z618,(R (R Z5118 u32 32) u96 96),Z618,Z618⟩,⟨Z1391,Z5983,Z1391,Z1391⟩,⟨Z2407,(R (R Z7078 u74 74) u110 110),Z2407,Z2407⟩,⟨Z3353,(R Z7807 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z864,(R (R Z5378 u42 42) u120 120),Z864,Z864⟩,⟨Z1596,Z6342,Z1596,Z1596⟩,⟨Z2667,Z7251,Z2667,Z2667⟩,Z3581⟩,⟨⟨Z1093,(R (R (R Z5588 u32 32) u42 42) u96 96),Z1093,Z1093⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6626 u64 64),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2845 117),Z7468,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1124,(R (R Z5618 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u103 Z2004 103),Z6719,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u57 Z2927 57),(R Z7508 u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4982 u15 15) u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1299,(R (R Z5776 u42 42) u124 124),Z1299,Z1299⟩,⟨(R Z2237 u111 111),Z6915,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3180 u64 64),(R Z7681 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z651,(R Z5218 u120 120),Z651,Z651⟩,⟨Z1469,(R Z6129 u74 74),Z1469,Z1469⟩,⟨Z2498,(R Z7126 u74 74),Z2498,Z2498⟩,⟨Z3420,(R Z7844 u110 110),Z3420,Z3420⟩⟩,⟨⟨Z940,(R (R Z5434 u32 32) u96 96),Z940,Z940⟩,⟨(R (R Z1734 u36 36) u42 42),Z6442,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u53 Z2731 53),(R Z7306 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3875,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1155,(R (R (R Z5634 u32 32) u96 96) u120 120),Z1155,Z1155⟩,⟨(R (R Z2052 u36 36) u39 39),Z6781,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨Z2946,Z7586,Z2946,Z2946⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z5023 u15 15),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1338 u74 74),Z5822,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u100 Z2279 100),(R Z6979 u111 111),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R Z3233 u64 64),Z7721,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z739,(R (R Z5274 u42 42) u124 124),Z739,Z739⟩,⟨Z1518,Z6202,Z1518,Z1518⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7166 u64 64) u74 74),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3495⟩,⟨⟨(R u4 Z980 4),(R Z5490 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z1790 u36 36) u39 39),(R Z6517 u110 110),(R (R Z1790 u36 36) u39 39),(R (R Z1790 u36 36) u39 39)⟩,⟨(R u117 Z2752 117),Z7386,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4201 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1182,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1182,Z1182⟩,⟨(R u121 Z2121 121),(R Z6825 u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3001 57),(R (R Z7631 u64 64) u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z5075 u32 32) u96 96),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1370,(R Z5867 u124 124),Z1370,Z1370⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7041 u74 74),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7762 u64 64),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u78 Z788 78),(R (R Z5347 u32 32) u96 96),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1553,Z6286,Z1553,Z1553⟩,⟨Z2611,Z7209,Z2611,Z2611⟩,Z3546⟩,⟨⟨(R u117 Z1062 117),(R (R Z5520 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u100 (R u68 Z1863 68) 100),(R Z6557 u111 111),(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,⟨(R u117 Z2788 117),Z7438,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3753⟩⟩,⟨⟨⟨Z281,(R (R Z4449 u32 32) u96 96),Z281,Z281⟩,⟨(R u57 Z1248 57),(R Z5699 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2193,(R Z6874 u110 110),Z2193,Z2193⟩,⟨Z3072,Z7658,Z3072,Z3072⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z5122 u32 32) u96 96),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1398,Z5998,Z1398,Z1398⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z7087 u74 74),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3372,Z7818,Z3372,Z3372⟩⟩,⟨⟨Z887,(R Z5386 u120 120),Z887,Z887⟩,⟨(R Z1600 u96 96),Z6358,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2675,Z7263,Z2675,Z2675⟩,Z3586⟩,⟨⟨Z1103,(R (R Z5592 u32 32) u96 96),Z1103,Z1103⟩,⟨Z1935,(R Z6658 u110 110),Z1935,Z1935⟩,⟨Z2866,(R Z7475 u110 110),Z2866,Z2866⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3839,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1128,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1128,Z1128⟩,⟨(R u103 Z2016 103),(R Z6736 u74 74),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u121 Z2933 121),Z7520,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4986 u15 15) u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1310,(R Z5781 u42 42),Z1310,Z1310⟩,⟨(R Z2241 u111 111),Z6940,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3197,(R (R Z7686 u64 64) u111 111),Z3197,Z3197⟩⟩,⟨⟨(R u78 Z692 78),(R (R (R Z5237 u32 32) u42 42) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1473,(R Z6146 u74 74),Z1473,Z1473⟩,⟨(R (R Z2502 u110 110) u111 111),(R (R Z7136 u64 64) u74 74),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3427,(R (R Z7849 u110 110) u111 111),Z3427,Z3427⟩⟩,⟨⟨Z954,(R (R Z5438 u32 32) u96 96),Z954,Z954⟩,⟨Z1743,Z6466,Z1743,Z1743⟩,⟨(R u117 Z2737 117),Z7330,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3879,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1162,(R (R Z5638 u32 32) u96 96),Z1162,Z1162⟩,⟨(R u103 (R u100 Z2061 100) 103),(R Z6789 u110 110),(R u103 (R u100 Z2061 100) 103),(R u103 (R u100 Z2061 100) 103)⟩,⟨(R u57 Z2951 57),Z7603,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z493,(R (R Z5032 u15 15) u120 120),Z493,Z493⟩,⟨Z1343,(R Z5835 u124 124),Z1343,Z1343⟩,⟨Z2299,(R Z6991 u64 64),Z2299,Z2299⟩,⟨Z3244,(R Z7728 u110 110),Z3244,Z3244⟩⟩,⟨⟨Z748,(R Z5288 u120 120),Z748,Z748⟩,⟨(R (R Z1526 u14 14) u32 32),Z6226,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2580,(R (R (R Z7171 u64 64) u74 74) u111 111),Z2580,Z2580⟩,Z3505⟩,⟨⟨(R u4 Z987 4),(R Z5500 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z1802 103),Z6528,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2756 53),Z7409,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4333,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1195,(R Z5664 u42 42),Z1195,Z1195⟩,⟨(R u121 Z2128 121),Z6837,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3011 57),Z7636,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z555 4),Z5090,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1377,Z5954,Z1377,Z1377⟩,⟨(R Z2347 u111 111),(R (R Z7052 u64 64) u74 74),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3323,Z7782,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5351 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1571,Z6309,Z1571,Z1571⟩,⟨Z2635,Z7227,Z2635,Z2635⟩,Z3563⟩,⟨⟨(R u117 Z1069 117),(R (R Z5548 u42 42) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1888 53),Z6570,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2807 53),(R Z7443 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3759⟩⟩,⟨⟨⟨Z321,(R (R Z4463 u32 32) u96 96),Z321,Z321⟩,⟨(R u121 Z1268 121),(R Z5759 u42 42),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2200,(R Z6879 u110 110),Z2200,Z2200⟩,⟨(R Z3077 u64 64),(R Z7664 u111 111),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z5126 u32 32) u96 96),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1410,Z6021,Z1410,Z1410⟩,⟨Z2458,(R Z7105 u74 74),Z2458,Z2458⟩,⟨Z3378,(R Z7832 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z897,(R Z5404 u120 120),Z897,Z897⟩,⟨(R Z1604 u96 96),Z6370,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R Z2690 u36 36),Z7278,(R Z2690 u36 36),(R Z2690 u36 36)⟩,Z3593⟩,⟨⟨Z1110,(R (R Z5596 u32 32) u96 96),Z1110,Z1110⟩,⟨Z1945,(R Z6672 u64 64),Z1945,Z1945⟩,⟨(R Z2881 u64 64),(R Z7479 u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3805,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1117,(R (R (R Z5611 u32 32) u42 42) u96 96),Z1117,Z1117⟩,⟨Z1963,(R (R Z6697 u64 64) u110 110),Z1963,Z1963⟩,⟨(R u57 Z2916 57),(R (R Z7485 u64 64) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4924 u15 15) u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1277 121),(R (R Z5765 u42 42) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2217,(R Z6889 u74 74),Z2217,Z2217⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7674 u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z5174 u120 120),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z6078,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2467,(R Z7113 u74 74),Z2467,Z2467⟩,⟨Z3386,(R (R Z7837 u110 110) u111 111),Z3386,Z3386⟩⟩,⟨⟨(R (R Z914 u66 66) u84 84),(R (R Z5418 u32 32) u96 96),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨(R u65 Z1689 65),Z6409,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2723 53),Z7285,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3602⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3860,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1135,(R (R Z5627 u32 32) u96 96),Z1135,Z1135⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z6746 u74 74),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u121 Z2939 121),Z7555,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4994 u15 15),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1319,Z5797,Z1319,Z1319⟩,⟨Z2261,Z6969,Z2261,Z2261⟩,⟨(R Z3207 u110 110),(R Z7696 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R Z5242 u32 32) u96 96),(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1497,(R Z6164 u74 74),Z1497,Z1497⟩,⟨Z2507,(R Z7156 u74 74),Z2507,Z2507⟩,Z3446⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5449,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u100 Z1752 100),Z6486,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u117 Z2742 117),Z7341,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3884,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1174,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1174,Z1174⟩,⟨(R u57 Z2099 57),Z6804,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2979 121),Z7621,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z532,(R Z5042 u15 15),Z532,Z532⟩,⟨Z1351,(R Z5843 u120 120),Z1351,Z1351⟩,⟨Z2310,(R Z7023 u110 110),Z2310,Z2310⟩,⟨(R Z3261 u111 111),(R Z7740 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z757 u111 111),(R (R Z5327 u32 32) u96 96),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1535,Z6246,Z1535,Z1535⟩,⟨Z2601,(R Z7187 u64 64),Z2601,Z2601⟩,Z3534⟩,⟨⟨(R u53 Z1032 53),(R (R Z5513 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u100 (R u68 Z1851 68) 100),Z6538,(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,⟨(R u53 Z2761 53),Z7426,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3735⟩⟩,⟨⟨⟨(R Z249 u14 14),(R (R (R Z4431 u32 32) u42 42) u96 96),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R (R (R Z1232 u72 72) u96 96) u120 120),(R Z5670 u42 42),(R (R (R Z1232 u72 72) u96 96) u120 120),(R (R (R Z1232 u72 72) u96 96) u120 120)⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z6860 u111 111),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨(R u121 Z3036 121),Z7641,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z5102 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1388,Z5978,Z1388,Z1388⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z7071 u74 74),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3341,(R Z7796 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z851 65),(R Z5359 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1593,(R Z6333 u110 110),Z1593,Z1593⟩,⟨Z2663,Z7242,Z2663,Z2663⟩,Z3574⟩,⟨⟨Z1087,(R Z5568 u120 120),Z1087,Z1087⟩,⟨(R u117 Z1907 117),(R Z6614 u110 110),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2821 53),Z7459,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3827,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1121,(R (R (R Z5615 u32 32) u42 42) u96 96),Z1121,Z1121⟩,⟨(R Z1974 u110 110),(R Z6710 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2921 57),Z7501,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4966 u15 15) u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1288,(R Z5772 u42 42),Z1288,Z1288⟩,⟨Z2225,(R Z6899 u74 74),Z2225,Z2225⟩,⟨Z3158,(R Z7678 u110 110),Z3158,Z3158⟩⟩,⟨⟨Z639,(R (R Z5195 u32 32) u96 96),Z639,Z639⟩,⟨Z1447,(R Z6118 u74 74),Z1447,Z1447⟩,⟨(R Z2477 u64 64),(R Z7122 u74 74),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3415,(R (R Z7841 u64 64) u111 111),Z3415,Z3415⟩⟩,⟨⟨Z924,(R Z5428 u124 124),Z924,Z924⟩,⟨(R u65 Z1703 65),Z6426,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2727 53),(R Z7292 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3868,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1151,(R (R Z5631 u32 32) u96 96),Z1151,Z1151⟩,⟨Z2044,Z6762,Z2044,Z2044⟩,⟨(R u121 Z2943 121),(R Z7574 u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5017 u15 15) u42 42) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1335 u74 74),Z5817,(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2269,Z6976,Z2269,Z2269⟩,⟨Z3230,Z7718,Z3230,Z3230⟩⟩,⟨⟨Z734,(R (R Z5246 u32 32) u96 96),Z734,Z734⟩,⟨Z1505,Z6182,Z1505,Z1505⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7161 u74 74),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3472⟩,⟨⟨(R u4 Z973 4),(R Z5478 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1779,Z6494,Z1779,Z1779⟩,⟨(R u117 Z2748 117),(R Z7361 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z193 1),(R (R (R Z4071 u15 15) u32 32) u96 96),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1179,(R (R (R (R Z5647 u32 32) u96 96) u120 120) u124 124),Z1179,Z1179⟩,⟨(R u121 Z2115 121),Z6821,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2998 u124 124),(R Z7628 u110 110),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z5069 u120 120),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1365,Z5855,Z1365,Z1365⟩,⟨Z2319,(R (R Z7033 u64 64) u110 110),Z2319,Z2319⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7757,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z5344 u32 32) u96 96),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u78 Z1545 78),Z6266,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2608,Z7197,Z2608,Z2608⟩,Z3540⟩,⟨⟨(R u117 Z1056 117),(R (R (R Z5517 u32 32) u96 96) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u100 (R u68 Z1859 68) 100),Z6546,(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,⟨(R u117 Z2785 117),(R Z7431 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3746⟩⟩,⟨⟨⟨(R u78 Z263 78),(R (R Z4439 u32 32) u96 96),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1239 57),(R Z5689 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6871 u111 111),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R u121 Z3040 121),Z7655,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z619,(R (R Z5119 u32 32) u96 96),Z619,Z619⟩,⟨Z1392,Z5984,Z1392,Z1392⟩,⟨Z2413,(R Z7080 u74 74),Z2413,Z2413⟩,⟨Z3355,(R (R Z7812 u110 110) u111 111),Z3355,Z3355⟩⟩,⟨⟨Z879,(R (R Z5379 u42 42) u124 124),Z879,Z879⟩,⟨Z1597,Z6344,Z1597,Z1597⟩,⟨Z2668,Z7255,Z2668,Z2668⟩,Z3582⟩,⟨⟨Z1098,(R (R Z5589 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u117 Z1914 117),(R Z6638 u110 110),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7470 u110 110),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1125,(R (R Z5619 u32 32) u96 96),Z1125,Z1125⟩,⟨(R u103 Z2007 103),Z6725,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u57 Z2929 57),Z7510,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4983 u15 15) u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1300,(R Z5777 u42 42),Z1300,Z1300⟩,⟨(R Z2238 u111 111),(R Z6916 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3181 u64 64),(R (R Z7682 u110 110) u111 111),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5222 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1470,(R Z6130 u74 74),Z1470,Z1470⟩,⟨Z2499,(R (R Z7127 u64 64) u74 74),Z2499,Z2499⟩,⟨Z3422,(R (R Z7845 u64 64) u110 110),Z3422,Z3422⟩⟩,⟨⟨Z941,(R (R Z5435 u32 32) u96 96),Z941,Z941⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6446 u64 64),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u53 Z2732 53),Z7308,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3639⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3876,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1157,(R (R (R Z5635 u32 32) u96 96) u124 124),Z1157,Z1157⟩,⟨(R (R Z2055 u36 36) u39 39),Z6782,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨(R u57 Z2947 57),Z7595,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z5028 u15 15),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1339 u74 74),Z5823,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6980,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z3234 u64 64),(R Z7722 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z742,Z5278,Z742,Z742⟩,⟨(R (R Z1521 u14 14) u32 32),Z6206,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7168 u74 74) u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3498⟩,⟨⟨(R u4 Z982 4),Z5494,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1791 u39 39),(R Z6519 u110 110),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2753,(R Z7387 u64 64),Z2753,Z2753⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4203 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1186,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1186,Z1186⟩,⟨(R u121 Z2123 121),(R Z6826 u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3002 57),(R Z7632 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z5078 u42 42),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1373,(R Z5872 u124 124),Z1373,Z1373⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7042 u74 74),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R Z7765 u64 64) u110 110),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u96 96),(R (R (R Z5348 u32 32) u96 96) u120 120),(R (R (R Z809 u72 72) u76 76) u96 96),(R (R (R Z809 u72 72) u76 76) u96 96)⟩,⟨Z1564,(R Z6289 u64 64),Z1564,Z1564⟩,⟨Z2613,Z7213,Z2613,Z2613⟩,Z3547⟩,⟨⟨(R u117 Z1064 117),(R Z5522 u42 42),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u100 (R u68 Z1864 68) 100),Z6561,(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,⟨(R u117 Z2789 117),Z7439,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3754⟩⟩,⟨⟨⟨(R (R Z303 u15 15) u39 39),(R (R (R Z4457 u32 32) u96 96) u124 124),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u57 Z1253 57),(R Z5705 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2194,Z6876,Z2194,Z2194⟩,⟨(R Z3073 u64 64),(R Z7659 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R (R Z5123 u32 32) u96 96) u120 120),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1403,Z6002,Z1403,Z1403⟩,⟨Z2454,(R Z7089 u74 74),Z2454,Z2454⟩,⟨Z3373,(R Z7819 u110 110),Z3373,Z3373⟩⟩,⟨⟨Z888,Z5390,Z888,Z888⟩,⟨(R Z1601 u96 96),Z6361,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2677,Z7266,Z2677,Z2677⟩,Z3587⟩,⟨⟨Z1105,(R (R Z5593 u32 32) u96 96),Z1105,Z1105⟩,⟨Z1937,Z6666,Z1937,Z1937⟩,⟨Z2872,(R Z7476 u111 111),Z2872,Z2872⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3841,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,(R (R Z5623 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u103 Z2022 103),(R Z6737 u74 74),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u121 Z2934 121),Z7525,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4987 u15 15) u32 32) u96 96) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1311,(R (R (R Z5783 u42 42) u120 120) u124 124),Z1311,Z1311⟩,⟨Z2242,Z6941,Z2242,Z2242⟩,⟨Z3199,(R Z7687 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),(R (R Z5238 u32 32) u96 96),(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨Z1474,(R Z6148 u74 74),Z1474,Z1474⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z7139 u74 74),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3428,(R (R (R Z7850 u64 64) u110 110) u111 111),Z3428,Z3428⟩⟩,⟨⟨Z956,(R (R (R Z5439 u32 32) u96 96) u120 120),Z956,Z956⟩,⟨Z1744,Z6470,Z1744,Z1744⟩,⟨(R u117 Z2738 117),Z7332,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3880,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1163,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1163,Z1163⟩,⟨(R u100 Z2067 100),Z6791,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z2953 57),Z7616,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z5034 u15 15),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1344,Z5837,Z1344,Z1344⟩,⟨Z2300,(R Z7000 u64 64),Z2300,Z2300⟩,⟨Z3246,(R (R Z7729 u64 64) u110 110),Z3246,Z3246⟩⟩,⟨⟨(R Z753 u111 111),(R Z5289 u124 124),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1531,(R Z6229 u64 64),Z1531,Z1531⟩,⟨Z2581,(R (R Z7172 u64 64) u74 74),Z2581,Z2581⟩,Z3506⟩,⟨⟨(R u4 Z989 4),(R Z5506 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z1803 103),(R Z6529 u64 64),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2757 53),Z7411,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4369 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1198,(R Z5665 u42 42),Z1198,Z1198⟩,⟨Z2131,(R Z6838 u64 64),Z2131,Z2131⟩,⟨(R u57 Z3012 57),Z7637,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z557 4),Z5093,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1381,(R Z5958 u74 74),Z1381,Z1381⟩,⟨Z2350,(R Z7056 u74 74),Z2350,Z2350⟩,⟨Z3327,Z7785,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z840 65),Z5355,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1574 u15 15) u32 32),Z6318,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2639,Z7232,Z2639,Z2639⟩,Z3564⟩,⟨⟨Z1070,(R Z5549 u42 42),Z1070,Z1070⟩,⟨(R u53 Z1891 53),Z6594,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2808 53),Z7447,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3760⟩⟩,⟨⟨⟨(R u103 Z322 103),(R (R Z4465 u32 32) u96 96),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨(R u121 Z1270 121),(R Z5761 u42 42),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,(R (R Z6880 u64 64) u110 110),Z2207,Z2207⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7666 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z629 78),Z5130,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1415 u32 32),Z6022,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2459,(R Z7107 u74 74),Z2459,Z2459⟩,⟨Z3380,(R Z7833 u110 110),Z3380,Z3380⟩⟩,⟨⟨Z899,Z5406,Z899,Z899⟩,⟨Z1659,Z6374,Z1659,Z1659⟩,⟨(R u100 Z2695 100),(R Z7279 u110 110),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3594⟩,⟨⟨Z1113,(R (R Z5597 u32 32) u96 96),Z1113,Z1113⟩,⟨Z1946,Z6682,Z1946,Z1946⟩,⟨(R Z2883 u64 64),(R Z7480 u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3806,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1118,(R (R (R Z5612 u32 32) u42 42) u96 96),Z1118,Z1118⟩,⟨Z1966,(R (R Z6700 u64 64) u110 110),Z1966,Z1966⟩,⟨(R u57 Z2917 57),(R Z7486 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4927 u15 15) u42 42),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1279 121),(R Z5766 u42 42),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,(R Z6890 u74 74),Z2219,Z2219⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7675 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z635 78),Z5178,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z6102 u74 74),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨Z2469,(R (R Z7114 u74 74) u110 110),Z2469,Z2469⟩,⟨Z3388,(R Z7838 u110 110),Z3388,Z3388⟩⟩,⟨⟨(R Z915 u66 66),Z5423,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u65 Z1692 65),Z6410,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2724 53),(R Z7286 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3603⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3861,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1137,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1137,Z1137⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z6747 u64 64) u74 74),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u121 Z2940 121),(R Z7556 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4995 u15 15),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1325,(R Z5798 u120 120),Z1325,Z1325⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6970 u64 64),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R Z3208 u110 110),Z7703,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R (R Z5243 u32 32) u96 96) u120 120),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1498,(R (R Z6168 u64 64) u74 74),Z1498,Z1498⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7158 u74 74),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3469⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5465 u42 42),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1755,(R Z6490 u64 64),Z1755,Z1755⟩,⟨(R u117 Z2744 117),(R Z7342 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3885,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1176,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1176,Z1176⟩,⟨(R u57 Z2100 57),Z6806,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2980 121),(R Z7622 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z535,(R (R Z5044 u15 15) u124 124),Z535,Z535⟩,⟨Z1358,Z5845,Z1358,Z1358⟩,⟨Z2313,Z7025,Z2313,Z2313⟩,⟨(R Z3263 u111 111),(R Z7747 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z758,(R (R Z5340 u32 32) u96 96),Z758,Z758⟩,⟨(R u78 Z1536 78),Z6253,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2602,Z7190,Z2602,Z2602⟩,Z3536⟩,⟨⟨(R u53 Z1033 53),(R (R Z5514 u32 32) u96 96),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u100 (R u68 Z1853 68) 100),Z6541,(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,⟨(R u53 Z2762 53),Z7428,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3737⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R Z4433 u32 32) u96 96),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120),Z5680,(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120)⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z6862 u64 64),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u121 Z3037 121),(R Z7642 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z5115 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1389,Z5981,Z1389,Z1389⟩,⟨Z2402,(R Z7076 u74 74),Z2402,Z2402⟩,⟨Z3351,(R Z7805 u111 111),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z854 65),(R Z5360 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1594,(R Z6334 u110 110),Z1594,Z1594⟩,⟨Z2665,Z7246,Z2665,Z2665⟩,Z3575⟩,⟨⟨Z1088,Z5572,Z1088,Z1088⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6618 u111 111),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2843 117),Z7462,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3828,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1122,(R (R (R Z5616 u32 32) u42 42) u96 96),Z1122,Z1122⟩,⟨(R Z1975 u110 110),(R Z6712 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2922 57),Z7502,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4979 u15 15) u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1289,(R Z5774 u42 42),Z1289,Z1289⟩,⟨Z2230,Z6905,Z2230,Z2230⟩,⟨Z3175,(R Z7679 u111 111),Z3175,Z3175⟩⟩,⟨⟨Z640,(R (R Z5209 u32 32) u96 96),Z640,Z640⟩,⟨Z1450,(R Z6122 u74 74),Z1450,Z1450⟩,⟨(R Z2478 u64 64),(R Z7123 u74 74),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3417,(R Z7842 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z935,(R (R Z5431 u32 32) u96 96),Z935,Z935⟩,⟨Z1706,Z6430,Z1706,Z1706⟩,⟨(R u53 Z2728 53),Z7301,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3873,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1153,(R (R Z5632 u32 32) u96 96),Z1153,Z1153⟩,⟨Z2046,Z6767,Z2046,Z2046⟩,⟨(R u121 Z2944 121),Z7576,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5021 u15 15),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1336,Z5818,Z1336,Z1336⟩,⟨(R u100 Z2270 100),Z6977,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3231,(R Z7719 u110 110),Z3231,Z3231⟩⟩,⟨⟨Z736,(R Z5268 u42 42),Z736,Z736⟩,⟨Z1507,Z6186,Z1507,Z1507⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7162 u64 64) u74 74),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3489⟩,⟨⟨(R u4 Z976 4),Z5481,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z1787 u36 36) u39 39),Z6502,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u117 Z2749 117),Z7368,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4137 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1180,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1180,Z1180⟩,⟨(R u121 Z2117 121),Z6823,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2999,(R (R Z7629 u64 64) u110 110),Z2999,Z2999⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5070 u124 124),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1367,(R Z5860 u124 124),Z1367,Z1367⟩,⟨Z2320,(R Z7036 u64 64),Z2320,Z2320⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7758 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z5345 u32 32) u96 96),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u78 Z1546 78),(R Z6277 u110 110),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2609,Z7200,Z2609,Z2609⟩,Z3543⟩,⟨⟨(R u117 Z1058 117),(R (R (R Z5518 u32 32) u96 96) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u100 (R u68 Z1860 68) 100),Z6549,(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨(R u117 Z2786 117),Z7432,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3749⟩⟩,⟨⟨⟨(R u78 Z274 78),(R (R Z4441 u32 32) u96 96),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u57 Z1242 57),Z5693,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z6872,Z2189,Z2189⟩,⟨(R u121 Z3041 121),(R Z7656 u110 110),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z5120 u32 32) u96 96),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1393,Z5989,Z1393,Z1393⟩,⟨(R (R Z2423 u15 15) u39 39),(R (R Z7081 u64 64) u74 74),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3357,(R (R Z7814 u64 64) u110 110),Z3357,Z3357⟩⟩,⟨⟨Z882,(R Z5381 u42 42),Z882,Z882⟩,⟨Z1598,(R Z6345 u64 64),Z1598,Z1598⟩,⟨Z2671,(R Z7256 u64 64),Z2671,Z2671⟩,Z3583⟩,⟨⟨Z1100,(R (R Z5590 u32 32) u96 96),Z1100,Z1100⟩,⟨(R u117 Z1917 117),(R Z6642 u111 111),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2847 117),Z7472,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1126,(R (R Z5620 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u103 Z2010 103),(R Z6733 u74 74),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u121 Z2930 121),(R Z7511 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4984 u15 15) u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1302,(R (R Z5779 u42 42) u120 120),Z1302,Z1302⟩,⟨Z2239,Z6920,Z2239,Z2239⟩,⟨(R Z3182 u64 64),(R Z7683 u110 110),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 Z681 78),(R Z5225 u42 42),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1471,(R Z6138 u74 74),Z1471,Z1471⟩,⟨Z2500,(R Z7131 u74 74),Z2500,Z2500⟩,⟨Z3424,(R (R Z7847 u64 64) u111 111),Z3424,Z3424⟩⟩,⟨⟨Z942,(R (R Z5436 u32 32) u96 96),Z942,Z942⟩,⟨(R (R Z1738 u36 36) u42 42),Z6453,(R (R Z1738 u36 36) u42 42),(R (R Z1738 u36 36) u42 42)⟩,⟨(R u53 Z2735 53),Z7318,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3877,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1160,(R (R Z5636 u32 32) u96 96),Z1160,Z1160⟩,⟨(R u103 (R u100 Z2057 100) 103),Z6787,(R u103 (R u100 Z2057 100) 103),(R u103 (R u100 Z2057 100) 103)⟩,⟨(R u57 Z2948 57),(R Z7596 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z5029 u15 15),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R Z1340 u74 74),Z5826,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2295,(R Z6981 u64 64),Z2295,Z2295⟩,⟨(R Z3235 u64 64),(R Z7726 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z743,(R Z5282 u124 124),Z743,Z743⟩,⟨(R (R Z1523 u14 14) u32 32),(R Z6218 u110 110),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2560,(R (R (R Z7169 u64 64) u74 74) u110 110),Z2560,Z2560⟩,Z3500⟩,⟨⟨(R u4 Z984 4),(R Z5495 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 (R u100 Z1796 100) 103),(R Z6521 u111 111),(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨(R u53 Z2754 53),(R Z7397 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4261 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1189,(R (R Z5652 u32 32) u96 96),Z1189,Z1189⟩,⟨(R u121 Z2125 121),Z6827,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3003 57),Z7633,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z551 4),Z5088,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1374,Z5914,Z1374,Z1374⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7047 u74 74),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3317,(R (R Z7767 u64 64) u111 111),Z3317,Z3317⟩⟩,⟨⟨Z811,(R (R (R Z5349 u32 32) u96 96) u124 124),Z811,Z811⟩,⟨Z1566,Z6302,Z1566,Z1566⟩,⟨Z2623,Z7220,Z2623,Z2623⟩,Z3548⟩,⟨⟨(R u117 Z1065 117),(R Z5542 u42 42),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1871,Z6562,Z1871,Z1871⟩,⟨(R Z2805 u120 120),(R Z7440 u110 110),(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3756⟩⟩,⟨⟨⟨(R Z304 u39 39),(R (R (R Z4459 u32 32) u96 96) u124 124),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u57 Z1254 57),(R Z5753 u42 42),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2196,(R Z6877 u64 64),Z2196,Z2196⟩,⟨(R Z3074 u64 64),Z7661,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z626 78),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1404,Z6006,Z1404,Z1404⟩,⟨Z2455,(R Z7093 u74 74),Z2455,Z2455⟩,⟨Z3375,(R Z7820 u111 111),Z3375,Z3375⟩⟩,⟨⟨Z890,(R Z5393 u120 120),Z890,Z890⟩,⟨(R Z1602 u96 96),Z6362,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2681,Z7272,Z2681,Z2681⟩,Z3589⟩,⟨⟨Z1107,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1107,Z1107⟩,⟨Z1939,Z6668,Z1939,Z1939⟩,⟨Z2878,Z7477,Z2878,Z2878⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1130,(R (R Z5624 u32 32) u96 96),Z1130,Z1130⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z6740 u74 74),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u121 Z2936 121),Z7529,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R (R Z4988 u15 15) u32 32) u96 96) u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1312,(R (R Z5786 u42 42) u124 124),Z1312,Z1312⟩,⟨Z2248,Z6944,Z2248,Z2248⟩,⟨Z3202,Z7691,Z3202,Z3202⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R Z5239 u32 32) u96 96),(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1476,(R Z6150 u74 74),Z1476,Z1476⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z7143 u74 74),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3430,(R (R Z7851 u64 64) u110 110),Z3430,Z3430⟩⟩,⟨⟨Z958,(R (R (R Z5440 u32 32) u96 96) u124 124),Z958,Z958⟩,⟨Z1746,(R Z6477 u110 110),Z1746,Z1746⟩,⟨(R u117 Z2739 117),Z7337,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3881,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1164,(R (R (R Z5640 u32 32) u96 96) u124 124),Z1164,Z1164⟩,⟨Z2083,(R Z6792 u64 64),Z2083,Z2083⟩,⟨(R u57 Z2955 57),(R Z7617 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z5035 u15 15),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1346,Z5838,Z1346,Z1346⟩,⟨Z2302,Z7007,Z2302,Z2302⟩,⟨(R Z3258 u111 111),(R Z7730 u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z754 u111 111),(R Z5294 u120 120),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u78 Z1532 78),(R Z6232 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2582,Z7176,Z2582,Z2582⟩,Z3527⟩,⟨⟨(R u4 Z990 4),(R (R Z5509 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1805,(R Z6532 u64 64),Z1805,Z1805⟩,⟨(R u53 Z2758 53),Z7417,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z4371 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1203 u32 32),(R Z5666 u42 42),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2164,Z6842,Z2164,Z2164⟩,⟨(R u57 Z3013 57),Z7638,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z560 4),Z5094,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1384,Z5962,Z1384,Z1384⟩,⟨Z2351,(R Z7062 u74 74),Z2351,Z2351⟩,⟨Z3331,(R Z7786 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z843 65),Z5356,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1590,Z6326,Z1590,Z1590⟩,⟨Z2646,Z7233,Z2646,Z2646⟩,Z3566⟩,⟨⟨Z1076,(R Z5550 u42 42),Z1076,Z1076⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6602,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2810 53),Z7451,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u103 Z323 103),(R (R Z4467 u32 32) u96 96),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u121 Z1271 121),(R Z5762 u42 42),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,(R Z6881 u111 111),Z2210,Z2210⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7667,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z631 78),Z5131,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1417 u32 32),Z6054,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2461,(R Z7108 u74 74),Z2461,Z2461⟩,⟨Z3382,(R Z7834 u111 111),Z3382,Z3382⟩⟩,⟨⟨Z908,Z5407,Z908,Z908⟩,⟨(R u1 Z1663 1),Z6378,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z7280 u111 111),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩,Z3595⟩,⟨⟨Z1114,(R (R (R Z5608 u32 32) u42 42) u96 96),Z1114,Z1114⟩,⟨Z1948,(R Z6688 u64 64),Z1948,Z1948⟩,⟨(R Z2884 u64 64),(R Z7482 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1119,(R (R (R (R Z5613 u32 32) u42 42) u96 96) u120 120),Z1119,Z1119⟩,⟨(R Z1971 u110 110),(R Z6702 u111 111),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2918 57),(R (R Z7487 u64 64) u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4939 u15 15) u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),(R Z5768 u42 42),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,(R Z6895 u74 74),Z2223,Z2223⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7676,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z637,(R Z5179 u120 120),Z637,Z637⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R Z6110 u74 74),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,⟨Z2472,(R (R Z7115 u74 74) u111 111),Z2472,Z2472⟩,⟨Z3412,(R (R Z7839 u64 64) u110 110),Z3412,Z3412⟩⟩,⟨⟨(R (R Z916 u66 66) u84 84),Z5424,(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨(R u65 Z1698 65),Z6418,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2725 53),(R Z7288 u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3611⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3862,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1146,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1146,Z1146⟩,⟨(R (R u103 Z2029 103) u111 111),Z6752,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u121 Z2941 121),(R Z7566 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5000 u15 15),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1327,Z5802,Z1327,Z1327⟩,⟨(R (R Z2266 u36 36) u42 42),Z6971,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R Z3209 u110 110),Z7710,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z732,(R (R (R Z5244 u32 32) u96 96) u124 124),Z732,Z732⟩,⟨Z1499,Z6170,Z1499,Z1499⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7159 u74 74) u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3470⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5468 u42 42),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1763 u66 66),(R Z6492 u64 64),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u117 Z2745 117),Z7351,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3886,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1177,(R (R Z5645 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u57 Z2102 57),Z6816,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2981 121),Z7625,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z538,(R (R Z5048 u15 15) u124 124),Z538,Z538⟩,⟨Z1363,(R Z5849 u120 120),Z1363,Z1363⟩,⟨Z2316,(R Z7026 u64 64),Z2316,Z2316⟩,⟨Z3293,(R Z7753 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z5342 u32 32) u42 42) u96 96),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u78 Z1543 78),Z6258,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2606,Z7191,Z2606,Z2606⟩,Z3538⟩,⟨⟨(R u53 Z1038 53),(R (R Z5515 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u100 (R u68 Z1854 68) 100),Z6542,(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨(R u53 Z2763 53),Z7429,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3738⟩⟩,⟨⟨⟨(R Z254 u14 14),(R (R Z4435 u32 32) u96 96),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120),Z5687,(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120)⟩,⟨(R Z2186 u74 74),Z6869,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u121 Z3038 121),Z7643,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z599,(R (R (R Z5117 u32 32) u42 42) u96 96),Z599,Z599⟩,⟨Z1390,Z5982,Z1390,Z1390⟩,⟨Z2404,(R Z7077 u74 74),Z2404,Z2404⟩,⟨Z3352,Z7806,Z3352,Z3352⟩⟩,⟨⟨Z859,Z5361,Z859,Z859⟩,⟨Z1595,(R Z6337 u111 111),Z1595,Z1595⟩,⟨Z2666,(R Z7247 u64 64),Z2666,Z2666⟩,Z3579⟩,⟨⟨Z1090,(R Z5585 u124 124),Z1090,Z1090⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6622,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7466,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3829,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1123,(R (R Z5617 u32 32) u96 96),Z1123,Z1123⟩,⟨(R Z1976 u110 110),(R Z6713 u74 74),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2926 57),Z7506,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R (R Z4981 u15 15) u32 32) u42 42) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1290,(R (R Z5775 u42 42) u120 120),Z1290,Z1290⟩,⟨(R Z2236 u111 111),Z6911,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3179 u64 64),Z7680,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z641,Z5217,Z641,Z641⟩,⟨Z1459,(R Z6126 u74 74),Z1459,Z1459⟩,⟨Z2497,(R (R Z7124 u74 74) u110 110),Z2497,Z2497⟩,⟨Z3418,(R (R Z7843 u110 110) u111 111),Z3418,Z3418⟩⟩,⟨⟨Z938,(R (R (R Z5433 u32 32) u42 42) u96 96),Z938,Z938⟩,⟨Z1712,(R Z6438 u111 111),Z1712,Z1712⟩,⟨(R u53 Z2729 53),Z7305,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3874,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1154,(R (R Z5633 u32 32) u96 96),Z1154,Z1154⟩,⟨Z2050,Z6773,Z2050,Z2050⟩,⟨(R u121 Z2945 121),(R Z7577 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z436 u74 74),(R Z5022 u15 15),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1337 u74 74),(R Z5819 u120 120),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u100 Z2273 100),(R Z6978 u110 110),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R Z3232 u64 64),(R Z7720 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z737,(R (R Z5273 u42 42) u120 120),Z737,Z737⟩,⟨Z1509,Z6193,Z1509,Z1509⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7165 u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3493⟩,⟨⟨(R u4 Z978 4),Z5489,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z1788 u36 36) u39 39),Z6512,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u117 Z2751 117),Z7383,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4139 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1181,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1181,Z1181⟩,⟨(R u121 Z2119 121),Z6824,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3000 57),(R Z7630 u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z5073,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1368,(R Z5866 u124 124),Z1368,Z1368⟩,⟨Z2321,(R Z7038 u74 74),Z2321,Z2321⟩,⟨(R (R Z3314 u96 96) u120 120),Z7761,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5346 u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1548 u96 96),(R Z6282 u111 111),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2610,(R Z7201 u64 64),Z2610,Z2610⟩,Z3545⟩,⟨⟨(R u117 Z1059 117),(R (R Z5519 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u100 (R u68 Z1862 68) 100),(R Z6553 u110 110),(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,⟨(R u117 Z2787 117),(R Z7433 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3750⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u72 72),(R (R Z4443 u32 32) u96 96),(R (R Z277 u66 66) u72 72),(R (R Z277 u66 66) u72 72)⟩,⟨(R u57 Z1244 57),(R Z5698 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2191,(R Z6873 u64 64),Z2191,Z2191⟩,⟨Z3067,(R Z7657 u111 111),Z3067,Z3067⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z5121 u32 32) u96 96),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1394,Z5994,Z1394,Z1394⟩,⟨(R (R Z2425 u15 15) u39 39),(R Z7084 u74 74),(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3359,(R Z7817 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z885,Z5384,Z885,Z885⟩,⟨Z1599,Z6350,Z1599,Z1599⟩,⟨Z2673,Z7259,Z2673,Z2673⟩,Z3585⟩,⟨⟨Z1101,(R (R Z5591 u32 32) u96 96),Z1101,Z1101⟩,⟨Z1924,Z6646,Z1924,Z1924⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7474,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3837,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1127,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1127,Z1127⟩,⟨(R u103 Z2013 103),(R Z6734 u74 74),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u121 Z2932 121),Z7516,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z387,(R (R (R Z4985 u15 15) u32 32) u96 96),Z387,Z387⟩,⟨Z1305,(R (R Z5780 u42 42) u124 124),Z1305,Z1305⟩,⟨(R Z2240 u111 111),Z6934,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3183,(R (R Z7684 u64 64) u110 110),Z3183,Z3183⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z5235 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1472,(R Z6142 u74 74),Z1472,Z1472⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z7135 u74 74),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3425,(R Z7848 u64 64),Z3425,Z3425⟩⟩,⟨⟨Z943,(R (R Z5437 u32 32) u96 96),Z943,Z943⟩,⟨(R u100 Z1740 100),Z6462,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u53 Z2736 53),Z7320,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3878,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1161,(R (R Z5637 u32 32) u96 96),Z1161,Z1161⟩,⟨(R u103 Z2058 103),Z6788,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u57 Z2950 57),Z7600,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z5030 u15 15),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1341,(R Z5834 u120 120),Z1341,Z1341⟩,⟨Z2297,Z6990,Z2297,Z2297⟩,⟨Z3237,(R (R Z7727 u110 110) u111 111),Z3237,Z3237⟩⟩,⟨⟨Z745,Z5285,Z745,Z745⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z6222 u111 111),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2576,(R (R Z7170 u74 74) u111 111),Z2576,Z2576⟩,Z3501⟩,⟨⟨(R u4 Z986 4),(R Z5499 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u100 Z1799 100),Z6526,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u53 Z2755 53),Z7405,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4263 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1192,(R Z5663 u42 42),Z1192,Z1192⟩,⟨(R u121 Z2126 121),(R Z6828 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3010 57),Z7634,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z5089 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1375,Z5947,Z1375,Z1375⟩,⟨(R Z2346 u110 110),(R Z7051 u74 74),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3319,(R Z7768 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5350 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1568,Z6305,Z1568,Z1568⟩,⟨Z2634,Z7225,Z2634,Z2634⟩,Z3550⟩,⟨⟨(R u117 Z1067 117),(R Z5543 u42 42),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1879 53),(R Z6568 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2806,Z7442,Z2806,Z2806⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z306 u15 15) u39 39),(R (R Z4461 u32 32) u96 96),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R u121 Z1265 121),(R (R Z5757 u42 42) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2198,(R (R Z6878 u110 110) u111 111),Z2198,Z2198⟩,⟨(R Z3075 u64 64),(R Z7663 u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z5125 u32 32) u96 96),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1409,(R Z6018 u111 111),Z1409,Z1409⟩,⟨Z2456,(R Z7101 u74 74),Z2456,Z2456⟩,⟨Z3376,(R Z7822 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z895,(R Z5399 u120 120),Z895,Z895⟩,⟨(R Z1603 u96 96),Z6366,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2684,Z7276,Z2684,Z2684⟩,Z3591⟩,⟨⟨Z1108,(R (R (R Z5595 u32 32) u96 96) u124 124),Z1108,Z1108⟩,⟨Z1942,(R Z6670 u64 64),Z1942,Z1942⟩,⟨(R Z2880 u64 64),(R Z7478 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3858,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1132,(R (R Z5625 u32 32) u96 96),Z1132,Z1132⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z6742 u74 74),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u121 Z2937 121),(R Z7530 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4989 u15 15) u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1313,(R (R Z5787 u42 42) u124 124),Z1313,Z1313⟩,⟨Z2249,(R Z6945 u64 64),Z2249,Z2249⟩,⟨(R Z3205 u110 110),(R Z7693 u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R Z5240 u32 32) u96 96),(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1495,(R (R Z6158 u74 74) u111 111),Z1495,Z1495⟩,⟨(R Z2505 u111 111),(R Z7146 u74 74),(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3441,(R (R Z7852 u64 64) u111 111),Z3441,Z3441⟩⟩,⟨⟨Z961,(R (R Z5441 u32 32) u96 96),Z961,Z961⟩,⟨(R u100 Z1749 100),(R Z6478 u110 110),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u117 Z2740 117),Z7338,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3649⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u36 36),Z3882,(R (R u4 Z158 4) u36 36),(R (R u4 Z158 4) u36 36)⟩,⟨Z1169,(R (R Z5641 u32 32) u96 96),Z1169,Z1169⟩,⟨(R u57 Z2095 57),Z6794,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2977 121),(R Z7619 u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z517,(R Z5040 u15 15),Z517,Z517⟩,⟨Z1347,(R Z5839 u120 120),Z1347,Z1347⟩,⟨Z2304,(R Z7021 u64 64),Z2304,Z2304⟩,⟨Z3259,(R (R Z7731 u64 64) u111 111),Z3259,Z3259⟩⟩,⟨⟨(R Z755 u111 111),(R Z5303 u120 120),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1533,Z6238,Z1533,Z1533⟩,⟨Z2584,Z7182,Z2584,Z2584⟩,Z3530⟩,⟨⟨Z1023,(R (R (R Z5511 u32 32) u42 42) u96 96),Z1023,Z1023⟩,⟨(R u103 Z1808 103),Z6533,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2759 53),Z7421,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3732⟩⟩,⟨⟨⟨Z225,(R (R Z4423 u32 32) u96 96),Z225,Z225⟩,⟨(R Z1207 u32 32),(R Z5667 u42 42),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2176,(R Z6847 u64 64),Z2176,Z2176⟩,⟨(R u57 Z3014 57),(R Z7639 u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z561 4),Z5095,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1386,Z5966,Z1386,Z1386⟩,⟨Z2356,(R Z7066 u74 74),Z2356,Z2356⟩,⟨Z3337,(R Z7792 u110 110),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z845 65),Z5357,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1591,Z6328,Z1591,Z1591⟩,⟨Z2660,(R Z7234 u110 110),Z2660,Z2660⟩,Z3568⟩,⟨⟨Z1077,Z5552,Z1077,Z1077⟩,⟨(R u117 Z1903 117),Z6606,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2817 53),(R Z7452 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u103 Z327 103),(R Z4561 u42 42),(R u103 Z327 103),(R u103 Z327 103)⟩,⟨(R u121 Z1274 121),(R Z5763 u42 42),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2212,(R Z6883 u64 64),Z2212,Z2212⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7672 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z5134 u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1419 u32 32),Z6061,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2463,(R Z7111 u74 74),Z2463,Z2463⟩,⟨Z3384,Z7835,Z3384,Z3384⟩⟩,⟨⟨(R (R Z911 u66 66) u84 84),(R Z5408 u120 120),(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨(R u1 Z1666 1),(R Z6390 u111 111),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u53 Z2721 53),Z7281,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3596⟩,⟨⟨Z1115,(R (R (R Z5609 u32 32) u42 42) u96 96),Z1115,Z1115⟩,⟨Z1950,(R (R Z6690 u110 110) u111 111),Z1950,Z1950⟩,⟨(R Z2885 u64 64),(R (R Z7483 u110 110) u111 111),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3801⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29591 ok29591)
