import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s24633 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 927837189810274350) (lf 155653) (lf 155653)) (node (lf 3288670245) (lf 138555109113976) (lf 3288670245) (lf 3288670245)) (node (lf 52232238784583) (lf 5903651734897633214476) (lf 52232238784583) (lf 52232238784583)) (lf 8523817079)) (node (node (lf 1006739467) (lf 136347495350300) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994319) (lf 9372063002007264231514) (lf 34637904994319) (lf 34637904994319)) (node (lf 1777753) (lf 693635712783958036) (lf 1777753) (lf 1777753)) (lf 17249067249)) (node (node (lf 12013756563) (lf 8855419034664868462636) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 1022420479572934678) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1062977070778040484) (lf 1044917583902130198) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3408175)) (node (node (lf 4093911069) (lf 113262180548666) (lf 4093911069) (lf 4093911069)) (node (lf 15369609413) (lf 846777891659677752) (lf 15369609413) (lf 15369609413)) (node (lf 7315497005) (lf 8560181059691454447664) (lf 7315497005) (lf 7315497005)) (lf 3391845))) (node (node (node (lf 1204363) (lf 835589) (lf 1204363) (lf 1204363)) (node (lf 8560118009301034123428) (lf 8412697194487219961932) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 62127843434573) (lf 7231916387398939181068) (lf 62127843434573) (lf 62127843434573)) (lf 13872496543863466164312)) (node (node (lf 81000834017446539126980612) (lf 963882476215304220) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 1022401787203895308) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711884953) (lf 1153012774004375572) (lf 16711884953) (lf 16711884953)) (lf 3211529)) (node (node (lf 84023517546404981246148614) (lf 11677777966) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124557991190806554) (lf 1022425977399590938) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66528037642313) (lf 1044919782925271066) (lf 66528037642313) (lf 66528037642313)) (lf 3506491)) (node (node (lf 104464343318678) (lf 9150548933142830039098) (lf 104464343318678) (lf 104464343318678)) (node (lf 1646665) (lf 972880880249536572) (lf 1646665) (lf 1646665)) (node (lf 8523735143) (lf 855787289602146364) (lf 8523735143) (lf 8523735143)) (lf 3457387))) (node (node (node (lf 188423) (lf 112159246565452) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 9298122896727891165262) (lf 1417261) (lf 1417261)) (node (lf 1728659) (lf 6493920524759159963662) (lf 1728659) (lf 1728659)) (lf 1024123)) (node (node (lf 13892722831) (lf 1117012562409111580) (lf 13892722831) (lf 13892722831)) (node (lf 1080961229026328744) (lf 1022408384407977998) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8389238813) (lf 140747421122580) (lf 8389238813) (lf 8389238813)) (lf 3195157)) (node (node (lf 12416393367) (lf 1080966172666970166) (lf 12416393367) (lf 12416393367)) (node (lf 68723570745373) (lf 124805307940896) (lf 68723570745373) (lf 68723570745373)) (node (lf 909421) (lf 8560136014899087638560) (lf 909421) (lf 909421)) (lf 3490125)) (node (node (lf 12013887651) (lf 117661569302606) (lf 12013887651) (lf 12013887651)) (node (lf 15638143177) (lf 124807723860036) (lf 15638143177) (lf 15638143177)) (node (lf 13577312605488510992432) (lf 140750239809598) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3424633))) (node (node (node (lf 1187975) (lf 139647037456486) (lf 1187975) (lf 1187975)) (node (lf 103915728511117) (lf 9150611998930776129622) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232775721031) (lf 7305766415188206534670) (lf 52232775721031) (lf 52232775721031)) (lf 14093884496544902529086)) (node (node (lf 9731956877) (lf 1144008871808253996) (lf 9731956877) (lf 9731956877)) (node (lf 12685041829) (lf 1022407285298987028) (lf 12685041829) (lf 12685041829)) (node (lf 1859683) (lf 1153018271696814102) (lf 1859683) (lf 1859683)) (lf 3277089)) (node (node (lf 981886983751221386) (lf 1144027563506122806) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1597507) (lf 1022421580158320678) (lf 1597507) (lf 1597507)) (node (lf 1958059) (lf 8560081975002093977638) (lf 1958059) (lf 1958059)) (lf 3342681)) (node (node (lf 8412490009117514285188) (lf 131956025983066) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8043708269824413548682) (lf 5903597691702104670220) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811059) (lf 140753058463824) (lf 811059) (lf 811059)) (lf 3539327)))) (node (node (node (node (lf 155659) (lf 927843786880041018) (lf 155659) (lf 155659)) (node (lf 7046832169) (lf 8043708269816829296716) (lf 7046832169) (lf 7046832169)) (node (lf 52232104501263) (lf 1153006176397639692) (lf 52232104501263) (lf 52232104501263)) (lf 8523800679)) (node (node (lf 10403029131) (lf 1026922976333217820) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 1144039658134224996) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1777879) (lf 6789122476433113088020) (lf 1777879) (lf 1777879)) (lf 17249018097)) (node (node (lf 10182728842672787832836) (lf 963865983540707374) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136297) (lf 1022435872735952918) (lf 66524279136297) (lf 66524279136297)) (node (lf 108203214782563847118798918) (lf 6936696432321592819738) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211569)) (node (node (lf 4093878285) (lf 12483084346) (lf 4093878285) (lf 4093878285)) (node (lf 56630687899719) (lf 1022425979412856888) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175177901) (lf 1153040263674527792) (lf 16175177901) (lf 16175177901)) (lf 3359079))) (node (node (node (lf 1597587) (lf 16643981317) (lf 1597587) (lf 1597587)) (node (lf 3959808043) (lf 1026932872072429644) (lf 3959808043) (lf 3959808043)) (node (lf 62127843418129) (lf 846753701128798220) (lf 62127843418129) (lf 62127843418129)) (lf 141303956300009)) (node (node (lf 112711552868493) (lf 1117004865827602460) (lf 112711552868493) (lf 112711552868493)) (node (lf 62125695672337) (lf 1022420478901846028) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107586587) (lf 1153018271562596372) (lf 6107586587) (lf 6107586587)) (lf 3326217)) (node (node (lf 1677910037) (lf 139649654702126) (lf 1677910037) (lf 1677910037)) (node (lf 103916399648923) (lf 1044959918455324698) (lf 103916399648923) (lf 103916399648923)) (node (lf 136905372803301) (lf 8560027928508030550048) (lf 136905372803301) (lf 136905372803301)) (lf 3547567)) (node (node (lf 1318945) (lf 9372026955618059157562) (lf 1318945) (lf 1318945)) (node (lf 7047028807) (lf 1044938474623098940) (lf 7047028807) (lf 7047028807)) (node (lf 8523735087) (lf 891816086621175868) (lf 8523735087) (lf 8523735087)) (lf 3441009))) (node (node (node (lf 1237127) (lf 981897977524863054) (lf 1237127) (lf 1237127)) (node (lf 33538124849165) (lf 9150566958536455831630) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698569923) (lf 7305586271203111387150) (lf 14698569923) (lf 14698569923)) (lf 2072827)) (node (node (lf 7600842263877932630150) (lf 1117018059967332380) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466419) (lf 1022420479036063758) (lf 1466419) (lf 1466419)) (node (lf 69825364451415) (lf 8559982887014198624278) (lf 69825364451415) (lf 69825364451415)) (lf 3326229)) (node (node (lf 14563877013) (lf 14630469686) (lf 14563877013) (lf 14563877013)) (node (lf 138551150198956) (lf 1022418281489170468) (lf 138551150198956) (lf 138551150198956)) (node (lf 909355) (lf 7305793446681575456800) (lf 909355) (lf 909355)) (lf 3211601)) (node (node (lf 88255274378863047984037892) (lf 136353267253326) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107553867) (lf 1022435875957178438) (lf 6107553867) (lf 6107553867)) (node (lf 141303419314353) (lf 107758448410692) (lf 141303419314353) (lf 141303419314353)) (lf 3219847))) (node (node (node (lf 1187973) (lf 11543085084) (lf 1187973) (lf 1187973)) (node (lf 130304812884133) (lf 9150666042126304673878) (lf 130304812884133) (lf 130304812884133)) (node (lf 103367511432038939215151174) (lf 140747018469390) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141304358953151)) (node (node (lf 11879456909) (lf 113261241024556) (lf 11879456909) (lf 11879456909)) (node (lf 12685090965) (lf 846758100450377748) (lf 12685090965) (lf 12685090965)) (node (lf 811043) (lf 7305757412386998288406) (lf 811043) (lf 811043)) (lf 3227941)) (node (node (lf 2214830107) (lf 1135024762163740726) (lf 2214830107) (lf 2214830107)) (node (lf 13624713411) (lf 1044959919260631078) (lf 13624713411) (lf 13624713411)) (node (lf 1663147) (lf 891803991053746214) (lf 1663147) (lf 1663147)) (lf 3473755)) (node (node (lf 88859811084653856798556166) (lf 15301656676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436448781) (lf 639588118269378572) (lf 5436448781) (lf 5436448781)) (lf 2023651) (lf 229381)))) (node (node (node (node (lf 548883) (lf 13825064965) (lf 548883) (lf 548883)) (node (lf 12416524455) (lf 9150512914241415659596) (lf 12416524455) (lf 12416524455)) (node (lf 113813078204559) (lf 720652912501719052) (lf 113813078204559) (lf 113813078204559)) (lf 7986798647)) (node (node (lf 11476787339) (lf 14630469660) (lf 11476787339) (lf 11476787339)) (node (lf 97318524477583) (lf 1144046255204073574) (lf 97318524477583) (lf 97318524477583)) (node (lf 16711885015) (lf 8560009907512451268628) (lf 16711885015) (lf 16711885015)) (lf 3260675)) (node (node (lf 1243008891927830532) (lf 7600896323561772761134) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 16711622809) (lf 1022407285701640218) (lf 16711622809) (lf 16711622809)) (node (lf 62129454243941) (lf 792718202181648410) (lf 62129454243941) (lf 62129454243941)) (lf 3424567)) (node (node (lf 10805764239) (lf 139650460008506) (lf 10805764239) (lf 10805764239)) (node (lf 98531217821732469624815622) (lf 855787289937690684) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980484301) (lf 855785089639366712) (lf 16980484301) (lf 16980484301)) (lf 3506535))) (node (node (node (lf 172037) (lf 16912449543) (lf 172037) (lf 172037)) (node (lf 11611234467) (lf 9371972922318135263308) (lf 11611234467) (lf 11611234467)) (node (lf 12396716465226405969936) (lf 882782499087351820) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 141303956185273)) (node (node (lf 918828891648401540) (lf 1026933971449659420) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524526761) (lf 1022435872064864268) (lf 97318524526761) (lf 97318524526761)) (node (lf 137453652033738) (lf 1153024868632461332) (lf 137453652033738) (lf 137453652033738)) (lf 3260685)) (node (node (lf 2214797333) (lf 9150548926545760272430) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150620029098) (lf 1022418281220735008) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136905372803273) (lf 7010555469509138186272) (lf 136905372803273) (lf 136905372803273)) (lf 3260741)) (node (node (lf 158331889221648) (lf 117661435084876) (lf 158331889221648) (lf 158331889221648)) (node (lf 5973352521) (lf 1022424880303865918) (lf 5973352521) (lf 5973352521)) (node (lf 16175194287) (lf 140750105591868) (lf 16175194287) (lf 16175194287)) (lf 3359091))) (node (node (node (lf 204805) (lf 1144027563506122757) (lf 204805) (lf 204805)) (node (lf 103915728511147) (lf 9298239990318203011150) (lf 103915728511147) (lf 103915728511147)) (node (lf 14564237461) (lf 720654011073822734) (lf 14564237461) (lf 14564237461)) (lf 2072701)) (node (node (lf 3288473615) (lf 1117024657037197340) (lf 3288473615) (lf 3288473615)) (node (lf 1532083) (lf 124804099866638) (lf 1532083) (lf 1532083)) (node (lf 1576329145188302926) (lf 8560009908611962896406) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3277079)) (node (node (lf 1269787) (lf 16643981366) (lf 1269787) (lf 1269787)) (node (lf 69823216705583) (lf 1022425978070679588) (lf 69823216705583) (lf 69823216705583)) (node (lf 1958125) (lf 8560181050895361425440) (lf 1958125) (lf 1958125)) (lf 3424599)) (node (node (lf 11342749859) (lf 125358687682646) (lf 11342749859) (lf 11342749859)) (node (lf 13758980291) (lf 124809065988176) (lf 13758980291) (lf 13758980291)) (node (lf 1153054011731837104) (lf 1044943972181082182) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3441021))) (node (node (node (lf 1253521) (lf 11677319196) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488486564) (lf 1026940568653824090) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 118211661586583) (lf 5903633724897170210836) (lf 118211661586583) (lf 118211661586583)) (lf 1153061709118619838)) (node (node (lf 1543675923) (lf 11543560236) (lf 1543675923) (lf 1543675923)) (node (lf 103366442500244) (lf 124804502519828) (lf 103366442500244) (lf 103366442500244)) (node (lf 1876069) (lf 8560145016600784257046) (lf 1876069) (lf 1876069)) (lf 3162407)) (node (node (lf 33537051025421) (lf 1080983764853276726) (lf 33537051025421) (lf 33537051025421)) (node (lf 1613893) (lf 1022420481317765168) (lf 1613893) (lf 1613893)) (node (lf 8389533805) (lf 8560118009296671146032) (lf 8389533805) (lf 8389533805)) (lf 3244381)) (node (node (lf 92370185240710) (lf 139653278580836) (lf 92370185240710) (lf 92370185240710)) (node (lf 130305886822541) (lf 6493920523659648335884) (lf 130305886822541) (lf 130305886822541)) (lf 1859795) (lf 136348502523932)))) (node (node (node (node (lf 1335429) (lf 14362402902) (lf 1335429) (lf 1335429)) (node (lf 15637749925) (lf 8855401037858544992332) (lf 15637749925) (lf 15637749925)) (node (lf 1071970524325265550) (lf 6494001588452941152268) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 17114783959)) (node (node (lf 7453250302387237781643) (lf 16643981340) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715651750) (lf 138001326563388) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777817) (lf 738671708118220820) (lf 1777817) (lf 1777817)) (lf 3514795)) (node (node (lf 1237015) (lf 113261375242286) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 846761398985261082) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 62129454243881) (lf 846761397710192666) (lf 62129454243881) (lf 62129454243881)) (lf 3359035)) (node (node (lf 12819062935) (lf 8043708259921224646714) (lf 12819062935) (lf 12819062935)) (node (lf 927851487757353094) (lf 891816086956720188) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7584211047) (lf 140749837156408) (lf 7584211047) (lf 7584211047)) (lf 3342697))) (node (node (node (lf 1220741) (lf 17046683655) (lf 1220741) (lf 1220741)) (node (lf 12550791339) (lf 8043744299713359953998) (lf 12550791339) (lf 12550791339)) (node (lf 6107586579) (lf 1044912086343876620) (lf 6107586579) (lf 6107586579)) (lf 1153058410315186360)) (node (node (lf 81605370723237347941498886) (lf 981902372551442460) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 132503030849681) (lf 1022398488803180558) (lf 132503030849681) (lf 132503030849681)) (node (lf 1126020317460381850) (lf 8560172037099036901396) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3244303)) (node (node (lf 5972959257) (lf 1135002771931316270) (lf 5972959257) (lf 5972959257)) (node (lf 1548349) (lf 1022424878290599968) (lf 1548349) (lf 1548349)) (node (lf 1080992018976014504) (lf 1153018272367902752) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3211591)) (node (node (lf 1319057) (lf 131955086458956) (lf 1319057) (lf 1319057)) (node (lf 14564270279) (lf 1044959920871243838) (lf 14564270279) (lf 14564270279)) (node (lf 1974385) (lf 1153030369009254462) (lf 1974385) (lf 1974385)) (lf 3506547))) (node (node (node (lf 335897) (lf 1117012563415990362) (lf 335897) (lf 335897)) (node (lf 103915460059277) (lf 9150566962934502342742) (lf 103915460059277) (lf 103915460059277)) (node (lf 14094467220) (lf 8560081961807954444302) (lf 14094467220) (lf 14094467220)) (lf 140754468946108)) (node (node (lf 5435957261) (lf 95669054717996) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 140752723230734) (lf 12550824083) (lf 12550824083)) (node (lf 17181638816) (lf 6789194535126662774806) (lf 17181638816) (lf 17181638816)) (lf 3277083)) (node (node (lf 14698111123) (lf 981896874993221686) (lf 14698111123) (lf 14698111123)) (node (lf 140200551866543) (lf 140752723410980) (lf 140200551866543) (lf 140200551866543)) (node (lf 1941675) (lf 140748226543648) (lf 1941675) (lf 1941675)) (lf 3211609)) (node (node (lf 11611218085) (lf 138552827412566) (lf 11611218085) (lf 11611218085)) (node (lf 14698537163) (lf 124809066037336) (lf 14698537163) (lf 14698537163)) (node (lf 958547) (lf 1153049061244076102) (lf 958547) (lf 958547)) (lf 3408255))) (node (node (node (lf 1646745) (lf 442396) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488437388) (lf 1117012562409209946) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1108004270019068054) (lf 1153003977911222292) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 141304359002353)) (node (node (lf 10403094675) (lf 139649520484396) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930791) (lf 1022401787874983958) (lf 34638441930791) (lf 34638441930791)) (node (lf 107598382910851810972958756) (lf 8560181045397803286550) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3391789)) (node (node (lf 33537319477269) (lf 1144046255204073526) (lf 33537319477269) (lf 33537319477269)) (node (lf 13758931139) (lf 124806381568048) (lf 13758931139) (lf 13758931139)) (node (lf 7315693645) (lf 882802289357127728) (lf 7315693645) (lf 7315693645)) (lf 3318163)) (node (node (lf 2751782949) (lf 17046683750) (lf 2751782949) (lf 2751782949)) (node (lf 129756131049612) (lf 666609716973174796) (lf 129756131049612) (lf 129756131049612)) (lf 8389599349) (lf 1080958476085460999))))) (node (node (node (node (node (lf 548869) (lf 1105974) (lf 548869) (lf 548869)) (node (lf 3825541157) (lf 139654620758136) (lf 3825541157) (lf 3825541157)) (node (lf 44535523106831) (lf 6936669403027247153164) (lf 44535523106831) (lf 44535523106831)) (lf 8121147495)) (node (node (lf 1812045835) (lf 138546787041308) (lf 1812045835) (lf 1812045835)) (node (lf 34637770711055) (lf 9372081016405773746266) (lf 34637770711055) (lf 34637770711055)) (node (lf 66526426882073) (lf 8559982885914686996500) (lf 66526426882073) (lf 66526426882073)) (lf 141304224751857)) (node (node (lf 14161240211) (lf 9298276000423524368428) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 1022424877619511318) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1044961022799544484) (lf 140747555454998) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3440943)) (node (node (lf 33537050976269) (lf 117660227125306) (lf 33537050976269) (lf 33537050976269)) (node (lf 8412634141899923931268) (lf 1022420481854636088) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175177957) (lf 1153030368069730352) (lf 16175177957) (lf 16175177957)) (lf 3424613))) (node (node (node (lf 1335435) (lf 1106022) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 981896875798642764) (lf 1400875) (lf 1400875)) (node (lf 62127843434569) (lf 792710505600253964) (lf 62127843434569) (lf 62127843434569)) (lf 13872496543863466164280)) (node (node (lf 81000834017453136398098436) (lf 981896874993221660) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1450033) (lf 1022405085738827788) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 6789194534027151147028) (lf 1794139) (lf 1794139)) (lf 3227913)) (node (node (lf 14429642899) (lf 131953073193006) (lf 14429642899) (lf 14429642899)) (node (lf 105016045559987) (lf 124804905173018) (lf 105016045559987) (lf 105016045559987)) (node (lf 66528037642281) (lf 140747823775770) (lf 66528037642281) (lf 66528037642281)) (lf 3522875)) (node (node (lf 104464343318670) (lf 8412697184591615311930) (lf 104464343318670) (lf 104464343318670)) (node (lf 4899528773) (lf 1022435875286089788) (lf 4899528773) (lf 4899528773)) (node (lf 7449927759) (lf 1153025970828460092) (lf 7449927759) (lf 7449927759)) (lf 3285391))) (node (node (node (lf 319495) (lf 1117004866834595916) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 8412697195586731589710) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698602707) (lf 7010429358823966933006) (lf 14698602707) (lf 14698602707)) (lf 1040507)) (node (node (lf 11745222795) (lf 1135026961187029020) (lf 11745222795) (lf 11745222795)) (node (lf 1080961229026328720) (lf 1022413881966198798) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 191321063653404) (lf 1044916484390502420) (lf 191321063653404) (lf 191321063653404)) (lf 3227925)) (node (node (lf 14563877015) (lf 13690830902) (lf 14563877015) (lf 14563877015)) (node (lf 12685107373) (lf 1044959918857977888) (lf 12685107373) (lf 12685107373)) (node (lf 892971) (lf 1153024869437767712) (lf 892971) (lf 892971)) (lf 3440975)) (node (node (lf 8338730055520019054755) (lf 119860592590926) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 1044959921273897028) (lf 1663051) (lf 1663051)) (node (lf 13577312605488510795824) (lf 1153049060707205182) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3449251))) (node (node (node (lf 1253511) (lf 1135043454599921784) (lf 1253511) (lf 1253511)) (node (lf 130304812916909) (lf 1080981565830119510) (lf 130304812916909) (lf 130304812916909)) (node (lf 52232775720983) (lf 855761999895183374) (lf 52232775720983) (lf 52232775720983)) (lf 14093884496544902398014)) (node (node (lf 10805715087) (lf 102266124582956) (lf 10805715087) (lf 10805715087)) (node (lf 12685041813) (lf 1022408384810631188) (lf 12685041813) (lf 12685041813)) (node (lf 827491) (lf 828744800177422358) (lf 827491) (lf 827491)) (lf 3326241)) (node (node (lf 18143888236565) (lf 1026938369496236086) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 1022424878693253158) (lf 4765294659) (lf 4765294659)) (node (lf 1859787) (lf 828753596270444582) (lf 1859787) (lf 1859787)) (lf 3359067)) (node (node (lf 1368103) (lf 136354072559706) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 6124958620587021942796) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 140753058463838) (lf 679987) (lf 679987)) (lf 3624108037)))) (node (node (node (node (lf 286731) (lf 13690830853) (lf 286731) (lf 286731)) (node (lf 7046897705) (lf 8412643151291691417676) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644900102929465414) (lf 6493974566855176880140) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8523800663)) (node (node (lf 11476770955) (lf 13690830876) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155307) (lf 9372026978707803340900) (lf 105015240155307) (lf 105015240155307)) (node (lf 14564384969) (lf 6936696429023057936404) (lf 14564384969) (lf 14564384969)) (lf 1157564759124410608)) (node (node (lf 10182728842672787832836) (lf 981880382318624814) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136281) (lf 124804636852246) (lf 66524279136281) (lf 66524279136281)) (node (lf 108203214782563847118798886) (lf 720660608143589402) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244337)) (node (node (lf 10805797015) (lf 131953878499386) (lf 10805797015) (lf 10805797015)) (node (lf 56630687948871) (lf 124806918438968) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980484325) (lf 1044931877553291312) (lf 16980484325) (lf 16980484325)) (lf 3408231))) (node (node (node (lf 1597603) (lf 16644104312) (lf 1597603) (lf 1597603)) (node (lf 3959775267) (lf 8855464088253328293964) (lf 3959775267) (lf 3959775267)) (node (lf 12396576851988690042896) (lf 8560136003903971360780) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 141303956299993)) (node (node (lf 774698310208405636) (lf 1144026463994478620) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11215841098488869093392) (lf 1022424876948422668) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107521051) (lf 8560117993903508357140) (lf 6107521051) (lf 6107521051)) (lf 3178765)) (node (node (lf 2214797335) (lf 8043708253324154880046) (lf 2214797335) (lf 2214797335)) (node (lf 103916399583387) (lf 1022407286104293408) (lf 103916399583387) (lf 103916399583387)) (node (lf 132506789388489) (lf 6494001599448057430048) (lf 132506789388489) (lf 132506789388489)) (lf 3178821)) (node (node (lf 1297054836503805968) (lf 9298276008120105762874) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 5436416069) (lf 1044959920737026108) (lf 5436416069) (lf 5436416069)) (node (lf 7449731119) (lf 1153030368875036732) (lf 7449731119) (lf 7449731119)) (lf 3457393))) (node (node (node (lf 1368199) (lf 1026933973798649934) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 9298140911126400680014) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698569875) (lf 675618015739559950) (lf 14698569875) (lf 14698569875)) (lf 2089211)) (node (node (lf 1187857) (lf 131948912361500) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 1022421578547707918) (lf 3959873587) (lf 3959873587)) (node (lf 69825364451407) (lf 6493974572352735019030) (lf 69825364451407) (lf 69825364451407)) (lf 3162391)) (node (node (lf 12416458905) (lf 15301640246) (lf 12416458905) (lf 12416458905)) (node (lf 1564735) (lf 846766896543399972) (lf 1564735) (lf 1564735)) (node (lf 811051) (lf 882793493264105504) (lf 811051) (lf 811051)) (lf 3244369)) (node (node (lf 10773348921001831055364) (lf 138552290541646) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6107521091) (lf 124807858077766) (lf 6107521091) (lf 6107521091)) (node (lf 1153054011731837160) (lf 1044942872669454404) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3375485))) (node (node (node (lf 1253509) (lf 94564845453340) (lf 1253509) (lf 1253509)) (node (lf 130303739076749) (lf 9298239994716249522262) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038389123694614) (lf 972855591146553358) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 141304358887615)) (node (node (lf 11879587985) (lf 117659287601196) (lf 11879587985) (lf 11879587985)) (node (lf 12416491669) (lf 1022420479438716948) (lf 12416491669) (lf 12416491669)) (node (lf 1876195) (lf 1153024868766679062) (lf 1876195) (lf 1876195)) (lf 3260709)) (node (node (lf 15944730714125) (lf 1144031961552699446) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 140752723427366) (lf 13624729795) (lf 13624729795)) (node (lf 9224444023323630321834) (lf 140748629082150) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3490139)) (node (node (lf 96218610196643) (lf 131956697071716) (lf 96218610196643) (lf 96218610196643)) (node (lf 5167947789) (lf 5682263784414951669772) (lf 5167947789) (lf 5167947789)) (lf 2023635) (lf 1089564)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13825531982) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 9298086866831360507980) (lf 15637749927) (lf 15637749927)) (node (lf 131405532684431) (lf 8560009903114404757516) (lf 131405532684431) (lf 131405532684431)) (lf 7986667575)) (node (node (lf 13624270987) (lf 15301640220) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155279) (lf 1135043453861691494) (lf 105015240155279) (lf 105015240155279)) (node (lf 136903762043033) (lf 1153009475469443092) (lf 136903762043033) (lf 136903762043033)) (lf 3293443)) (node (node (lf 10268876947) (lf 8855274920576303972398) (lf 10268876947) (lf 10268876947)) (node (lf 136351858360472) (lf 1022408385213284378) (lf 136351858360472) (lf 136351858360472)) (node (lf 66527500755045) (lf 1153018271965249562) (lf 66527500755045) (lf 66527500755045)) (lf 3473719)) (node (node (lf 12819112087) (lf 8043699252721969889338) (lf 12819112087) (lf 12819112087)) (node (lf 118211393167559) (lf 1022421581634715708) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980484269) (lf 8560181064089500958776) (lf 16980484269) (lf 16980484269)) (lf 3539303))) (node (node (node (lf 303109) (lf 16912539772) (lf 303109) (lf 303109)) (node (lf 12550774955) (lf 1080976068271980620) (lf 12550774955) (lf 12550774955)) (node (lf 1728595) (lf 8560172032700990390284) (lf 1728595) (lf 1728595)) (lf 141303956054201)) (node (node (lf 1171471) (lf 113256543404060) (lf 1171471) (lf 1171471)) (node (lf 97318524526737) (lf 124803965763596) (lf 97318524526737) (lf 97318524526737)) (node (lf 137453652033690) (lf 855765298430066708) (lf 137453652033690) (lf 137453652033690)) (lf 3326221)) (node (node (lf 3825410069) (lf 9298122879135705120814) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150620029082) (lf 846764697520144416) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136905372803241) (lf 7231916398394055458848) (lf 136905372803241) (lf 136905372803241)) (lf 3293509)) (node (node (lf 158331889188880) (lf 119860458373196) (lf 158331889188880) (lf 158331889188880)) (node (lf 7047094345) (lf 124807321092158) (lf 7047094345) (lf 7047094345)) (node (lf 17114718415) (lf 1153049060572987452) (lf 17114718415) (lf 17114718415)) (lf 3391859))) (node (node (node (lf 204817) (lf 1144027563506122759) (lf 204817) (lf 204817)) (node (lf 97318390292621) (lf 9298276019115222040654) (lf 97318390292621) (lf 97318390292621)) (node (lf 14497235140) (lf 8560009904213916385294) (lf 14497235140) (lf 14497235140)) (lf 14020088513050675347516)) (node (node (lf 5435957263) (lf 1144046255204073500) (lf 5435957263) (lf 5435957263)) (node (lf 1466531) (lf 1022435872199081998) (lf 1466531) (lf 1466531)) (node (lf 17248755873) (lf 7231871356900223533078) (lf 17248755873) (lf 17248755873)) (lf 3162395)) (node (node (lf 50031738724379) (lf 16912449590) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216672815) (lf 124805576261668) (lf 69823216672815) (lf 69823216672815)) (node (lf 1941731) (lf 87967239110688) (lf 1941731) (lf 1941731)) (lf 3473751)) (node (node (lf 11611185315) (lf 14362132566) (lf 11611185315) (lf 11611185315)) (node (lf 14698520779) (lf 15234482256) (lf 14698520779) (lf 14698520779)) (node (lf 1153054011731804336) (lf 140750776565830) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 3473789))) (node (node (node (lf 1384593) (lf 927837185984806940) (lf 1384593) (lf 1384593)) (node (lf 8707655931444491223180) (lf 8855464095949909688410) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 135804116066455) (lf 6789077440436839301140) (lf 135804116066455) (lf 135804116066455)) (lf 1153061709118554302)) (node (node (lf 1812111379) (lf 131952938975276) (lf 1812111379) (lf 1812111379)) (node (lf 101167016476820) (lf 124804502634516) (lf 101167016476820) (lf 101167016476820)) (node (lf 57731139018789) (lf 1153025968278323222) (lf 57731139018789) (lf 57731139018789)) (lf 3211559)) (node (node (lf 1946378253) (lf 1135026961187029046) (lf 1946378253) (lf 1946378253)) (node (lf 11953832472922519257092) (lf 1022421580829409328) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7584194637) (lf 1153024870511509552) (lf 7584194637) (lf 7584194637)) (lf 3342685)) (node (node (lf 95668787273862) (lf 16107044966) (lf 95668787273862) (lf 95668787273862)) (node (lf 129756131049668) (lf 6936642381429482881036) (lf 129756131049668) (lf 129756131049668)) (lf 1859763) (lf 139646432673797)))) (node (node (node (node (lf 1138823) (lf 14630469637) (lf 1138823) (lf 1138823)) (node (lf 12416589993) (lf 9150548943038434689100) (lf 12416589993) (lf 12416589993)) (node (lf 130855776895118) (lf 7010510422517748121612) (lf 130855776895118) (lf 130855776895118)) (lf 139654621749462)) (node (node (lf 42334217805837) (lf 16912449564) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781442908838841073806) (lf 1022395190134030348) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16711885001) (lf 8560027921910960783380) (lf 16711885001) (lf 16711885001)) (lf 3547567)) (node (node (lf 47832447000599) (lf 117659421818926) (lf 47832447000599) (lf 47832447000599)) (node (lf 94905178124558541550665754) (lf 1022420479841370138) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66528037642341) (lf 846761398649716762) (lf 66528037642341) (lf 66528037642341)) (lf 3391803)) (node (node (lf 12819062927) (lf 8855364999165921312826) (lf 12819062927) (lf 12819062927)) (node (lf 963880284776317062) (lf 1022425979681292348) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8523751535) (lf 1153049060304551992) (lf 8523751535) (lf 8523751535)) (lf 3359083))) (node (node (node (lf 1351813) (lf 17046757502) (lf 1351813) (lf 1351813)) (node (lf 12550758563) (lf 8412679181188222074958) (lf 12550758563) (lf 12550758563)) (node (lf 1761491) (lf 140746884251660) (lf 1761491) (lf 1761491)) (lf 1153058410315055288)) (node (node (lf 9961593105863934074886) (lf 1117010363385823260) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 132503030833321) (lf 1022399588314824718) (lf 132503030833321) (lf 132503030833321)) (node (lf 8389353549) (lf 8560181044298291658772) (lf 8389353549) (lf 8389353549)) (lf 3260687)) (node (node (lf 5973155865) (lf 9298239972726016966702) (lf 5973155865) (lf 5973155865)) (node (lf 33539064438813) (lf 1022425977802244128) (lf 33539064438813) (lf 33539064438813)) (node (lf 1117020815994978472) (lf 828750297735561248) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3227975)) (node (node (lf 2617548835) (lf 136353133035596) (lf 2617548835) (lf 2617548835)) (node (lf 15638012103) (lf 1022425980218163268) (lf 15638012103) (lf 15638012103)) (node (lf 62129722695761) (lf 104459913527358) (lf 62129722695761) (lf 62129722695761)) (lf 3252619))) (node (node (node (lf 598041) (lf 1080989262411497479) (lf 598041) (lf 598041)) (node (lf 103915728511141) (lf 9298140915524447191126) (lf 103915728511141) (lf 103915728511141)) (node (lf 14497120404) (lf 1153018271159943182) (lf 14497120404) (lf 14497120404)) (lf 139105000063164)) (node (node (lf 3288604689) (lf 8855220876281263800364) (lf 3288604689) (lf 3288604689)) (node (lf 12685090995) (lf 1022399588717477908) (lf 12685090995) (lf 12685090995)) (node (lf 2097312) (lf 7010555464011580047382) (lf 2097312) (lf 2097312)) (lf 3178785)) (node (node (lf 12550627467) (lf 1144026463994478646) (lf 12550627467) (lf 12550627467)) (node (lf 17114325179) (lf 1022413883576811558) (lf 17114325179) (lf 17114325179)) (node (lf 1958115) (lf 1153018272636338212) (lf 1958115) (lf 1958115)) (lf 3227993)) (node (node (lf 125905692598437) (lf 139652339056726) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893197963) (lf 1044959922616074328) (lf 13893197963) (lf 13893197963)) (node (lf 958515) (lf 118753564754000) (lf 958515) (lf 958515)) (lf 3441023))) (node (node (node (lf 1646761) (lf 117653515976732) (lf 1646761) (lf 1646761)) (node (lf 1433647) (lf 1144034160576086106) (lf 1433647) (lf 1433647)) (node (lf 9076770979996205891734) (lf 5903651739295679725588) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17249067261)) (node (node (lf 10403111059) (lf 8855355984270085161004) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930775) (lf 1022405086409916438) (lf 34638441930775) (lf 34638441930775)) (node (lf 128108474179749) (lf 82469680971798) (lf 128108474179749) (lf 128108474179749)) (lf 3457325)) (node (node (lf 2214830101) (lf 1135043453861691446) (lf 2214830101) (lf 2214830101)) (node (lf 15369543875) (lf 124806381682736) (lf 15369543875) (lf 15369543875)) (node (lf 7315693613) (lf 1153029268558086192) (lf 7315693613) (lf 7315693613)) (lf 3342687)) (node (node (lf 3288670247) (lf 136355548954736) (lf 3288670247) (lf 3288670247)) (node (lf 1062962225558880396) (lf 8559955859918876213260) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8121131109) (lf 11677319173))))) (node (node (node (node (node (lf 90119) (lf 113258757996598) (lf 90119) (lf 90119)) (node (lf 7046766629) (lf 139654889193596) (lf 7046766629) (lf 7046766629)) (node (lf 52232238784527) (lf 7010456379322219577356) (lf 52232238784527) (lf 52232238784527)) (lf 8121147479)) (node (node (lf 1812062219) (lf 12482723868) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122169894) (lf 1117018059967348836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1549287205854838808) (lf 1153006176934510612) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 17249050873)) (node (node (lf 7748434236364146507923) (lf 9372062976718496792620) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 1022425977131155478) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1062975421309026468) (lf 1153049058022850582) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3457327)) (node (node (lf 1946329101) (lf 119859250413626) (lf 1946329101) (lf 1946329101)) (node (lf 1630279) (lf 1022421581366280248) (lf 1630279) (lf 1630279)) (node (lf 16980517101) (lf 96763332132912) (lf 16980517101) (lf 16980517101)) (lf 3457381))) (node (node (node (lf 1597579) (lf 16107044869) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 8855419052257054507084) (lf 3154485291) (lf 3154485291)) (node (lf 62127843434513) (lf 1153018271025725452) (lf 62127843434513) (lf 62127843434513)) (lf 13872496543862660726840)) (node (node (lf 112709673787531) (lf 1026932871938015260) (lf 112709673787531) (lf 112709673787531)) (node (lf 62125695688749) (lf 1022418279878557708) (lf 62125695688749) (lf 62125695688749)) (node (lf 6376087635) (lf 7010555462912068419604) (lf 6376087635) (lf 6376087635)) (lf 3260681)) (node (node (lf 963853893275631750) (lf 136351119769646) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105016045559979) (lf 1022435873004388378) (lf 105016045559979) (lf 105016045559979)) (node (lf 108807751456828358694338600) (lf 1153049058291286042) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162431)) (node (node (lf 104464343285902) (lf 8855419042361449857082) (lf 104464343285902) (lf 104464343285902)) (node (lf 5436416071) (lf 103360737558588) (lf 5436416071) (lf 5436416071)) (node (lf 7449927727) (lf 1153029269363392572) (lf 7449927727) (lf 7449927727)) (lf 3375473))) (node (node (node (lf 581639) (lf 1144026464598868044) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 981897975310270542) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134467) (lf 8559955861018387841038) (lf 14430134467) (lf 14430134467)) (lf 1007707)) (node (node (lf 13892706443) (lf 125351171489820) (lf 13892706443) (lf 13892706443)) (node (lf 1080961229026295952) (lf 1022418280012775438) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 191323345354780) (lf 140747421237268) (lf 191323345354780) (lf 191323345354780)) (lf 3277077)) (node (node (lf 10805780629) (lf 13825065014) (lf 10805780629) (lf 10805780629)) (node (lf 16980091067) (lf 140752723378208) (lf 16980091067) (lf 16980091067)) (node (lf 909411) (lf 855771895499833376) (lf 909411) (lf 909411)) (lf 3457359)) (node (node (lf 1351717) (lf 13825261646) (lf 1351717) (lf 1351717)) (node (lf 5302231115) (lf 140752723673156) (lf 5302231115) (lf 5302231115)) (node (lf 141303419363505) (lf 891820483728162884) (lf 141303419363505) (lf 141303419363505)) (lf 3473785))) (node (node (node (lf 1384583) (lf 94561624227868) (lf 1384583) (lf 1384583)) (node (lf 130304007577741) (lf 1117010363385954390) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106488855) (lf 855762000834707470) (lf 48934106488855) (lf 48934106488855)) (lf 115457101795695841518534718)) (node (node (lf 11879456911) (lf 9371783753541599313964) (lf 11879456911) (lf 11879456911)) (node (lf 12013838485) (lf 1022413882368851988) (lf 12013838485) (lf 12013838485)) (node (lf 843875) (lf 8560117995003019984918) (lf 843875) (lf 843875)) (lf 3178789)) (node (node (lf 18143888236557) (lf 117654589980726) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570601027) (lf 1022425978204897318) (lf 5570601027) (lf 5570601027)) (node (lf 1859755) (lf 8560118003799113007142) (lf 1859755) (lf 1859755)) (lf 3391835)) (node (node (lf 56628540203047) (lf 138553095848026) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436448837) (lf 6493893502061884063756) (lf 5436448837) (lf 5436448837)) (lf 111830139851395718072385586) (lf 3624108039)))) (node (node (node (node (lf 548875) (lf 13691297868) (lf 548875) (lf 548875)) (node (lf 11342766245) (lf 927853680270098508) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644900102929432590) (lf 6936696424625011425292) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8523800631)) (node (node (lf 13624254603) (lf 13825064988) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510351) (lf 9298276031209849946212) (lf 97318524510351) (lf 97318524510351)) (node (lf 16711885015) (lf 720657309608706068) (lf 16711885015) (lf 16711885015)) (lf 3162371)) (node (node (lf 1243006692703223812) (lf 1135002771930923054) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1405154423445192728) (lf 1044959918186889238) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 108203214782563297027211302) (lf 720660609083113498) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3309873)) (node (node (lf 10805797007) (lf 136351925076026) (lf 10805797007) (lf 10805797007)) (node (lf 98530627489893313900199942) (lf 124806918553656) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676941) (lf 140749300285488) (lf 15906676941) (lf 15906676941)) (lf 3424615))) (node (node (node (lf 7158066364012550996100) (lf 16912449541) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959775243) (lf 9150611993433217990732) (lf 3959775243) (lf 3959775243)) (node (lf 101553901283135817486237712) (lf 1153024868095590412) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 141303956299961)) (node (node (lf 918813498284261508) (lf 963883575726948380) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91882494582086001678942224) (lf 1022425976460066828) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 50033349713947) (lf 1153022669609173012) (lf 50033349713947) (lf 50033349713947)) (lf 3195149)) (node (node (lf 3825410071) (lf 927837187595681838) (lf 3825410071) (lf 3825410071)) (node (lf 105015911276715) (lf 1022408385615937568) (lf 105015911276715) (lf 105015911276715)) (node (lf 132506789388457) (lf 8560036935707285307424) (lf 132506789388457) (lf 132506789388457)) (lf 3195205)) (node (node (lf 1297054836503805968) (lf 9372080998813587701818) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 5973286981) (lf 140750105632828) (lf 5973286981) (lf 5973286981)) (node (lf 17114734831) (lf 140750105477180) (lf 17114734831) (lf 17114734831)) (lf 3482023))) (node (node (node (lf 1630343) (lf 113258758193230) (lf 1630343) (lf 1630343)) (node (lf 90673421238057828838834188) (lf 1135020364117360718) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564352197) (lf 6936669404126758780942) (lf 14564352197) (lf 14564352197)) (lf 2056411)) (node (node (lf 1140973581) (lf 136347495743516) (lf 1140973581) (lf 1140973581)) (node (lf 3959840803) (lf 1022424877082640398) (lf 3959840803) (lf 3959840803)) (node (lf 69825364418639) (lf 6789122477532624715798) (lf 69825364418639) (lf 69825364418639)) (lf 3211543)) (node (node (lf 14563942553) (lf 835638) (lf 14563942553) (lf 14563942553)) (node (lf 34638576148527) (lf 1022420480512458788) (lf 34638576148527) (lf 34638576148527)) (node (lf 614443) (lf 8560172043696106668064) (lf 614443) (lf 614443)) (lf 3260753)) (node (node (lf 10773348923201055662084) (lf 139651802185806) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 6107521035) (lf 1044959921408114758) (lf 6107521035) (lf 6107521035)) (node (lf 9445818464107210014896) (lf 140750642348100) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3391869))) (node (node (node (lf 1384581) (lf 1080958476085461020) (lf 1384581) (lf 1384581)) (node (lf 130304812884109) (lf 9298276023513268551766) (lf 130304812884109) (lf 130304812884109)) (node (lf 119311441649815) (lf 140747018584078) (lf 119311441649815) (lf 119311441649815)) (lf 1153061709118619886)) (node (node (lf 792721505079378060) (lf 119858310889516) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12684927125) (lf 1022424877485293588) (lf 12684927125) (lf 12684927125)) (node (lf 1859779) (lf 855766397941694486) (lf 1859779) (lf 1859779)) (lf 3309861)) (node (node (lf 33537051025429) (lf 1026940568519524406) (lf 33537051025429) (lf 33537051025429)) (node (lf 14161600707) (lf 1022418282294476848) (lf 14161600707) (lf 14161600707)) (node (lf 1941613) (lf 140748629196838) (lf 1941613) (lf 1941613)) (lf 3539291)) (node (node (lf 783718705347707014) (lf 136354743648356) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 100344827885064449117683724) (lf 5903624713299868942348) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 2023603) (lf 1105948)))) (node (node (node (node (lf 1138821) (lf 14362001413) (lf 1138821) (lf 1138821)) (node (lf 11879653541) (lf 8043744298613848326220) (lf 11879653541) (lf 11879653541)) (node (lf 130855776895174) (lf 1153009474932572172) (lf 130855776895174) (lf 130855776895174)) (lf 17114800375)) (node (node (lf 11476885643) (lf 835612) (lf 11476885643) (lf 11476885643)) (node (lf 105015105872015) (lf 1144050653250650214) (lf 105015105872015) (lf 105015105872015)) (node (lf 1777865) (lf 6789140490831622602772) (lf 1777865) (lf 1777865)) (lf 3416479)) (node (node (lf 1220755) (lf 9371783754641110941742) (lf 1220755) (lf 1220755)) (node (lf 1531963) (lf 1022413882771505178) (lf 1531963) (lf 1531963)) (node (lf 66528037642343) (lf 8560117997202043240474) (lf 66528037642343) (lf 66528037642343)) (lf 3522871)) (node (node (lf 12819112079) (lf 8855355991966666555450) (lf 12819112079) (lf 12819112079)) (node (lf 118211393151171) (lf 882808887701962812) (lf 118211393151171) (lf 118211393151171)) (node (lf 15906480301) (lf 140749837041720) (lf 15906480301) (lf 15906480301)) (lf 3178857))) (node (node (node (lf 565253) (lf 17046683653) (lf 565253) (lf 565253)) (node (lf 11611234443) (lf 1117004865827815500) (lf 11611234443) (lf 11611234443)) (node (lf 6107619411) (lf 1153029266142167052) (lf 6107619411) (lf 6107619411)) (lf 136904835801273)) (node (node (lf 9961448974183116652550) (lf 1080977167783411740) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 132503030849709) (lf 1044959917515800588) (lf 132503030849709) (lf 132503030849709)) (node (lf 137453651968154) (lf 855765299369590804) (lf 137453651968154) (lf 137453651968154)) (lf 3162383)) (node (node (lf 5972893717) (lf 9371927869829187059758) (lf 5972893717) (lf 5972893717)) (node (lf 9224218816401005428890) (lf 1022420480244023328) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1117024664621449416) (lf 792721500716531744) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3342661)) (node (node (lf 1297054836503805968) (lf 125358016593996) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 7047159881) (lf 104460249186366) (lf 7047159881) (lf 7047159881)) (node (lf 17114718383) (lf 891817185193279550) (lf 17114718383) (lf 17114718383)) (lf 3424627))) (node (node (node (lf 335889) (lf 1144027564110495822) (lf 335889) (lf 335889)) (node (lf 103915460059301) (lf 9372062995410194464846) (lf 103915460059301) (lf 103915460059301)) (node (lf 14497235092) (lf 7305658328797149446158) (lf 14497235092) (lf 14497235092)) (lf 140754468946156)) (node (node (lf 2214731789) (lf 1135043453861691420) (lf 2214731789) (lf 2214731789)) (node (lf 1466515) (lf 124804099981326) (lf 1466515) (lf 1466515)) (node (lf 2097368) (lf 7305658333195195957270) (lf 2097368) (lf 2097368)) (lf 3195163)) (node (node (lf 10404368996933625331722) (lf 17046683702) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1432213954964701238) (lf 124805576376356) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 2056429) (lf 1044923081460154400) (lf 2056429) (lf 2056429)) (lf 3490135)) (node (node (lf 125905692565667) (lf 131955757547606) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758980235) (lf 127558583386192) (lf 13758980235) (lf 13758980235)) (node (lf 1153054011597586608) (lf 972886377472131142) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 3359103))) (node (node (node (lf 1646737) (lf 1080959575597105180) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488486540) (lf 9150612001129799385178) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1108004270019068102) (lf 675621313334919188) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1148555360443678910)) (node (node (lf 1812127763) (lf 136350985551916) (lf 1812127763) (lf 1812127763)) (node (lf 103366039732372) (lf 1044959918052671508) (lf 103366039732372) (lf 103366039732372)) (node (lf 107598678076773038304280644) (lf 891795194960723990) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227943)) (node (node (lf 4093878299) (lf 1144034160575987766) (lf 4093878299) (lf 4093878299)) (node (lf 97926681079912863791333380) (lf 1022424879364341808) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584194605) (lf 855780691592855600) (lf 7584194605) (lf 7584194605)) (lf 3244383)) (node (node (lf 95668720124038) (lf 16643981414) (lf 95668720124038) (lf 95668720124038)) (node (lf 112713499443340) (lf 7231790286609372577804) (lf 112713499443340) (lf 112713499443340)) (lf 1728691) (lf 11543085061)))) (node (node (node (node (lf 1204359) (lf 14630838362) (lf 1204359) (lf 1204359)) (node (lf 15637815465) (lf 9298122895628379537484) (lf 15637815465) (lf 15637815465)) (node (lf 130855776862350) (lf 6936768482219049484300) (lf 130855776862350) (lf 130855776862350)) (lf 2039929)) (node (node (lf 80999653353768227677749252) (lf 17046683676) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959783715651726) (lf 1022398488668962828) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16711884953) (lf 6494001592850987663380) (lf 16711884953) (lf 16711884953)) (lf 3383707)) (node (node (lf 10256632912558071889926) (lf 119858445107246) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 94905178124558541550600218) (lf 1022421579353014298) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 62129454227529) (lf 1153024869035114522) (lf 62129454227529) (lf 62129454227529)) (lf 3440955)) (node (node (lf 12819030159) (lf 9298086856935755857978) (lf 12819030159) (lf 12819030159)) (node (lf 963883583378350214) (lf 103360737443900) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7584211023) (lf 855787288662622268) (lf 7584211023) (lf 7584211023)) (lf 3391851))) (node (node (node (lf 1613957) (lf 927853682484691020) (lf 1613957) (lf 1613957)) (node (lf 12550758539) (lf 8855401038958056620110) (lf 12550758539) (lf 12550758539)) (node (lf 1794259) (lf 1153049057351761932) (lf 1794259) (lf 1794259)) (lf 1121531562716496056)) (node (node (lf 9731956875) (lf 119853613269020) (lf 9731956875) (lf 9731956875)) (node (lf 132503030833297) (lf 1022401787338113038) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107537437) (lf 1153030366190682132) (lf 6107537437) (lf 6107537437)) (lf 3326223)) (node (node (lf 10268893333) (lf 9298276001523035996206) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860077) (lf 124805307826208) (lf 68723570860077) (lf 68723570860077)) (node (lf 1117024664621220008) (lf 846764696245076000) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3260743)) (node (node (lf 11208532131) (lf 138552156323916) (lf 11208532131) (lf 11208532131)) (node (lf 14564270277) (lf 124807723745348) (lf 14564270277) (lf 14564270277)) (node (lf 62129454063665) (lf 972881979425620030) (lf 62129454063665) (lf 62129454063665)) (lf 3375481))) (node (node (node (lf 598057) (lf 1135032459483644004) (lf 598057) (lf 598057)) (node (lf 97318390243469) (lf 1026938369630568534) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 7010609502809062080526) (lf 1761367) (lf 1761367)) (lf 2089087)) (node (node (lf 5436088337) (lf 11543167020) (lf 5436088337) (lf 5436088337)) (node (lf 12416606373) (lf 1022401787740766228) (lf 12416606373) (lf 12416606373)) (node (lf 17181638816) (lf 792716003158392854) (lf 17181638816) (lf 17181638816)) (lf 3211553)) (node (node (lf 14698111115) (lf 1080977167783411766) (lf 14698111115) (lf 14698111115)) (node (lf 17114325167) (lf 846767996055027750) (lf 17114325167) (lf 17114325167)) (node (lf 2056431) (lf 891802891542118436) (lf 2056431) (lf 2056431)) (lf 3277145)) (node (node (lf 15369314469) (lf 125358956118106) (lf 15369314469) (lf 15369314469)) (node (lf 14698504387) (lf 127558583386206) (lf 14698504387) (lf 14698504387)) (node (lf 974947) (lf 127550328914000) (lf 974947) (lf 974947)) (lf 3473791))) (node (node (node (lf 7379454317793767374980) (lf 125351036895260) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637904994343) (lf 9298239996915272777818) (lf 34637904994343) (lf 34637904994343)) (node (lf 1108004270018969750) (lf 6493947549655459119124) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 141304358969585)) (node (node (lf 12013723795) (lf 9298086849239174463532) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 1022418280549646358) (lf 31339772698647) (lf 31339772698647)) (node (lf 130307497435301) (lf 1044917583902015510) (lf 130307497435301) (lf 130307497435301)) (lf 3522861)) (node (node (lf 33537319477261) (lf 1144052852273938486) (lf 33537319477261) (lf 33537319477261)) (node (lf 13758963909) (lf 1044959919931719728) (lf 13758963909) (lf 13758963909)) (node (lf 8389501005) (lf 891809488611885104) (lf 8389501005) (lf 8389501005)) (lf 3514795)) (node (node (lf 3825541159) (lf 138554572243056) (lf 3825541159) (lf 3825541159)) (node (lf 129756131000460) (lf 6124994649384040972300) (lf 129756131000460) (lf 129756131000460)) (lf 8389566565) (lf 11677319175))))) (node (node (node (node (node (lf 155655) (lf 12483354682) (lf 155655) (lf 155655)) (node (lf 3825606697) (lf 7896134317226884448332) (lf 3825606697) (lf 3825606697)) (node (lf 43435743043599) (lf 693631314737446924) (lf 43435743043599) (lf 43435743043599)) (lf 8121147447)) (node (node (lf 9597722763) (lf 963872580610506780) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 1135032458745266276) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1549304248486395928) (lf 6493974571253223391252) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 17249050865)) (node (node (lf 1220629) (lf 11677384750) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 124804636737558) (lf 1515577) (lf 1515577)) (node (lf 57731273252903) (lf 6493974574551758274586) (lf 57731273252903) (lf 57731273252903)) (lf 3522863)) (node (node (lf 4093878293) (lf 125356808634426) (lf 4093878293) (lf 4093878293)) (node (lf 56630151028807) (lf 1022424879901212728) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175177933) (lf 140749300170800) (lf 16175177933) (lf 16175177933)) (lf 3506533))) (node (node (node (lf 1335443) (lf 16107233392) (lf 1335443) (lf 1335443)) (node (lf 3959791659) (lf 9150566957436944203852) (lf 3959791659) (lf 3959791659)) (node (lf 62127843418185) (lf 7010609501709550452748) (lf 62127843418185) (lf 62127843418185)) (lf 13872496542763149099064)) (node (node (lf 112711552835723) (lf 112157031759900) (lf 112711552835723) (lf 112711552835723)) (node (lf 62125695672361) (lf 846753702403866636) (lf 62125695672361) (lf 62125695672361)) (node (lf 6376087579) (lf 8560081965106489327636) (lf 6376087579) (lf 6376087579)) (lf 3293449)) (node (node (lf 1253401) (lf 138550143057966) (lf 1253401) (lf 1253401)) (node (lf 105016045559963) (lf 124804905287706) (lf 105016045559963) (lf 105016045559963)) (node (lf 108807751488355205487591464) (lf 6125057710773940551712) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3350935)) (node (node (lf 104463940632718) (lf 9371927876426256826426) (lf 104463940632718) (lf 104463940632718)) (node (lf 5973286983) (lf 124807186989116) (lf 5973286983) (lf 5973286983)) (node (lf 8523735119) (lf 7969885255928744820796) (lf 8523735119) (lf 8523735119)) (lf 3408241))) (node (node (node (lf 1171591) (lf 963883579015348302) (lf 1171591) (lf 1171591)) (node (lf 33538393350157) (lf 8855419053356566134862) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430134419) (lf 1153002877996924942) (lf 14430134419) (lf 14430134419)) (lf 1007675)) (node (node (lf 13892968591) (lf 1080989262411497500) (lf 13892968591) (lf 13892968591)) (node (lf 1080961228892078224) (lf 846754801915494414) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232909938767) (lf 1153049057888632852) (lf 52232909938767) (lf 52232909938767)) (lf 3293461)) (node (node (lf 12416393365) (lf 14362001462) (lf 12416393365) (lf 12416393365)) (node (lf 16980091053) (lf 1022408385884373028) (lf 16980091053) (lf 16980091053)) (node (lf 909387) (lf 8560145022098342395936) (lf 909387) (lf 909387)) (lf 3178833)) (node (node (lf 10773096719422698307588) (lf 131955220676686) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 6107537483) (lf 124807857963078) (lf 6107537483) (lf 6107537483)) (node (lf 141303419347121) (lf 8560181070686570725444) (lf 141303419347121) (lf 141303419347121)) (lf 3187075))) (node (node (node (lf 1646727) (lf 837764092583575580) (lf 1646727) (lf 1646727)) (node (lf 103915460010125) (lf 1135024762163871830) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232641372183) (lf 1153030365788028942) (lf 52232641372183) (lf 52232641372183)) (lf 141304358953199)) (node (node (lf 10805715085) (lf 112161729380396) (lf 10805715085) (lf 10805715085)) (node (lf 12685090981) (lf 1022418280415428628) (lf 12685090981) (lf 12685090981)) (node (lf 811075) (lf 1153022669743390742) (lf 811075) (lf 811075)) (lf 3195173)) (node (node (lf 33537319477275) (lf 1117010363385823286) (lf 33537319477275) (lf 33537319477275)) (node (lf 13356277955) (lf 124805710479398) (lf 13356277955) (lf 13356277955)) (node (lf 2056395) (lf 855775194034716710) (lf 2056395) (lf 2056395)) (lf 3440987)) (node (node (lf 88858040197222780681601030) (lf 139652607492186) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388872717) (lf 7010402336126691033100) (lf 44535388872717) (lf 44535388872717)) (lf 2056439) (lf 102258473926661)))) (node (node (node (node (lf 286739) (lf 13691314252) (lf 286739) (lf 286739)) (node (lf 11879653543) (lf 8855365009061525962828) (lf 11879653543) (lf 11879653543)) (node (lf 100949364644899552838074382) (lf 720652911562194956) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7986798679)) (node (node (lf 10403045515) (lf 14362001436) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155303) (lf 9372063007504822370404) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564384969) (lf 720657310548230164) (lf 14564384969) (lf 14564384969)) (lf 3195139)) (node (node (lf 1243008891726479364) (lf 102266258800686) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16711622825) (lf 1022405086678351898) (lf 16711622825) (lf 16711622825)) (node (lf 1908841) (lf 8560009910810986151962) (lf 1908841) (lf 1908841)) (lf 3408183)) (node (node (lf 12819112091) (lf 138550948364346) (lf 12819112091) (lf 12819112091)) (node (lf 98531217785703672605851654) (lf 1044959920468590648) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676909) (lf 1153049059767681072) (lf 15906676909) (lf 15906676909)) (lf 3457383))) (node (node (node (lf 106501) (lf 16912523388) (lf 106501) (lf 106501)) (node (lf 11745468587) (lf 9298185946023162839116) (lf 11745468587) (lf 11745468587)) (node (lf 12396716465226540187664) (lf 855760901323079692) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 141303956185305)) (node (node (lf 918828891447050372) (lf 981897974504865820) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11216124826914795094032) (lf 124803965648908) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 104576584825607806998102042) (lf 8560136008302017871892) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3244301)) (node (node (lf 5972893719) (lf 9298086850338686091310) (lf 5972893719) (lf 5972893719)) (node (lf 105015911211163) (lf 1022413883174158368) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904835899561) (lf 6936768493214165762080) (lf 136904835899561) (lf 136904835899561)) (lf 3227973)) (node (node (lf 158331889221656) (lf 113263388508236) (lf 158331889221656) (lf 158331889221656)) (node (lf 7047028805) (lf 140752723607612) (lf 7047028805) (lf 7047028805)) (node (lf 16175194319) (lf 1153040264479834172) (lf 16175194319) (lf 16175194319)) (lf 3539313))) (node (node (node (lf 204807) (lf 1117005966346223694) (lf 204807) (lf 204807)) (node (lf 97318390292645) (lf 1144027563506319438) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564352149) (lf 6493974567954688507918) (lf 14564352149) (lf 14564352149)) (lf 2056379)) (node (node (lf 2214731791) (lf 138546787434524) (lf 2214731791) (lf 2214731791)) (node (lf 3959840787) (lf 1022425976594284558) (lf 3959840787) (lf 3959840787)) (node (lf 1576312102422495310) (lf 720658409120333846) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3227927)) (node (node (lf 14564139161) (lf 16107044918) (lf 14564139161) (lf 14564139161)) (node (lf 69823216705591) (lf 1022424878559035428) (lf 69823216705591) (lf 69823216705591)) (node (lf 109412288176133264657432618) (lf 891800692518862880) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3342673)) (node (node (lf 95119098552483) (lf 119861129461846) (lf 95119098552483) (lf 95119098552483)) (node (lf 13893214411) (lf 140752723689542) (lf 13893214411) (lf 13893214411)) (node (lf 1085498367919587504) (lf 1153049061109858372) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3416479))) (node (node (node (lf 1646725) (lf 1116987273641295900) (lf 1646725) (lf 1646725)) (node (lf 6936768500368374268044) (lf 9372062999808240975958) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 135804250415255) (lf 1153049057485979662) (lf 135804250415255) (lf 135804250415255)) (lf 9445881521099734106302)) (node (node (lf 1204243) (lf 125355869110316) (lf 1204243) (lf 1204243)) (node (lf 103366442500260) (lf 1022425976996937748) (lf 103366442500260) (lf 103366442500260)) (node (lf 1859747) (lf 855766398881218582) (lf 1859747) (lf 1859747)) (lf 3326245)) (node (node (lf 1946378261) (lf 119853613269046) (lf 1946378261) (lf 1946378261)) (node (lf 8338874188302428700867) (lf 846773493613166640) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584194661) (lf 1153049059096592422) (lf 7584194661) (lf 7584194661)) (lf 3178845)) (node (node (lf 783718705347707014) (lf 138553766936676) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 112713566560397) (lf 6051198665889813790732) (lf 112713566560397) (lf 112713566560397)) (lf 2056419) (lf 113258757996572)))) (node (node (node (node (lf 1204357) (lf 14362001415) (lf 1204357) (lf 1204357)) (node (lf 12416524453) (lf 8412679180088710447180) (lf 12416524453) (lf 12416524453)) (node (lf 113813011087502) (lf 7231862344203410636812) (lf 113813011087502) (lf 113813011087502)) (lf 16712130775)) (node (node (lf 13624369291) (lf 16107044892) (lf 13624369291) (lf 13624369291)) (node (lf 7010555477762724118670) (lf 9372081032898448162936) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 2040025) (lf 7231862348601457147924) (lf 2040025) (lf 2040025)) (lf 3482023)) (node (node (lf 1253525) (lf 112161863598126) (lf 1253525) (lf 1253525)) (node (lf 34638710399003) (lf 1022418280818081818) (lf 34638710399003) (lf 34638710399003)) (node (lf 62129454243913) (lf 7010609509406131847194) (lf 62129454243913) (lf 62129454243913)) (lf 3309881)) (node (node (lf 10403111055) (lf 9150503897146556252218) (lf 10403111055) (lf 10403111055)) (node (lf 7896134315035445444742) (lf 1022424880169648188) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9298240007367613317292) (lf 1044936275599802424) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3309929))) (node (node (node (lf 1155205) (lf 17046741118) (lf 1155205) (lf 1155205)) (node (lf 11745452195) (lf 9298276018015710412876) (lf 11745452195) (lf 11745452195)) (node (lf 6107586627) (lf 76972122832908) (lf 6107586627) (lf 6107586627)) (lf 1153058410315186392)) (node (node (lf 9961593089371192508422) (lf 1117005965339246620) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 132503030849705) (lf 140752723214348) (lf 132503030849705) (lf 132503030849705)) (node (lf 1126020317460381850) (lf 8560145015501272629268) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3211535)) (node (node (lf 3825475609) (lf 1080959575597563950) (lf 3825475609) (lf 3825475609)) (node (lf 9224227823600260169882) (lf 1022421579755667488) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117024664621449384) (lf 8560081971703559094304) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3162439)) (node (node (lf 1319065) (lf 13691043916) (lf 1319065) (lf 1319065)) (node (lf 13490512069) (lf 124807321206846) (lf 13490512069) (lf 13490512069)) (node (lf 16040714415) (lf 891817186132803646) (lf 16040714415) (lf 16040714415)) (lf 3473779))) (node (node (node (lf 598033) (lf 1144031962157006934) (lf 598033) (lf 598033)) (node (lf 95119232770189) (lf 8855419057754612645974) (lf 95119232770189) (lf 95119232770189)) (node (lf 118761350267028) (lf 792711605111881742) (lf 118761350267028) (lf 118761350267028)) (lf 1153060609606910140)) (node (node (lf 3288473613) (lf 1144050653250650140) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 1044959917650018318) (lf 12550824099) (lf 12550824099)) (node (lf 1769632) (lf 747680006884605974) (lf 1769632) (lf 1769632)) (lf 3244315)) (node (node (lf 12550627475) (lf 927853678659469366) (lf 12550627475) (lf 12550627475)) (node (lf 12819325103) (lf 1044959919126413348) (lf 12819325103) (lf 12819325103)) (node (lf 1941707) (lf 1044923081460269088) (lf 1941707) (lf 1941707)) (lf 3178841)) (node (node (lf 15369281699) (lf 136353804124246) (lf 15369281699) (lf 15369281699)) (node (lf 13893198019) (lf 17181728848) (lf 13893198019) (lf 13893198019)) (node (lf 974965) (lf 140750776680518) (lf 974965) (lf 974965)) (lf 3383707))) (node (node (node (lf 1384601) (lf 102258474139676) (lf 1384601) (lf 1384601)) (node (lf 8707709974640019669132) (lf 1080983764853375066) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 972895731106496662) (lf 8559964871516177481748) (lf 972895731106496662) (lf 972895731106496662)) (lf 141304359002361)) (node (node (lf 10134659219) (lf 138550008840236) (lf 10134659219) (lf 10134659219)) (node (lf 103366442385556) (lf 140752723279892) (lf 103366442385556) (lf 103366442385556)) (node (lf 107598678076773038304280612) (lf 891795195900248086) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260711)) (node (node (lf 18143888187405) (lf 1135039055815114806) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940559313576148996) (lf 1022425978875985968) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8389501029) (lf 855780692532379696) (lf 8389501029) (lf 8389501029)) (lf 3277151)) (node (node (lf 1384489) (lf 16912449638) (lf 1384489) (lf 1384489)) (node (lf 1062962225558880396) (lf 666609716033650700) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1126035161941164210) (lf 11543830572)))) (node (node (node (node (lf 1335431) (lf 15301640197) (lf 1335431) (lf 1335431)) (node (lf 15637881001) (lf 9371909871923351961676) (lf 15637881001) (lf 15637881001)) (node (lf 1071970524325265550) (lf 7010555458514021908492) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 66527500640313)) (node (node (lf 81000833945388945089052676) (lf 927853678659469340) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715618958) (lf 1022399588180606988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16711885001) (lf 7010510426915794632724) (lf 16711885001) (lf 16711885001)) (lf 3178761)) (node (node (lf 10256777027746147745798) (lf 125356003328046) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178115550791936065562) (lf 1022424877887946778) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 62129454227497) (lf 855768597904474138) (lf 62129454227497) (lf 62129454227497)) (lf 3473723)) (node (node (lf 87971266216078) (lf 8855401027962940342330) (lf 87971266216078) (lf 87971266216078)) (node (lf 963883583311200390) (lf 124807186874428) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584210991) (lf 7969849227131725791292) (lf 7584210991) (lf 7584210991)) (lf 3441003))) (node (node (node (lf 122887) (lf 1026932874287022156) (lf 122887) (lf 122887)) (node (lf 6862972516324592599178) (lf 9150548944137946316878) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728707) (lf 6124985643284297842702) (lf 1728707) (lf 1728707)) (lf 1153058409375531192)) (node (node (lf 11745239183) (lf 1080983764853276700) (lf 11745239183) (lf 11745239183)) (node (lf 797232803100295312) (lf 1022405085873045518) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8389353501) (lf 1044916484390387732) (lf 8389353501) (lf 8389353501)) (lf 3178773)) (node (node (lf 10805780631) (lf 12482723894) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860061) (lf 1022435873407041568) (lf 68723570860061) (lf 68723570860061)) (node (lf 9150666052578913616040) (lf 846764697184600096) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342663)) (node (node (lf 11476967587) (lf 139651667968076) (lf 11476967587) (lf 11476967587)) (node (lf 15638012101) (lf 1022435875822960708) (lf 15638012101) (lf 15638012101)) (node (lf 13577312605488510992464) (lf 1153040264614051902) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3408249))) (node (node (node (lf 79791760605869320014184452) (lf 131948912361479) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304007577765) (lf 8855464093750886432854) (lf 130304007577765) (lf 130304007577765)) (node (lf 48934106587207) (lf 1153024868229808142) (lf 48934106587207) (lf 48934106587207)) (lf 14093884496544902529118)) (node (node (lf 5436219409) (lf 1135001672419295276) (lf 5436219409) (lf 5436219409)) (node (lf 12416606357) (lf 1022405086275698708) (lf 12416606357) (lf 12416606357)) (node (lf 17181638816) (lf 8560081966206000955414) (lf 17181638816) (lf 17181638816)) (lf 3244321)) (node (node (lf 14698373275) (lf 1135020364117164086) (lf 14698373275) (lf 14698373275)) (node (lf 139650796044462) (lf 1022420480646676518) (lf 139650796044462) (lf 139650796044462)) (node (lf 1958091) (lf 6789194543922755797030) (lf 1958091) (lf 1958091)) (lf 3293529)) (node (node (lf 15369347237) (lf 14630568026) (lf 15369347237) (lf 15369347237)) (node (lf 14698504331) (lf 140753059471464) (lf 14698504331) (lf 14698504331)) (node (lf 974899) (lf 17180639312) (lf 974899) (lf 974899)) (lf 3506559))) (node (node (node (lf 1138699) (lf 6845546524) (lf 1138699) (lf 1138699)) (node (lf 26941189316623) (lf 9298276025712291807322) (lf 26941189316623) (lf 26941189316623)) (node (lf 1108003719927611542) (lf 6936669407425293664276) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17249067257)) (node (node (lf 14161207443) (lf 981879283612598316) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 846759199962005526) (lf 34638307581975) (lf 34638307581975)) (node (lf 1062977070778040516) (lf 140747555340310) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3359023)) (node (node (lf 2214830093) (lf 112162668904506) (lf 2214830093) (lf 2214830093)) (node (lf 15369576645) (lf 140752723509296) (lf 15369576645) (lf 15369576645)) (node (lf 8389500973) (lf 891809489551409200) (lf 8389500973) (lf 8389500973)) (lf 3375461)) (node (node (lf 7046766631) (lf 139654083887216) (lf 7046766631) (lf 7046766631)) (node (lf 1695823) (lf 8559964867118130970636) (lf 1695823) (lf 1695823)) (lf 2023543) (lf 11678048302))))))
set_option maxRecDepth 524288 in
private def p24633 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x195e32486569d37193474d4df1809637c2346c68d0025042602f81090d821a82799c9fd124e0a9447b4f31873613b41b685f6888f159411e823b0bee1116222844700593cbe2b2856301323972796c02900420f82795c36b07313ca62f486369e4f011c025829a9e4b013423b4f23857a3902533c6090c16299a790c617091a18ea78fc5a90b4224e2771c49f1dc5124e249847a8943128426e4f1d8b5e3c6e1e7841a9e3310f42fb4f1793ee0e2c4ec4f1582f605fc5fc4c6598ca36ec2018db69d8f16bc763469d8c821a72789cdeb0efd3c4627285a50c22079428546618c821982786c039007a3c32787c5fd0aee194e32086529def185477b46fb8f5a1bea786c49708b53c2e0b58b0e901b20bc40687ea9e1316bc20e4e418b5e1742330c6531c8219823a2c7ad0e893c1e264865e901b00dc01e84c107fa2032782c719181a05ac684471982c605dc601469d8d3a1c62781c64704520d3418c4f018ac2174277fc7050e3d1ed63e184330f691bfe3eb86fe9dfb07e45b44edb9db6017a77dc28d05260cda77cc5af0b953bde2d6866e8f1b124431b47438f1a1f0c3a14ef5891a11d23c2c7ad0f093bce24b8456816f00fc05b4ef18b421422777c64b0c9e0a4c1af46a38f761a8c02f4eed8e9e06b439386e29d87017c76181c69dd717f42bb84e305e60bc40e2833909ee194c3c187c30fa13ba60a0807c9dcf3b34765863a9dcb1d5c365c7c70d953b8e250807c9dc31e3c3b44ecb82963b2a3d9c7cf0f661792385c05f0d461eec38582ae9dbf06b475bceb70d9d3b763ac86c18f921b0276dcecf0d413b6636f81b49c6f03c408f46ad9c6e1ab2388c7c30e213b5e3e187b58f6a17923adc7bb0eb53b5636d86b58f8e1ad275bc7bb0dbd296e76a8eb714b53b5626484cd14953b26764898e9da71e3c38f4ed18e923b3e3e486ac9d9b0534765c0eb00f93b261a789529d8f14c42e54ec58992132c51d4ec38dce1a82387cdf90e1d38f602f8e3d0eb93b063ad87bb0e953afe15e807c8d4b017c35287a30eba121a75ec04705411ba63dd86e89d77053c03e4eb9892211e275bc4cb14813ad615a8eb38b620a72758c44306da0e5a757c201038d3ab61b6836708a53aae16c82d71cc5198e323834f0cc5195632686549d53192432a47518f861d42722c43d09611e6e2cd84c90c161e6a391c7290e451c4e389878f8f5a1e3a3eac647069e3912330c7d50e32177e32186610bbe0c62753ce0d0f953a961c58bce9c8f13947234ea38c12168432f4ea18716142274fc3cf07e53a761df807c9d370f4c21e84b69bd3193c6f383351bd20b5c16c8e648da71f1c3694e998dc23a5e71e805e9bcf193c2b4823b047a379a74ac2190a793a4e1e0807c8e2f1de438b4e91891239da747c64f06b219ca746c5870b953a2e2cd865e8f431e842a74e898b5a19b2743c6190cd93a16224802c8f9b193c25985f5066d1a5634a87cc9d0710842e1469d8d3a1f2c3294e81847215aa73fc64f04720d642da86750bda0cda73ec3cf1cf7031c20d4e7987020fca73bc43b08f139d6327823906b216d419885ed0ce91d8e3eb87629ce716b433946638c1a198a738c43f088200b223ec64f06b619d2161c21d057d0b061618073058111de23e85eb08ed39be2d486430c1a0d4c3304e6d87b60f5c0164e6b8c8618242d086608a1b13942864e69879e39526f8c4ef03dd1e6e6f8865e8ed7153c3e587d70f351a6634c876a9ccf126403e47658f9e1d92732c3df07ba00b2731c3d507a200b2704ce090ec93986288850a9cbf39343ed4e5d89da13bc0164e5b8c16133432f4e598f9a1f3c3d34e579bd61e9272ac5951a59394e2cd8e518c861982727c4eb0b16140238dc0c704720d5c14e470784720a7234bce410fa9101e272871b0e3e1a5434b87010f161e84144850d080e153a34dc69b0e0d39363e1878c9c9708a41424e49844a0a94142479d8f3a153a723c38b0a1938fe3328e3f0509391616583189c8708a416583208cbf190c32f4e418fae1f2a382c7ad0e0938fe38287ad0fb938f63d186a4851f0d9c1cc41ed8096083c14781ec815700dc13080aa9c7704c40798109035e38e63608e378f921b7271ac443096538ce06a81aa9c630b441984e2f8072051c03e4e2587763892716c1bd03c138ae026836b079e0e5a6a4cd49074a0e8c6a54d499a9e0eac6a44e2996760e9459e4e27876e0fca696c64f046615aa694c14f0782389a693cd271a5a07e46944d2783fe08146934e2580963892713c04b042201f2712c1f100560e6a711c04d077601f2710c261058d387e70d80ad0b2a09c270ec6310b920c4c03c853c9c3700dc05546e78f921b9a70cc20d009606f40f84e17851e384a70ac04b042207c400c807c9c27012c10781f28e6f1f1c39b4e11887a38063268e009c1f05640ae802c9c1b1f5c38c4e0b8c860b2c30683211bf61982704c6950fb1381e1a48da2849b160412644ff89d613fa702c6cf0f761ae2701c64d088638061ec84b09be719346f94dff83be37f627583810a0937ee3ec8df98f9e1c6a126c09b049937de1df853c9beb1ad43e387469be70f6425cc443097137c62a787d90f3b1f3c3ce4def8bf215f43294ded85960c7a6f5c7d70fa937a625b85f50669379e25b8449089600b26f2c36b073d14de0388077058d14d629a807b0a6d) (q (ReplayFast.packedGroup 6 0xa2e2d783cf0836161c20a828b0b9e087c19683f901c2388c0a584d685bb1a9c3de428b8b5e0f3c20d841505ba161c10d80e51f7e3bbc73b828a9ddf16bc7774fbf8b5e0f3c20d82dd04360cbc72a82930cfa0d7a64bc0d1019e34d2627c085016d111606e80d3189d0c9601880350066325a16ec3cf0b5e13ac16e8631043e14ec1dd841485bb17a42f784ef0b0e0f3c19685af0b9e3c7402380e5052603140ce8415088a0b741924fbd8b5e106a7ddc3b117a93bbe7778f1a9f7301e403d83129f5f01cc7d742dd8b0e16bc33e866905ba39dc2e742dd9f62013410f83bb0a763cc416e8504888b111423c4fb78bda17d423c4fb5820a00b27d7c07106250a1e11482869cef086c1e7864b0cd2106c1978e771f620fdc129856b1f5e3ece03c83129f630edc70e4e77843601341e7832d072601f40a08e769a5b1e0c3ed428b8ad60a2c1af8d2d057d3eb60dd81c69f2b09740f0432f8526039415f432d807a00dc1fb4325843601341e7835f0c9e3eb47d7856b1caa0cb4192832f057e3cc40348f949f5f13b42f8839b0836067423c4fad843601340378075076e0afc1fb8d2d04660d0c16880a704ba397417a80f906693eae07380b08d9b1b04366424d838a09327d4c5a90cc91ac635886c49f4f01c41624ed181b210c476880a09f4b158419b47d78b521f5a7d1c54d06413e863018ed69f3f150c18f4f9d845e09d27cdc22f0ad53e661e485ab081d3e5e736856a9f2b111c19a4f858ce219cc2f68f849f2718543384f91810e00b249bc5a9126d1c4e0ef8500860318440f28f110e260c027c7c4e50c223b5a7c6c2d106653a6674c81aa9f171a8c35c4f898ad209d27c3c2cb06353e162b083309f0701d41c14f81887a3d827bfc4891efb10ec22a4f7b82960c4a7bcc37908a53dde16882f09eeb186433a4f7383be3dc62c785049edf0d1432d4f6d844e0c727b5c2d10bed3da61198e309ecf08ec11e8e709ecb022c70d4f6383a609c27b0c3d30961195672285570ca93d7e394874a9ebb1e1427a4f5b887a114a34bc6970ca53d662cb856a9eaf0d9c1cb4f558ca63a9c18d4f538876114a7a8c3730e6a017a7a7c5fb09e93d363e38f4b8c423d263a687bc9e8f08e41504f45860e0bba7a1c639078218ea7a0c6950f7d3cfe10b83129e7b087c29c4f3b8bf6144c3114f398e1a1a8279bc1df05dd3cd61c08f19887612242294efb879e39e62c68e789de30f3c20a4eeb8c2a19b2765c5b50ce53abe2c6838109fd3a862c58ea89c9316cc7434e438b223aa271fc21d0a7138ee22184b09c6f08a41904e21843a14f270fc5b30cd9105e2af84169c3b0d9c1cd4e0b8f3a1e2a203c5ab080d37b63208eea8f37190c3cd47d78c8638fa3e7c1631c751f2601b8e1e8f8f183c75047c3843638723e0c34f1c151eee3268f188f73193c77d471982f21c623dbc0411c6d1ec62728ef08f5b086c76544938c2e124a3d5c0331d5d1e8e2cf8e488f430d34721478981d2388218ec647063913d627184f48a13139428441c9806607220e5c0330395071e01981c686eb00d41ba4373806a0dca1bbc03506ed028601780a0813b00bc04e409f805e027a051c02f014504860208120823f010408f411d80820472086c031021902d601f80b4817300fc05c40bb807e02ea0f4c04303d1079e02181e6822300c408841cd80660732087c031021d042e018810a8f03191c6f6438f808a0e3a1c8c04507210e36022838c8a17139428546f98f9e1be23bec7cf0f011a9e3eb86a68e9b1f5c3c440138f46004a398c7a30e611bde3d186f68dd71e8c37546b18f461ac235dc7a30d751cf63d1874c8e771e8c39e472f8f761cba37ac7bb0de91b3e3dd86ce8d871eec36147298f761cea38ac7290e291bf639486fc8eab1df43aa47418efa1d023cfc7ad0f411e663d687aa8f071f0c3e0477b8f861e0a393c7270ef51dce39387728e6b1c9c39a47978e4e1e623b0c7270ec11d3e393874e8e7f1c9c39f47798ef21e5a386c7790e191bb63bc86ec8d1f1f24347472d8f921cb236ac7c90da91a363e3868c8e4b1f1c39246f18f8e1bc22f2c7b90bc91aa63db85e48d4f1ec42f2454f8f3e153a02fc6a900bd1a86353805e8d3f1a8402f46918d3e017a009c69100251a4e34980128d1f1a3c0094e618b32139473043198c8e0c62190c64706410c6e323831a863f191c18f4def8c8237ba332c6430cc912be32284ae89ef138c27b44f989c613e2795c04d1e553c8e2c48f229def192c77b4e418b0e3902758c04d1d613ad61178eb49ce7192c7394e898c963a22747c5b51d1d3a1e3258e86815703a4055428f809a0a3a38dc5b70e35396e2d38e5a8973193425c4e358c9a38d2718c64f1c6138b61068e2c9c4b084c71241ef809607ba0f8c04b03e107d602581f4873701341cd439f809a0e7a1ccc04d07310e5e0268396873b01341ce4de5809a3792338c64b0ce119be325866e8ce7192c339466d8c9619b233ac64b0ce907ce02581f283c300ec0f044b58c9a12d2259c64d09650cde32783368963193425844b78c9a12da722c64d1c8919663248658815f00dc05740ad806e02b20e1c4ef03850dbe276836e8193011c064412580920492058c0370161140627585008a0713ac2814383807a0e0a198c64f06610cce3278332866b193c19a450589d6141232dc6490cb5) (ReplayFast.packedGroup 6 0x1cc63988484a1830e448608376a1ef053c18950f182d643c287ac3bb07353f1e07380ac9c7338e40d544d181a6101425380b71f8e1342879c0d907ce027a878c083013d43b609890eca17f186485f4fe18e961d243948ecf1fc243be1d2838c9dbf04ac76f811e9def19f477b50ed81e242ca875c0fb024943a604380e10159439e215874b0e8e1cbc35a8373001a02da872c0f70249438e21e84b2a1c316cc33950df88ce1b327f0c00d013d00760228fe0802f005c00e807c802b005400d807ca1bb0e94200842a9f9b3b3c7e650db86d20e0a86cc7b30f16143286bc04506c63d4286ac21f0a753fce0988ff2a1a7040c21e81608117022c046856a800f00c40da86dd0dbe1b0435180070215434620280b6a19f0a0c05a50cd880602da865c27f016904260188108a19302041f380a0a18f038470d50c5806e039c03e50c387460d8c1c6837321831cb439c50bf8b6619d285ec5f90ca542ee20884130ad51c5e079810a89f70efc27d46a18d420c3638b830ca17307e40dd81caa16f087c10b85008d9b04a4078816f0d99000e39d8e9700060e3285ac0db20e10a36048828d019142ce0bd9059a0b206b20f7c29103de008c06450b1810a02d238cc71917d6059c5f950af84e209dc07480aca15b023c72e5069a11e41a2855c04700c20a8416250a9819e2b42853c5bd1679429609480f1023927a628a89e8a12f144451a4efda12e2f0c1d58bd4968f2d1c77e8b56a147172429a50a18d8a042a84fc03b006e09da84ec0d51fcb020c04e4a6981be03445684a6189d629a47f28a60a1370d7433a50998c3e27ea7d9c4eb043e3ecc29d4b47840a07fc5a3509787660ebc5de4ec383763b0a84ad09502f2059c56e509595d6058c58d509381aa03745574fcd8d823f32848c593068e196a847c01b00c202b2846c6c50219422e10d831296fb021c0644b69a1162df40fd8b68a11708240ff8b5aa1131b4408f508381aa020c84150878f3e1c7c18f4a6582d22c9a52ec4eb14ba299428d8a62a01315bc8044b0b8ab6158c20a85f109622c2c582840108c228e42538af8a10b14444fd4ee5823e3b94242506388c2418a466c51113e9231628a851b1189231e46388cca107027435681aca103164c754507f8be2114a83ec4f31671231e463907b8a2a225283cc5f108a9231e27588cb0a26231a835c0c108351de63bc86a091a300e483548cd89d6232646488d10a22233283bc7d920eb37e418d507389d6019c0328538953b05ec0bf8a9ca0db05a483650718d46415a79ccf39055541be5e58bd908ca2c2a836cb2902f605fc57a8ab520d703e4834c0891cb9419e275807900ee14e27cfc7d30f961e647068f9f0b7d41962cd86011ca138f671e8484a0c70ec4200838d1ebe10aa830c5510ab20a7282fc73b0eb941762c784fe9f97050c7e5505b890a0ddc398c7310eb911ce014839a88e311c423985f6a0b31b74360810aa0af1b7c0d95055842207c2829c0f7027b04f4092505181d2386a827c505043213fa826c59504ed3d762fd8f5c8c5b18b42fb504b8b0e039c1fc4de79bce0cd2824c15f1bce0cda823c60d1ca141162bb851320451b6635d86d8a0870d1432b5041887617da81fc4af0fbf1a643ef8e5a8bab1a5c32f45d38baa15442e9503d89ca1f1a81dc5b308f93d067a086209e9b167427285151e9940e63a687ca9e0f182c78350378a36188281ac37109e940ce39187e11ca11efe3df86209e9318847a48508a06316b474346a98f3e1aa2817c1b909b940b63438e42a0570e2c72d84cd0fba1d1420550298a1e0a8c2e050278a1e3aba812c67b1d5140262cd86010a3640247284dff8b2a37fa811c7dd0fb61e147a2c78309ee188c0e28f44a04317b4177501f897e130480f891ca02340443ee501f9f02245a80ec3810b1a14141768458a0370bb422d5019887a057c259501783be163c138477d8efa1e9a196c32d0fb540563df86229ebb146c27a47bf8efa1efa3d7cf5d0f891bf637e87aea02709e413a81d3046a00b2808c7990b81403e0af8e9aa01b395c32f500b87021162389c58f0e25402672b85bea00f3c440f287158f261c54182480d8a66203403e500582e63f02801c125200303fc07e85f69fff0e347fec73f0d791a467fa86909ff703c408643fd8aa2157c1fb43f587fa155c1fa4eed81ba3bb42154019843e00627fcc50703d13fde2c785009db3037476c4ff58d960472749c02f01b21a4200fc5590ad20fe200cc01f0032053c7494ff381e6058c085441d86c60dca20bc41708393f567ea86e49fe30dcc39a86b29f4f01dc7d3400f823a003c0f34fef87760e727f6c5b31e353fae2da835d0ce53fa62a8855f07f13e6e2ca8f9a8d57129c3554fe78e6a1b227f2c51114c93f8e31a853c9fc30ea43514fdf8aae15a41384fdd8b26196a7edc44d0bed3f660808089065205827ebc78f0d513f5637881e89fa704042fb4fd181e2042a366c10b0d9a1eda7e7c20d03dd13ee27d853e9f9b042c004809c9f9711b40924fc981e605ac0854fc78d761dda7e2c08901593f0e37686c69f83020405b809f1d9e1ada7dfc08101711b5e07a8155023e1b3c36b46ab810602742efc1550da61aaa2eec6470bba1e7c38f87dd0bbd17762ee85e11ddf394474ecdfb063139de10b81e08f7b00f474e46a7818e0d7a196c7830c45))) (q (ReplayFast.packedGroup 6 0x47de2b7879e83df083c0f7509f8ad20f741ef909f005939960af8e3485c30b842fb44b98886193423c81991cca12e2167c3370bda19d2166c2cf059a1a3437281c6a3eb057c8ba51f38b5e173a8f8c5a91ca147be6f59064a3db166c2b88696851302cc14451eb834a068404780c88143020406680a0a2b316c48ac51e9841e0afa740c64b0b6a3a028f3c6190ce146761ad815f2339479630c847c9cfb16b473e51e3879e0fda8f0c1831801477e30c909aa3bb186423a509b8b6a426a8edc061005947160b191c4a3b313942d183c90f3d3e862728fa09ccb39948ebc5630bed092e125831e9ccb0b4c73251d5a23e17da3a4c72d0e91474e168833686eb13cc1ba51d185a245d28e7c5ab0f3d1bde20085088da315a413941e783ce1bdc368519f8b32467a8e6c1e50f45472e7d88414a393166428a86030a15471e05b8ed5035947160799058a3871d2c3978374a38314543018622a37f16742e0415d89ca05728dec3d9096946ee1ec8e7aa3730f7c1ee911f005a074c17751b79cc60fca8dac59d1d091bf637e85c29d0b10842df477d9eba1df42df415d8c1e3b5a0acce9b1ec205740ac8e84a2cf0b4c8b34ed98d463b628b3c23122cd46ce2ab856904ed46c601d803704dd46be1de84d68bc315cc2b78a2e8b030f3c1fc424b8bc21e7a04dc09b0b02092a8d6c07700e20afa8d5c5810f3d46a610d82bea34f074c13b51a586d20f828d1c23305a20d0c19a4f6986863da28d0c3c9095d3a0e2ce8e82a33f14542e04a938a362a4a8cec3370ac215a433a85eb096d0fc61f783f10ad5466e30b8478a333022c0565197a15e022413b51958ade146c7ae877d0b81464e1e78e7aa32303a4058518f8aa2157c1f951158b223a7a683d115066931f663e817b1a0d46362cf85c0a3170d5c8b6518980be1d3c2154d0798fa05bc6834c7d98fa05a464351878abe12da8c2ce2d05320a846c0c21521b11d363a687a498b331642048d80a30708741634a898a2a2a228c0c09701120fe28bfc049008e06928bec15f0f9b1f342b484b4a2f72a0452a84c714dd45e6827853d09fd14162c7825b0a0214141df8e20a2ef0c4c17950d981ca0b1a2f2c61309ca0e2c86c85e505fe1d542354e7b8b6e39ea8bac23906ae0cda8b9c3cf0b0e3c7486383f8a2e302240574f6384623d8a8b7c50f060e188a8b6c2391c6145ae06084169bcf057c6f351698aee17f427b4e658bea0b5473284b6889712cc25a844b07be00b2224c44907ba12c21fdc59507f5459e0e981c2a2cb161c1e98f610be215aa8b1c4f7225f143c89751618ade146c3c287991eba0f942df515f8b1208cc138515d8a360cb483250878c8e421a808c59b0ade419428d9010a2b7144c7885159845e16242b5515788863d828aac023046242ba34bc6971ca145262888f10a1b3139486c40078262001a406c5311019451e2b891468e630eb4398430d84060c3282cc13120b13f4e06c8fd2a1af0e8c86b50ab80ca42aa001c045000542ce09890b29e9b183c7a644478c9e111a798c04d1e6140ce3069032a2670ec48995131876a44c276fc0f51dbd134604284d0a217180488550cb810a432a841c165210540160669004a057169c81550078c22401a3e7c0310f9d45061659148a08f166c82343a7874e45028a9c13302211c5e0998716a1ff034c87f50cd81a64332868c0d321a1432606990c8a0d300dc83441ef81ca07ba7e0c0cd1f813fe60ff8ff89fc7087c7f14f3b8c063cea3e3c5a30f8d4516074914488df050c2375117868a445a6edc3d51bb513ee10c84faa2a3084c0f84fad83f23eb27aec56f1eb942760b2909ca07b168c81e4fbf819a3efa7cac2151f29325e0698c96888b037c22247b782521eda3d8c6090f611e8632387a08f13086c3c4514f8d0a390a2c2c6870b09431e04390c6851b03941464b7d81c22df28a6c5910cb53d5e1db8f56851f0edc1474e2d807638b28a5c5b7018e0a82819c34f20661f528a4c227069e0c6288fc2d5223d451e34b90469f3b0ad47ce467d8c2a19f2777c5410a863bba75dc21b1d75451610a825d058d450e10e853e88df11bc092505f88c2450482f8484a2831184200838ca27f010409786a2a27b13fc0f0513b83fe13cc0dd81c8a273101405d51378b5e173c89ac55708353e9e10d8fa7062544ce202842aa263082c09d86a2a25f16242e7512d81d2443a895c0cd2253020420290d1224f37d421551258ac215a420f5123838208fa890c097012a15aa88fc2d300593f3e0de8fcea23b16bc1e785870ad51c3e16583050e1e0c62398c73106e519f633e8e889ed7193c7b5511b8b6a0d743374e0585a60b5473645858b0a3aa214fcc4f01ea381214bc29f0ac20a5a88cc58b0cb5445e71891158ab2196a889c7d91bf23e1a884d10907e5220e3068882a223039c887c0891c3541262fa9048a21b161c10e87bd07e5442e2fc85d49bb7029c11a80989bab08a43e04c6b98d6376c2018dd4a213165470d83f4a20f17ac2584fe1831e12d27e8c1291fa13f4e86e84011fc122e625388b88207040c7e95105810244126fec5350b1b16346fe5105819a027a877c40121dd133e25384cea20700d41d58e96a2030ee403e50ff810a433287ec3e3085543ee39f805e9fe31b840d6427987ce3fc4879426f84de156413c4e059c0a047287cc14d2189) (q (ReplayFast.packedGroup 6 0x1292126c1c70b0a27fc41d8837113a0b2c3238607212223e419d8227208a1c7c38e87850df61e6439889f10b164464126850f203626fc80e858d070211040eb91b6a03715d425e89e71c2246d44e64e4f8b1a0e0480d424d9d5e393c12689bea08b089c19d8781206305440a990e313cd3b6e76d909ca047161c2e8501781e20422808c3c70f3d3f560fc8fd4a01313ac9024375875e0dd27f1c0d322653e3e06991389e6f03448654eef8c163bba78ac4eb1ed53c0e30491f89d0f161c8f145e18ae21782741c3c11fc51f5633d87d48d23010c3484e6b8bfa411249cc5fb204524ce2898a8a905f24cc49c838b125d1fd68f580e503491fae78a8c8f030a30423f0c4ad1da6483a3eacea90aa2155c883866c8f8f154474347c19f1e153a3dac5870b9644342e8440783ca101a331c681112d152e2d68e8c8a8b19ec34089fc8a871a0481844ad85963c0a16ec4e305ba40da252c9f10a3627fa219c229063108ae2b98e82838f08ac0e3834f1cd6419491643d99c8a155c32d422b869e071c73584330c0e39442a484ad07b212941a78607038e39442a285490cc60b2c323822a87b3438c1ec81510f8112b61a78607038e39442d389cb246e2232252c891246e2792219c5f913ed08ae11583210e3a129476b422b838e129c33141c7838e08ac1658607069e1f6c38883050fb237e43f085852232196c2ab8e450866485c3fa88ed11e6402447744338fd2224444b9009112508ae3f08fdd038f071c3ea87b5067e21a40e387d5067e17e43ed87830fba1e143f086070596191c115889309c615dc76b84330e62225c2a18891097612b44458871056a46c22a1c7d5067e191c16586070fb61f843c1822b11261f743c28731112e16242fc84e31dae10cc2bb923910e208bc15a8271038a4574287916884571fb43f585f91bfe08ac21cc88b086f12ec44841c78fb20d3c16581c713b210dc4f28a4d086a13247d144378fb237e444d921711ee20cc41787db0f061f84303861d087a10dc2fd89ef0e263dcc2c78f3706fe143c1838faf216e1894717848108a910de0e389d90fb237e444d921711ee20cc41787db0f061f743c787e10c0e38444e5822b13de138c4fb85130f8d08ae21e871322de3cda0e3c7d91bf2226c90b88f70fba1e643f0834f0596427c5268dd50642249c11185430a9240444f785fb0fb237e444d921711ee427c5268dd5124e279441682cb0c0e0d3c3ed8711060a1f843ee87990642088c2a18549202227bc80489fd056a16c4115822d0a961e1432392431dae0c2421b84390d261bb40e39162a023404480b82b513f9427e21d87d91bf2226c90b88f7106620bc3f0861d091238ec22a84490aae15a408a81172476422c8dc4f3783be3dcc2c78dff06f63cdc8aa82d5223e427c11a9197096d490e3c186070c46143c38989ef1e7627da920c36707053e8e6fc87651f4548fe38989eea46712ac919523d8b3616fa8d8c22f0b623c9c2ca827103b209d405491b1243612048978620a2bb16c42e750358b9e0fcc28790349f2f16bc7cb4ee5825e3b92814c42508150c1602180410609399e22c845506fe399a808c7132052405a804c34f20ca1f6c3c187dd0f0a181c165864709c617ec808915d20123d7481b8ed701be0c2c18483ad086a38f290dc45308aa0df490d523b84e209d40e9802d213e022425b521988aa116424a8382895b0b2c32392191baa1f7425687da9f473e8c257457989c615e491a44ad9dae12b491a5239a46a0f0c2585237867e1f523dac33d0fa91cc63c187b486cb0c2c1b284350e6148d632385a904521e7a3dac4e30bf61ed491852338c8e089c2ba879e8853109c2148e3c8f830d3c165864706421f04258871d0a8a1ed2918cf5d206e0dc42408452a06f17ec81b5229877a116290dc11700f941de24484d4949b486c44d47e18fc2384419c834f0faa41dc91892330fb229346fc9228a4670d3c73589f6a4630ce43ea907713c91f863f08a4d86721f5483b889a8fc30ce483b87d5069e1f8452687d91bf23e1c90dc15313c929361a7860724351f86303833920ee1f5421e834f059612cc0a8831b0e461f847288e6b0b4e2932917c7230fc21c8434c8435099219942a3c547095d486e4e5921b13c91f5630385f90fa9489e28a903ca0ef0d1c917858506720d3c165907711e6489c832522f8672089c81985a10b3648b62c289f29fab06ec7ea81caa45716144e3522982a63e1a83bc339068e21a4479907711d9489e3ec8df91f0e48960a890e2a0ef054c83b9064a447155c258522182a6247290fc4cd139d4876113921ca437169c26586649ddf169c26686648fab0b2c1a78eef0ca61f5490d521d8b3640ca127c24f04be15aa7ebc4e51fae3c426eac5a91ba9486e77786968fab1f2c2a48e0d0fa91df628d877ca28f166c8a3521986a647c290bc33b228148561139032836314543038e4d0f06472417c8622835f06bc02981b08bcb168c2f25213a3820be48e452118a2a1e847698f108f7f146c3df8f5ca0870d147188559208546ae3238227078a46aa907c1e52391483628a8508a41718047454e099c123c1a904c59b1e0d481e890816084970cec11385750495481629a8bde9f8f02247e3520381660a82900cf750abe38ea8e7c3c9239d47fe2b08274a3fb16a488551fb8b0613fa8fcc5a10a19) (ReplayFast.packedGroup 6 0x11ec55ac14f0ab6154c24b908b0b9d21863c09174828f051c22b42498492215654a89fe849313bc2758249042e078484882eb08f617c45ef8ef30d1509264ff8a95113a11ec5ab85f310c22eac42a9091229a2d6419d82491322406c55a4b59a12223e242ac8550be21a2c319845290c317c4174845890af41f45a1485588f613ac5ef8bc516b213cc4f8478182ae056c72e45318f02280a26fcf9f125111ee7d9863109be11ec17585308caf26449168a048a63154c32b8531175d02e65a685650aa602c4874824104e22b247d682c501a6100c372827b0d6a02e2298c5650aa62814937889d04ee0d0447c447b9f66087c23d906720e6497c3de85f11de5137e23d907324be087c83387bd1f6617c41748ef288f73ecc318863509be17a42ad85630be20124023804d10c2106423d88551d4a215a26fd27d1f6614c4318821f0bd2137c41b8ee689bf3ecc318863509bd3e7e7cf8954a4fb3ecc318855b0aa6174293dc991069a255293cc3c124ed2db65b6817702ca2b7293bc21d1d39429e27584ef214d49d655583e9177949ce1fc8382a4e320dc41d889d09a641b45a1526f907615942f988d1066a48b44c8526d8ab613ac276807b043620e41c151db89d6087c1df853a9e172a8c5978245165501a627784ed00d2476a5b6cf0b15bd2d261078df0954b2db45a48245154949ae2ad85530b9d3afe27584ef0076085475f81e0a4d313b4236839aa0fb41f459552678b321674527526581c201f2931d0c705352dfe5ac8b7f048a2ada930c2131be1497e275807500e614e254ac4eb13e214444fc4a8f92520a9447c4a899512146c2888a94951313ac5448a8ea4bb03dc797525b8bd2125c31e525989d613bc12d90a7842a07827a5cb43214e2cba545c4eb15162a442f48f4aa4af17c492ac3bd08a93b6e59c8aab163e03540988edaa4a718ec1e08e3ea15b03ec8564f4b8c7227ec2898bde8a17180c2fd85131e96142a781c0eb23511c067518e5f1e051be637c8700a4a3247415288eca26b154489a524f8d0a3aa2926c6150cfe19b2299c5310a6601f2925cc690812374a636cddf1bae100c636502b878a40aa883cc3b1a4605ac6604e0f8b4e441a225c4491c1e112a8aac3b91f9611b4014839683ab163c0ea9154a33b0124026847e932b3e044ca4e9f8b2a3a7a8c3c15f233a17b42fa9186a38f05dc04091c6811702b40588589011549261f4922f880a3f02880c04d22013db619d8f6ca407078c9014fa3879e106238ac7150a190a162d282848ccb16a433045498c1648ba190c4c9086a48bc7d183210fb2152433251a1886a468237ec5730b3e0a9437e809aa48f19a408151d58bb6194a723c60f1c8d0f7e326856307be47528ebc64d23ae12da922c3db018a107a8fbc4e323ed1dae27185770ed63c3a74ec4eb0a75198633092450bb63a72922ce510bae1982921c34f208d3bfe2b88652863f176c18f4285869a12b40f28eff05090b5e10c81e084770b5c11d83368ec70dec22c45479bd61d8c21a84c90a8e3c1a723c5a31c8d1a761ee836e8bc7022401645418bc617642a485410d3a0c628bbc1a1011e0692036c03b00720bca035c06d007600e4035917688673a9c219454b8d02152a91dc51b0a2627ca37ac0430de9461e8c386749e9318141c585a31e913a162ce8e849f3b16247ce523989ee090c2e05237837e08fa916c33f113947a6072829123d11e063c0895492d3071c4b452238a261ec290bc1c7128548160e38944a3f30d448fc4f498a263d228fcc353127d456e8ad8e6e9d0b146c7424d539bbe134c6a94973838e25ca8adce5f22b526764ce81c712bd0e561ca84149223169c2d48910a06f0a8c8114d2d8c02482c6969036a3c715a420882a0a39f0a8c14e51b98452473a744c6811d1146de29a8de2a36318344a8516f8a2240f237bc6f70b7d14fe1dd82190a7d458e2d384cb0cbd2a361ad8670865b1804196920a8ef314542888a8c8a4f1de4293515d8b66105289cc41522670ee41cd512f8c2e18f2886c0eb058d1ac63588fd08cef185433b8e1ea20f180432f50cb8726105a84fc67b1c853ae621d8eb89d87008c01381608deb07e4761400f8d9e1bd4007509d810202d2822c26122593cee1de803d008e039475d47af9e76144c3d748398b0e173a3c0c781140a09344c8883913ce10f41a292230cb540d62c58f6ea063382c788501b815e45c411e83349f3f07944fc48398f0228141268991068a45344df84bd11391e063c0889c906b16bc74647818e6209344c884bf201e279a398c4c1137d1c767b491a30df7063c26d44a5a346057c1b2c4bf13cd0c2e05790c7011a106a126c1c7113a0934502833f0bf220e441a82cb0c0e1bec47c836513fe15c432987d30fa21f2c3cc87831c1a12b481887810a9212947cf85c10c4618841d880df06160c2479c4365838e22741268a050bf21bec47c8589067e0b2c38e87d30f961e1470684ad125208bc15a836520620c6c1a58eb521d209cc0ef89f1056a08bc2d885891d6a43a413981c5225e45a21b2c1c7113a093450285f90df623e419f871d0f9638342568929056a16c43e887830fa61e142c482cb0c8e181c1f18dff13e2173c2718577206a143c76b83d30c46188427a836513cd1c767878def13e237fc4df46fb867e15fc32987cb1c1a4112252c50f0e26)))) (q (q (ReplayFast.packedGroup 6 0x1c2401889f116020ab4564869e855b0a8c0a0804909d60e843dc8bc3043e3cf4318807d0b7200ec01b8b7f05592c060618bb116c6010c01884eb15921a7c1d087b921aa2f0a4f8c14100e60c4c5b180c3176200c44f88bc30f722a3c564c131156b064c59c49f18c622f1241bc3b11dfa2efc31a90d4855f030c5d889f103322ce458f89352389030e0a08b6306960abc13d80c304fa2b345ba80e5106e01a413d834b23523da48fc48378436422c77b82c4855f2d8c384883716ea07ec5de80df178a0abc554c4eb0b7216f45e186310a6920de5e2821b16c6010c01887c3106e2f0c75281ff154b2efc09a869f177a2a5606e80d3167206445664a8b83f607fc5ba8a8b17852a3e02181ff0d3d2a2e2758bc50c62428a4f8c19303222ec40618acc926b033c499c19d159921862f982f2906f13ac1d087b90a822f0a3dcc3a11dce0ea4341d2691775195e2f9925905e118e62698bc48bdf021c82845cd810e02aa2a0c21d0b9214e223dd259214e2e5c120817d0139051e1a7890e818713bc13d828303ea2d8a052c513210901b6023804b054101a64aa8147069601a42b285f300da02941a6899110761e0419b40a592523bcc0a3834b0ab615940618e1905320a8485382b505620acc02380a50d16173431790670f7a41fa14ac5410b81030e23d80690be60bbc19c8ef309d628144f885770bfa030c15182b513fe0a542a0ce591dfd030e0a3834b00d217cc41d82f300da156c2b284ef09da0a7406184e1822a00b223dc0690be60bcc1778ef3028e0d2c2ad856508f6012c430829d15120cdc1a4447b80d217cc17982ef1de6051c1a5855b0aca0a64150804715121ee41a4414792aa11ec4948147106e1a0a14ac9f9152a17ba0a3c9f90c2213ac4f88657140a17f42bb8641052a0a8c0a3833909c226441658f0f0fa61f443e587991dae38342a08319044e23e415a89ff152a1702052c06909d618e429a80a48c7317a427592530c712186277820f03e11a0e430804b0ab615941ab8ebd10c10a56341855b0aca0a5414d81c50b990a560a38683151e17cc034806d1516264449989350aca156c79385e90be2066c0ce829523ae279c0a9889c951f1a0c2f9806900da15942ad8f2710c317cc4304a8b80d217cc17985650ab63c9c2f885f309de13b470c82ed05360a64061819d03363ed214aca89163a0a5426f4a89807213bc276808f01f200b249ac55b0aca0a640e28bb89267143c03485e90a622a5431c88558d1227fa341c47b1251195e0a39091068a1a0c32b835f01720b045b946578a621a0c42a8147068a424419c80690bd213ac4fc89f111f222744c889ff0c22144411382cb06321c7c3c78e6103c60bf449986570c7249c431e493380d2156c2b282990536431c0cd819d032a2a7c26f816515f5215642a86838aa63aa4341853090ab01a44998855171d24ce0a3834500d22e141af8b59126613ac3428534926701a449a81c5126524d603485e9171e2a2c31c8a88926742442f4855b0aca13ac27782d70a6a3d0c71f9263154924560ce81048caf497c8c141c589de45420a3c47b038a2e4c32b80690be6159419a8b83028e01b43c0465780d22e0c0a385e90ab617c42b285f30cae2c0403682ef05e2386407b81990326067472e8b1b23ae2cd4564893300fe04dc067829b016a245449a86b502a61b6c0d549338be613ac277806d05de0bc47ca925c8caf01a45c185f305fa2d7c70c82ee828f01240258146838b27e423d80690aca17cc275855309de0bbc17881c5125227c42e6850f05ae4244502857724de45a413a8f9d0ef60a8c4ff87a90bdf16642e045cd8a6201a492d44df96262be417e8b1688f713bc13d81f508f60d7c26f8b6088f709ec2e6847b09de07d403485e9107620dc2988f9f162622740b48b2d01d6468c8d682c10a6618e4269863c8b9b20ec41b878088f709ec26f84ef04f607d45b0847b064e0ce42e691a313f214c427589f104f613bc0fa8b5b0ab6154c05c8683140a3c3c3e9878f1e22143c2e745cd89de09ec0fa8b5b0ab6154c8d185d1017111ee2b285f309de13b419a815b02ae20ec41b802c86232344030910e828f2c0417e8b5e80d311ec2ad84eb09da051c0348311014a3a3455a85cd00f20e0a188c4971e5102964998bde80d33bcc23d81471f760c3c18886890c6601a405240b9951e27fa052c14709d613b41c183b7074201d40338ef30bde00f45ab847b0be215942f9855308aa0ba408a8e5d00fe029413b82c70172195c0ad833481732eac5a68b7115522e7c1f482450b7a3b42052c5650be6234419a865717362d7c05c8b9e80d3051c01e85630be2154c1be8455022a406c03480a507f1406e41d807c9f7700f42f884eb09da3ebc3458ab524da0c4c03c80631f67486c1c14ef38a62154c9274baf975e2f1a5b5cb6b16752a461ff828e8b9b156c2a98f2921161732499ca8909d627ec4998a90979f2f3c1da83b317a12f3e7dd8bda975f2f542838b6696d72cb42838b428bdf17a42f981471de60ef42f78217029e0c4c2468f311f662d5c23d8bdf16d62ebc5e74fb3842e3a94779c2eb20f13b9e1d783b5177d3a960a7863306252ebe28389f896af13bc82a4b5187322eea124cbbb09e62d420a3c249028e1a24298414796ae092423d85e90ab617c42a985cd0c6e051c8454b578492) (q (ReplayFast.packedGroup 6 0x444484886f30e161c24034818f0ce91c2e2f481790be211fc888909115e62f2c0c38ba7208a063c5bd80b30ab615945db829d050220bc25f892a8e13182c01d828f0c72053424085e90be211fc2b184b10ab613ac52d84c91486212426984970bfa1ed452487bf148d1bce2ad85630166106c2f884b1147212fc52046838076158c275855309da495c93942ad855a2f4c2018bca8c7341bc31c846108c62c1231ccbc908ce2c22001c2d7016600ec2ad85631682106c59e80d3080a0a3c59d8adf168206140c38aa3166a41140bc8afb08ce46bc1478e2916762b7c2f88455092e000a0bcc04901f605e2216c62f0a69000e27580f1025213b41c183e3211a2cf4275873d000610b40fb853b1e950b5e01d82d701f2114401f80b30ab6158c2f884eb09da2f645a084b117a6106c1d880d3051e2f2c2018311070641a41df8ab317ba00bc1f4818908562e9c3a582e922622e32188c0f90ac6154c1fc9181062205840c78f6885af03e42f4855b0ac617c425882d711a20224026919d02c21054156847d108e2124264806885af158c01d84510166156c2a9841b07f20a3c15682998be217a401d828f08ea0a62156c40508122f1a14cc5630be212c44e18553097a12fc5038a1309924094034403b8bd2156c2b185f10aa600ec576907f05322b3431c8b1f01f22f0425882ad1672134c2448ea9177a0fcc20d866d080a41a4034927514b6282425f889e855b18e458f82d705322b345e0803b15da03e42b18553177a0fcc92482ac8c7318e459c816905322b345e084a70be2158c0a884b70ab62ef420d8405115d18e631c907e8bc71b640aa42999782178c2a9856307e6011c01d8aed15122c7c0b982988bc7011c01d8aed15122c7c25385530ac60fcc2f884b721d249d4451447b877249a218bc0471f210b5e01d8aed030205fc5cb8aab05d223445c3804900962c0c5b182fd10050ab68348aaa83d303dc72e41c5862e0bfc43b410782fe04ac0d6406f808e2a2201dc06f0076041c0bd8b38820f041c55580e700de00ec2b1855307e611ea090c27d05f2241a083c06f030a00ea037c06f170e041c103820316ea195c5a7403b977a01bc5c3813300762c0c078810b0d8a048437582ac824303c40208bbd00de2e1c099803109da1afc36286cb1d2e0e8477e83a517760e6c22e812105fa07145b1403b80de041c2f9803b05e505e627784ed006e178a01dcbbd152a00c40bc806f170e04cc3418acd007e1a7c76781e90d8a0124083855b0aca13ac2a984ef09da00ec32b8b75021603bc00480f3005a2c7c0448aab013a090416b8e2d1786173c5b1829b0b7a09fc43a468383d21b140378b870e2e065c58f41e9977a1bac0f482ad81be034c1568b75159a2d8c2f7c20f052237c20f4c031177a05e40378b87026607a474b4299a1d22aaa0f4c04316c601bc08385f31c320bca0bcc3a107620e943418bbe81871b74360915280df01bc3738107006217c42f984ef09da2ef40618b5716c6010c156817916ea07ec14c8b3902621bcc5d885ef04fe2b34023870903d200dc0438915005907a6384829916ae2d8c0bc8b7503f6010c0618031155607a476d470982f22dd45ab8b630062010c03786e7055a07ec14c8b3902622ef406186f3176217bc13f819b159917be5de85ef01861c2a379c1fb008609f438585ef95522f12157c3e901450a660dc817916ea2d5c5b182af176209f42ad85650532158c2a983f310e211ee0b78185163e3f1455542af96ae2d8c0bc8b7503f601bc37382ad0086030c018818f163e064c0ca8b03159a04a47c58f3683d313ac2778241048a39dc5a7417980de3b3c0bc8acd03d22aac1578b3908f617bc93a91048bdf05ac0c78b1e88f70abc59c8179159a07a4555808100de1b9c5ab8b63055a3b3c2ad856505423c0c120818501390abe0bc8acd03d22aac040806f0dce2d5c5b182ad0086030c7678031026211ec0bb8b4f03f23a620f4c179159a086c03786e716ae2d8c1568043018600c42ad856509d613bc7ca80e9169e07e40f482610f12411415f8b1f04f60a8404282af167204c435186b901690abe7d58357205a0d220f4c4ef09d63e5408381838be60bd20bcc06f0dce2d5c5b182ad0d82011c0c181e9167204c41578037010e397407785cd172e05e408542af80622d5c5b1806f0dce0ab40c18b4f03f2030c02181e9167204c435186df155605dc7194183808e086c0378ecf09d613bc01d81e11f2a0b9c1208aab172e060c7e68fe502522c7c8568b0283d3086c03786e716ae2d8c15680c3169e07e40f4832f176200c40c68191163e2c0c079812905fe1a420f4c1e916c50ab65de84eb09de037c06980d916ea2b345558f950bde07a65a782411f5901be5ab810700622d8c021806f160604a454580c30d3e2ef406c8aab0be613ac27780df01a62dd45668f950b9a0bd2061c3a109d620dc5de406f81862ec40378aab126a24ca037c6b701862ec415782ad16ea1ee41d0806f0e120504845804916c6010c3798107006217cc27584ef1f2a2d3c17a81bb03f21e240f485331786141c5dd83b9154924d635b82af019a42723dcc70904360504024807d0326067401b8b39159a2aac49a909c8e1313b403a80e501d22b345de8aab1f7e0ffc2018b50855b030c5d882ad01b62ad2156cb6303f60abc0618bb10086) (ReplayFast.packedGroup 6 0x26840a984de8623038c03184d3008e00f42f4863d061e0ba492b807c861b2f3c27580ab14c2297428a851314bd02ae5ed8b29093a2c32001c03b0006124c0938121015617c426984548157158c2f8845115a602ac7d88acf062212c4186431188c22b52055c4510156107a186cad70ab6158c2758fb1159e0c34342858515a2106456a8a6114ba10042898a3a861b3ec4567855b09d613b4270838306222af47d1830d15a113867d88acf0ab6158c033837d15a210641868abd11a22a6c1f488a1143a12fc50a430d95aa129c2008a388243049c249800300760c34269812115a6064c0c78ad101562aec55e83b10c72127607a8ee482430efc2708ac30a4e2b142ad856515960a74930812115810c36249812709a600ec83c8047077e13ac276849d0705049e249800300762afc09383bf09c20c34293c63123b513862758540861b00ec2498003157e138409383bf061a3a743179078861b2cc45978207167a037c56f8133006213b427583bf0706011c01e85630aa613bc1098219165a2cac0218527167e0fe4043802d01de043436286c71d2e0c3471482fd24d22bea293c48120f1138627584ed024e0efc1c18047093b00f42b1855309de0fe404384e0824f049c22884d6824f2d0c59e83b315be049c55180d90a4e1274099813516623cec59f449d893a2cac2f78b2d00862d0c1028033007a1a7c36086571f922c3a32bc5ef165a011c27784ed011e42b40168afb01de1a4417f819b166d149e59e81271546036456f8b43076612745958205008e00f42ad85650aa63d2c2e78f0b04e61fe429390ad15f6061436b452795462db4436412795be011c01e855b09d6154c27784ed01c2021c01680ef0a4e04cc094813516622bec59f90ad077a3cec5878383165e3d2c2e7816f024d149e02384ed09de00f4043802d01de2b7c59e8b43093a2cac2f8865701be2cbc2f78b2d03761ba413d86f3215a2c3c0b7810b0d7e1bc47fc852716751bce2f885f30de51ba602384ed09de00f4043802d0be217cc5be86e90de7041482282f48dd3156c2b181232395195e5a1849d165608140198b3d0766195c34f86c1008e13b4277803d010e00b4077810d15bd195e2f8804500822cec57d8527876e49a422a449d9686011c01e855b0ac613ac2a984ef09da2cf41d986e91662082c3848adf0cae01fc0188133165e3d2c2e783f901be0384043802d01de1c2c59f849d0c3a149c084885f014a216a293c187218e099c59a449d877a2cf459780df1e962d0c1d9803d0de6123424e8fb100fa2cec106804516d6149a385cb31168617a4240861f0c7a1bca384c6e916622d0c59e85e90ac613ac2a984ef08a22cfc31e861f0de63e5492c8aa307f22cd40c483e911511bce2ad85531e96173c4fd46e9842e0bac83c8047007a158c275855309da0ef40a7838324ca0fe2249c00309262d1225bc21f1c5d049e1f18b3d16860ecc06f84310e961b0c0858fd1024e04cc57d807d166249a41088b6b1195124e01d84d508a201fc01e85630aa613bc27683f915b2011c043802d0be217cc0c8818d02090a6e2ad84eb0aa614d493b85d080070a6c00142ad8ade1df214dc2ad007501c65ea84031799000e001803b00e20a6c23f8b3a85af156c2b1841a853702cc01d855b0ac60b5c2b1855b01661064275803b0dd20efc2f8829b0a761bcc09f814d092612da379c03b077e13ac29c87ef09da0e0c2b1904b0f790a6e059855b0aca08741098b7716ca0a6c13f88728dd302cc2ad8563015610645e6855b09d6154c45988b10a22144c45a88b70d12172a36bc129202d1a0e25384670dad12de31c88ac80e3000c038407f8be213ac2768077a4aa0e0a038c563070a156c05984191119000e01d85630be2000c0388b0f00fe2cf425b807707c611fc59d86f3168111fe05980aa80ef2cf4059855b0ac613ac276838300ea0edc05884191676424403b407f961e05cc5514071800600ec03f8070883f17a42f884748157156c2b182d680e302cc01e841f051e01c403383a1077a495c79780ef01ee18e423f8b2116462c9c20180aa88ff05cc54f8ee5156101de201829880e3158c275855309da49ca031c03d0be213ac276807900ee018c038814d1f65107e2b1855b0166107c2b184eb0aa613b41db927280ff02cc01d855b0ac601fc16bc41b051d01fe001807e85330a6450984bf14110a6625e84c1149501fe2b1803b0ab602cc20c82ad05ae01fc22880ab08fe0f8c14c447f8be217a423a85f323ae158c2ad80b308321a0c5e38bc908fe37d47f146838de62f4423084a7147102ae2f885e908ea17cc8eb85630ab602cc20c8b2516422c8c23080d3147212f48318fe3001a1d1c35a80b680ff00ec15680e709d613b483c83bd07060f8c3418b2116462b7406983a5030e10ac58d874b0e8e1ba435a90cd00fe002c70d80ab0482099c58a87ab16211bce06990ff0d7a1d3c86e468382de2bc457780d3074a449c87f42d7964e0b5c0b78af285af2c9c0ba8ba717962f4c1d280d3055a13ac276845108fe1af43a7842b07c60e0c1df82d688ff034c62742d797ba2f4c5ec80e70bd2156c2a980b104c22dec2e782e90b7a18f484c8b8c855b0ffc14782ac800702cc01d855b0ac60b5c001841b051e0ab42f4868302f217c401d855b0ac602cc044841b051e11fc25880e7015a))) (q (q (ReplayFast.packedGroup 6 0xc1b885630aa62c1c0698abb07e643a2089c00306e241fa02bc05700ff01fc00140578186015c2a9856300060dc4065812100060dc42b185f309d6154c277803703063e54177826107e6464202bc0c30196000c1b885630aa6015c1f98fc480af044c0a280c3019617a42ad85630be213b40b3803702f2060c10d81bb083611e41cf863900ae06bc0698bd08377000c1b885630aa612541f98015015906be56984d315b1060e5348ac301a62de202bc057093905e655e80d31645059e2a9856300060dc406580c3024300841f980ac8227030c00885f10aca17cc27584ef02422c3c07a8b3d01a6037c55f8b2f006e431c7ca85cd020a090419a8112824300440908b3c80ff0dc403f41218186004427584ef01a6037c55f8b2f006e01bc7ca86f28227004459585ef165a032c2f982ef02263eb410d86e503062cdc14982c506be19f48454037806e13bc27683168187048406180d900222cf42698bd68187048406680d900ae000c1b885f1160e2b445e88bd300aa030c5914121955e034c54d80111546015c09084d3156d0486001837115662a7c2f88ab100aa2a84061c06f08ad0156231849c8023424c20f80dd006e048404385ef16ce030c02a8b23002207a43e78af080ab13bc2758f9516a63eb4120912c80230374583841f000613bc2758f9516a601542798bd5024217bc5b38047006e021c72e85cd173e032c2f885650be62c8c19a810502ce00440e28bb28023087401b85e90be213b4149801121ea388c0a484788187037400184ef083e13ac7ca8b5300aa13cc5ea81210bde2d9c0238037010e397407785cd00a6032c2f485650be61b9437586c501862c1c7fa818305fa2ecc5c582930f86066c0648e1f066a1a9a061c03702f1015606e84ef083e13ac7ca8b53024217bc5b38047006e021c72e80ef0b9a014c0618bb300aa1b9437586c503062c1c0bcc17903d242540858af08307014c17f8ff480ab06ec02a81c904824142061c41f0186086c06e84ef09d63e545a981210bde2d9c0dd8047006e021c72e80ef00a6015406585f10be60a4c0ce832f033600445838105048238bc0e48bd307721b945e886cb08c6047a061c41f0242173427784eb1f2a17cc17740ab8dda42e203fc5f108b1018e30682cb064100ee0f3811c800f3fcc36086dd035d000e2a98007085a00ec249845100fe158c1fc8003030607e403180ab02f6030a055c183000602ac0bd8045074a11fa031c06309de07dc0f88b6888ff000c0c181310a4e1b5c59481791619030e061855b0aa6018c00385cf118d02ae0c1803b09260ef40018bcd24d202aa0fcc0c30926156c2a98063000e173c01d84510006137c4638bd48187125c2494007892600ec003863523b5001e216803b0926000c0c183bd09d607e429a8539091a07dc7d880c302f6000c0c18131036a001c36e83a50d8218c2061c1830076124c228800309be2e2c061847e83f310b40018183026200c4031803b09260ef4228855b09d6154c2e8862f0a7607dc10981f9051e0c3427086c30d4618c41d284df22a62e2a318c18300062e240bd915289c310b4001818302621b7c0bd81b488ff10b40018183026200ec249845109be06d2216c0630006107e06e80db16f107e62b1855b082a00ec0fc8492830700ec249818303f312247d84183800600ec24984510aa601fc2b18aef07f207e4270817915b604ac1f1806315ca036c57883a5030610c43a786e3036507e601d849308a201fc1f1800300c62b9406d8aef15e20e940c184310e9e1b8c0d7418380c600ec249845115ca13ac2dc85bd15ee10b457a40638076124c228807f0ac6154c03183f8815743b458640638306411401d86310926114403f83e30006018c06e8af116463fcc3648773083e130a031c183208a00ec318849308a201fc1f1800301562bc456e8063157207e435e86b50e9e1b6c0d6805b085611fc2018aee83f300ec249845121fe313c5488aee80c713bc2758f950076124c22880ab15c22bc40c1904500c618c41de8003007a17c42f98047010e17bc79d8e5d15c62b9c082804303f204dc9348aef074a3b62055c03b0c62000c01e80ab008e021c72e80ef20b102ae31880ab09de13ac7ca803b09261144074803d077a3aec43040ab800604c4024804d0d2202ac0789058815700ec249845100fe0f8c0018b0515760e94055418389de13ac7ca803b092611440c14691800604848768b068caf0e9474b46318076124c2288003153a1384822863103022baa318c17b0005138601d849308a21384001452782c6149a2a0c02f1d31149e079810889c305a40bd8adc89bf05ec5784493800606a60d484d683d301240f4441f894e2f4a188c3b108563b04242430d808a010c5b241278bf61eba090c0dd215102ae2018eec80c700c40198ae08023156c2b1841516f9000e01d8493024e048400184d300c617a42b185f1096206440c684791f622f3c00886390bd217c423c80ab17462f640ba88b8815712745858b06802318e45928b2115f22c9c591812f1dca004482f406380c617a42ad85630be215942f98553096206540c8818d09a611e419b8675179e3ec4034863906220c3493586870b9a17bc1fc908b0156107c27084df164a187c58b44e190f6071c44344df8ac6156c20a829902e62abc55684011565107e45d8a5912ce) (ReplayFast.packedGroup 6 0x35c252ec1fd0416081c6b04a4b837a07b23e4cfe70d4d1c6607090c704621f220bec16502fa1c62521c16d02e22fb20b2cf0502c9002613f80088e17102438546b1874a1004385409d8d6202723b7c4090edd290652083e907ca30d2520cdcd07d630ea51dcc6d080a10046334a398406081c6ad429f988e32f46628409195a311c6428c79194204b414f4a3786f200b2509c2d11426221250ec879069a21c2509c5ed142621e41a6909b10e1284e43c834f1139281e1bd850293e30b44442469d82c21a7401649378312305218cc33d044e15fc8ea8318926b222c25d8e1111211dc625f84bb114907a611381e88ed70f242ce876a8edf0334385400d89861dc43b7872f0da60dcc00681548833158c2ad84189267100c87f8ffd071d1cfe1d18363080643241c7873f0d6524b60e1802c9257084c0e1491582a60c82483cd0105f6365a46acd0305f6366204dc1e5013520a630686090c162592410c0e500f90a7e17e829e8ffb1ff45fc816f180d1ff60b9818519011c5e09b87168ff7167c2ce859912591f161a98870866317b419847b38c2e3ae23cfcd131a4616f4692406d8ab21544036477f806a00cc0178c168dfb384c0e146ab85a20d1468343df84520d4418e43dd87ba0f7a22fd11324850cce3028e4d0f063e84284845f0c410b6616c81570665188e2fd877b1e8913d611286fc89e3086410f82f2885348a422a432d8b42166c49b42dd82e61aaa121c2fb03663adc08e41278a3615bc2fd84e30ffa1fec093859d05ba24a43218601085224741e4916309961f74696832d0f0a1e643cf813b09ea13dc91e806b075a080412184251e7110a616e89290c02049c21e8f81122e1efc3d4877b0f0648c216ec67b0faa1ecc48e412789e2246409389290cf61f5416e891c824f246428d85fb0c02166c708891d024e245c88a83710f120ab47ae919501be1dfc3c28deb0f8a3c1c311813b0621049e2cd86010ade1ff43fd8821123610ec244845312420dc40938789055a465409d8207085120960c884768f671ecc72189168f6712f443842dd8b7216cc7248673120e248448d89230b3210d43028645123e146c2fd84e30c3a46dc1ad890f05960b743d984610f161422410c59b1e0e45843ee4147a3f2051c483403b81ea0552007c9b9054a245a005c7690eda1c8c125400983f6003c35c80b50012002c01d481f86b63e1240dc3511f51204610a82ee9017054c7b647e9854a46323c3c64520211d06401836e87db0fb43a084bf0fd118ee30a863a8a5314a4389474190360fb43f4843d1ec2130440544f986b639ca1f6c821105a20a4342914f0b0a20944058ea1103e13e43c3874107da204470887e9097a206a465c5890d123c8c2998ef889f315bc27c463f8c7e46a42e943ed805e00d41e2857308420fb2460c1b7037201f245dd03d1cbe396a3e7c3530f9d13e601980350a2213e23c0c58f04660d0c8d181df1bfe465a01cc0390f0114ce01c853287bf00e41ef48b980724402225c039089522d601c921a916700e473348af80723e5a25cc0390971056601c8158915b00e46f348878072381243ac039223d21ce01c8eba90db00e48244863807241b2430c0392025217e01c8f66888f00e4223485b80723b8a42cc0391d991eb601c87ac909300e47554847807237a241bc0391cd920be01c8e62900700e473847f9807239723f8c0391a5100b601c802c80fb00e403e42ab8fe20fac15547f198460f9461047cf83ca1f3a3f7c09707c11f3e7238e5f1ddd1f0e34484d4894306dc250411d825a0472166c0330599195e0228656863f15fc18f418381a2060a083c0d5020d1dae320876a8643182c19046f580661bd23dfc56f1d091ee62fd8f488f6b19148dc4631884218c20bcc03f02f11ebe1e7906a8f5716dc8f14473877211ca23cc61508f11e8e1ad91868497191c125478d8b3a40a23c4c5fb0f7d1df632691648ea700d486b4743809642aa39dc039078208747664717840e42d232bc0dd0cad1c2e09480f108ce0e3484447098c2e410237cc43508d63e643a287528de7482c7898f5c8de310ec24684548dd733dc2018cfa8a770efc1c0853a8dd33d8474d83d322ae3d5c75883b91c4e0fd426b859522210c7e113833d063e194a372c1630e2d1b8e253817307d2228a36bc4671dbd124e24988d514fe12f451b44938926130425d88c08d8f21643f884bf10c50e3635d873b016e00341c646a786c60e8c1bb409b844a0a943d186f901351a7e21d86171de91a4603a80730a791996302859d0716145428487430815198606385b706ae3d1a31cc3ab0766371a318c3c50b3a102a2f7c6170f191736012802902c114e60478f8102c1149e3f48e9886d70dac87a44e18072012477444df81a6100c05d447388da11cc7e5449d85f64292249c8a9097e289a23fc4ad1d4e37ba23cc67f151910b66208c9d0506329220fcdc3050635ba1fbc56907ed0cd630a867f1c3d0a161148284862f079472342ab87d235e20fcc35103f10a4e09d8e3c83f308a433241e9867a1982035c59b0b8100f602086d6807300e401e84591e1a17d403541e78bea11620e4c5eb08b105965f98c8b02ca31fa0e2c0c7224a452a0ddc04b008e15a42af82a0835f0edc920418384fe0aaa0bcc0d32205059e22785f6824318447eb40c38902135202bc0570186)) (q (ReplayFast.packedGroup 6 0x6ca16ec0db1a1e355c16e8c128653090c269849905e60b541944691848601fc26984990c96079c0e482f305c21104194c1250341090e24a82430aa2155c134858f0b2a3914194832705e617341c181e6865319d42f682f2848701fc12181e703920ca4325866b064e0bcc170912121a50ca612181c909a6125424c864b0cea15842da832915261fd229ccd4d1826355c6298c911aaa0f940c2922e8653072403f827306860ca21d7cad114ba036c28e8acb084e07fc562907086530b840ec917f21a62ad403e424380fe134c24a84990c9616e4226824309f614d43b183290cd62acc890887500ca37da194c6911c4209cc04a822f01920c8e87581a48487113403f864b048619ac33483230e26040c58a920684873d5c226807f09a6125424c864b0cba14e411983291fb6199c890856b21d6090c1aac1a50fea0394569424384663d5c1398e1914ba0ebc06d831522fa46941f18eaf084e07fc56281b315421b6c37087250e7a0d5448390dd19f232ec6c980f104851b060c28c0a8a731c4c58a90eb0b9a06948bb921922fe14e41f1887501de0bcc12d8e1901b6297421381ff158a06cc550810d8dba1b84360873d021a330c86e8cba83ff2b640ff81851825247e063891e962f089c8434b13962623d248fc5b715c1049e093891e962b10f47b0844924312c4e46e824d11c50be658882f912a12c263f791a516112ab655688f49623272421089ba961f166c9334b0b8ec600b2368c5570da12c2621f8458960f15c42b789ee960b262428889868e831d040164b03826204dc56a4b019e2e272a317c62f15bd2be62138d5495ef31646c54a5f9a9a304c6ab8d5107d6297a549c14321d51de63bc8a93150d2bd648b8af3924e12ec48e4af1808a010c01f8c54955333441f48aa895bf0f0474a4acb806200d40178bf48a43329c56f8cde83ff00f406dc0db03fd147628e85211ba20e8c6e54a9b825604dc67249e9808a2a6a24dc49b18e204b464448cd919a35246a78d4b181e34ec667836307d6081c0968f50919b01140208cf4884f23344f489ec84f334848418c3881470dc400190db1eb1001606e85b90a6a06b436e86df1d9e001428e83ab084e028c61940058d46010c020800517fa09e46694ab787364572554c4671fa50abe577812b026e33642de8ce481b7036c56541ff9596037c06b8c0e803b2a8456281ad0dba3b3c3608e17055e00747e881fe8a3f147c28e86a2950b00c4019802f17dd18e620b83b915c50ebe55b83af01b618e42de8cb321da33b231cccb721da33c21d7cd470b7a35121cbcaa9072e0eba290c3a50c71147628e85210a2e2a1217cc2f91b2233b417e8d6685f32bc467182f919ad2bc617d82ff1ac52bbe095813719c52bb608287f8919b146c46641ab83561b743608fd11fe6332254ac0dd008204ac8818ff081c303840438a9495d7038404380c91592426a0bcc5bd02f23112573c427084626ba572cf710a692b8e2d98ae188360c9620b83d7073500761928ad10cae06b455086dd0dbe00743738dc51ad244ec6ae465781ba06b436f86e10d46195c31c4ad180822b42222c0db08892b6656c8c8c95532aa4222403d872e00f256fcfd101e21afc82c86cb01ba1edc6be84671b092b160988ac494c3333c6468d531a9e437c685426d86e2000c133826d04b2140486d856a8647192c33483230bed0e5e5308d4f199e32341cb8d5495bb199c7ed4a618b7a2982554c0df15510da61b4802c875f321c6998ccb075e34da56dc045008233e2530ca61074a354256ccc870b7a324256acca30b7a32aa569c2b106ba06ec03e4ad1808a010c66a4acf8096083c03e41ff83fe32ac1028c9483ff080c1058c9a807b321c6958d3703fe00f2291c08121a1126e099813102523332108c3ab06ed053e0a782111c2a126c189451f8a46147c28c8a849043011c410468381b23444041805301b233746be86831b092b365668de10752374a566c3b3074a3762565cacb01aa03746114acb9816036469a40cd9596033406c80d317c1033660780cd18a12b2e06a80dd019e2fa2261c4a709852b263458669034100f669a8d3719960ecc01e4ac5826e04ac6394ac386ba0692560c4672185111664b844518ad2af60cf820903452aee10a821b05e52ae64c48981207a260a55bcc1f194a34c466d8d7501b243b214ac5710bf20a5255ac08f01d92ace278853c9563003c4734aad854a24923ffc7ff054a1fda0dfc047012206fc40142478b723ccc6f682469557074c4014aa981a23142552caa511ce10844744aa58b720a94007842112312a7602683b700f9091601081248413192c09286692001073669091c5197d041e10485bd01b62fdc63a8c99005e01040958245020e1b7436f86e7039a1a8a157c2af17fd1ab606d8c7717f6326c1f48a9d0d5a041a550ccbf21da33f254fc14f21d506ae09881aa953b09140514a9b807e3122088c1311c7204421cbc3a900790db67ab839706da116254ad09b01911b5e6618c8318ee1b5c65d424791de0a9448f409d99a235046298c1301a2091c040809c9047208c28a882a875f0ebc01e41cd8a3a0732548c06503c12a2e13e8281187d2a260a1812494d3051c4944a61992200f46684a5f8802430a485c34f06a2242a0b8cc111a1a05c469f4a5d94ba297c10481fb1ac9297e52e8d5f03fe) (ReplayFast.packedGroup 6 0x5e402390e904aa09d41378235045e08cc317825b01de041c10481ab20f62262083c0db113241ec0e79059196e21c4442834d10f1038624a801d0b723884389403da21202b200ec01d02f201fc32590e901c22df433381c907de3e6a00ec4d3003609540138495093216e408685350222007404e810702f2011c0d5813d00e604940148021070600f406441cf9a1e355c60986e31aa904f609e807c8357036c12a826903561b5a09ecfaf024a03f4178401d89a6006c12a81110b7214d40868495093209040bc804701ca07bc410828d10e607dc1588215209a0324542802500420e0c09287f504d204f4568801d0cae06d606a8c3882f3134c013849900fe2af2081c1c90ce9009e24c801b004e43ac0bc858f0112134c24a807f0c9616e48bc8381211e43a40ea825b020619a40d24179962a126400d84d3004e093c87581ff0112125403f8257015209ac7ef83ef0392038400b806503ee085c10681cf105e03bc084c13d0b72043429a851d15e2099c0888397088a06d455081090dc2329c0bc8cb884cf16e429a842704ce06040bd8cae84d7134c3258e551f36058492391ea84af006c24c84d3004e093c3258fc504da022403f825704d62c242b5426d9f5e0bda127c6670cd6038419141ff804e01fc00d864b0b7203a48a282531f8a093c1f881fe84cf35040c38c90849f03a426984990c96199c2da866b020604948f540278036093c24c90eb09a609bc2dc862f021a077c04e81071c8a09540888026813b155c7c4402784be125424c8027013a099c2e6823306b60cc423e4267811e011c4019218813b036c12a8269154209bc076809d004a00541c181f7042e0834565826684d3355c6098d551552354204ec25f01b609bc12a80ed013a2a84134844d034a0d6c86d803684d309540e48acb002e07dc10b820d04cf04f45688656802f005c23e8160813b2b6404e8d36804f00ac0118027070605840e4847c84bf15448ff425b90062c2a127c4950b723884389824e84ab096c12a818703122fb212dc18102f605fc5f94255981a0614645424f8932006c12a825f042a093c7c0918106260bc47bb82d502c1093e24a849904aa0854410825f00fe192c12d824f21b6072458a864b1e5a11f4903425b89a61264335832284ab12542698499003646cc87581ff089a00dc73a835b0fe909461ad81a483ff079c17a41ed8a36145451441118b72044209ecac50935044646288c8821b0ee41ce409381b6233469a401b8cf6006a01ec1c9213500de25881070b9a0e0a00dc49909a600f4227801b022a0b8c1a18057012a00dc092819e80af0454325808902c239147b0813d0ac643a404981a4803700f422784d3022a0b8c176801b00ae02542a9856504e5015e01e85b90036438c22782e308a23dcc29a8495073a1474176811505d20fd4269849904820254277855b0bd219d409281ed00ae2d1c0cf804703fe2dac42b8a870ee229c204ac5b90c9604342fb401b892a113c171839d05da0d0c08a84d30c96006c3688e4502c20254047813d04e606942a980938cd217da00dc44f05c611447b985b90a6a14741768343022a0ba42698495093209041318251012613bc2b1855b0bd201bc7228675019a05840cc81ed00362d1c08881ff83fe2d4c5b38aef0de907fe00185b90a6a109c4318a95161904460018b6b157e2cf459d873f1545024e32585f70cce19a423783550ad500f624a85b9007a044416d8ab305b60d0c03f84950c9607fc56e809283ff01fc2698499039211640708abd0112434a0e6cfdb07e5044601e826700fe134c24c85b902220bcc57285ed0a6a03842c6837b211e21d40448abc822300f4133807f09a6126438982f3162a17b47ec80e11579024e12c83f104d900f62dc80931d06024c03f84d3092a0ce432585b904b61c4c1a182e705b62c54368803d1fb6041c1c180290b9a04362378ac8820f16541fc403d892a0db43898b1509a612642408459088200f408881cd1f5e38540928ad101b604340ff8131020d07361fa8c7d055622a445388a1114a1ee444f41118e2607241fa80db060e120454f909b04aa109c086caa1039a0444356403d88b2110424a836d0e2612640868faf1c2a0494693803c821b1164869808f0219096e0498499211509562f087fb084e17043d48e4d0f062ae41218af5139228044f189ed04521daa121c6250bae189a0e6c17b02fe2fea086c4270a71024e03f84950c9616e40868669012602f429a862f0a7a163c7b8806504e60dec7ed823510e902f624a8e208127073408686690cd6090c871807f09a6125424c864b017a0954134856b05c2076421f844d07ea0f8404980ed002902f60e6810d04861c4c17981e705a6126403f8209150a12541ce84d301b62af41ae804703ea29741108ad100fa02f443a8379007a2b140ff8aa104b60b74573871685bb2b548e28d1484b731f429041ff950a036c28f86df035a31f40bd8106807b036c530803d03fe16f463e41cd821a19ac121807f09a6125424c864b04b6098c128856b00fe1c4c179820905aa0b4c0f390db105e011c0cf410d892a16e408685350c5e14f4710858f1ee20194139837b046a21d4179410d892a0e74121807f09a61264120864b0d221134194825504b609a438982e10cce15ac86d83e30342109c06d812501de0b740e68b03021a))))) (q (q (q (ReplayFast.packedGroup 6 0xfd41c0853501c204341fa83811fd2007c240834905a20d6c8e9917f02ae056c875825304a201bc1738faf029e070a037c5b905e646146c080ed084e091c037409d913612ec4454093812606040c48c0e8127041c0b48d1880af015c28780050cf60274227814921ca134c24a811508a216e424b8481021a3a0c29e862f0a6a3884032821322f2155c2ac836f017e408484d8f150ff603b43bf817d012606d60c0817f185105f65528b11055609dc4bf833b11cd02fe171834903860d6c8bb802c80af02740a490e50cf6134c24a85b9092e120408680bf05d2015a05fc0bf013a0524872867b09a612542dc84970902043402bc05701c303840764057822a1144227864b22f2140c02b855903ae19a45648e3122fe45dc34e40bf800a19ec04e814921ca134c24a811508a216e424b864b09020ce417683490efe140c086901906b6094428e859722fe45dc0d087f90486199c132802b017e0a8c86c91e903ee2b440be811104d22a6c32b81b51d3105f6213826f02fa3552137c2f904de272c4e28599052909be2ce842104dd02fe0768427017e08840f1827902fa2be213ccb110532167421089b70a1626d205fc07d03e202fc3fd85b9084e0be413b8f3309822ac213bc2ab04df0a544de4245892612fc26085151445015e22884eb00ae140a0bec17f1871027604e84d3092e095433d80a3890203b204ec67b09a6125424b80050c9616e41a482d106b645fc0be82e71d0609b404e866703923ebc051832b0489027600284970cf60d24269835b02fa11f42b091d3153e3ebc04e406f80de05fc0bd8bf084db0d6c2808a070ab23ebc8e9814f02ae056c496417d800a19ec1a4835b05a212541b684d30b72125c32582f30c5e09b4716817d0bd6199c0e49219014600a4195846f034105f61a4835b00fe192c2dc909b02fa3f6c1608a93075d09b62dc80050cf60d241ad82d105e618bc269917f2032125403f8499092e192c24081dd03ae09b42f5866703921d8c27e8265157a39fc41080ed0b7231f479984bf24a109b61a482d105e605f4170815b100509ae6848d3f0dc63032076c89b1132223444780ed112909161ad8e7f0346068406481430489099e11e80c884cb0cac3f7856a84c7154c2b183f284af2a4c1284253905e28dc3a0422f864e0d22106d2510556228a0e7c869054a21c20bec34902fa15948e9417d86920b4411d91d31ed63f6c179855910be13fc54841718be617c457641658c0a180c4e940ed8bf23d32066c04113d102762da866b0b6647aa04ac6df15b61a8a00dc17d02ca290c8f08c7a802b15442b0855b05c209ca002c015092a033422880051d3e03b2002c20d002a03342288095093243947088497092a134c120864b0b722b8c0ff822f013a14d48ae839b06c205c4334801b00ae20840cd80e521162b3c3bf81f704a604440e78a9b000a09e2129c5b90a6a0382127c17f02d2300a0b8c0cd002a125424c820d15c602748ae839b21ca38442698f6902e1083624c80cd21ca0054708867b092e125426985b30c9616e411782430cd2083408a834304c6481c564424385c6059a117c4ed0ac62ada106c34305da1b448ae839b02e317340d040cd802a16cc0668171014e0f3c77880a91f6244220b8c0cd002a1254076d0e915c5033600a80cd0b2a1602066c495093200540b880cd013a457407682099f620722076c5b90932125424b809d22ba03b40f7826f0a7e13ec0ffc58f22f107be10e882081db02748ae864b01da06bc0bc40ed9f62417204ec41101da0272066c015092e12542dc80cd03923ec48ae90db0a0a077c36840cd802a125432580cd22ba3ec40bcc1e71e6103360b88047092a126400a81790da2208410d80cc82f30f6c03f864b15560b820b8c639002904f60c28c0e81db457420b91b3042a2082066c88705e502561e783fa811f05fc5fb406f8d82321a00ec0a70152442200dc26f00de015a00ac4970029005e12982650ad500562dc801d08a200542c7905d209e0f0429e401589a6025400d801d1fba113c0a490e50c9616e400a801715d609bc0378ac900ad01be2a9856504e9015e1728166802f023c0378017046638c43348f6a802f03e40b08017013a391200ac4d3092a025400e844f0292439400d819f002a005c119835b1c61005e04480f902c2015c72282e51fbd0056137825f013a03b40ec8e4500fa005400b866922fd025633d849509a600740a490e508a216e404a80e9159e033457585b9003a11440a484d3012a12540748acf019a43940cf40cd84a603a407c80891f8a093c8b3803d1f0220bc0b0835b0e8502562dc8495228619ec26982a3003a113c0a490e508a2006c1fa85e1019a02cc0728821051a0ac410a87fb01921fd413b8021011e0d2c2a9809501c204444f885c10f4a1bfc1438870820f30340b88d3d0dc63422066c10d0b7212548a184d3003a0524872845100361204066819f02921254269867b08a20fd42f085b9228603840888151054616e456187f50ff60b14845834b0b8208543d382ef1bf20b244f88e3710e10336872807305661fec33d80cd07ea178428e82a303e62b440708111113209a42e087a90f06090c09b8527061221e2070c427004f009c0bf81811855009e60981891a8100760708495003a0db42c7802721c6134c24c807f003616e48bc838103aa) (q (ReplayFast.packedGroup 6 0x2687b800881a32b346348dd319fe377c6c380d10e1503fe51d9189015f034c06f8c5a801312040f990f900121b1c51d8789109500de0028093002a05941f18feb0cba16e40d3849702b600dc757810d01ce05342dc849501b20b147d38acf03ee2b340bc810901fe02ba084ca3b01a60a7c018810882f3109c6374109819a0a7c215874b02121a8a06cc0d90f3e04446378de109a2378a004c19f0011024e00284db002a001404981659fd606548708b7c812700540738497000a16e431c810d012614d47e28ea121c6027407f810f94760a62049c005002a039c24a8fc51f56438c051809281b302540b7879e8127039c7d58fc5211e0364049825d0f5a0bda06cc0950f3e05bc04e40a38b26409200ac0a3000a005426d81931fd219ca051c025092e00147f585b9002a056c1f18fe907ea19b43398fb10bda06540c781b901462aec16240a3817e02540c280a30f3e43c43598acd037e1d3c0d940d78b7a3382051c0d70d05026606b80d91b0d024651d83e9113d01fe03f80ec802b005424b809104aa001432c807f014502460028099002a125c0a6818f0ce217b40484099800a005432c90e309b6001404c8103806e438204cc005092e120408680ed0ffa0a648838103080232f2048c2f11e7e0bd200ac005002a438403bc4db006f065431c4015802a009600284da802b001400a81c90ce2063c0028015092e0724336855f0ac215443388193032a079c08685b921c611647548099088205e452081bf14760a6444f4015892e0534002810d1fd612042dc83bd089a06e400a8195031a03243388025012217b490c807700e62acc38940158b7207d400a818f0ce219cc2f685510abe2acc75483490e2600da00ac1f51fd616e400a86511d42420429a82c1017e02543cf8185010603cc088810f0d7e1b24369877302aa131425383e91bb9005632585b9069205947108ab30bda0054336416589660dc43898383005204940df8a3b053222dc45881650f1107d67f585b905a20d141a18ab3058202fc04a818501d907761ad81cd951a19cc2f68fa4837f2b3467f8c3b1982374c6ef876f18d106ce51d842a8357108444641a586760cfc47b419f99fe35ac17e8d9480ef3a8475485510cde17ac03b81c882fb28e46cd4179878214f429a8adf00ca084c0e1825a82e30604658416d830e350a0b5c0d901be034c5f2415b878214f410c8dfc829f165412c856a821304a40998ce6820f05ec0b4817f17d5040e0818d1d03123022081c16b02da30b2080cd9b1b1e37846ec8dcf1a0a04b406f87528013361c6b58d9519fe31a4068812d001103fe660816f1a4503f62138de081c3303c0c48d3c8183038449b8d42817f309461e85bd187502be0888de0812b32a466385bd1981024e130919080e7474c1a4406f86924082010c0210302062460540219a5e05fc60e4005804201cc2698a93015e113c07c8e0100de45dc002911702c101be2d9819b06b6106c1ed8160800b001401080731526024c2d984d3015e0524228844f1c020fd424a849700de013407c84810cea06948bb891f226617b40608161005622e40fa80bf042e0ba425b826d0129036e1228778817f16e416085ff07ea02fc287821920420ce42dc82c107ea036c15589bb122e167c13b40db8b722ab47998ab10bf23d046f740bf84420bb40ee8095884e009c03f406f81f216cc2dc916b248a105c20a8161008e066c06385570ad220dc718807d0582074417481f7209e1dfc29a851d084e036c03782af012a06ca057c073004202bc1e780be815f008403980af017f16cc20a841b0336082433a40af804201cc24c849507ae44cc1eb85570b6645ac20b8047033601f433a85ed0bd6486485b81dd05e501ce0398021000a024e86385b308363fb41ed80ae80e7134c0108005237a126433d8073017e43940d0835b0692024c03fc935113501ce01085b300e601fc2398ef080ff001433d84d3004212640398125005203fc07e8101009201fc2d98abd2432030489988b3082a155c85b82f0820316cc1a4835b059e15a489c407380fe19ec24b84d30042192c2dc819f1592011c062807307ea0de443a8fda80e7001433d84d3004216e40cf8047092a031424b8ac900fe16cc32580730aae165c20a81790c963f6c1bd887480e7001433d84d3004206841ad8349033e011c24c8495018201f42dc80c70582125c564807f0b66192c03981e708b2413c08090bb037e0bd2080c01b0b7214d408881aa80e701fc0cf80c7008e11347ed8887033e011c06281710bee448c2b54057853a41841fb4021800a015c86380210292439403991712222022407c8f8104a20582039c021029243940028057218e134c0cf4021804216e424b81071d5e056c24c80570206134c8758005221e01cc89680891f0201fc863864b04ae069456181610cd23ebc0f980ef020229747ed8108820f18bc6fe402189a6001402b90c722e202bc0108106820701fc33d8057000a192c1a482d1029e056c117832b02fa0fc4081417d8c9615442af86670399056e002807f09a6126402b90c71579053e002807f09a6126402b90c722e22af2083ca89033d027604e88908127024c070c181049d024e049826b02ea0624600406f9aaa355c6688d5108ce297a02bc05700de02fe22883f480df015c24b80050b72120424c84d30cf6) (ReplayFast.packedGroup 6 0x29bc126896a86ab25a4536433194aa09344b04329933a294a193c65f0fb21d94191c9cb05ee2792184c4bf13090bf67838e5b13310bee0e3895c85f315c42cd8e530d2e1f642ed907485ef131c15742f5899a442a173d227207242f2172c74d233d0b8626383c9095e3b8491342dd9d0e3ec408042dba41e1d34084411b82361a92082c11502090b263a685be812b0d4404a42bd887e3de215cc0d3224e313a15bcdaf19d6118c6d842b3884240aa158ced31c8d0abe0a991a0853f182c78785770fa61f442ea878f0f06144c14f9222855715c42fc859b1dfe17543e987d10f1e1e0c28a87b1053f118431042438c260b2c76b404b8e361984025817a8127024c7774095a3e2024e6fd83de81230254049809104850a762258e450ad2070a14dcd1d02d2350a146c32303450a1e7c08fc5015a023425a427f8aae157c2e5427d8aba09e62b3841a84ef109c4f5923b13f509be296852b00f909ae137826b226d09be2d78ae0826b04d4085403b80761b64627411d85f60472136c8031ef200b2135c3bb082d09a60788ee484cb146c49c42619daa313a12fcf831f8909761e4903e84b7182c306887a84b318a42fb4257887a1152128c1d105dd093e30d83dc848f166c70484ae848b057c423422f869e21e2110c221034a238c1a0898e84432214434833d1135085e118802c841b055c8cb81d3115d08262fe85d483ff138c2b7879a80c73b24031895283eb155c2af85d083e725d412689a683db27ec4d4824d12f1079e4c5815313c1076e4428899038e21e20e4c531130a25240e389e281b7036c13e828117c5036e06d8be6837f2a2c64f827f188506d600183eb07ca2aba0d9c55b0aa60a6c2e541ad9bae378c2838d6c833f262c126894e832b2a5c4d6824d12f9060e48189ab228225ea0bec047009a105a0bdc2b7057201f20bcc2bb057a01f20b8c58723e505b64c58351124505963e38ea880df1084037415b874a24ca0a7c14724f629a20a6c36307460e4209ed0c7221e069a088c5f90d2d043e06781ac81fb04c407e410d8c8a4762084c5750fd1041e0fd8182820704a47fd41018b5e3bc2013c52f004d03fe3018e6a81fb03548e340ed868e431a070c86f10ce071c432403b810a00ea06dc27f1835036660f82831831035e2f485e7029e386a068c3cf221103363f987e3038e1f9a060c8e5049a2382004c1ed001102fe8bd80bf0996132451f40bf9492133452c406b9ca6395c03540bd817a30c41f28c36817b0fa41f58dc88177227444884c9111d025604a81750302343204acd3f02d2346a049c0931a1a05bc647409382d205ec640409194ca2d02047c1b501c101fe083807f1802061463d407f82e605bc5f6406f80de04f4646406f82f6023a013c1db1fed00962cd8829201a170a00ac56f0aea23ba004d097145900160128009000a040a004c00509b60014004845100de125c00a85b902923fac160914521160984013918f204219b2013c02700df009424b80150b7202f4004800508a2125c00a810d00fe0634037407fa1c63fac2dc82c120ba028c1fa807f1a4a01fc61e8de30dc6378203fc0db022101be1fa8a41017626ba00ac00509b600540048451092e16e403783c102b614d40ff8faa80df125c00a8009000a414c7f58b7d08a2043432e802707c63abc8c78673031e1e7c05d806f00fe374c67f8ddf1582373203fc07f1bc61344637407f822216f40ba8d7280df0ba4176842702fa0402013c49701ce00147f58b7d021a12047e28fab21c6028c05d829901d9005600280150aa219cc37d800908a20fd400284db000a00542a886730012155c7228feb08a2125c08685b9032a01fc0138e8300dd01fe2dc8ea10b2614d405f879f02e60834088807e80df001400a85510ce6065424b835b0012155c722866d08a204342dc802715be14d42c7806e804f02fc3cf8091148202ec8028c68802b001426d80150012009c2af8e4508a20ff42dc8005092e0254754810d031a02fc0488c69148202ec14c8fc08123043c048401581260024013855f1c8a11441fe85b9000a125c04a84ff1d523fac0e68015017e1e7c12f849302e62314106807f894e46da013c0050ce60d6c00a866d0bd2002422885b9092e025427f8ea90c961204049818f01f2481c7c08427004e01fa049c00908a20fd41ad8015000a3aa424b84810126030403f40938b72001424b800908a20254754810d032a024a04ac3c122f214d2049d0e309fe02fc3cf849302e623140488de0802b00240028497021a3aa422885b9069204541768f7304e61b4429a8235046239140b087410fda02fc0b9879e8013001426d8009000a064c8708005021a03342dc809302b60f8c06880151d96384c5be8eaf0129034600480d1000a064c26d40d18b72024c00280cd02b6002400a865d0ce63b2c8708a930abe2df473c80d8819b00240a180050c96185477581250ab6400205dca3b249631b2004c0050012136a01bc03702e2324a01bc17b02d90026002801502ca039c0a6809307c616e401b818f0ce23e4c87085eb0392056c086842907020024567809581fa05e45668a3b01a610ac3a386b50176109c20f4009800a00dc0c78f930ce217ac214809303920e041b890e1021a16e40ad85ff002a390c7c0816507c63fac04a8031019a2b34068800903ee03fc09480d71a09))) (q (q (ReplayFast.packedGroup 6 0x182c4d041c58b3214548e4850903c60e140e2416d867e093c49181e713c205b42a483de849f0cfc2b881f9097e2472115c4bf012713044d94025804a024c3408e891fd617fc115898f13b2249c4e58953160227dc2d581e50a1a1e2c3b28df9064648943d0422b8d023fac2d6822b13060cfc48d894713a6096426089b084571a047f5822b097e093a12cd0370509093e4c2833f138624744a4824f13bd08ae74485eb1ec20a4c74485eb1ec21a047f5822b067e0a7c2608943122e093e0f282b1095908ae7b084c1135d024e0128093045628144c789e513b2296c4e587df055d08ae0498309097e08ac04989e6845712fc04989c3139e07240c18eef0fb21a546fc833f06323c3c476852913b9060e1a7894882b30de44ef409382b2263c0ac8a0502b202d41aa8159012602d41948ec91dde1f646fc8ec921c6391421e81511eda08ac46f81a5038e060a115c5690b620ad4793824e812705644c7835f02b2281405a8355016a074c4e58ec91dde13343ee8bb504560f1491a856d21c639142b4809283bf254c3e789f681270544266860b078a0f8c40d80930fba0ce40d28579232e077c4f7422b9f0226f20e9c90d038e24f20acc1d302b208ac14941d38456438c7228f81016a155c2b481d30a62260c12c8f8112fd074e19c8221232e201c0e9844a84b315f4488898d05ea2602115c22b016a0d8411bc947038e275a115c22b016a14c20acc5b10c9a161c7b083d30efa17c48ac83f9046e3d940308158845702d419f8e45087a3e0411585a7099a09642be910b1056093a12cd217137508ae2608a11038e255a083c931038e242205ac6890235024e1a88092804b0094115898f020e02d45288a6b14fa0bdc3b6872304b224ec2a28fea84b3054c3d08976816b276441689e513ee02d44e54107931e27644fe810704b2426c2f58f6113ee272c50089bd0b321454913857308420b2212cc7fb1f020962083c9fd0cfe3e4c926855f000a041a12cc64713ee272c4938953137a139411481e50ae60f142a78e4d1c8d08ae0128259130608ac4ea833f13a616644e989c113ae205440b81ac84b309641848f81052713044bf4259804a09641158305067e0a4c2fc8eff0fa61e3c1b784bf0557489c4ef4293897e278a12cc02504560964149909b0bd63d841b64293867e27ec491894f1f0211fc4dc425984560964149909b0bd63d8414e833f0bf23bfc3e58e0d0fa23d8487181511f0e06c414fc4c1136d0a7626089ba8527184c19f82cb0ae2190414985f91dfe1f443e590e31c1a0544256831b03622482149c9c9124a27d4114834d080e12b212cc33f128a25344a885f9244e40e477f422d8cfe1352115c67f0235041e7f084d8804b009408389da835b15c42fc85150c063bfc14a87d30fa21e3c3cc8783239214242df91c10c4207ec1c384250525041e01289d9004a041c25f89ce820f260c08389d50c120cfc871815105f20d3c4a34107867e298c8718151105225941a782f8816b0e2c2d1860f09ca10d426383c905ee1da43b387450f1e1d44207840b0f1a40f4234846b0b76108c28c913f0f6a043435c822d016900960128a05004a27fc4c8833f020e06b411582590ae212fc1738a8084b312fc53d422b820e391421e8f810982211412741ad8ae22c3c3208a4f10a6214452a860f0bf2145414a86530fa61f443c787990f060ccc8e485090b7e470431082cb03fa0e2406f84830d41041e08383648237125c26a4107939a0cfc4fc838b0c9a01a48718e45087a125c7ad8de504ae414c083834905c60bb408d871304b2135208dc5690aae11247c0825f21b609cc03382a3053a078c723878b1c9a1a543d48f0f045628c2083cda91b4e118c6744025804a27f4012898f161e041c52d860b064d041e4e584cd1cb61f743a2878f13ee0e2c45d916f1c8e18c428781e3020e48fc0d24107820e1c4c8b38a2f10ba0562083c3491b521ba44de4025804a041c08d89fb0bf212fc4d28a4714ee0cfc2d384cd11760a7c885850f14e615f47578a2482372c3c18485710c160cfc25f811b099a396c88585d50fba29e42fe8745071622ec53a86310a1e3abc513411b8c1629241558a44820f0094083811b0982265208dc9890236133472d838b11761f74380850f0a2a1d140f18631132e1a2c37481ac8237202430d8e45087a0f72083c33f020e27ec17d85a7099a442c2be8449073e0acc7c08a32820f0cfc5878571020e133488584c108920e7c08d82b387161a2c6eb411b9f0228d2083c33f0c16271415589c8804b046c4c48025020e12fc4d241078b420bf43ee87450f1e041c266838b097e22ec318916f0a1e264c75789a2820f12fc4cc40258236262c08d89890b4218741f68981099a0e2c45d87010a1e146428b802504421c4c58240259cb61f6c3a887dd0e8a010c26685710c1617542ec846908d61124097839f0d4a121c6d484250ebe0d24012840d0e1a0904083411b8c3a0fb4159811b060b12fc4f0411b867e182c5878571097e0dbc26685d50bb2176c2fe84c11cb61f6c3a887110fba1d14266860b07020d3c1829215206615341c1838b117611a4235878d0a32145c08d4383944623fc6ff8a70870325bc4b6895906f3409c45d436f897e270a159c2b31f020db626089b885670cfc30590e31f02054417c834f128a250c159894c86c3) (ReplayFast.packedGroup 6 0x18c01284bf0f46273c1ad87a31ed2022c0e68e7302ae0b044f0800524a236246c6846308c233846c1812500f20e72045c7a30d0227843d1835b1ed2045c045859d24a2046c14a851513bd046e3d1847913c5045e1a088ec81171e8c4e140638116281408b802500c6022c4ec82d122ea05442518a5b086a09744e54117811628144ec892703be272a051c92706a6254a045c4bf00c70094045802500c6028c4f3410d8b0e0fe2051d00f0e6102561c587450f1e103c9018e4680c7009403180a32032270c4e784cd1cb61f6434a809511da0d04787815913b902567b483432346063c04a40a3804a406404940959b6206046ac40918afa239a037c33906820432031c02500c601bc50284a314b60b444ec89cb086a396c1e487d90eca12bc0a8917503be249a037c4bf00c70094045802500de0b444f3883b02be403c8fa88ad234626fc49485310672018c42a406f804a0b44048806f0146025419c834111da04363fb88ac814740644e740959cb61f6434a8f0f203227742608159136502460128f692346063c0af8781068620744e789c313ba182c26685a70aee17f42ea84c1031206040c389b3191e304408b80a909ae125424b807d0d160aec0ec915e811740644f2406fa032270a012c02521220094037800b1c220434045898480df002c012806f0cf6427c7f58335014616140488153012a0cec47988f511b2237490888f0812b025425e89b91286245c3f089b6812b12f44dd40918cf63fac19a87d5032a252448e89df13c616143f089e080df0244012800b012a01bc72184bd137d0256012816b012300940058091012904362c891150b02431c7d88416812304342c891150b0202448a6410d80de093425e894281db04344914095804a002c0379091012a0094005806f2122046c342809593ae054c30584bd137623d48c9833b012a2492037ce1100de161406081a481230df40768090834b27ec1268970832b0cec476416d86764852093c2a512350436093892480df38440378e431d5215442c9830b021a155c73d410d8b7249441608c2502e605fc6898d39031a44d2048ce1d082d01be3428e110391002e012800b00de19ec7f58989012204342c2899b133e244c4a0838b098e183c21a81e51c8e1e443aa80c308d104363ea89848123001433d84d480df002c012858513160094005806f0122390c0454091804a002c4c0806f0182022c4c8800b1306002c0f184cb0b3a197c3ec87650fba1e643c28025229a0f243248435095e05444c6810d0122238c0b689868123407472785eb09a602420b6c5750bf6146c91c81fe821b0d1c8a6408b897a25fa037c98513023e044c8898312fe1084815898880170094005867b1fd61f548128585014619642a8856d067219cc1a584d5000a48ac4f0815300de0c7438f8721021a1a6417b8a6280df089c11488da801700942c2800b00de03040f6406f8b0a42440378e431d423aa42ab80c11c8a27ec30089c702da132c045916282db071c4b8406f8b0a1a14037408b8b4e1f743ec876501160abc25e8a18811728944808a7309c646aa037c19f13f5002e012808b212203040378ea90aae3914005406f81824244037800b8662002c0b640c18d0a046a005c24d0b3a42440f981530792030400582f712d505b62ce8a8114de24140a983c900160bda037c6852122192487183d9087a3e048b88331140609340b6845509a601bc4ad416d80d20b8c30d85f682d71a14298408b804a05ac0b690910236022a0b6d0910d0a022e04589c1139e054c1e484cb0b36275c475920b0fba1f646fc824a8117022c2668e5b0fb21d9415781c882d7438c32a81510d0a424411b808b1c8a0f0c2cd8e5b0fba1f646fc824b1625041e300860d12cd022e90289c880c7273447c842109e90096083898f020e0094045806281a305cc68b408b9c2203440b6406b8b5e022c874827880c700940838e1100d606540f3815300c62762035c1d3037201ac0fc85b72326031c7088e7b05ae44d420b85670ad20f6c192836b1f62466403d81f113ca125c0b585eb08a505ae0a983a100f6125c31e845b05d20bac85781a5221a313468c8d1b180605ac25e912884b3414c80185eb08ad07c6761818f03e21eaa0e9c49709ad01ae0358e11032a079c0e981531baa254a0f3c25914fd01ae0f38efb1c220a4c49389e5140a054c11486471e3e299c1a88e510fba1f644fe89d9106227bc4fb87850f1e47dc6fc8b070642144473083cd0796202c2ed806b03f60b3427b425992e62a0a0f3ce1102db279425e89bc820f00940b6810680ef1a04739807709a905b6708822b01a316cc7f687af1de203147d880d0820f0964012810703cd051e34481f9028d041e012816d1c22041c15881f9818e44d40be8689094209ac763817a828f05f42508497119640bc299863e820f051c1af833f05660a7c1428efb020e08a42d481f9206615dc4b1429f9c220a7a159c17d0d1212844658e06853f0d7c19f829f056312fc0e4429f82fa1a2425088cb069236c46d184c912150a4e2d787af0b0e05f434484a1101a20d2142c33f123607e42be89b082db05b412cc025049f38441b2416d804a05b44c58e11129e0b2c1a789e1122a27520b6c02502da079e708830882db38440b68571067e07e480f84bf0982464c50a416d82da464c11541e38c02)) (q (ReplayFast.packedGroup 6 0x1eea13cc0030bed09ae2b8923c84c71f1443c425d9392024c48c424f85a209aa124c6010c1a2202109c3b1090e3b747e841f98ab215842e541e98b660b3c7d8856922b907861bd81e0836b22640d9c885049a21e20b4c0031ed504de01c84790049049e2cc920c8227490c4424107911e133444640d7867e262a05fcd9d080a3172056c12711d5029612e8f20811b1324083407187d244aa037c08d03f101a606b80ac8047131c37c401180461c62004c57f03d1000e004800306e2098a004c0110006156c2a9811309a601a42e582cd001101a615584eb0a6a004426983c103650046008800306e2098c034806f211e06d2037c2ab09d6210c4208513107d01a6023804d0832000c1b8826305560a545ea8ad707ca01c441e4009855600248044011822613b4170813700060dc413182ab0ab6158c275801116862cf459d83e5082a2d042008a0d1416144c5084009855613ac0048a2b014a28ca008c13700060dc413181130ab6158c2f884eb0aa613b400884db096210542449219093212540b485b90d02173c75f817b00d22d2405f83e500dd02fe2b1855b082a000c1b88efd04c613ac05f8bd504922d4a05fc00305b61d2c3978373017e0d8c5e6416980220aac0018213036a0f944688bd5164605a446342138ac6156c20a85f10962000c1b88efd04c60aac275821317aa2f4c0048a19141e131c51242138556000c275821300122f345ee836321ba1d241b9424989e62ebc51440bf80d2158c2f884b100060dc427580bf179609247628a20817f158c2f884b10556000c1b1824f06ea2d5405f84010a2609e2109c2ab000613ac1f282db145628cc3a580a50e5e10745e6413780060dc41318113055600d42ad85630be213ac2a992790a6a0f042e882b10b721a0486a8e9d00d207dc10984b1026e2cf45a08b2d07560f9416d80430e961ca4351829308f6105459d8363080243bc2648a08826f044c27682e10556044c1e08e9d042607dc2ad84eb0a6a154c93c85d10d0201a486a85b90562000c01a856305921054186848905ce0f9416d874b0e5e1a8c1b9813706c62e22173c5630be212c4037c06f17a50b86244913285b70f9421842d7931221ac19e88ce859b0f945eb42c980060e8c1d58bc68577001444b42b581de0492159c7ff104d0ac60088b3d01be2cba157c72d0d4d0aae24b8112853f079c32d429580ce019474e429385262cc40968afa852704ac09b8afc851b04541b48f5284cf0d2403982d122ea099a142c80308a909e61d2838f1ebe10ba139ce27073109ae223833684bb1ecc2f7869f07761382127c3ab238610c20f6c1ed0a6108fe1ab82391d65061e11f8175030e3212123c2331ec908fe68e816f196108de24484dc841b156478041ff8876114c147847683f30fbc8d241f3803e0fe4424833683e33ad47b28eb2803b0fd4417801c83db18048d841e78b2616448b8405787fa015a0f1c0c9047e42ea0efc981139209344a241d38dfa09ca0d2d0bf1be606640c041958326060630c8e9082fb0774012416b827e400a031c02500c619ec1ad86730aa240920a3c9f303ca248a08bc02500c60d6c33d90e0822349444f04107886a091a051c0a30996132451e40a3948e133452b406f80de132c26489c0812b083c886406fa43e270a007c00f11f5018e012806300720cd41ad90e10d023da404a806f013715144a989f7140223dc49380938a2a0b6a037c02500c600e41ad90e10d023da404a87a31ed243843408335097e27844f1811713be14542cc9251052900e6012806300de024c0be80391c22279425e91731379024e012806300de024c04a82c11e66026c051802500c601bc049809501360d2c4fe895313ee249c47b91cd0e0a1f7473740a3a2fa276405189e5099235da04dc06f1409024e7b48357140a0cb44148f6906961e0472887dd0f1e27f44a989ef13ee4524493408b89ca16943c3406f80c60094037809b0222024c0a384bf0115024e0128063020e02540494147818e198473d8f091c4a09fa04dc0630222051c03180250136018c012816b012712fc0494111849e018a083c71d004901be01282d100c601bc8c991f5045501be012806300de060425f868b011705f401c808b020e384448e41078b52384408b894911da278c1a9857f022100e68d18039020d060601280630d1205ac0c0809586ae031c38d80950cc106060318025097e1a24049c181022e252448e89e106a6451c2fe89dd1df6024a0c0c15f237905ae25f91a302be3da41ab834b0f02252448e89e113ba411c3ee878f2292277a037c06300de14c2083c5af0c9e08cc1a191a30b1239a4106406f804a1a24037809b86ae031c38d86611ed2025629b820f221a0a32037c689004a0b4425289ff12520d94807917d00de26fc1a5895511f2026c4fc408b8c16041a031c02500c611e41ad87a301163da404a8feb039a39cc0a889d902b327f450089f713ca10d41708158812b276434089fd0f460d6c7b484791402279421a89f70b3205ac2da82391cfe054404a89ca82d714543d1868113ca0b047998159098e0e2c6c58fef1afd056628a892f11fa04243d48e4d241e257a04ac3c9098e02543b484ae8117018c01287a308f2022c7f58e75097e056208dc59d023505664e7868113c20ce44f185f91dfe1f4c3c782ab1385046e28a86f68117) (ReplayFast.packedGroup 6 0x105c426800b026e022c402806d109e3da4400809311d101863f680190202011c026841700ee01840328067001604dc045806d0a7a3da4162810f10462bda087c0770565040603b88268123059c1784077812201dc32887ed003200e2048c7ed009a011c2a186811e1239cc045c35b001501de2c2883280db0d640dd806d05910066244829e802f392403b40038122005c33c8002802f024400b808a8007022c0488f1d018a040432582b10b0e39f433e85b30f5e047c001802b0382043c8d48fb902e2390417d80190515043e91b834905dd0246045909f001d022e0d2810f03c6047c110835d03c6022c48b8e1115e5022e708822308ba078c08f81a50242045c045809103d2226a048c67d1131022e3e987cb1c1a12b44c7897f11c62614048822501162622111c1e3023e0694090822304c207a43e58e0d095a150c4c142618cfa3a2430c89d68447150c4ec41e9812242f20f1c585034b02f40d28e4903c5069633d800e817b16e400780bd0cf639220aec09310d102f62dc800f017a16e4007867b0b72003c33b81210b6619cc32c835b0672045c438888511321f8444a41218242003c33d8278802f3c741e785b30c9620d43398e411c920874197801705b9051e49f833f10f104863408278801f06940f4811f1316003c4fe40d781ae225a007c92313e616944a7834d05960cd400789d50c32122421d8e9123ba04641c28222801f27ec2fc8e1113c2248c4f985a5129e051c1a682cb0c8e10d40ae81210e06143c13b8e4b09763bec389800e83d306948ef81e3822e225a0d2c33504c207a40d28a01113627dc7088305149a477c9088926834b07a413082bb034a27d444c89250c220c1419f8229069a079430c870f02323a420d2c261057607a416581a5124222541a680c2834b17e413082bb0ae207a416581e3217e06941a582f9067e030c9108f5485f314542fc82cb0c8e21c44489211095204820f1c5150b3209840f482bb0ae2191c08b88712422078c70884ab11210aee8ef9193022e46ec21c426192a609840d28289929212fc43c42799c92098608b8878844718440f2871483d307a408f8e11061222120f4c11f131d07160e28e4d0f52031c0f4919f0446473a0f4c4e50b3207143c5879d078639ea0b7c2cb069a08a42cf92110a2a483c0f28151200e1e4c08c869b0512069a08fc35b21c21a0481d85eb0b660d6c8f2811f09ae114c0f48fb1031a105a08fc5b323ca045c15d410f8d024382085c28f1ea5033e160803a818715c42fc833f017310cc329408d878e0232057c7c90215027e7ff8c4e81330b8c13c4087a37a0c32041c0cf04c2043a01dc4db018636242448d8d1b0e00ec670818b1a26129c0418ca902de03cc0c88c5b015e021420285e3016d020e01d905319c100f60129043007100ee26d84d5013e32a404c8d1301ea361c6c684a70106309407382f91b060ee4192811f08ba00ec01e90e88077344c2538c5b015e134401d865d017100f61dc8e2b010e114401e432581ce361c1ff840518b6021c874828f1e56442208fc0f5099e1dd43bb86cf0e7a1aec08f805b00a6313c2158c5b07c643a217cc0f5074a100423384cf0eea1ddc367873d05f2047c62d805321fa43a204fc1290132344c07a816f02161b243b98d871b1a1b34261845d08ce0f946c18fb11af502666c380991af6063462d80af013e0c946548d8d09aa1ac46c184891ead0c9604c8d7b0647114426a409f831a02646bd809f082d0c8623183b104d1027e83b8fb0813336346c380990756063462d80af080a439a04cc3e307ce3f1c6124083813205cc04183e90bbe027a18ecf6902c10c6e3758c4a86331234897430d9d6212ca0bec17d0171035601f80d50a810c2e248800485cb0b9490740fd880a03f214fc0491e4909562b991b483cf168c27283c90c8e15fc1138b1709521aa205ec67b1fd502e61868038814717e430091ec811f063c8d14021804219641a2808f09120092047c58509120aec0108ea90aae3a842c2849709121204722889d0176225c44c8d2d11250086010867b092e023c80c81b4811f023c010867b092e1aac0da408f804219ec2c28497091212040a88891112e226444e888f0176023469683c3078e224c73c888a8043134c2c28489011e0094186909120320d1414f918b05820444010408f89120c34051867b09a61614244802521223dbc1a291170aa2155c2c881e7011e09548c5819b0836114416080210172132405e8aa5001d028e24480a306160a7c1a280248617122418640a38cf6134c2c2849709120c2c051830d8d560092185c4810fd611441fa80bd1436286450f8d2d004a40d450b40a3894619ec2698585091200948488f6f068a445c1ab85510aae066c160841b004202b405180b8860b045c01c42fd860a1614708891d05fa249a182c305124e3bec8a780ec860b384448e82fd897e21c217dd0bf0735085e11a821685f3034c201838c812315fc04842f7906e0e5401641838306261217ac4e50f810bb628a898885cf10ec8ee421f911a223c3e78894814b17bc790821f0149078e27282292061000e00181e282d7000c0b5406b800601aa12cc00304b1005e001801685c3000c31642db80061c220b3c00302cd0b3e00188ae859b000c89042c980063a02158c00322390aae0018470852b000c82042938006)))) (q (q (ReplayFast.packedGroup 6 0x5341578738805300a40c58b1900262e5401a84e909ce03cc0c88ac7007e0214346872b00a100a626b8143005e43ac58c8b3320a62ba40b1812501de00a40098b95009e00cc5cc915507720ffc0418ac7033a031c5c882d905f6053a019c04f09c602ba017c013172a139c27284e308ba11b45cc83a32181004e5d28b9d005e2e841d8801316de013c0198b99076e0d9c021819303222e4456382811f1e1ae43ad848508ba0e6a021c02f09ad00ce5ce802f17420ec402784e720bd00be0198b19005e04aa019cb9d00262dbc27380fb03322a4c0cb8ba51f962e4422e8ac717320a048778ffd09bd00be079802f1666058c0098b6f173a037c82c402f973a004c5b784e909ce13940c5819303222c645c88ba5158e056c140803f010a2e647c78fcb0d6e03bc07b868f00622ba200dc4850eb6415a009c04309ae010c599805d17022e7402784e909ce050c1de8033175208740f78067158e03a401f8aa7005e02040228a93024a414c0778ae90036004a022c4e708ba11b45d28b990a463ff487740338286037402784e909ce082c1d9803316960854023882101d22b1c553803f005e3a4c0408045056a1a32019c20b00660114549905316322ba404f8fc30dc9010e27284e300862e841de806100a608545ae8b4b032606445c88ac705063f52021c0eb027e01745c08b9d009e0ec407e8acf008e2d740fb821d042a010c5d48b4b00b600cc3cb805f01a6035207ec4e7077e0edc5d48b9900b61e5439b83a7174901765ce84e709ca050410d805d09c22a741de8b9903522ccc0c58b1902b603560c88ac680bb2e7402780eb01ca03a45998ac7154e020407e8ba10762048402e8ae902ee035207ec0fd02571144574405d80ba03a455380e5158e02040758b33173a048457480fd81fa2e92090ca9909ce1394829845d05be0aac5cc83911ffa433204fc4e909c6072a02dc4e509c6187c10583b50a49014e1078060808b11b45cc8045009e014c1d490fa80b303745ce405389ce139422e846d17320ea41c8405189ce138c1088b9c809f013c599812b15fe04c457480f702722e8402d84e709ca138c8298fcb08ba11445cc90c11729013e02d805909ce138c027818b15fe04a40968ae917020484377873502c9013e029805b09ce2c640278b81027604cc0968ba115d22bfc8298ba5032211742368ac71732102404f404f963206ac574812915fe03cc0298051009e016427484e709c6064c0c88b91158e021434786930d6e1bb485890cf039609ec5ae8fcf169506ae02d8a9909ce13940d5873903622bfc829845d05be0e441558b98836304bc0d6cba109a62eb20d5c0590dce04820b2c12f06ee2e84093c4511729048627484e305d6072c5a5411b95760b1a083c617087605a2070c1cf112d03363c1877b246217d431140c18182033421b889a819b030444d81271132046c0b28101024e22340d5810708ba39942fc8573019a038409088771312145491e87a90f4a06c48f741218b3a071c19e887f0fca06b2083c11b02ca10f40608101024e06ac08387dd0fb21e6434a826b1bde145430d816905ad041e44681071c1d046e0b2888d0356046c4478e5b0fba1e643df826b0a1e1c4c43e81c72032222208dc11b06720f8c2448e4521c611240908f530aae075412f8260823718042ce85731bde442c3e9878f0f32046c44a416582022272093c101113a08b40d5888d078a03040b28127086d059621d861704ae132c0b288c284af167412b87dd0e8a102c1c2869e84af220c32f422d8182041c44d81ab111a08b42ff83c50b3a3a2c3ee8745081609bc447422d911e12ec24b8e5b20561f743cc826b0a1e18f445e829305be095a093c43d0c2e059c71d410182020c2c1164101911a030444a83e3113622643018127087209bc44786190912040490041278ae61454093874d236905960b38e448183030444683c50356226413c82850cf6059444a8665111d0a1644680c104f20a143ea8890850b131c447867b02c909e644c889d04f2132c2668891111e39940d942799132227470787dd0f321efc449858b1ede06d2117c22f110909be446838b112909b62c48499092a05e42e7401380264282036c0a700d9098611891a684bb124426b42178222033a05cc2cb0171002e005821684a7002c17b424f8016093a123c00b05190916005828483e7002c0f9401d80160072111c00b118107a6005826e83c7002c12241c1801609b20bdc00b02f505e600581788377002c12941a580161cea0b3c00b07b90486005844a823f002c45a410f80160b3a080c00b0971030e00588748127002c439407d8016431203bc00b10d901b6005886080cf002c3de40658016216a030c00b10b10136005882e8093002c401402d801600b2023c00b00f9007e123801e8033192c30c8294800716e433d800f0006477c01287a306de272a001c5b90cf6003c00c835b1ed227144a2867f000500662dc867b001e260448c8945069a19fc4e589c9130224644a282cb0185000e001825d11d1002e03080190cf6002a00cc04700322062023c049008e013420b881280171fb40308047009a105c00c800b068a1962024c83b0202396c3ee8745008e013402484cd06361fb403084170032002c032834518d645342328631101d0196010806180321fb401c80610fda00640808047009a) (q (ReplayFast.packedGroup 6 0x22544478435098e179204ac00f0202222c15e80030b3a15c42fc8095112a05bc43891df111e0e7c263826f1b6d0256007800307920b2c320866906ba064c4388e910452223c21a82f5112901fe007807e81271a0433d800f004621e403fc025091201c608582e6807f19fc33d803f00e2226201fc67f0cf63e044f18a01097e2262011c03f00460b4403f81810f4600fc26b80050d0202b203fc0190135008e33d835b0d0200fc0d081191cfe003c0d18b7d01661e8c1688337000602842ac856100fe07cc7ba847d10e2223c04985ff04de008a01fc35b007e062c11d84d30cf60284054403f86b602548b6803e812b0d6c7b481b90d0219ec0078095031a099a04ac35b1ed21a040d3803f065616d41508095015500fe1ad867f015e00fc4388879112a22647b4815c807f02bc1ad867f0d021e8c7b4803f0ae212fc0888949123a278c17289de815f1a043d180ad8cc6278425f85448007223400189c6815716d438340a99ed23e34039823d048902868298619049d027e24484d681372a4c26b40918c5618cc04840939146030445f408b85a60942044c0c111a5021e0438c2702ea3012043c18901a102160d784768027004c016407781b603645f24013802644f202fc05f10f1019610d881080af020c1a58f691426052c040916d05d2015c0758abb02360c4c03287c280af0d2c040916d068a3da411c8073031a3acc1a58f6900ae02048b68345047201cc888864f142600ec34582e100ee06343838fe90139015e44e826306963da45098239066e4444151814b03721c6c0c682971d66385444b80c111160df402b40078692001a041c22f11390206131889c80fb40547a7407b880a10046304071853a2802033c0c11115017e44e821f10e101767c0889080b715ec1044049857a16547b18049046a002c08a8244809316547b1827104ea076405380a90092047a02cc68120450156298859b12fe48544a1405380421352028c2c101c200ea027c6470485011605689d480870d3c22f4041822e022a01fc67b013500de11881d2806b161c1f9403386fe07a48fd403191aa3702017c1a509a900ae03d848b023d00a624481fe8037132c0c1400d929225142658954800f006c00382b70052006c6d7800719d600341348cb08053006c6d783b11b59006e00d8d430052001c675800d196203c482c801b001a00da00dcdb11b5a001c675800d196200bc35f86cb0f6e119c6d583b9005636c40038ceb001a32c435f86cb0f6e119c6d5822303ee006c68e8087094e224200dc6bf0d6a1b140038ceb001a32c40948031008206340c78c5f1b46034c7c78e970502006c6b9402b800e33ac0068cb1005e1afc36587b708ba061c012818f005500be0038ceb001a040c658402b903e00f2006cdad005636c40198d1d094e001c67580f5005e11446d283ab07ca05f4006402b9b5e0ec40038ceb005600ce6d880f909b6063c0c684d50372317c2288da5075601c4616808922220a1c18e402f86463c62015cd1d00aa36c2003c02f006600ac6a1803520a62a4c65880071a3900d6019802b15260a6a019c02b046d00be26c802b9b6236b401584050322317a015c18b1a3a36b46d8802b08ba064462f80d3189e1af439384ce8057062c0158db10322064c8298d1d196203cc6d78c5f1b5a034c2028c4f0d721b0c7c68025026900ae6d88dad0912062c68e84a7032205f462f808501a6101426880b70cba1adc36a815501e632c444680bb089e3802014c0dd1b59006e1d983b11b6606946d7401380560782000c00115d2004c57f80f100362ccc5ce80dd216500060008ba10052049a00dc1ad0003006c5998b9d00662ba40a283b100262bfc0278035000201141d88029172a004c57f8041009e1d5c3ac875d0e6e3b3c39e802f17320edc01f807d153a2a9c06580eb01c60fa474b8b6f158e10c415380a0807f1d7c376876100262bfc020804f09d2138c0fb805f0396037c5a5821516dd00d65ce83b100262bfc772801300862bfa019cba500260c8457f401b80362e72017c4e709ca11941c8401b81ba0ec40098aff009e2e94231801a80532e7401484e709c60842014c033005e2ccc02c805115d200d439a801315fe0104027805f00522dbc103820117020bac5a5402980262bfc020804f0e6a00d402f81f700522e840288ae902921cb45ce803f158e20841e08ba9151e08145ae8b4b05223f3a01fc029174201445748149005e2ccc39786af0e561cdc01a8053173200fc0748aa7010205fc879405389ce13940334051806a1cd40178b3300522e8439586cb0e6e004c57f8041009e13a427384e501e21a3402d805f00a601445638b6f01022a9c074805d1702024c5ce83b91732019e201838e80bb004c57f820303fa12745a58b5d14962e4202dc02f00b22cca029c01315fe1b24020804f00be01445b780531722066c7f98b1880a703940098aff214a03c408e82ff17022d7414887f11f9e2ea41028b4a80a307ec1008b5d1c322d2a022c4850087118c5d2402f806600ba01fc7350e66004c57f8041009e138c1dc88b903ee017c06f8b6f159e08545ae80ab169500ce1d58b9c805f06b4014cba50e5a1d640098aff009e118c2424013809e139c2718013172a00a457480f720a611740178b991f962e841d6905a805f00a4574905308ba004c5ca84e509c6) (ReplayFast.packedGroup 6 0x1f2067c0cf00f900d601a807c807b00f403e409d8b72027202ec05d00f90086010807c806700cc03e40518b720142086c26d00f902d605a807c82173ef403e4109821a01f2082c23f00f9040e0f8807c8097012c03e410183d201f207ec17b00f903ee0bc807c81eb05c403e40f39e1201f2078c83900f903be087807c81db150c03e40e9a2e601f2072d15f00f9038675a807c80e316e403840df8d1201f206ec5c900f9036e2e3807c81b3171403e40d78b6201f206ac5af00f9034e2d6807c81a3162403e40cd8b0601f2060c5b9058102f62e7807c812b174c03e407590e2407c04a402b80ea00aa056c1bf085901e622080ac806701e40194041808200e205cc0030cd901f605c807d097e225a05cc9e12032006402289e08167064c3d9404d8b1a075c059900b08820132059c58d03ae0454026c04d1cf101b619c8f8c80d7122401c406181ce01aa02cc08f09ad015e0228038809f05a40554049897e21a2017c023000612240604019804a0006000888e800b16547b1806d00590006002889d012622140178891086a006444b920909761f6c44580011bfe224c27185fd009e21e2000c005003200bc448889d112e48243ec86951bf21f742cd8093110a01ec0558869000248cc18f402f803238440078896803302d400281b4801f00bc03340058006003c30a8671110a21e4165834b08ba012444b80050006003c30a911b10e218ec31b83070a1e0c0444a400f8092000c0078093110a008c1a5835d112e226443c88710ae217e400c80b88093000c0078093110a191c024888d10f2222c2be83c51fd621c444a82290b560c5c2728e0a8093000c2d680b500b23a3429d8021006900f63e18635061e127c03085d2803315c401e833900f6051c3038885049a22346ff80191126012428d82a3019a1ea48df403d80ce02f40d94031837200f401891d323a202cc0284031807a015c0e6917d0c9e08cc19b85ed02d602ec0188878807b073401e4057839a00f40e6917d00ae02ec6e040cf80423912065c35b0045022616a82d301860d9c0dd402380063b2c00191e70ce2008c7398089004a225a044c00323ce0014044864b0ce2136401181b7004a223c4428a1d1b8236fc23084631b7233cc7ab82588183065426c40b3841a0b0c0fc402380063a3c06081510112000c01186150f4613e47b48051042e12fc05940c180060772011c0031d1e0d6c00186150c3213e47b480228113000c870402380e2008a00dc43d1c023d8400d88d711561a2404440ad85aa0412047c08f1ed1027605680ce804f125c7a9869f153a009c0d7400d801a027205bc00d026d00e60068038816700340ac4073801a01ca057c00d053102b60068f3280e3003403840ab801a0d22054c00d11ed028600689bc813700344a94095801a249a049c00d11350236006898e810b00344e5407f801a281203ec00d13f901ee006822080b316b402c821d0a9501762e285c70599015600689e4802f123c1c988252195001e0068006801f003400b800e80470b04011400b80163d92029cc6500f6318c2048db4805f128c02e400d801a014a010c4db03ea00bc13f401b808a078c0124015a3260bf2006c687001a00541a2914d1372225c0f184bd13c1005600d800d0d0a000c0f6853121220d14355911705a240d48a6801502a20d2c729802104ca26ec4eb808d03c6278a010c15113a226d404681e313b9006e00683450d56445c8a6801b00423d4c0cc8084803740d4006c685000601f43439119067201fc0cf9091162615d4006801b0fba1e6429881c7012a011404981c905da04244879193036a12f402a40958d0a000c04a40938d0a000c0ef853100fa1a1c88c833900fe067c8488b130aea003400d87dd0f32071c049805505da0952049cf3500f9006e29881c7241641941a5814f0126077c72d801b008a260a049c5310c8607b42db81c51311003634280030d0e01f488c833900fe067c8488b130a6206d4049920b20ca053c01280450392003425e91931285024e49f85310b361f743ec8df9004a01140e48153101612f4125814f12860f248c981de80ff14c44c6895113f6166c90a909111e901f600186850a6201f434389fb0b364244589807f036901f634280030d0e4244049819f00fa00840ef81b50a6200940228f5303920dc426586f280fb000c04986850a62166c0f68b13002a01f404ac025036901f61ff85fb00421a1c342845d1ea60dc413b9195055a1e2403e82a5055204ec18880ed07c6031c0d784168127261c126894a80ff26340b6895080e3000c34540078442001a022c0451c0600a2022ce351c76062c091844302ce11bc26b403f8922466a011c0450075000e33d800300461514340800f003201c444d400380461a04001803f13c2391421e81670cc61864012403f8d02000c01f84bb137100fe3408003007e024c011898b00fe0b2c33d800f138e181c2fc86411f02278404a89eb09c6026c06b865281371f4c3e887b51dae248c21a91df13a9025600186811f02278401f80930046262c165867b001e271c30385f91bfe23cc19e81e713e501fe2be857f0aee26e44798dff13d5000e00c86810cf6003c0118003110a01c603880248033122400240038046190401f85f901261a0433d800f00060b2c03f810111163e044488019012a135a00cca130032))) (q (q (ReplayFast.packedGroup 5 0x240008f690012223c00080cb113a003c028916d05a2474419c91f502a2224425d854711161f2c787804d112500260078009092213640dc80a4801300b40658531005a0074049800f001201448b68339113217e40518eff0fa61f443c7878310f2484c44a402d805e06d2007c003113a003c018807100020b44327802d2316024402c808110e201c4018800105a2193c0e7809c805b01c4018800101260ce41a18869092e224405d84bb005a393c445403180e200c4442889d010621e4089860d05961f743ed878f0e221ecc34f8119070a0c0c18383190a1e1ec444a4031820e01c2016c25b0b36024c02d8892804b0864495401f957613c404a4019808a10f472281670032007c01080df0c35003e708800e8033384400c80cb00ae403c0334019808a0062011c00300fa03b401180410001007e00f80230cd2033a00fc0d30171006e01981ae802300440d081a7005a33bc012861d01c602dc00d87cd006201b42698da11b7600dc171801f066d00de6de812f042632d2012c02d1a3e06840d380e3006e05cc617813d003a009201bc1a1034e038c00087cd23a6007e00f800c805b008c008803900021f3405d40118f66010c01181b5008600dc0d081a7091211dc0db81ff1efa3ab403c80c505d20bac845802d0022021a01bc1a1034e12247db8477036e038c0ff8f191d223ab403c80c7018a10442099077153a00b4038808b03a200cc0558069006e16540d74043a3a6158411e82390342069c07180c9047601e4129403b808a224200ec71d00e203441a1803b1ec603940ec82331c62468c327819902ae057c02c80ef1d4a3ddc2288029003a0104006403b8e3a01c406e80d9021a016200dc0b70001001e003807b015201fc04d921d0119001e00380ab00f6006c44280570611006e00d804311f1006e038861d0076227400d83648077166c90a887900ae0a22004c047010a00241af803b00ea012480c807105a2193c1a5809d05b600e204ec869113a21e416d82250c1a02ec3eb81e51129012601d807105a201d432782a505b60104434403b80ea030401d82a5013a01140249250813b0104028400986ae002404e8041110902761ab800700e202cc12e4085801202141ab808c810b011c04e8071012600e4083835e80130024023807f017a089c2ba8009062a011c1a5859b019a01540808085079201ec2ee4101819a015408080a1097a024a080c31523260d7a066c31500ae011400040bd8152002602380bd0b360d2c004804391ba0c5403d80430092054487188ec817b227402b8364808f032c0018006806700cc0668101008e140410a80bc80fb13e403e406180c2) (ReplayFast.packedGroup 4 0x566cf8da118ba367468b83b1017e0ae2007c0e7057a002c001808f014e03ec04481c122ce07ac012800f06be053c07a8191051e014c0ef40118006008c0354007802e000c0038109001206e42b4855f07a20f5421d80210186134c123811f03a2070c012820f01e1001e871822b00aa12f4050400581e6035400d40038012027c0018011001a134c0a28071001206e430b843b08ea00fc04c804f032215542b3827d004e3ab41394003802a00440068003002e134c0a28071001206e430b843b08ea00fc0b480f70322001c7a980271d5a376c002808900ca2a7200bc09f0011005600680030072122400a818b09ad005600687b300e1004600680710de20022007c35f029e0042006d0770013018c01c40018126005c0008009001a003c06f871d10d1003e00b8001003a21a2006c009016a22642bf82410032005c0008009001a005419c918b01d2005c007865d00bd0056007865d0032005c05d91fd221600542d3888c802f00ec016800f005e132c4468009112a035405a889910f2122426b81b9036e005c019804b1126456c438402f912a003c0168009016a092400e88690afe22642fc83150b423a8c2ea84bb0672222c4f88f3501fe224a016c00f001202d40ed400f8012008c44e400980120004007802d06ae1c74028402d8126)) (q (ReplayFast.packedGroup 3 0x16004800f000e000c002808f031a041403a82d122220bcc70c80ad030a01da002c14b000a001a004c007028a00160c680070316000c00481b900523c6406a8f1b0009003e00180230022001c00b800f031a03e40c58003003200e40b08097021607fa007cf7d0071001e0038f7f0011003600180b480172aec15f4007802e000c01180391c6a001c073800b00c243a40588f190052023c147819301c2053c02980ae8017000c01180391c6a001c00583cf00de3c62005c017001a134c1f181450006008c01c843b016a001c0738035022a00ac15e811f0016003c07490c70052064c8e9807300f600540a780fd0205) (ReplayFast.packedGroup 2 0x8017000e063c00280eb0022002400780070006003400e82d11eee002c179832b01ae063470c82a080230044004800f00060b4400f803d1ef5004600280030022052c06f908a8023000c06d80d9000e003c327805d01ba03ac004800f000e023c0ab818d05a23ddc00582f315760cac15081bd0025))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24633 : (runProg 6 (evenMask 217) (s24633,get4 s24633 0) p24633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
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
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h90 h91 h96 h104 h106 h111 h112 h115
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have good : Claims4 f s24633 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4212,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z982 4),(R (R Z5650 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1982,Z6764,Z1982,Z1982⟩,(R u57 Z3000 57)⟩,⟨⟨(R u1 Z176 1),(R (R Z4810 u78 78) u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1137,Z5836,Z1137,Z1137⟩,⟨Z2242,(R Z7065 u111 111),Z2242,Z2242⟩,(R u112 Z3298 112)⟩,⟨⟨(R u65 Z430 65),Z5168,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1363,Z6194,Z1363,Z1363⟩,⟨(R Z2608 u122 122),(R Z7290 u111 111),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3538⟩,⟨⟨(R u46 Z668 46),(R (R Z5510 u32 32) u96 96),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨(R u106 Z1755 106),Z6493,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2763 53),Z7671,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4449 u32 32) u96 96) u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1018,Z5681,Z1018,Z1018⟩,⟨Z2033,Z6821,Z2033,Z2033⟩,(R Z3073 u64 64)⟩,⟨⟨Z251,(R Z4840 u78 78),Z251,Z251⟩,⟨Z1181,Z5966,Z1181,Z1181⟩,⟨(R u112 Z2287 112),(R Z7106 u64 64),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3352⟩,⟨⟨Z517,(R (R (R Z5242 u32 32) u96 96) u115 115),Z517,Z517⟩,⟨Z1473,Z6266,Z1473,Z1473⟩,⟨Z2683,(R Z7386 u104 104),Z2683,Z2683⟩,Z3595⟩,⟨⟨(R (R u79 Z754 79) u111 111),Z5556,(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1818,Z6549,Z1818,Z1818⟩,⟨(R u53 Z2817 53),(R Z7738 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4496 u115 115),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1076,Z5723,Z1076,Z1076⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6889,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u79 Z316 79),(R Z4880 u78 78),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R Z1230 u96 96),Z6050,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u46 Z2368 46),(R (R Z7162 u64 64) u104 104),(R u46 Z2368 46),(R u46 Z2368 46)⟩,Z3413⟩,⟨⟨(R u68 Z580 68),(R Z5427 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1520,(R Z6338 u111 111),Z1520,Z1520⟩,⟨(R u53 Z2721 53),Z7451,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3677⟩,⟨⟨(R u65 Z854 65),(R (R Z5599 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1864 68),(R Z6618 u111 111),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2881 u64 64),(R (R Z7795 u64 64) u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4708 u115 115),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1116,Z5804,Z1116,Z1116⟩,⟨Z2194,Z7002,Z2194,Z2194⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z361 68),(R Z5101 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u90 Z1319 90),Z6114,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2507,(R Z7237 u64 64),Z2507,Z2507⟩,Z3472⟩,⟨⟨(R Z650 u78 78),(R Z5463 u91 91),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1659,Z6414,Z1659,Z1659⟩,⟨(R u117 Z2745 117),Z7576,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3732⟩,⟨⟨Z913,(R (R Z5628 u32 32) u96 96),Z913,Z913⟩,⟨Z1919,Z6716,Z1919,Z1919⟩,⟨(R u57 Z2927 57),(R (R Z7842 u64 64) u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4380,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),Z5655,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1995,(R Z6778 u64 64),Z1995,Z1995⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z206 65),(R Z4820 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1155,(R Z5856 u115 115),Z1155,Z1155⟩,⟨(R u112 (R u106 Z2269 106) 112),Z7071,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,(R u112 Z3307 112)⟩,⟨⟨(R Z461 u26 26),(R Z5213 u91 91),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1403,Z6214,Z1403,Z1403⟩,⟨Z2634,Z7297,Z2634,Z2634⟩,Z3546⟩,⟨⟨(R u46 Z672 46),(R (R (R Z5516 u32 32) u96 96) u115 115),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1773,Z6506,Z1773,Z1773⟩,⟨(R u117 Z2783 117),(R Z7681 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4457 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),(R Z5693 u115 115),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2046,(R Z6842 u104 104),Z2046,Z2046⟩,Z3083⟩,⟨⟨Z270,(R Z4846 u78 78),Z270,Z270⟩,⟨Z1198,Z5990,Z1198,Z1198⟩,⟨(R u46 Z2302 46),(R Z7117 u64 64),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3359⟩,⟨⟨(R u4 Z548 4),(R (R Z5246 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1479,Z6286,Z1479,Z1479⟩,⟨Z2703,Z7409,Z2703,Z2703⟩,Z3620⟩,⟨⟨Z758,Z5583,Z758,Z758⟩,⟨(R u4 Z1828 4),Z6561,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2821 53),(R Z7751 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4524,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,Z5729,Z1093,Z1093⟩,⟨(R u121 Z2126 121),Z6910,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z330,(R Z4891 u78 78),Z330,Z330⟩,⟨Z1235,Z6062,Z1235,Z1235⟩,⟨Z2413,Z7186,Z2413,Z2413⟩,Z3420⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6358,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u53 Z2729 53),Z7461,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3690⟩,⟨⟨Z887,(R (R Z5605 u32 32) u96 96),Z887,Z887⟩,⟨(R u53 Z1885 53),Z6634,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2903,(R (R Z7805 u104 104) u111 111),Z2903,Z2903⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1120,Z5811,Z1120,Z1120⟩,⟨Z2210,(R (R Z7026 u64 64) u104 104),Z2210,Z2210⟩,Z3244⟩,⟨⟨(R u68 Z372 68),(R (R Z5116 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u90 Z1326 90),Z6129,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7250,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3491⟩,⟨⟨(R u46 Z656 46),(R Z5479 u91 91),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u65 Z1692 65),Z6442,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2751 117),(R Z7612 u104 104),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3738⟩,⟨⟨Z940,(R (R (R Z5638 u32 32) u96 96) u115 115),Z940,Z940⟩,⟨(R u46 Z1939 46),(R Z6725 u104 104),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u121 Z2936 121),(R (R (R Z3997 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4425 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1004 68),Z5660,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2016,(R Z6790 u111 111),Z2016,Z2016⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1161,(R Z5865 u115 115),Z1161,Z1161⟩,⟨(R u112 Z2274 112),Z7080,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3323⟩,⟨⟨(R (R Z466 u26 26) u42 42),Z5224,(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨(R u90 Z1436 90),Z6238,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2667,(R Z7337 u104 104),Z2667,Z2667⟩,Z3575⟩,⟨⟨(R u79 Z736 79),(R (R Z5520 u32 32) u96 96),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1789,Z6533,Z1789,Z1789⟩,⟨(R u117 Z2787 117),(R Z7699 u104 104),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3791⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4463 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1056 117),Z5697,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2056 u48 48),(R Z6860 u111 111),(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z3096⟩,⟨⟨(R Z280 u78 78),(R Z4853 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1209,Z6010,Z1209,Z1209⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7136 u64 64),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3376⟩,⟨⟨(R u4 Z557 4),Z5282,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1495,Z6306,Z1495,Z1495⟩,⟨Z2709,Z7425,Z2709,Z2709⟩,Z3637⟩,⟨⟨(R (R (R Z782 u15 15) u32 32) u48 48),(R (R Z5589 u32 32) u96 96),(R (R (R Z782 u15 15) u32 32) u48 48),(R (R (R Z782 u15 15) u32 32) u48 48)⟩,⟨(R u4 Z1836 4),Z6570,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2836 117),(R (R Z7767 u64 64) u111 111),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4549,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1104,Z5748,Z1104,Z1104⟩,⟨(R u106 Z2177 106),(R Z6940 u104 104),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3158⟩,⟨⟨(R u4 Z340 4),(R Z4898 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z6078 u104 104),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R (R Z2425 u15 15) u48 48),Z7200,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,Z3427⟩,⟨⟨Z599,(R (R (R Z5440 u32 32) u91 91) u96 96),Z599,Z599⟩,⟨Z1568,Z6374,Z1568,Z1568⟩,⟨(R u117 Z2737 117),Z7472,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3719⟩,⟨⟨(R u90 Z892 90),(R (R Z5619 u32 32) u96 96),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u117 Z1903 117),(R Z6654 u104 104),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2909 u104 104),(R Z7821 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1124,(R Z5823 u115 115),Z1124,Z1124⟩,⟨Z2230,Z7038,Z2230,Z2230⟩,(R Z3260 u111 111)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5122 u32 32) u96 96) u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u90 Z1337 90) u122 122),(R Z6146 u104 104),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2560,Z7263,Z2560,Z2560⟩,Z3498⟩,⟨⟨Z660,(R Z5484 u91 91),Z660,Z660⟩,⟨Z1712,Z6454,Z1712,Z1712⟩,⟨(R u53 Z2755 53),Z7641,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3745⟩,⟨⟨(R (R Z967 u91 91) u115 115),(R (R Z5642 u32 32) u96 96),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z1969,Z6736,Z1969,Z1969⟩,(R u121 Z2942 121),(R Z4040 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4436 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1012 68),Z5676,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2026 u104 104),Z6806,(R Z2026 u104 104),(R Z2026 u104 104)⟩,(R u121 Z3037 121)⟩,⟨⟨Z225,(R (R (R Z4835 u32 32) u78 78) u96 96),Z225,Z225⟩,⟨Z1177,Z5914,Z1177,Z1177⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z7089 u104 104),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,Z3337⟩,⟨⟨Z493,(R (R Z5236 u32 32) u96 96),Z493,Z493⟩,⟨Z1469,Z6253,Z1469,Z1469⟩,⟨Z2673,(R Z7356 u104 104),Z2673,Z2673⟩,Z3589⟩,⟨⟨(R u79 Z743 79),Z5534,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1814 u115 115),Z6541,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u53 Z2807 53),(R (R Z7731 u64 64) u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4467 u32 32) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),Z5717,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2102 57),(R Z6872 u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z3100 u122 122)⟩,⟨⟨Z304,(R Z4868 u78 78),Z304,Z304⟩,⟨Z1218,Z6030,Z1218,Z1218⟩,⟨(R Z2347 u111 111),Z7150,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3385⟩,⟨⟨(R u4 Z564 4),(R Z5305 u115 115),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1500,Z6318,Z1500,Z1500⟩,⟨(R Z2715 u115 115),(R Z7433 u64 64),(R Z2715 u115 115),(R Z2715 u115 115)⟩,Z3644⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R Z5594 u32 32) u96 96),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u68 Z1853 68),Z6594,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2859,(R Z7781 u64 64),Z2859,Z2859⟩,Z3840⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4640,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1110,Z5793,Z1110,Z1110⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6980,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R u4 Z347 4),(R (R Z5060 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1280 121),(R Z6098 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),Z7227,(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,Z3446⟩,⟨⟨(R u79 Z638 79),(R Z5446 u91 91),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1594,(R Z6398 u64 64),Z1594,Z1594⟩,⟨(R u117 Z2741 117),(R (R Z7487 u64 64) u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3726⟩,⟨⟨(R u90 Z901 90),(R (R Z5623 u32 32) u96 96),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u117 Z1911 117),(R Z6678 u111 111),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2917 57),(R Z7832 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1128,(R Z5829 u115 115),Z1128,Z1128⟩,⟨(R Z2238 u111 111),(R Z7052 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3292⟩,⟨⟨(R u65 Z418 65),(R (R Z5126 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1346,Z6170,Z1346,Z1346⟩,⟨Z2583,Z7276,Z2583,Z2583⟩,Z3528⟩,⟨⟨Z664,(R Z5505 u91 91),Z664,Z664⟩,⟨(R u106 Z1743 106),(R Z6470 u104 104),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2759 53),(R Z7661 u104 104),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3756⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5646 u32 32) u96 96) u115 115),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6745 u111 111),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u57 Z2947 57),Z4175⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z984 4),(R (R Z5651 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1984,Z6769,Z1984,Z1984⟩,(R u57 Z3001 57)⟩,⟨⟨(R u1 Z180 1),(R (R Z4811 u78 78) u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1146,Z5837,Z1146,Z1146⟩,⟨Z2252,Z7066,Z2252,Z2252⟩,Z3301⟩,⟨⟨(R u65 Z431 65),Z5190,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1364,Z6202,Z1364,Z1364⟩,⟨(R Z2610 u122 122),(R (R Z7291 u64 64) u111 111),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3539⟩,⟨⟨Z669,(R (R Z5512 u32 32) u96 96),Z669,Z669⟩,⟨Z1761,Z6494,Z1761,Z1761⟩,⟨(R u117 Z2780 117),(R Z7672 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4452 u32 32) u96 96) u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z5682 u115 115),Z1023,Z1023⟩,⟨Z2036,(R Z6823 u104 104),Z2036,Z2036⟩,(R Z3074 u64 64)⟩,⟨⟨Z254,(R Z4841 u78 78),Z254,Z254⟩,⟨Z1182,Z5970,Z1182,Z1182⟩,⟨Z2295,Z7107,Z2295,Z2295⟩,Z3353⟩,⟨⟨(R u79 Z532 79),(R (R Z5243 u32 32) u96 96),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1474,(R Z6270 u104 104),Z1474,Z1474⟩,⟨Z2684,(R (R Z7387 u64 64) u104 104),Z2684,Z2684⟩,Z3596⟩,⟨⟨(R (R u79 Z755 79) u111 111),Z5560,(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨(R u4 Z1822 4),Z6550,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2818 53),(R Z7740 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4504,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1077,Z5726,Z1077,Z1077⟩,⟨(R u121 Z2121 121),Z6892,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u79 Z321 79),(R Z4881 u78 78),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R Z1232 u96 96),Z6054,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R u46 (R Z2370 u42 42) 46) u48 48),(R Z7170 u111 111),(R (R u46 (R Z2370 u42 42) 46) u48 48),(R (R u46 (R Z2370 u42 42) 46) u48 48)⟩,Z3415⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u90 Z1531 90),Z6342,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u53 Z2725 53),(R Z7452 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3683⟩,⟨⟨Z859,(R (R Z5600 u32 32) u96 96),Z859,Z859⟩,⟨Z1871,Z6622,Z1871,Z1871⟩,⟨(R Z2883 u64 64),(R Z7796 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4724,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1117,(R Z5807 u115 115),Z1117,Z1117⟩,⟨Z2196,(R Z7003 u104 104),Z2196,Z2196⟩,(R Z3234 u64 64)⟩,⟨⟨(R u68 Z365 68),(R (R Z5102 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u90 Z1320 90),Z6118,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7242 u104 104),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3475⟩,⟨⟨Z653,(R Z5475 u91 91),Z653,Z653⟩,⟨(R u1 Z1663 1),Z6418,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2747 117),(R Z7582 u104 104),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3733⟩,⟨⟨Z917,(R (R Z5629 u32 32) u96 96),Z917,Z917⟩,⟨Z1924,Z6718,Z1924,Z1924⟩,⟨(R u57 Z2928 57),(R (R Z7852 u64 64) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R Z3989 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4421 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z990 4),Z5657,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1998,Z6781,Z1998,Z1998⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1157,Z5859,Z1157,Z1157⟩,⟨(R u106 Z2270 106),Z7072,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R Z3312 u96 96)⟩,⟨⟨(R Z462 u42 42),(R Z5214 u91 91),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1404,(R Z6222 u111 111),Z1404,Z1404⟩,⟨Z2635,(R Z7301 u104 104),Z2635,Z2635⟩,Z3547⟩,⟨⟨(R u79 Z732 79),(R (R Z5517 u32 32) u96 96),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1782,(R Z6510 u104 104),Z1782,Z1782⟩,⟨(R u117 Z2784 117),(R Z7685 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4460 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1041 53),Z5694,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2052 u48 48),Z6846,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3084⟩,⟨⟨(R Z275 u78 78),(R Z4848 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1203 u32 32),Z5998,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u46 Z2304 46),Z7126,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3372⟩,⟨⟨(R u4 Z551 4),Z5260,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1481,Z6294,Z1481,Z1481⟩,⟨Z2704,Z7411,Z2704,Z2704⟩,Z3632⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z5584,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u4 Z1831 4),Z6562,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2822 53),(R Z7753 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4532,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1100,Z5730,Z1100,Z1100⟩,⟨(R u121 Z2128 121),(R Z6914 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z334,(R (R Z4894 u78 78) u115 115),Z334,Z334⟩,⟨(R u57 Z1248 57),Z6066,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2415,Z7190,Z2415,Z2415⟩,Z3422⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1553,Z6361,Z1553,Z1553⟩,⟨(R u53 Z2732 53),(R Z7462 u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3691⟩,⟨⟨(R Z888 u26 26),(R (R Z5606 u32 32) u96 96),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u53 Z1888 53),(R Z6642 u111 111),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2906 u104 104),(R Z7806 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4763 u78 78) u115 115),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1121,Z5812,Z1121,Z1121⟩,⟨Z2215,(R Z7028 u111 111),Z2215,Z2215⟩,Z3246⟩,⟨⟨(R u68 Z377 68),(R (R Z5118 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u90 Z1328 90),Z6130,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7256 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3493⟩,⟨⟨Z657,(R Z5480 u91 91),Z657,Z657⟩,⟨(R u65 Z1698 65),(R Z6446 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2752 117),(R (R Z7622 u64 64) u104 104),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3739⟩,⟨⟨Z944,(R (R Z5639 u32 32) u96 96),Z944,Z944⟩,⟨(R u46 Z1942 46),Z6732,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u121 Z2937 121),(R (R (R Z3998 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4428 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),Z5661,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2022,Z6791,Z2022,Z2022⟩,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1163,(R Z5866 u115 115),Z1163,Z1163⟩,⟨Z2278,(R Z7081 u64 64),Z2278,Z2278⟩,Z3325⟩,⟨⟨(R u90 Z469 90),Z5231,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R (R Z1445 u91 91) u96 96),Z6242,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2668,(R Z7342 u64 64),Z2668,Z2668⟩,Z3577⟩,⟨⟨(R u79 Z737 79),Z5524,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1796,Z6534,Z1796,Z1796⟩,⟨(R u117 Z2788 117),Z7716,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3792⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4464 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5698 u115 115),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2083,Z6861,Z2083,Z2083⟩,Z3097⟩,⟨⟨Z281,(R (R Z4854 u78 78) u115 115),Z281,Z281⟩,⟨Z1211,(R Z6018 u111 111),Z1211,Z1211⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7139 u104 104),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3380⟩,⟨⟨(R u4 Z560 4),Z5283,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1496,Z6309,Z1496,Z1496⟩,⟨Z2710,Z7426,Z2710,Z2710⟩,Z3639⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R (R Z5590 u32 32) u96 96),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u4 Z1837 4),(R Z6578 u104 104),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2846 117),(R Z7768 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4551,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1105,Z5750,Z1105,Z1105⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6944,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z341 4),(R Z4900 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6082,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u112 Z2499 112),Z7219,(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3441⟩,⟨⟨Z609,(R (R (R Z5441 u32 32) u91 91) u96 96),Z609,Z609⟩,⟨Z1571,(R Z6378 u104 104),Z1571,Z1571⟩,⟨(R u117 Z2738 117),(R (R Z7476 u104 104) u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3721⟩,⟨⟨(R u90 Z895 90),(R (R (R Z5620 u32 32) u96 96) u115 115),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u117 Z1905 117),(R (R Z6662 u104 104) u111 111),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2910 u104 104),(R (R Z7822 u64 64) u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4773 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1125,Z5824,Z1125,Z1125⟩,⟨Z2235,Z7042,Z2235,Z2235⟩,(R Z3261 u111 111)⟩,⟨⟨(R u1 Z392 1),(R (R Z5123 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z6158 u111 111),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2576,(R Z7264 u64 64),Z2576,Z2576⟩,Z3500⟩,⟨⟨(R u46 Z661 46),(R Z5486 u91 91),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R Z1734 u42 42),Z6458,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2756 53),(R Z7651 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3749⟩,⟨⟨(R (R Z968 u91 91) u115 115),(R (R (R Z5643 u32 32) u96 96) u115 115),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6738,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u121 Z2943 121),(R Z4045 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4437 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),Z5677,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z2027 u104 104) u111 111),Z6809,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R (R Z3050 u91 91) u115 115)⟩,⟨⟨Z248,(R (R (R Z4836 u32 32) u78 78) u96 96),Z248,Z248⟩,⟨Z1178,Z5954,Z1178,Z1178⟩,⟨(R u106 Z2282 106),Z7093,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3339⟩,⟨⟨Z503,(R (R Z5238 u32 32) u96 96),Z503,Z503⟩,⟨Z1470,Z6254,Z1470,Z1470⟩,⟨Z2677,(R Z7359 u111 111),Z2677,Z2677⟩,Z3591⟩,⟨⟨(R u79 Z745 79),Z5538,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1815 u115 115),Z6542,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u53 Z2808 53),(R Z7732 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4468 u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),Z5719,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6873 u64 64) u104 104),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R Z3101 u122 122)⟩,⟨⟨(R Z306 u15 15),(R Z4873 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1221,Z6034,Z1221,Z1221⟩,⟨(R u46 Z2356 46),Z7156,(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3386⟩,⟨⟨(R u4 Z566 4),Z5308,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1508,Z6322,Z1508,Z1508⟩,⟨(R Z2716 u115 115),(R Z7438 u104 104),(R Z2716 u115 115),(R Z2716 u115 115)⟩,Z3645⟩,⟨⟨(R u1 Z814 1),(R (R Z5595 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1854 68),Z6602,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2871,(R (R Z7784 u104 104) u111 111),Z2871,Z2871⟩,Z3854⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4679,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1113,Z5794,Z1113,Z1113⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6981 u64 64),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u4 Z351 4),Z5069,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u90 Z1315 90),Z6102,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),Z7229,(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112)⟩,Z3469⟩,⟨⟨(R u79 Z639 79),(R Z5453 u91 91),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u79 Z1595 79),Z6402,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u117 Z2742 117),(R Z7511 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3727⟩,⟨⟨Z903,(R (R Z5624 u32 32) u96 96),Z903,Z903⟩,⟨(R u117 Z1913 117),Z6682,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2918 57),(R (R Z7834 u104 104) u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4804 u78 78) u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1129,(R Z5831 u115 115),Z1129,Z1129⟩,⟨Z2239,Z7053,Z2239,Z2239⟩,(R u112 Z3293 112)⟩,⟨⟨(R u65 Z424 65),Z5134,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1347,Z6174,Z1347,Z1347⟩,⟨Z2602,(R (R Z7280 u104 104) u111 111),Z2602,Z2602⟩,Z3531⟩,⟨⟨(R u46 Z665 46),(R Z5506 u91 91),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u106 Z1746 106),(R Z6482 u111 111),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2760 53),(R Z7666 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3757⟩,⟨⟨(R u4 Z976 4),(R (R Z5647 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1975 u110 110),Z6746,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z2948 57),(R (R Z4201 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4328 u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z986 4),(R (R Z5652 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1986,Z6770,Z1986,Z1986⟩,(R u57 Z3002 57)⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1151,(R Z5854 u115 115),Z1151,Z1151⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z7067 u64 64),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,(R u112 Z3302 112)⟩,⟨⟨Z436,Z5191,Z436,Z436⟩,⟨Z1367,Z6206,Z1367,Z1367⟩,⟨(R Z2611 u122 122),(R Z7292 u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3540⟩,⟨⟨(R u46 Z670 46),(R (R Z5513 u32 32) u96 96),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1765,Z6498,Z1765,Z1765⟩,⟨(R u117 Z2781 117),(R (R Z7675 u104 104) u111 111),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4453 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),Z5683,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2040,(R Z6828 u64 64),Z2040,Z2040⟩,(R Z3077 u64 64)⟩,⟨⟨Z258,(R Z4843 u78 78),Z258,Z258⟩,⟨Z1186,Z5986,Z1186,Z1186⟩,⟨(R u46 Z2296 46),Z7109,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3355⟩,⟨⟨(R Z543 u91 91),(R (R Z5244 u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1475,Z6274,Z1475,Z1475⟩,⟨Z2690,(R Z7397 u64 64),Z2690,Z2690⟩,Z3606⟩,⟨⟨(R (R u79 Z756 79) u111 111),Z5562,(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R u4 Z1825 4),(R Z6557 u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2819 53),(R Z7747 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4512,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,(R Z5727 u115 115),Z1088,Z1088⟩,⟨(R u121 Z2123 121),Z6899,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u79 Z322 79),(R (R Z4889 u78 78) u115 115),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R Z1233 u96 96),Z6058,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R u46 (R Z2374 u42 42) 46) u48 48),(R (R Z7171 u64 64) u111 111),(R (R u46 (R Z2374 u42 42) 46) u48 48),(R (R u46 (R Z2374 u42 42) 46) u48 48)⟩,Z3417⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u90 Z1533 90),(R Z6346 u64 64),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u53 Z2726 53),(R Z7455 u104 104),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3684⟩,⟨⟨Z864,(R (R (R Z5603 u32 32) u96 96) u115 115),Z864,Z864⟩,⟨(R u53 Z1874 53),(R Z6626 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2894,(R Z7797 u104 104),Z2894,Z2894⟩,Z3862⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4753 u78 78) u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1118,(R Z5808 u115 115),Z1118,Z1118⟩,⟨Z2198,(R Z7006 u111 111),Z2198,Z2198⟩,Z3237⟩,⟨⟨(R u68 Z366 68),Z5114,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u90 Z1322 90),Z6122,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7246,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3488⟩,⟨⟨Z654,(R (R Z5476 u91 91) u115 115),Z654,Z654⟩,⟨(R u1 Z1668 1),Z6422,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u117 Z2748 117),Z7586,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3735⟩,⟨⟨Z935,(R (R Z5630 u32 32) u96 96),Z935,Z935⟩,⟨(R u46 Z1935 46),Z6719,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u57 Z2929 57),(R (R Z3991 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4422 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),(R Z5658 u115 115),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2002,Z6783,Z2002,Z2002⟩,(R u57 Z3012 57)⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1158,Z5860,Z1158,Z1158⟩,⟨(R u106 Z2271 106),(R Z7076 u104 104),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3317⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z5220 u91 91),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R (R Z1415 u26 26) u32 32),Z6226,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2639,(R Z7304 u111 111),Z2639,Z2639⟩,Z3550⟩,⟨⟨(R u79 Z733 79),(R (R Z5518 u32 32) u96 96),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1787,(R Z6522 u111 111),Z1787,Z1787⟩,⟨(R u117 Z2785 117),(R (R Z7686 u64 64) u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4461 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1043 53),Z5695,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2053,(R Z6847 u64 64),Z2053,Z2053⟩,Z3085⟩,⟨⟨(R Z276 u78 78),(R Z4850 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1205,Z6002,Z1205,Z1205⟩,⟨Z2313,(R Z7127 u64 64),Z2313,Z2313⟩,Z3373⟩,⟨⟨(R u4 Z554 4),(R Z5263 u115 115),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1484,Z6298,Z1484,Z1484⟩,⟨Z2705,Z7421,Z2705,Z2705⟩,Z3633⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z5586,(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R u4 Z1833 4),(R Z6565 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2834 117),(R (R Z7758 u64 64) u104 104),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4536 u115 115),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1101,(R Z5745 u115 115),Z1101,Z1101⟩,⟨(R u106 Z2164 106),Z6922,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z335 4),(R (R Z4895 u78 78) u115 115),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1253 57),Z6070,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2418,Z7191,Z2418,Z2418⟩,Z3424⟩,⟨⟨(R u68 Z590 68),(R (R (R (R Z5438 u32 32) u91 91) u96 96) u115 115),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1564,Z6362,Z1564,Z1564⟩,⟨(R u53 Z2735 53),Z7466,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3692⟩,⟨⟨(R Z890 u26 26),(R (R Z5607 u32 32) u96 96),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u53 Z1891 53),Z6646,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2907,(R (R Z7807 u64 64) u104 104),Z2907,Z2907⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4764 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1122,Z5814,Z1122,Z1122⟩,⟨Z2224,(R (R Z7035 u64 64) u111 111),Z2224,Z2224⟩,(R Z3258 u111 111)⟩,⟨⟨(R Z384 u104 104),(R (R Z5119 u32 32) u96 96),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R u90 Z1331 90),Z6138,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7259 u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3495⟩,⟨⟨Z658,(R Z5482 u91 91),Z658,Z658⟩,⟨(R u65 Z1700 65),Z6450,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2753,(R (R Z7631 u64 64) u111 111),Z2753,Z2753⟩,Z3741⟩,⟨⟨(R Z964 u91 91),(R (R Z5640 u32 32) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1947,Z6733,Z1947,Z1947⟩,(R u121 Z2938 121),(R (R (R Z4000 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4433 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),Z5672,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6792 u64 64),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u65 Z218 65),(R (R (R (R Z4833 u32 32) u78 78) u96 96) u115 115),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1172,(R Z5867 u115 115),Z1172,Z1172⟩,⟨(R u112 (R u106 Z2279 106) 112),Z7084,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,Z3331⟩,⟨⟨(R u106 (R u90 Z476 90) 106),Z5234,(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨Z1447,Z6246,Z1447,Z1447⟩,⟨Z2671,Z7351,Z2671,Z2671⟩,Z3579⟩,⟨⟨(R u79 Z739 79),Z5528,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1802,Z6537,Z1802,Z1802⟩,⟨(R u117 Z2789 117),(R (R Z7722 u64 64) u104 104),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3793⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4465 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5699 u115 115),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u57 Z2095 57),(R Z6862 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3098⟩,⟨⟨(R Z302 u15 15),(R Z4855 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1212,Z6022,Z1212,Z1212⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7142 u111 111),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3382⟩,⟨⟨(R u4 Z561 4),Z5291,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1498,Z6310,Z1498,Z1498⟩,⟨(R Z2713 u115 115),(R Z7428 u104 104),(R Z2713 u115 115),(R Z2713 u115 115)⟩,Z3641⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R Z5592 u32 32) u96 96),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u4 Z1838 4),(R Z6589 u111 111),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2847 117),(R Z7776 u104 104),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4552,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1107,Z5751,Z1107,Z1107⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6964,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R u4 Z345 4),(R Z4901 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z6090 u111 111),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),Z7220,(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112)⟩,Z3443⟩,⟨⟨(R Z621 u15 15),(R (R (R Z5442 u32 32) u91 91) u96 96),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R Z1576 u15 15) u32 32),(R Z6390 u111 111),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R u117 Z2739 117),(R Z7477 u104 104),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3722⟩,⟨⟨Z897,(R (R Z5621 u32 32) u96 96),Z897,Z897⟩,⟨(R u117 Z1907 117),(R Z6666 u104 104),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2911 u104 104),(R Z7824 u111 111),(R Z2911 u104 104),(R Z2911 u104 104)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4780 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1126,Z5825,Z1126,Z1126⟩,⟨(R Z2236 u111 111),(R Z7047 u104 104),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u1 Z398 1),(R (R Z5124 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u90 Z1339 90) u122 122),Z6162,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2581,(R Z7272 u104 104),Z2581,Z2581⟩,Z3501⟩,⟨⟨(R u46 Z662 46),(R Z5487 u91 91),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1735,Z6462,Z1735,Z1735⟩,⟨(R u53 Z2757 53),(R Z7654 u104 104),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3753⟩,⟨⟨(R (R Z969 u91 91) u115 115),(R (R (R Z5644 u32 32) u96 96) u115 115),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6740,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u121 Z2944 121),(R (R Z4137 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4440 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),Z5678,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6819,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,Z3052⟩,⟨⟨Z249,(R (R (R Z4837 u32 32) u78 78) u96 96),Z249,Z249⟩,⟨Z1179,Z5958,Z1179,Z1179⟩,⟨(R u106 Z2284 106),Z7095,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3341⟩,⟨⟨(R Z514 u15 15),(R (R Z5239 u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1471,Z6258,Z1471,Z1471⟩,⟨Z2678,(R Z7361 u64 64),Z2678,Z2678⟩,Z3593⟩,⟨⟨(R u79 Z748 79),Z5540,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1816 u115 115),(R Z6545 u104 104),(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R u53 Z2809 53),(R Z7735 u104 104),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4472,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),Z5721,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6883 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R Z3102 u122 122)⟩,⟨⟨(R u79 Z309 79),(R (R Z4878 u78 78) u115 115),(R u79 Z309 79),(R u79 Z309 79)⟩,⟨Z1224,Z6038,Z1224,Z1224⟩,⟨(R u46 Z2357 46),(R Z7157 u64 64),(R u46 Z2357 46),(R u46 Z2357 46)⟩,Z3390⟩,⟨⟨(R u68 Z574 68),Z5310,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1509,(R Z6326 u104 104),Z1509,Z1509⟩,⟨(R Z2717 u115 115),(R Z7447 u104 104),(R Z2717 u115 115),(R Z2717 u115 115)⟩,Z3647⟩,⟨⟨(R u65 Z840 65),(R (R Z5596 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1859 68),(R Z6606 u104 104),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2878,(R Z7788 u111 111),Z2878,Z2878⟩,Z3858⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4688,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1114,(R Z5802 u115 115),Z1114,Z1114⟩,⟨Z2189,Z6992,Z2189,Z2189⟩,Z3211⟩,⟨⟨(R u4 Z352 4),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u90 Z1316 90),Z6106,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z7232 u104 104),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,Z3470⟩,⟨⟨(R u79 Z640 79),(R Z5460 u91 91),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u79 Z1599 79),Z6409,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u117 Z2743 117),(R Z7546 u104 104),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3729⟩,⟨⟨(R u90 Z905 90),(R (R Z5626 u32 32) u96 96),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u117 Z1914 117),(R Z6702 u111 111),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2920 57),(R (R Z7840 u104 104) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4807 u78 78) u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1134,Z5833,Z1134,Z1134⟩,⟨(R Z2240 u111 111),Z7056,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3295⟩,⟨⟨(R u65 Z427 65),Z5146,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1349,Z6190,Z1349,Z1349⟩,⟨Z2605,(R Z7281 u104 104),Z2605,Z2605⟩,Z3534⟩,⟨⟨Z666,(R Z5508 u91 91),Z666,Z666⟩,⟨(R u106 Z1749 106),Z6486,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2761 53),(R Z7667 u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3763⟩,⟨⟨(R u4 Z978 4),(R (R Z5648 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6751,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R u57 Z2951 57),(R (R Z4203 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4372 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z987 4),Z5654,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1990,(R Z6776 u111 111),Z1990,Z1990⟩,(R u57 Z3003 57)⟩,⟨⟨(R u65 Z202 65),(R Z4817 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1153,(R Z5855 u115 115),Z1153,Z1153⟩,⟨(R (R Z2268 u42 42) u48 48),Z7070,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,(R u112 Z3304 112)⟩,⟨⟨Z440,(R (R (R Z5209 u32 32) u91 91) u96 96),Z440,Z440⟩,⟨Z1394,(R Z6210 u104 104),Z1394,Z1394⟩,⟨Z2623,Z7295,Z2623,Z2623⟩,Z3543⟩,⟨⟨(R u46 Z671 46),(R (R Z5515 u32 32) u96 96),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1771,Z6502,Z1771,Z1771⟩,⟨(R u117 Z2782 117),(R (R Z7677 u64 64) u104 104),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4456 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),Z5684,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2042,Z6839,Z2042,Z2042⟩,(R Z3078 u64 64)⟩,⟨⟨Z264,(R (R Z4844 u78 78) u115 115),Z264,Z264⟩,⟨Z1195,Z5989,Z1195,Z1195⟩,⟨(R u46 Z2299 46),Z7116,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3357⟩,⟨⟨Z546,(R (R Z5245 u32 32) u96 96),Z546,Z546⟩,⟨Z1476,(R Z6282 u111 111),Z1476,Z1476⟩,⟨Z2691,Z7398,Z2691,Z2691⟩,Z3613⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5565,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u4 Z1827 4),(R Z6558 u111 111),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2820 53),Z7749,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4520,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1090,Z5728,Z1090,Z1090⟩,⟨(R u121 Z2125 121),(R Z6900 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u79 Z327 79),(R Z4890 u78 78),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R Z1234 u96 96),Z6061,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2412,(R Z7172 u64 64),Z2412,Z2412⟩,Z3418⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u90 Z1544 90),Z6350,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u53 Z2728 53),Z7459,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3689⟩,⟨⟨(R Z885 u26 26),(R (R Z5604 u32 32) u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u53 Z1879 53),(R Z6630 u104 104),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2900,Z7801,Z2900,Z2900⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4754 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1119,(R Z5809 u115 115),Z1119,Z1119⟩,⟨Z2207,(R Z7021 u64 64),Z2207,Z2207⟩,Z3242⟩,⟨⟨(R u68 Z371 68),(R (R Z5115 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u90 Z1325 90),Z6126,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7247 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3489⟩,⟨⟨Z655,(R Z5478 u91 91),Z655,Z655⟩,⟨(R u65 Z1689 65),(R Z6426 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2749 117),(R Z7599 u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3737⟩,⟨⟨Z938,(R (R Z5631 u32 32) u96 96),Z938,Z938⟩,⟨Z1937,Z6722,Z1937,Z1937⟩,(R u121 Z2935 121),(R Z3993 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4424 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),Z5659,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2003,(R Z6787 u104 104),Z2003,Z2003⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1160,Z5861,Z1160,Z1160⟩,⟨(R u112 Z2273 112),(R Z7079 u111 111),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3319⟩,⟨⟨(R (R Z465 u26 26) u42 42),(R (R Z5222 u32 32) u96 96),(R (R Z465 u26 26) u42 42),(R (R Z465 u26 26) u42 42)⟩,⟨(R u90 Z1435 90),Z6234,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2666,Z7305,Z2666,Z2666⟩,Z3574⟩,⟨⟨(R u79 Z734 79),(R (R Z5519 u32 32) u96 96),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1788,Z6526,Z1788,Z1788⟩,⟨(R u117 Z2786 117),(R Z7687 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4462 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1053 117),Z5696,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2055 u48 48),(R Z6853 u111 111),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3095⟩,⟨⟨(R Z279 u78 78),(R Z4851 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1207 u32 32),(R Z6006 u104 104),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2321,Z7135,Z2321,Z2321⟩,Z3375⟩,⟨⟨(R u4 Z555 4),Z5266,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1487,Z6302,Z1487,Z1487⟩,⟨Z2707,Z7424,Z2707,Z2707⟩,Z3635⟩,⟨⟨(R (R (R Z781 u15 15) u32 32) u48 48),(R (R Z5587 u32 32) u96 96),(R (R (R Z781 u15 15) u32 32) u48 48),(R (R (R Z781 u15 15) u32 32) u48 48)⟩,⟨(R u4 Z1834 4),(R Z6566 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2835 117),(R Z7762 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3832⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4544,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1103,(R Z5746 u115 115),Z1103,Z1103⟩,⟨(R u106 Z2166 106),Z6934,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z339 4),(R (R Z4896 u78 78) u115 115),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1254 57),Z6074,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z7196 u104 104),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3425⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5439 u32 32) u91 91) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1566,Z6370,Z1566,Z1566⟩,⟨(R u53 Z2736 53),(R Z7468 u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3696⟩,⟨⟨Z891,(R (R Z5617 u32 32) u96 96),Z891,Z891⟩,⟨(R u117 Z1900 117),(R Z6650 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2908 u104 104),(R Z7817 u64 64),(R Z2908 u104 104),(R Z2908 u104 104)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4765 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1123,Z5815,Z1123,Z1123⟩,⟨Z2225,(R Z7036 u64 64),Z2225,Z2225⟩,Z3259⟩,⟨⟨Z387,(R (R Z5121 u32 32) u96 96),Z387,Z387⟩,⟨(R (R u90 Z1336 90) u122 122),Z6142,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7262 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3496⟩,⟨⟨(R u46 Z659 46),(R (R Z5483 u91 91) u115 115),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1706,Z6453,Z1706,Z1706⟩,⟨(R u53 Z2754 53),(R Z7632 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3742⟩,⟨⟨(R Z966 u115 115),(R (R Z5641 u32 32) u96 96),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1957,Z6734,Z1957,Z1957⟩,(R u121 Z2939 121),(R Z4008 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4435 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),Z5674,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z2025 u104 104) u111 111),Z6798,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1176,Z5872,Z1176,Z1176⟩,⟨(R u112 (R u106 Z2280 106) 112),Z7087,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,Z3335⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R (R Z5235 u32 32) u96 96),(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨Z1450,Z6250,Z1450,Z1450⟩,⟨Z2672,Z7353,Z2672,Z2672⟩,Z3586⟩,⟨⟨(R u79 Z742 79),Z5529,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1813,Z6538,Z1813,Z1813⟩,⟨Z2805,(R Z7730 u111 111),Z2805,Z2805⟩,Z3799⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4466 u32 32) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),Z5705,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2100 57),(R (R Z6871 u104 104) u111 111),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R Z3099 u122 122)⟩,⟨⟨(R Z303 u15 15),(R Z4856 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1215,(R Z6026 u64 64),Z1215,Z1215⟩,⟨(R Z2346 u110 110),Z7143,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3384⟩,⟨⟨(R u4 Z563 4),(R Z5303 u115 115),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1499,Z6314,Z1499,Z1499⟩,⟨(R Z2714 u115 115),Z7432,(R Z2714 u115 115),(R Z2714 u115 115)⟩,Z3642⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R (R (R Z5593 u32 32) u96 96) u115 115),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R u68 Z1848 68),(R Z6590 u111 111),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2848 117),(R Z7779 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4620,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1108,Z5792,Z1108,Z1108⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6976 u104 104),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,(R Z3206 u122 122)⟩,⟨⟨(R u4 Z346 4),(R Z4902 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),Z6094,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R Z7221 u104 104),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112)⟩,Z3445⟩,⟨⟨(R u79 Z637 79),(R Z5443 u91 91),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u79 Z1593 79),Z6394,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u117 Z2740 117),(R Z7486 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3725⟩,⟨⟨(R u90 Z899 90),(R (R Z5622 u32 32) u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u117 Z1909 117),(R (R Z6670 u64 64) u104 104),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2914 57),(R (R Z7831 u64 64) u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4799 u78 78) u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1127,(R Z5828 u115 115),Z1127,Z1127⟩,⟨(R Z2237 u111 111),Z7051,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3291⟩,⟨⟨(R u65 Z415 65),(R (R Z5125 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u90 Z1340 90) u122 122),(R Z6166 u64 64),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z2582,(R Z7275 u111 111),Z2582,Z2582⟩,Z3503⟩,⟨⟨Z663,(R Z5504 u91 91),Z663,Z663⟩,⟨(R Z1736 u42 42),Z6466,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2758 53),(R Z7657 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3754⟩,⟨⟨Z970,(R (R (R Z5645 u32 32) u96 96) u115 115),Z970,Z970⟩,⟨(R Z1973 u104 104),(R Z6742 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R u121 Z2945 121) u122 122),(R (R Z4140 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4445 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1016 68),Z5679,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2029 u111 111),Z6820,(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3072⟩,⟨⟨Z250,(R Z4838 u78 78),Z250,Z250⟩,⟨Z1180,Z5962,Z1180,Z1180⟩,⟨(R u112 Z2285 112),Z7098,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3351⟩,⟨⟨(R Z515 u15 15),(R (R Z5241 u32 32) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1472,Z6262,Z1472,Z1472⟩,⟨Z2679,(R Z7367 u111 111),Z2679,Z2679⟩,Z3594⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z5555,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R Z1817 u115 115),(R Z6546 u104 104),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u53 Z2810 53),Z7736,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3805⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4492,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1070,Z5722,Z1070,Z1070⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6888,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R Z3104 u122 122)⟩,⟨⟨(R u79 Z315 79),(R Z4879 u78 78),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R Z1229 u96 96),Z6042,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u46 Z2358 46),(R Z7161 u104 104),(R u46 Z2358 46),(R u46 Z2358 46)⟩,Z3412⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1510,Z6330,Z1510,Z1510⟩,⟨Z2718,(R Z7450 u111 111),Z2718,Z2718⟩,Z3651⟩,⟨⟨(R u65 Z843 65),(R (R Z5597 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1860 68),Z6610,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2880 u64 64),(R Z7790 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4695 u115 115),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1115,Z5803,Z1115,Z1115⟩,⟨Z2191,(R Z7000 u64 64),Z2191,Z2191⟩,(R Z3232 u64 64)⟩,⟨⟨(R u4 Z353 4),(R Z5100 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u90 Z1317 90),Z6110,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u112 (R (R Z2506 u104 104) u110 110) 112),Z7236,(R u112 (R (R Z2506 u104 104) u110 110) 112),(R u112 (R (R Z2506 u104 104) u110 110) 112)⟩,Z3471⟩,⟨⟨(R u79 Z641 79),(R Z5462 u91 91),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6410,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u117 Z2744 117),Z7567,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3730⟩,⟨⟨(R u90 Z908 90),(R (R (R Z5627 u32 32) u96 96) u115 115),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u117 Z1917 117),(R Z6710 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2922 57),(R (R (R Z7841 u64 64) u104 104) u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3885⟩⟩,⟨⟨⟨Z175,(R (R (R Z4808 u78 78) u91 91) u115 115),Z175,Z175⟩,⟨Z1135,Z5835,Z1135,Z1135⟩,⟨(R Z2241 u111 111),Z7058,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u112 Z3296 112)⟩,⟨⟨(R u65 Z428 65),(R Z5167 u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,Z6193,Z1358,Z1358⟩,⟨(R Z2607 u122 122),(R (R Z7282 u64 64) u104 104),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3536⟩,⟨⟨(R u46 Z667 46),(R (R Z5509 u32 32) u96 96),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u106 Z1752 106),(R Z6490 u64 64),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2762 53),(R Z7670 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3775⟩,⟨⟨(R u4 Z980 4),(R (R Z5649 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1977,Z6762,Z1977,Z1977⟩,Z2999,(R (R Z4204 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24633 ok24633)
