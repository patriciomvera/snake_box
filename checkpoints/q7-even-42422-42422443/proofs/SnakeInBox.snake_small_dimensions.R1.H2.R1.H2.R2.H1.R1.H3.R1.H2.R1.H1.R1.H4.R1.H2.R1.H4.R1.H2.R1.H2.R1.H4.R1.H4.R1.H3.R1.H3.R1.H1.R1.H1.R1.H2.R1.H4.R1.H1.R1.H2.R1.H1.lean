import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s29771 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244369) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 15435874332) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638143177) (lf 1022399588314824718) (lf 15638143177) (lf 15638143177)) (node (lf 1941675) (lf 936852081955274772) (lf 1941675) (lf 1941675))) (node (node (lf 1384593) (lf 3408255) (lf 1384593) (lf 1384593)) (node (lf 130304812884133) (lf 11677679662) (lf 130304812884133) (lf 130304812884133)) (node (lf 62127843418185) (lf 1044959918857977888) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023635) (lf 6789194540624220913696) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 117656670355510) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025198314593337364) (lf 1035953265466703926) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711885015) (lf 1022435876628267088) (lf 16711885015) (lf 16711885015)) (node (lf 14020088513050675347516) (lf 7010609521500759752752) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805797007) (lf 1135024762768031830) (lf 10805797007) (lf 10805797007)) (node (lf 69823216672815) (lf 138553901154406) (lf 69823216672815) (lf 69823216672815)) (node (lf 130307766132901) (lf 6493974567954688507918) (lf 130307766132901) (lf 130307766132901)) (lf 3178785))) (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (node (lf 15637749927) (lf 1117005965339246620) (lf 15637749927) (lf 15637749927)) (node (lf 44535388921869) (lf 140754333843470) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693645) (lf 1153009475603660822) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476787339) (lf 113258623778844) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994319) (lf 1035923579323858990) (lf 34637904994319) (lf 34637904994319)) (node (lf 1008921229187940496) (lf 1022420480646676518) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523817079) (lf 7674728328156437577760) (lf 8523817079) (lf 8523817079))) (node (node (lf 10182728842672787832836) (lf 14362386518) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11511025036863824265240) (lf 7600977394952135344186) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16913268940) (lf 738667307118788620) (lf 16913268940) (lf 16913268940)) (node (lf 17114783935) (lf 1153049059767681072) (lf 17114783935) (lf 17114783935))) (node (node (lf 1237135) (lf 1135032459349426276) (lf 1237135) (lf 1237135)) (node (lf 14161600707) (lf 8412679181188222074958) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 8560136005003482988558) (lf 131407143297191) (lf 131407143297191)) (lf 3375405))) (node (node (node (lf 1155205) (lf 3342697) (lf 1155205) (lf 1155205)) (node (lf 11611234443) (lf 125351842578460) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323533) (lf 1022407285433204758) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735143) (lf 7674701301061115166742) (lf 8523735143) (lf 8523735143))) (node (node (lf 7527046280383705464964) (lf 138547391594524) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715618958) (lf 17046683700) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 65426915254343) (lf 1022435874480783408) (lf 65426915254343) (lf 65426915254343)) (node (lf 2039929) (lf 6936804524210208047140) (lf 2039929) (lf 2039929))) (node (node (lf 5972893719) (lf 16912449541) (lf 5972893719) (lf 5972893719)) (node (lf 94905178115550791936065562) (lf 125358150811726) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1585320401054597152) (lf 7010456379322219577356) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3383707) (lf 7674728343549600366652) (lf 3383707) (lf 3383707))) (node (node (lf 11208532131) (lf 1144008871808172060) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 8486529217773582450784) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227497) (lf 936833390257324052) (lf 62129454227497) (lf 62129454227497)) (lf 3391803))) (node (node (node (lf 204817) (lf 3375481) (lf 204817) (lf 204817)) (node (lf 90673421238059478307651620) (lf 117659287601196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912858267791) (lf 1022424877887946778) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225344864161882050265136) (lf 1153018271965249562) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 2214731791) (lf 11678031918) (lf 2214731791) (lf 2214731791)) (node (lf 97318457376912) (lf 136347495825460) (lf 97318457376912) (lf 97318457376912)) (node (lf 14430036119) (lf 140754334220348) (lf 14430036119) (lf 14430036119)) (node (lf 1153058410315186360) (lf 8560118003799113007142) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 50031738724379) (lf 963883578881130574) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570860077) (lf 16643981402) (lf 68723570860077) (lf 68723570860077)) (node (lf 141302345441489) (lf 7674638245168773726220) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326223) (lf 1153049061109858372) (lf 3326223) (lf 3326223))) (node (node (lf 8412490009117514285188) (lf 123151745204252) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028807) (lf 124803965157388) (lf 7047028807) (lf 7047028807)) (node (lf 1117020816129196200) (lf 936838887815544852) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3293509)))) (node (node (node (node (lf 155655) (lf 3178841) (lf 155655) (lf 155655)) (node (lf 3825541159) (lf 17046683676) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 1022408384407977998) (lf 6107537483) (lf 6107537483)) (node (lf 1958059) (lf 891820483057057812) (lf 1958059) (lf 1958059))) (node (node (lf 1646761) (lf 3539327) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488486564) (lf 138550143057966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192721) (lf 1022413883442593828) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056371) (lf 1153018272367902752) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 8926396470) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 1144052852273938486) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711950553) (lf 140751448006736) (lf 16711950553) (lf 16711950553)) (node (lf 16980484285) (lf 7969840213335401267248) (lf 16980484285) (lf 16980484285))) (node (node (lf 12819112087) (lf 136348368306266) (lf 12819112087) (lf 12819112087)) (node (lf 17114325179) (lf 17046683760) (lf 17114325179) (lf 17114325179)) (node (lf 8707908163813707907236) (lf 1153011674090078222) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3522851))) (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 12416589993) (lf 117655261069340) (lf 12416589993) (lf 12416589993)) (node (lf 12248998395249496195084) (lf 124805575901204) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7315497005) (lf 7305658333195195957270) (lf 7315497005) (lf 7315497005))) (node (node (lf 7453250302387237781643) (lf 8926216220) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 126450682740788) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107586627) (lf 936839988602601510) (lf 6107586627) (lf 6107586627)) (node (lf 8523800679) (lf 8560181050895361425440) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256632912558071889926) (lf 737287) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12416516248) (lf 117661435084876) (lf 12416516248) (lf 12416516248)) (node (lf 2089185) (lf 855760899175251980) (lf 2089185) (lf 2089185)) (node (lf 141304224751841) (lf 8560136028093227171896) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1318945) (lf 1117019160351539302) (lf 1318945) (lf 1318945)) (node (lf 55530505183301) (lf 8412724217184495861838) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076843046387410583718) (lf 1153030365788028942) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457327))) (node (node (node (lf 122887) (lf 3285391) (lf 122887) (lf 122887)) (node (lf 12550758563) (lf 1117019159478976540) (lf 12550758563) (lf 12550758563)) (node (lf 1695823) (lf 1022420479572934678) (lf 1695823) (lf 1695823)) (node (lf 8523735087) (lf 1153049058022850582) (lf 8523735087) (lf 8523735087))) (node (node (lf 43433863553039) (lf 918828890909671468) (lf 43433863553039) (lf 43433863553039)) (node (lf 62125695688745) (lf 1135020364117164084) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104419557713788998) (lf 1022420481854636088) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 13872496543863466164280) (lf 7674692301558441803812) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3825475609) (lf 17046741118) (lf 3825475609) (lf 3825475609)) (node (lf 103916399583387) (lf 139651802185806) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843361) (lf 6493974566855176880140) (lf 1843361) (lf 1843361)) (node (lf 3260681) (lf 8560226102284798001212) (lf 3260681) (lf 3260681))) (node (node (lf 12013854883) (lf 112155286732828) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 9150621013826612281444) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642281) (lf 792721498568917012) (lf 66528037642281) (lf 66528037642281)) (lf 3522875))) (node (node (node (lf 598041) (lf 3473785) (lf 598041) (lf 598041)) (node (lf 103915728511147) (lf 126455380754476) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893198023) (lf 1044959918455324698) (lf 13893198023) (lf 13893198023)) (node (lf 974965) (lf 1153029267081691162) (lf 974965) (lf 974965))) (node (node (lf 3288473613) (lf 1026916381478387758) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 13825065014) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 1044959920871243838) (lf 1777753) (lf 1777753)) (node (lf 1024123) (lf 1153024869840420902) (lf 1024123) (lf 1024123))) (node (node (lf 102264984453258) (lf 1026933971449659397) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570810909) (lf 126458870415456) (lf 68723570810909) (lf 68723570810909)) (node (lf 827491) (lf 8560136003903971360780) (lf 827491) (lf 827491)) (node (lf 3277077) (lf 1153040265822011472) (lf 3277077) (lf 3277077))) (node (node (lf 1368103) (lf 138546787041308) (lf 1368103) (lf 1368103)) (node (lf 5973352521) (lf 1022407284762116108) (lf 5973352521) (lf 5973352521)) (node (lf 892971) (lf 140748628738068) (lf 892971) (lf 892971)) (lf 3227975)))) (node (node (node (node (lf 548875) (lf 3342681) (lf 548875) (lf 548875)) (node (lf 7046766629) (lf 1026932871938015260) (lf 7046766629) (lf 7046766629)) (node (lf 13893214411) (lf 1022421578547707918) (lf 13893214411) (lf 13893214411)) (node (lf 1663147) (lf 1044949469739221012) (lf 1663147) (lf 1663147))) (node (node (lf 1812045835) (lf 95666571690012) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488437388) (lf 8265069182209072152622) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553901350691461164236816) (lf 1022424878559035428) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1126035161941164210) (lf 8560118000500578123808) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 3422740499) (lf 918836587491065914) (lf 3422740499) (lf 3422740499)) (node (lf 93696104703966975552176150) (lf 12482986042) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1558312547387064394) (lf 140753059471464) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 14093884496544902529086) (lf 1153025970023153712) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1564833) (lf 123154228707424) (lf 1564833) (lf 1564833)) (node (lf 4765294659) (lf 8412643151291691417676) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 1153012773601722382) (lf 57731273252903) (lf 57731273252903)) (lf 3260709))) (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (node (lf 3154485291) (lf 138546787336220) (lf 3154485291) (lf 3154485291)) (node (lf 14027432139) (lf 124807723646996) (lf 14027432139) (lf 14027432139)) (node (lf 16980484301) (lf 7231916392896497319958) (lf 16980484301) (lf 16980484301))) (node (node (lf 80999653353768227677749252) (lf 125351036682247) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403519221903) (lf 14362001460) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728659) (lf 140752723427366) (lf 1728659) (lf 1728659)) (node (lf 7986798647) (lf 1153035864554209312) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268893331) (lf 15033491552) (lf 10268893331) (lf 10268893331)) (node (lf 136351858360472) (lf 126457528238156) (lf 136351858360472) (lf 136351858360472)) (node (lf 2089167) (lf 1044912086343385100) (lf 2089167) (lf 2089167)) (node (lf 141304291885280) (lf 7305793459875714990136) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 10625756950164750401552) (lf 94561490010140) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 11953940561512800755716) (lf 9150611994532729618510) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66527500755045) (lf 720658405899026452) (lf 66527500755045) (lf 66527500755045)) (lf 3309873))) (node (node (node (lf 1171591) (lf 3457393) (lf 1171591) (lf 1171591)) (node (lf 26941055131661) (lf 139646433361948) (lf 26941055131661) (lf 26941055131661)) (node (lf 12322920481182758551566) (lf 1022435872735952918) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040911023) (lf 7010483408616565243930) (lf 16040911023) (lf 16040911023))) (node (node (lf 9961593105863934074886) (lf 1008900883457245228) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11216124826914795094032) (lf 138546787336244) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16577667287) (lf 1022435875017654328) (lf 16577667287) (lf 16577667287)) (node (lf 136905775456473) (lf 1153035864822644772) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12416393367) (lf 963882479369502796) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150619963546) (lf 14362214486) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101206689) (lf 7231844329804901122060) (lf 15101206689) (lf 15101206689)) (node (lf 3244301) (lf 1153030369009254462) (lf 3244301) (lf 3244301))) (node (node (lf 55528894308389) (lf 126450682724380) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486430125394151096454) (lf 9298276031209849946212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835916005) (lf 882793492458504212) (lf 136904835916005) (lf 136904835916005)) (lf 3277119))) (node (node (node (lf 1253511) (lf 3391869) (lf 1253511) (lf 1253511)) (node (lf 103915460059277) (lf 11677368366) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405532684431) (lf 1022413883174158368) (lf 131405532684431) (lf 131405532684431)) (node (lf 974947) (lf 1153049058291286042) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 112159112134708) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 15435874358) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769417) (lf 1022435875822960708) (lf 66526963769417) (lf 66526963769417)) (node (lf 2072827) (lf 1153030367398641702) (lf 2072827) (lf 2072827))) (node (node (lf 15944730714125) (lf 1117005966212005966) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685099180) (lf 139653010145376) (lf 12685099180) (lf 12685099180)) (node (lf 1859779) (lf 1153030365653811212) (lf 1859779) (lf 1859779)) (lf 3211543)) (node (node (lf 88859811084653856798556166) (lf 102262098051100) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399367) (lf 1022420478901846028) (lf 14027399367) (lf 14027399367)) (node (lf 811083) (lf 936845484885409812) (lf 811083) (lf 811083)) (lf 3391821)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 89464347826477860678582308) (lf 1008919572671741980) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 13893197963) (lf 1022431474152505358) (lf 13893197963) (lf 13893197963)) (node (lf 8389533805) (lf 6493974572352735019030) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403029131) (lf 1089564) (lf 10403029131) (lf 10403029131)) (node (lf 26941189349391) (lf 9371873826633658515502) (lf 26941189349391) (lf 26941189349391)) (node (lf 8265082710607389065360) (lf 1044959919126413348) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8389566565) (lf 8560136014899087638560) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013756563) (lf 13825515598) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813337) (lf 12483166266) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843405) (lf 7674485122781442850828) (lf 1843405) (lf 1843405)) (node (lf 17249067255) (lf 1153030368069730352) (lf 17249067255) (lf 17249067255))) (node (node (lf 12819062927) (lf 125353251962980) (lf 12819062927) (lf 12819062927)) (node (lf 97322144410151951708749891) (lf 9371954907919625748556) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 131407277777095) (lf 1153018271159943182) (lf 131407277777095) (lf 131407277777095)) (lf 3227943))) (node (node (node (lf 106501) (lf 3457383) (lf 106501) (lf 106501)) (node (lf 3959775243) (lf 123152819290140) (lf 3959775243) (lf 3959775243)) (node (lf 130306155323589) (lf 124809065988116) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211047) (lf 1153022669743390742) (lf 7584211047) (lf 7584211047))) (node (node (lf 112711552835723) (lf 136348368306204) (lf 112711552835723) (lf 112711552835723)) (node (lf 7010555477762724118670) (lf 15435874356) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1777861) (lf 846773495223779376) (lf 1777861) (lf 1777861)) (node (lf 16712130775) (lf 6789194542823244169252) (lf 16712130775) (lf 16712130775))) (node (node (lf 1253401) (lf 1089648) (lf 1253401) (lf 1253401)) (node (lf 34638710399003) (lf 139651667968076) (lf 34638710399003) (lf 34638710399003)) (node (lf 193520556769360) (lf 5903651734897633214476) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260675) (lf 1153049060304551992) (lf 3260675) (lf 3260675))) (node (node (lf 123156108083344) (lf 918828887084204060) (lf 123156108083344) (lf 123156108083344)) (node (lf 15369609413) (lf 8486529212276024311894) (lf 15369609413) (lf 15369609413)) (node (lf 62129454243881) (lf 792718200033984532) (lf 62129454243881) (lf 62129454243881)) (lf 3178809))) (node (node (node (lf 139271) (lf 3424627) (lf 139271) (lf 139271)) (node (lf 33538393350157) (lf 1135001672419295276) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027448523) (lf 1022405086678351898) (lf 14027448523) (lf 14027448523)) (node (lf 1144045712428351662) (lf 1153009475872096282) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 13892968591) (lf 1116987274514333740) (lf 13892968591) (lf 13892968591)) (node (lf 797232803100295312) (lf 1117018059967332404) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135804250415255) (lf 1022424880169648188) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956185273) (lf 8560081975002093977638) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14564139161) (lf 1026932874152804428) (lf 14564139161) (lf 14564139161)) (node (lf 33539064504365) (lf 15033172058) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101272225) (lf 1153009474932572172) (lf 15101272225) (lf 15101272225)) (node (lf 3162383) (lf 8560181070686570725444) (lf 3162383) (lf 3162383))) (node (node (lf 88255274414891845003001860) (lf 442396) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 9372063008604333998182) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 140748226035732) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3178821))) (node (node (node (lf 1253509) (lf 3506557) (lf 1253509) (lf 1253509)) (node (lf 103915728511117) (lf 102266258800686) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750412365) (lf 1022424878290599968) (lf 53331750412365) (lf 53331750412365)) (node (lf 811059) (lf 7674584212968361459744) (lf 811059) (lf 811059))) (node (node (lf 14026940559) (lf 136348368306228) (lf 14026940559) (lf 14026940559)) (node (lf 31339638464533) (lf 17046683702) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691900403601495359512) (lf 1022431477910601798) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1711436586065756268) (lf 1153049059096592422) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 33537319477269) (lf 1026938371710943318) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564735) (lf 138553766936676) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280644) (lf 140747017977870) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326231)) (node (node (lf 783718705347707014) (lf 14362001436) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564270277) (lf 1022435872064864268) (lf 14564270277) (lf 14564270277)) (node (lf 1958125) (lf 936849882931986452) (lf 1958125) (lf 1958125)) (lf 3359055))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 917532) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 1022401787338113038) (lf 1663051) (lf 1663051)) (node (lf 1958115) (lf 1044938474622779412) (lf 1958115) (lf 1958115))) (node (node (lf 1646737) (lf 3441023) (lf 1646737) (lf 1646737)) (node (lf 130303739076749) (lf 123156980039726) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192781) (lf 140752723378208) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023603) (lf 6936768493214165762080) (lf 2023603) (lf 2023603))) (node (node (lf 14027071633) (lf 8926216246) (lf 14027071633) (lf 14027071633)) (node (lf 31339772796951) (lf 125351842578486) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564384921) (lf 1044959922079203408) (lf 14564384921) (lf 14564384921)) (node (lf 17249050861) (lf 7231970450385677025328) (lf 17249050861) (lf 17249050861))) (node (node (lf 12819112091) (lf 123154228576346) (lf 12819112091) (lf 12819112091)) (node (lf 1432213954964701230) (lf 139653412798566) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 128108474179749) (lf 6789122473134578204686) (lf 128108474179749) (lf 128108474179749)) (lf 3211553))) (node (node (node (lf 1138823) (lf 3408225) (lf 1138823) (lf 1138823)) (node (lf 11879653541) (lf 1135020364117164060) (lf 11879653541) (lf 11879653541)) (node (lf 42336231399437) (lf 124804636262420) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 6789140491931134230550) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624270987) (lf 113258757996572) (lf 13624270987) (lf 13624270987)) (node (lf 34637770711055) (lf 9372080992216517935150) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728595) (lf 1022421580158320678) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 8560172043696106668064) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182836929063844724740) (lf 14362001415) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94300641405253634983526424) (lf 8265060181606887161914) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 15101255887) (lf 792710503452540940) (lf 15101255887) (lf 15101255887)) (node (lf 17114718399) (lf 7010609525898806263864) (lf 17114718399) (lf 17114718399))) (node (node (lf 1564823) (lf 126452763590758) (lf 1564823) (lf 1564823)) (node (lf 8338874188302428700867) (lf 8486466157483194499150) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 1153024868229808142) (lf 135805189808295) (lf 135805189808295)) (lf 3457325))) (node (node (node (lf 1351813) (lf 3359083) (lf 1351813) (lf 1351813)) (node (lf 11745452195) (lf 1117018059967332380) (lf 11745452195) (lf 11745452195)) (node (lf 13758931085) (lf 1022408384944848918) (lf 13758931085) (lf 13758931085)) (node (lf 7449927759) (lf 1153025968278323222) (lf 7449927759) (lf 7449927759))) (node (node (lf 918828891447050372) (lf 138546786828295) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959233624260750) (lf 927853678659469364) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106488855) (lf 1044959919931719728) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528306077785) (lf 7674674287159932289060) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 2214797333) (lf 16912523388) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124557991190806554) (lf 13825343566) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843417) (lf 7674539165976971395084) (lf 1843417) (lf 1843417)) (node (lf 3178761) (lf 1153029269363392572) (lf 3178761) (lf 3178761))) (node (node (lf 11476967587) (lf 11677319196) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 1026943867859796064) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 1044919782924828692) (lf 66527500738633) (lf 66527500738633)) (lf 3440955))) (node (node (node (lf 335889) (lf 3408249) (lf 335889) (lf 335889)) (node (lf 90673421238059478307651596) (lf 11543461932) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040730831) (lf 1022425977399590938) (lf 16040730831) (lf 16040730831)) (node (lf 13577312605488510795824) (lf 1153022670011826202) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288473615) (lf 11677319175) (lf 3288473615) (lf 3288473615)) (node (lf 97318323159184) (lf 12482723894) (lf 97318323159184) (lf 97318323159184)) (node (lf 16577650839) (lf 1022424880303865918) (lf 16577650839) (lf 16577650839)) (node (lf 1153058410315055288) (lf 1153022670817132582) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10404224881745549475850) (lf 963883579015348302) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 68723570860061) (lf 16912449626) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709622460577) (lf 1153018271025725452) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178773) (lf 8560226107782356140102) (lf 3178773) (lf 3178773))) (node (node (lf 1026913085091496068) (lf 126450682740764) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436416069) (lf 1022399588180606988) (lf 5436416069) (lf 5436416069)) (node (lf 1117020815994978472) (lf 1044925280483049492) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3342661)))) (node (node (node (node (lf 548871) (lf 3211609) (lf 548871) (lf 548871)) (node (lf 7046766631) (lf 927853678659469340) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 1022413881966198798) (lf 6107553867) (lf 6107553867)) (node (lf 1859787) (lf 1044942872669356052) (lf 1859787) (lf 1859787))) (node (node (lf 7379454317793767374980) (lf 125353386082309) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707655931444491223180) (lf 139649654702126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553310987325458780586000) (lf 1022418281489170468) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 6936804522011184791584) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 136348368306230) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 112162668904506) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885001) (lf 140754334384208) (lf 16711885001) (lf 16711885001)) (node (lf 1153060609606910140) (lf 8560136023695180660784) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1319063) (lf 138547391594586) (lf 1319063) (lf 1319063)) (node (lf 17114325167) (lf 138555109113976) (lf 17114325167) (lf 17114325167)) (node (lf 1044961022799544484) (lf 6936723447322287325198) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3178789))) (node (node (node (lf 1204363) (lf 3375461) (lf 1204363) (lf 1204363)) (node (lf 15637815465) (lf 1117010363385823260) (lf 15637815465) (lf 15637815465)) (node (lf 12249124497688531386380) (lf 124805710135316) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16980484325) (lf 7674593214670058078230) (lf 16980484325) (lf 16980484325))) (node (node (lf 1155085) (lf 123154228576284) (lf 1155085) (lf 1155085)) (node (lf 105015240155303) (lf 12482723892) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107586579) (lf 1022431475763118118) (lf 6107586579) (lf 6107586579)) (node (lf 8523800663) (lf 1153030366995988512) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256777027746147745798) (lf 15033171973) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16644513960) (lf 13690945612) (lf 16644513960) (lf 16644513960)) (node (lf 17114521807) (lf 882782497342128140) (lf 17114521807) (lf 17114521807)) (node (lf 1157564759124410592) (lf 1153024871048380472) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 53328528777241) (lf 1135033558861054054) (lf 53328528777241) (lf 53328528777241)) (node (lf 11953832472922519257092) (lf 9371954909019137376334) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870067985174806694) (lf 1153035863346249742) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211569))) (node (node (node (lf 188423) (lf 3375473) (lf 188423) (lf 188423)) (node (lf 12550758539) (lf 1135033558256893980) (lf 12550758539) (lf 12550758539)) (node (lf 44535523106831) (lf 1022424877619511318) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 6493974574551758274586) (lf 7449731119) (lf 7449731119))) (node (node (lf 9961448974183116652550) (lf 927836090164428844) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 62125695688721) (lf 1117010363385823284) (lf 62125695688721) (lf 62125695688721)) (node (lf 12618104419557713788950) (lf 1022424879901212728) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 13872496543863466033208) (lf 8560136017098110894116) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5972959257) (lf 17046683655) (lf 5972959257) (lf 5972959257)) (node (lf 102816351084699) (lf 14362034262) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272273) (lf 6789122472035066576908) (lf 15101272273) (lf 15101272273)) (node (lf 3293449) (lf 1153035866433257532) (lf 3293449) (lf 3293449))) (node (node (lf 8338730055520019054755) (lf 113254932578332) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 9298194966416557129828) (lf 127008023044291) (lf 127008023044291)) (node (lf 108807456308923179341512744) (lf 828750296124751892) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3195197))) (node (node (node (lf 598057) (lf 3187075) (lf 598057) (lf 598057)) (node (lf 97318390292621) (lf 11543642156) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893197967) (lf 140752723329050) (lf 13893197967) (lf 13893197967)) (node (lf 958563) (lf 1153030366593335322) (lf 958563) (lf 958563))) (node (node (lf 5435957261) (lf 1116988374025961518) (lf 5435957261) (lf 5435957261)) (node (lf 3557187619) (lf 14362001462) (lf 3557187619) (lf 3557187619)) (node (lf 53332287348809) (lf 140752723623998) (lf 53332287348809) (lf 53332287348809)) (node (lf 1040507) (lf 7674701309857208188966) (lf 1040507) (lf 1040507))) (node (node (lf 18143888236565) (lf 1026933973664432206) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723570745373) (lf 15033303136) (lf 68723570745373) (lf 68723570745373)) (node (lf 843875) (lf 1153024868095590412) (lf 843875) (lf 843875)) (node (lf 3293461) (lf 1153049061915164752) (lf 3293461) (lf 3293461))) (node (node (lf 56628003266595) (lf 12482723868) (lf 56628003266595) (lf 56628003266595)) (node (lf 7047094345) (lf 1022408384273760268) (lf 7047094345) (lf 7047094345)) (node (lf 909411) (lf 828759092217905172) (lf 909411) (lf 909411)) (lf 3260743)))) (node (node (node (node (lf 286739) (lf 3359067) (lf 286739) (lf 286739)) (node (lf 3825606697) (lf 1035940071326973980) (lf 3825606697) (lf 3825606697)) (node (lf 13758980291) (lf 1022424877082640398) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 140751447654420) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812062219) (lf 3489890311) (lf 1812062219) (lf 1812062219)) (node (lf 1433647) (lf 8412643134799017001006) (lf 1433647) (lf 1433647)) (node (lf 114912858316945) (lf 1022425978070679588) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389599349) (lf 1153022670414479392) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403111059) (lf 927843786745823290) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730988573316399126) (lf 123157785346106) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1558312547387064346) (lf 140754334580840) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1720444884832141374) (lf 7969876242132420296752) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10403111055) (lf 1135030260326170720) (lf 10403111055) (lf 10403111055)) (node (lf 5033730115) (lf 9150512914241415659596) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798918) (lf 6936768483318561112078) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309861))) (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (node (lf 3959791659) (lf 139646433181724) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 138001863180308) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484269) (lf 1153018271696814102) (lf 16980484269) (lf 16980484269))) (node (node (lf 81000833945388945089052676) (lf 125353386082332) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015105872015) (lf 737332) (lf 105015105872015) (lf 105015105872015)) (node (lf 1777875) (lf 1022418282294476848) (lf 1777875) (lf 1777875)) (node (lf 7986667575) (lf 8560262115688654241824) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429659287) (lf 15301910628) (lf 14429659287) (lf 14429659287)) (node (lf 136351858360472) (lf 13691125836) (lf 136351858360472) (lf 136351858360472)) (node (lf 139653010866382) (lf 140746883760140) (lf 139653010866382) (lf 139653010866382)) (node (lf 141304291852512) (lf 8560226100085774745656) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 1297089471455658008) (lf 94561624227868) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 13758931139) (lf 1035941171509903438) (lf 13758931139) (lf 13758931139)) (node (lf 57731273498665) (lf 828744798566531092) (lf 57731273498665) (lf 57731273498665)) (lf 3424565))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 1135043453861691420) (lf 24741897609229) (lf 24741897609229)) (node (lf 12322920481182758518798) (lf 1044959918186889238) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 17114718415) (lf 7231844337501482516506) (lf 17114718415) (lf 17114718415))) (node (node (lf 9961593105863866925062) (lf 1026915281966759980) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11216124826914660876304) (lf 123152819290164) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14564384919) (lf 1044959920468590648) (lf 14564384919) (lf 14564384919)) (node (lf 136905775456441) (lf 1153049058962374692) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14563877015) (lf 112159112249420) (lf 14563877015) (lf 14563877015)) (node (lf 9224218816401005428890) (lf 136353804124246) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17248821409) (lf 7305631306099873546252) (lf 17248821409) (lf 17248821409)) (node (lf 3260685) (lf 8560226103384309628990) (lf 3260685) (lf 3260685))) (node (node (lf 55528894341157) (lf 7516618780) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 9372063007504822370404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608659625) (lf 891800691847462932) (lf 128108608659625) (lf 128108608659625)) (lf 3350935))) (node (node (node (lf 1384583) (lf 3416479) (lf 1384583) (lf 1384583)) (node (lf 103915728511141) (lf 11677384750) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714383) (lf 1022418281220735008) (lf 16040714383) (lf 16040714383)) (node (lf 974931) (lf 6493992592248802672672) (lf 974931) (lf 974931))) (node (node (lf 9731956877) (lf 117656670355508) (lf 9731956877) (lf 9731956877)) (node (lf 102266595197074) (lf 917558) (lf 102266595197074) (lf 102266595197074)) (node (lf 66526963769369) (lf 1044959921273897028) (lf 66526963769369) (lf 66526963769369)) (node (lf 2089211) (lf 8560226090190170095654) (lf 2089211) (lf 2089211))) (node (node (lf 33537051025429) (lf 1135020364721520718) (lf 33537051025429) (lf 33537051025429)) (node (lf 16912982202) (lf 126459138850916) (lf 16912982202) (lf 16912982202)) (node (lf 1859747) (lf 1153035863212032012) (lf 1859747) (lf 1859747)) (lf 3227927)) (node (node (lf 88859811120682653817520134) (lf 1116994970222805020) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270279) (lf 1022424876948422668) (lf 14564270279) (lf 14564270279)) (node (lf 811051) (lf 1044931877552914452) (lf 811051) (lf 811051)) (lf 3440973)))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 1026933971449659420) (lf 11342766245) (lf 11342766245)) (node (lf 927853687049044106) (lf 1022435872199081998) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584194637) (lf 6789122477532624715798) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476770955) (lf 229383) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994343) (lf 1008901980485795886) (lf 34637904994343) (lf 34637904994343)) (node (lf 941365585509941392) (lf 140752723410980) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8389566517) (lf 1153024869437767712) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161240211) (lf 13825064967) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136309) (lf 136351925076026) (lf 66524279136309) (lf 66524279136309)) (node (lf 2072801) (lf 1152999579327774732) (lf 2072801) (lf 2072801)) (node (lf 17249067247) (lf 8560226095687728234544) (lf 17249067247) (lf 17249067247))) (node (node (lf 1269903) (lf 125353386180708) (lf 1269903) (lf 1269903)) (node (lf 13356277955) (lf 8486529206778466173004) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288199) (lf 1153022669206519822) (lf 135805324288199) (lf 135805324288199)) (lf 3260711))) (node (node (node (lf 172037) (lf 3211625) (lf 172037) (lf 172037)) (node (lf 11745468587) (lf 1117015860944044060) (lf 11745468587) (lf 11745468587)) (node (lf 114912724033677) (lf 127558583386132) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523751535) (lf 7674692293861860409366) (lf 8523751535) (lf 8523751535))) (node (node (lf 112711552868493) (lf 136347495137287) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651750) (lf 917556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14497235140) (lf 1130506872374657072) (lf 14497235140) (lf 14497235140)) (node (lf 17114783975) (lf 6936768495413189017636) (lf 17114783975) (lf 17114783975))) (node (node (lf 1677910037) (lf 1106032) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665770) (lf 117661569302606) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1585320401054597152) (lf 6493947545257412608012) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326211) (lf 8560145037491505184828) (lf 3326211) (lf 3326211))) (node (node (lf 1335331) (lf 94565516541980) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 1035951066443415642) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500754985) (lf 828746997589819412) (lf 66527500754985) (lf 66527500754985)) (lf 3277113))) (node (node (node (lf 204807) (lf 3506547) (lf 204807) (lf 204807)) (node (lf 33538124849165) (lf 102266124582956) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858300559) (lf 1022408385213284378) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129454063665) (lf 6936714446720102334490) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7600842263877932630150) (lf 1135001673023848492) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318457409704) (lf 126451354222644) (lf 97318457409704) (lf 97318457409704)) (node (lf 14430134471) (lf 1022431477239513148) (lf 14430134471) (lf 14430134471)) (node (lf 141303956054201) (lf 1153018272770555942) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1269787) (lf 112159112429644) (lf 1269787) (lf 1269787)) (node (lf 33539064504349) (lf 15301640282) (lf 33539064504349) (lf 33539064504349)) (node (lf 17248821457) (lf 6936714439023520940044) (lf 17248821457) (lf 17248821457)) (node (lf 3211535) (lf 1153030369411907652) (lf 3211535) (lf 3211535))) (node (node (lf 88255274414894044227608580) (lf 113254932594716) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4899528773) (lf 124805710831654) (lf 4899528773) (lf 4899528773)) (node (lf 1117020816129425576) (lf 828752495148040212) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3195205))) (node (node (node (lf 1384581) (lf 3539325) (lf 1384581) (lf 1384581)) (node (lf 130304812916909) (lf 112161863598126) (lf 130304812916909) (lf 130304812916909)) (node (lf 62127843434573) (lf 1022425977802244128) (lf 62127843434573) (lf 62127843434573)) (node (lf 679987) (lf 8560027928508030550048) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 136347495333895) (lf 10805715085) (lf 10805715085)) (node (lf 64325255864341) (lf 1008923970718318646) (lf 64325255864341) (lf 64325255864341)) (node (lf 12691900407449987383320) (lf 1022435875957178438) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 14020088513050675347516) (lf 6936804530807277813808) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 33537319477261) (lf 117656670568534) (lf 33537319477261) (lf 33537319477261)) (node (lf 34638576148527) (lf 139653278580836) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076773038304280612) (lf 6124994650483552600078) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162395)) (node (node (lf 8486285992611741450374) (lf 737308) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 1044959917515800588) (lf 15638012101) (lf 15638012101)) (node (lf 1941731) (lf 1044936275599491092) (lf 1941731) (lf 1941731)) (lf 3408207))))) (node (node (node (node (node (lf 548869) (lf 3424599) (lf 548869) (lf 548869)) (node (lf 2751782949) (lf 16643981340) (lf 2751782949) (lf 2751782949)) (node (lf 5302231115) (lf 1022405085873045518) (lf 5302231115) (lf 5302231115)) (node (lf 2056431) (lf 140750105313300) (lf 2056431) (lf 2056431))) (node (node (lf 1384601) (lf 3473791) (lf 1384601) (lf 1384601)) (node (lf 130304812884109) (lf 126455514972206) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843418129) (lf 140754333990944) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056419) (lf 7674638256163890004000) (lf 2056419) (lf 2056419))) (node (node (lf 14027202705) (lf 123154228576310) (lf 14027202705) (lf 14027202705)) (node (lf 34638441930791) (lf 1117019159478976566) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709622509721) (lf 140751447810128) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304224653501) (lf 7305757426680649449520) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1319067) (lf 125353251864666) (lf 1319067) (lf 1319067)) (node (lf 12819325103) (lf 16643981424) (lf 12819325103) (lf 12819325103)) (node (lf 1062977070778040516) (lf 7674566188674247294990) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3244321))) (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 12416524453) (lf 1026938369496236060) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 124804904730644) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 6936714444521079078934) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476885643) (lf 117656670355484) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 102258474139700) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107619411) (lf 1022424878693253158) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 1153029267484344352) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836931263069331460) (lf 737285) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11511308765289750265880) (lf 8265069188806141919290) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1843415) (lf 828739301008375820) (lf 1843415) (lf 1843415)) (node (lf 9445881521099734106302) (lf 7674692312553558081592) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1564815) (lf 126452897808486) (lf 1564815) (lf 1564815)) (node (lf 1613893) (lf 9150548944137946316878) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 1153025967741452302) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506477))) (node (node (node (lf 1613957) (lf 3391851) (lf 1613957) (lf 1613957)) (node (lf 12550791339) (lf 1144039658134208540) (lf 12550791339) (lf 12550791339)) (node (lf 15906480269) (lf 1022413882503069718) (lf 15906480269) (lf 15906480269)) (node (lf 7449927727) (lf 1153029266813255702) (lf 7449927727) (lf 7449927727))) (node (node (lf 918828891648401540) (lf 139646432673799) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 1008918473160097844) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 140752723509296) (lf 47834326425623) (lf 47834326425623)) (node (lf 66527500640313) (lf 8560118002699601379364) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825410069) (lf 16912449543) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559987) (lf 136353267253326) (lf 105016045559987) (lf 105016045559987)) (node (lf 1843409) (lf 8559982881516640485388) (lf 1843409) (lf 1843409)) (node (lf 3211529) (lf 1153030368875036732) (lf 3211529) (lf 3211529))) (node (node (lf 12013838499) (lf 3624304668) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 1035951067114553440) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738601) (lf 140747823333396) (lf 66527500738601) (lf 66527500738601)) (lf 3473723))) (node (node (node (lf 598033) (lf 3424633) (lf 598033) (lf 598033)) (node (lf 90673421238057828838834188) (lf 123156845821996) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027448463) (lf 1022431474957811738) (lf 14027448463) (lf 14027448463)) (node (lf 13577312605488242360368) (lf 7674692296060883664922) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5435957263) (lf 963865986695086126) (lf 5435957263) (lf 5435957263)) (node (lf 1466419) (lf 1135009369000722486) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 1022425979815510078) (lf 135804116066455) (lf 135804116066455)) (node (lf 1121531562716496056) (lf 7674692302657953431590) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12550627475) (lf 113258623877198) (lf 12550627475) (lf 12550627475)) (node (lf 33538661785629) (lf 17046683738) (lf 33538661785629) (lf 33538661785629)) (node (lf 141302345441441) (lf 1153022669072302092) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195157) (lf 1153035867104346182) (lf 3195157) (lf 3195157))) (node (node (lf 1026915284114751620) (lf 7516635164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5973286981) (lf 1022401787203895308) (lf 5973286981) (lf 5973286981)) (node (lf 909421) (lf 140748494503956) (lf 909421) (lf 909421)) (lf 3162439)))) (node (node (node (node (lf 155659) (lf 3227993) (lf 155659) (lf 155659)) (node (lf 3288670245) (lf 963882476215304220) (lf 3288670245) (lf 3288670245)) (node (lf 5302214667) (lf 1022418280012775438) (lf 5302214667) (lf 5302214667)) (node (lf 1859755) (lf 140750642249748) (lf 1859755) (lf 1859755))) (node (node (lf 1138699) (lf 126452897726469) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 7600977388355065577518) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553901283135817486237712) (lf 1022420480512458788) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859763) (lf 7305739403486046912544) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 138547391594550) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855654) (lf 113262180548666) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711884953) (lf 1044959922616074328) (lf 16711884953) (lf 16711884953)) (node (lf 2089087) (lf 1153024870511509552) (lf 2089087) (lf 2089087))) (node (node (lf 12819112079) (lf 1026943867054456837) (lf 12819112079) (lf 12819112079)) (node (lf 139650796044462) (lf 139654620758136) (lf 139650796044462) (lf 139650796044462)) (node (lf 1062975421309026468) (lf 7305658328797149446158) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3195173))) (node (node (node (lf 1335435) (lf 3391845) (lf 1335435) (lf 1335435)) (node (lf 15637881001) (lf 1135024762163740700) (lf 15637881001) (lf 15637881001)) (node (lf 12249124496039062568972) (lf 124806918242324) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906676941) (lf 1153012774138593302) (lf 15906676941) (lf 15906676941))) (node (node (lf 24740957921293) (lf 123151744991239) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318524477583) (lf 13690830900) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761491) (lf 1022435873809694758) (lf 1761491) (lf 1761491)) (node (lf 8523800631) (lf 7969930276531855818784) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517546404981246148614) (lf 15033475168) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16644513944) (lf 123158993305676) (lf 16644513944) (lf 16644513944)) (node (lf 1761487) (lf 891789696731086860) (lf 1761487) (lf 1761487)) (node (lf 141304291885304) (lf 7674701319752812838968) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 53328528777233) (lf 138547391594608) (lf 53328528777233) (lf 53328528777233)) (node (lf 97926681079912863791333380) (lf 8486529207877977800782) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 1153040261392826382) (lf 1908841) (lf 1908841)) (lf 3244337))) (node (node (node (lf 319495) (lf 3408241) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 136347495825436) (lf 1417261) (lf 1417261)) (node (lf 12322920481182758551622) (lf 1022425977131155478) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17114718439) (lf 6789122479731647971354) (lf 17114718439) (lf 17114718439))) (node (node (lf 9961593089371192508422) (lf 963864887183458348) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11215841098488869093392) (lf 1135024762163740724) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564384979) (lf 1022425979412856888) (lf 14564384979) (lf 14564384979)) (node (lf 113643491687329514818043960) (lf 1153024869706203172) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5973155865) (lf 17046757502) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150620029098) (lf 123159664394326) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248821465) (lf 6936696424625011425292) (lf 17248821465) (lf 17248821465)) (node (lf 3326217) (lf 1153040264479834172) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 123151745187868) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 9371981942711529554020) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751456828358694338600) (lf 846764694902669332) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162431))) (node (node (node (lf 79791760605869320014184452) (lf 3219847) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915460059301) (lf 138550008840236) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714439) (lf 1022407286104293408) (lf 16040714439) (lf 16040714439)) (node (lf 958547) (lf 1153035864151556122) (lf 958547) (lf 958547))) (node (node (lf 3288604689) (lf 1089588) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 737334) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 1022425980218163268) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007707) (lf 1153025969352065062) (lf 1007707) (lf 1007707))) (node (node (lf 18143888236557) (lf 113258624057422) (lf 18143888236557) (lf 18143888236557)) (node (lf 11658900734476825231388) (lf 136354475212896) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1876195) (lf 1153025967607234572) (lf 1876195) (lf 1876195)) (lf 3326229)) (node (node (lf 56628540203047) (lf 927843783054671900) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047159881) (lf 1022413881831981068) (lf 7047159881) (lf 7047159881)) (node (lf 909387) (lf 846773490995822612) (lf 909387) (lf 909387)) (lf 3342663)))) (node (node (node (node (lf 548883) (lf 3391835) (lf 548883) (lf 548883)) (node (lf 7046832169) (lf 1117004865827602460) (lf 7046832169) (lf 7046832169)) (node (lf 13758980235) (lf 1022425976594284558) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 140753058463764) (lf 1941613) (lf 1941613))) (node (node (lf 2885902347) (lf 9060139036) (lf 2885902347) (lf 2885902347)) (node (lf 26941189349415) (lf 8486430111093989425198) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709085573265) (lf 1022431475628900388) (lf 123709085573265) (lf 123709085573265)) (node (lf 8121131109) (lf 7010609512704666730528) (lf 8121131109) (lf 8121131109))) (node (node (lf 12013723795) (lf 1135009369605242938) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 125356808634426) (lf 1515577) (lf 1515577)) (node (lf 1558312547386998810) (lf 5903597691702104670220) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 1720444884832075838) (lf 8560172052492199690288) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 12819062935) (lf 1035953267547095140) (lf 12819062935) (lf 12819062935)) (node (lf 5033746499) (lf 9371873843126332932172) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798886) (lf 7674638246268285353998) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162407))) (node (node (node (lf 1597603) (lf 3408231) (lf 1597603) (lf 1597603)) (node (lf 3154468899) (lf 1026943867054456860) (lf 3154468899) (lf 3154468899)) (node (lf 13758980237) (lf 124807857881108) (lf 13758980237) (lf 13758980237)) (node (lf 15906480301) (lf 6936804516513626652694) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017446539126980612) (lf 126452897726492) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384938639) (lf 15033172020) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564352197) (lf 846773493613166640) (lf 14564352197) (lf 14564352197)) (node (lf 17114800375) (lf 1153049058693939232) (lf 17114800375) (lf 17114800375))) (node (node (lf 14429642899) (lf 15301640199) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 136353133035596) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 6493929530858903093260) (lf 1843297) (lf 1843297)) (node (lf 141304157634784) (lf 1153035866164822072) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1297089471455625232) (lf 837764092583575580) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 125907840311491) (lf 9150621001731984375886) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642343) (lf 140747554865172) (lf 66528037642343) (lf 66528037642343)) (lf 3473717))) (node (node (node (lf 1368199) (lf 3506545) (lf 1368199) (lf 1368199)) (node (lf 33538393350181) (lf 11543150636) (lf 33538393350181) (lf 33538393350181)) (node (lf 12322920480632667160590) (lf 140752723296278) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17114718383) (lf 7305631313796454940698) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731956875) (lf 94566926385196) (lf 9731956875) (lf 9731956875)) (node (lf 97318524526761) (lf 1035953265466703924) (lf 97318524526761) (lf 97318524526761)) (node (lf 135804250415303) (lf 140752723574840) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775325369) (lf 6789194543922755797030) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12416458905) (lf 1008918475643289676) (lf 12416458905) (lf 12416458905)) (node (lf 9224227823600260169882) (lf 138552827412566) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272273) (lf 7674566187574735667212) (lf 15101272273) (lf 15101272273)) (node (lf 3293453) (lf 1153035866567475262) (lf 3293453) (lf 3293453))) (node (node (lf 88253503491431971867082756) (lf 136347495333916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466157489772093574) (lf 1144040757645934694) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136904835915945) (lf 936836688792256532) (lf 136904835915945) (lf 136904835915945)) (lf 3547567))) (node (node (node (lf 1646727) (lf 3441021) (lf 1646727) (lf 1646727)) (node (lf 97318390243469) (lf 1026916379263418414) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781587041621250719886) (lf 1022420480244023328) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974899) (lf 6789140497428692369440) (lf 974899) (lf 974899))) (node (node (lf 10805715087) (lf 123154228576308) (lf 10805715087) (lf 10805715087)) (node (lf 33538930286629) (lf 16643981366) (lf 33538930286629) (lf 33538930286629)) (node (lf 12691792317210438467608) (lf 140752723673156) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056379) (lf 1153035864956862502) (lf 2056379) (lf 2056379))) (node (node (lf 33537051025421) (lf 117656670388310) (lf 33537051025421) (lf 33537051025421)) (node (lf 138551150198956) (lf 15301738596) (lf 138551150198956) (lf 138551150198956)) (node (lf 1876069) (lf 1153049057351761932) (lf 1876069) (lf 1876069)) (lf 3277079)) (node (node (lf 88859811120685952419553286) (lf 13690830876) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638012103) (lf 1022425976460066828) (lf 15638012103) (lf 15638012103)) (node (lf 614443) (lf 140749299908628) (lf 614443) (lf 614443)) (lf 3457357)))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 1204357) (lf 1204357)) (node (lf 11879653543) (lf 1035941170838618140) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 1044959917650018318) (lf 1679437) (lf 1679437)) (node (lf 7584194605) (lf 7674566193072293806102) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624254603) (lf 1105948) (lf 13624254603) (lf 13624254603)) (node (lf 26941189316623) (lf 8486511175887282241582) (lf 26941189316623) (lf 26941189316623)) (node (lf 1008921229322190992) (lf 1022413883576811558) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7852564533) (lf 1153025968949411872) (lf 7852564533) (lf 7852564533))) (node (node (lf 945853788618670227) (lf 13825531982) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 66524279136297) (lf 138550948364346) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980385997) (lf 693631310173995020) (lf 16980385997) (lf 16980385997)) (node (lf 17249067199) (lf 1153035865627951152) (lf 17249067199) (lf 17249067199))) (node (node (lf 1564827) (lf 1117018059967332357) (lf 1564827) (lf 1564827)) (node (lf 13624713411) (lf 1035940071998275660) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288167) (lf 7674692289463813898254) (lf 135805324288167) (lf 135805324288167)) (lf 3309863))) (node (node (node (lf 303109) (lf 3260777) (lf 303109) (lf 303109)) (node (lf 11611234467) (lf 1135030259721961500) (lf 11611234467) (lf 11611234467)) (node (lf 15906513101) (lf 17181728788) (lf 15906513101) (lf 15906513101)) (node (lf 7584211023) (lf 7969840199041750106134) (lf 7584211023) (lf 7584211023))) (node (node (lf 774698310208405636) (lf 136348502523932) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781442908838841073806) (lf 16643981364) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1761367) (lf 1022424879364341808) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 8560081973902582349860) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214797335) (lf 16644087928) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550665754) (lf 13825163342) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 193520556769312) (lf 6789095450437302304780) (lf 193520556769312) (lf 193520556769312)) (node (lf 3416479) (lf 1153025970828460092) (lf 3416479) (lf 3416479))) (node (node (lf 2617548835) (lf 1116987273641295900) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 1144037459110920282) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 846761396367736852) (lf 66528037642341) (lf 66528037642341)) (lf 3309881))) (node (node (node (lf 335879) (lf 3539315) (lf 335879) (lf 335879)) (node (lf 59926403915789) (lf 112161729380396) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448519) (lf 1022418280818081818) (lf 14027448519) (lf 14027448519)) (node (lf 13577312605488510992464) (lf 1153012774407028762) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1187857) (lf 95666571755566) (lf 1187857) (lf 1187857)) (node (lf 797232803100295312) (lf 1117019159478976564) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 118211661586583) (lf 1044959920737026108) (lf 118211661586583) (lf 118211661586583)) (node (lf 136904835801273) (lf 6936804525309719674918) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 50029725442067) (lf 1117004866700378188) (lf 50029725442067) (lf 50029725442067)) (node (lf 68723570860085) (lf 15435874394) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101206689) (lf 1153011673955860492) (lf 15101206689) (lf 15101206689)) (node (lf 3244303) (lf 8560226106682844512324) (lf 3244303) (lf 3244303))) (node (node (lf 125905692565667) (lf 117653515976732) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436416071) (lf 124807724097604) (lf 5436416071) (lf 5436416071)) (node (lf 1049465172316979368) (lf 846766893925957652) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3227973))) (node (node (node (lf 1646725) (lf 3359103) (lf 1646725) (lf 1646725)) (node (lf 130304007577741) (lf 113261375242286) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192783) (lf 1022431475360464928) (lf 62128917192783) (lf 62128917192783)) (node (lf 111830139851395718072385586) (lf 6936723457217891975200) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456909) (lf 1089590) (lf 11879456909) (lf 11879456909)) (node (lf 33538661720085) (lf 123151745499190) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101272279) (lf 1044959921408114758) (lf 15101272279) (lf 15101272279)) (node (lf 1711436586065756220) (lf 8560118009296671146032) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 33537050976269) (lf 117656804786262) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216705591) (lf 15435956326) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076771388835266596) (lf 1153003977508569102) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277083)) (node (node (lf 1035920284480454790) (lf 15033171996) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564335817) (lf 140752723214348) (lf 14564335817) (lf 14564335817)) (node (lf 2056429) (lf 140749836845076) (lf 2056429) (lf 2056429)) (lf 3440975))))) (node (node (node (node (node (lf 90119) (lf 3473751) (lf 90119) (lf 90119)) (node (lf 3288670247) (lf 16912449564) (lf 3288670247) (lf 3288670247)) (node (lf 5167996995) (lf 1022407284896333838) (lf 5167996995) (lf 5167996995)) (node (lf 1958091) (lf 140750239547412) (lf 1958091) (lf 1958091))) (node (node (lf 1646745) (lf 3506559) (lf 1646745) (lf 1646745)) (node (lf 6936768500368374268044) (lf 11677859886) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192777) (lf 1022408385884373028) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056403) (lf 8560081971703559094304) (lf 2056403) (lf 2056403))) (node (node (lf 7674638256168252850316) (lf 125353251864630) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638441930775) (lf 138546787516470) (lf 34638441930775) (lf 34638441930775)) (node (lf 136903762043033) (lf 140752723771472) (lf 136903762043033) (lf 136903762043033)) (node (lf 17249050813) (lf 7674692308155511570480) (lf 17249050813) (lf 17249050813))) (node (node (lf 10805764239) (lf 8926396506) (lf 10805764239) (lf 10805764239)) (node (lf 140200551866543) (lf 16912449648) (lf 140200551866543) (lf 140200551866543)) (node (lf 1062977070778040484) (lf 1153009475066789902) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3277089))) (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 15637749925) (lf 1035945568885194780) (lf 15637749925) (lf 15637749925)) (node (lf 12249124497688531386436) (lf 124805307432980) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389500973) (lf 1153011674626949142) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624369291) (lf 117656804573212) (lf 13624369291) (lf 13624369291)) (node (lf 97318524510375) (lf 442420) (lf 97318524510375) (lf 97318524510375)) (node (lf 5839151171) (lf 1022425978204897318) (lf 5839151171) (lf 5839151171)) (node (lf 8121147447) (lf 7674737335355692335136) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 1089626) (lf 1237015) (lf 1237015)) (node (lf 11511308765289616048152) (lf 113263388508236) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1843407) (lf 846753699786293260) (lf 1843407) (lf 1843407)) (node (lf 141304359002361) (lf 7969840217733447778360) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 855771900466610318) (lf 1117019159478976517) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 55530505150531) (lf 1008919572671840334) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870068535266394278) (lf 1153029266276384782) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522861))) (node (node (node (lf 1105927) (lf 3457387) (lf 1105927) (lf 1105927)) (node (lf 11745452171) (lf 126451354222620) (lf 11745452171) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 1022418280549646358) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735119) (lf 1153035863883120662) (lf 8523735119) (lf 8523735119))) (node (node (lf 1171471) (lf 11543814188) (lf 1171471) (lf 1171471)) (node (lf 62125695688749) (lf 1008919572671742004) (lf 62125695688749) (lf 62125695688749)) (node (lf 65426780905495) (lf 140754334122032) (lf 65426780905495) (lf 65426780905495)) (node (lf 13872496543863466164312) (lf 1153022670682914852) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972893717) (lf 17046683653) (lf 5972893717) (lf 5972893717)) (node (lf 103916399648923) (lf 138552290541646) (lf 103916399648923) (lf 103916399648923)) (node (lf 2105569) (lf 1153006176397639692) (lf 2105569) (lf 2105569)) (node (lf 3227913) (lf 7969930291925018607676) (lf 3227913) (lf 3227913))) (node (node (lf 11476983971) (lf 426012) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 9298194964217533874272) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 738678302235164692) (lf 66528037642313) (lf 66528037642313)) (lf 3506491))) (node (node (node (lf 335897) (lf 3449251) (lf 335897) (lf 335897)) (node (lf 90673421238059478307602444) (lf 125355869110316) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 131405666967695) (lf 1022435873004388378) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312604388730732592) (lf 1153024869035114522) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2214731789) (lf 1008901982968873006) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 13690830902) (lf 3691421747) (lf 3691421747)) (node (lf 9076770979996205891734) (lf 1022431477373730878) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153058409375531192) (lf 7969840207837843128358) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 12550627467) (lf 1008919575154917454) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810925) (lf 125359358771296) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345375905) (lf 7010609501709550452748) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227925) (lf 1153049061244076102) (lf 3227925) (lf 3227925))) (node (node (lf 1026915284316102788) (lf 136347495350300) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 7047028805) (lf 1022405085738827788) (lf 7047028805) (lf 7047028805)) (node (lf 893003) (lf 846767993437601812) (lf 893003) (lf 893003)) (lf 3211591)))) (node (node (node (node (lf 286731) (lf 3277145) (lf 286731) (lf 286731)) (node (lf 3825541157) (lf 1008918473160097820) (lf 3825541157) (lf 3825541157)) (node (lf 6107521091) (lf 1022420479036063758) (lf 6107521091) (lf 6107521091)) (node (lf 2056395) (lf 140750776483860) (lf 2056395) (lf 2056395))) (node (node (lf 1006739467) (lf 95666437472284) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 8265060175009817395246) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553901350691461298454544) (lf 1022421580024102948) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1728691) (lf 7674674284960909033504) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 12483338298) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730989123407855638) (lf 117660227125306) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9150593986187843141784) (lf 140752723837016) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1720444884832141422) (lf 8560145030894435418160) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1319055) (lf 1026943869269082208) (lf 1319055) (lf 1319055)) (node (lf 1597507) (lf 139654889193596) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 7674593210272011567118) (lf 1892455) (lf 1892455)) (lf 3227941))) (node (node (node (lf 1597579) (lf 3424613) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 136347495645212) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531337228) (lf 124807186710548) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 15906676909) (lf 6936768487716607623190) (lf 15906676909) (lf 15906676909))) (node (node (lf 42334217805837) (lf 125351036682245) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015240155279) (lf 13825065012) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728707) (lf 1044959919260631078) (lf 1728707) (lf 1728707)) (node (lf 7986798679) (lf 8560226086891635212320) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777044238889312262) (lf 15033171975) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 136351858360472) (lf 125358016593996) (lf 136351858360472) (lf 136351858360472)) (node (lf 2089175) (lf 936825693675880460) (lf 2089175) (lf 2089175)) (node (lf 1157564759124410592) (lf 1153025970560024632) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1297054836503805968) (lf 1135043454465704056) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 11953940559313576148996) (lf 1026933972255146062) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454243941) (lf 1153049057485979662) (lf 62129454243941) (lf 62129454243941)) (lf 3260721))) (node (node (node (lf 581639) (lf 3441009) (lf 581639) (lf 581639)) (node (lf 33538393350187) (lf 138546787516444) (lf 33538393350187) (lf 33538393350187)) (node (lf 100949364581849158054887438) (lf 1022431474689376278) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16040911055) (lf 6936696432321592819738) (lf 16040911055) (lf 16040911055))) (node (node (lf 81605370723237347941498886) (lf 94566926204972) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91882494582086001678942224) (lf 7516930100) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14564384967) (lf 1022431476971077688) (lf 14564384967) (lf 14564384967)) (node (lf 141303956299993) (lf 8560226089090658467876) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10805780631) (lf 927853682350473292) (lf 10805780631) (lf 10805780631)) (node (lf 9224227824150620029082) (lf 125358687682646) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272225) (lf 7010483400919983849484) (lf 15101272225) (lf 15101272225)) (node (lf 3195149) (lf 1153049060572987452) (lf 3195149) (lf 3195149))) (node (node (lf 55528894275619) (lf 125351036878876) (lf 55528894275619) (lf 55528894275619)) (node (lf 7896134315035445444742) (lf 1144039658134306916) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807751488355205353373736) (lf 855771894291628052) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3244351))) (node (node (node (lf 1187975) (lf 3375485) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 139649520484396) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893165199) (lf 1022408385615937568) (lf 13893165199) (lf 13893165199)) (node (lf 958515) (lf 1153040262198132762) (lf 958515) (lf 958515))) (node (node (lf 5436088337) (lf 1105972) (lf 5436088337) (lf 5436088337)) (node (lf 12550824099) (lf 15033172022) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348761) (lf 1022431477776384068) (lf 53332287348761) (lf 53332287348761)) (node (lf 1007675) (lf 1153029267886997542) (lf 1007675) (lf 1007675))) (node (node (lf 33537319477275) (lf 113258758275150) (lf 33537319477275) (lf 33537319477275)) (node (lf 139100906021037) (lf 138553498501216) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892579) (lf 1153029266142167052) (lf 1892579) (lf 1892579)) (lf 3162391)) (node (node (lf 88858040197222780681601030) (lf 102260621656092) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512069) (lf 1022418279878557708) (lf 13490512069) (lf 13490512069)) (node (lf 909355) (lf 882802288551657492) (lf 909355) (lf 909355)) (lf 3375437)))) (node (node (node (node (lf 548899) (lf 3440987) (lf 548899) (lf 548899)) (node (lf 7046897705) (lf 1144026463994478620) (lf 7046897705) (lf 7046897705)) (node (lf 13893198019) (lf 936826794463068174) (lf 13893198019) (lf 13893198019)) (node (lf 7584194661) (lf 1153006177068728342) (lf 7584194661) (lf 7584194661))) (node (node (lf 9597722763) (lf 102263641554972) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994347) (lf 927837188266770478) (lf 34637904994347) (lf 34637904994347)) (node (lf 1008921229322191048) (lf 1022435873675477028) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121131061) (lf 7674692299359418548256) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161207443) (lf 13691297868) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813353) (lf 126456320278586) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765696388194831515674) (lf 6493893502061884063756) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14093884496544902529086) (lf 1153029268558086192) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1269911) (lf 1035953267681312868) (lf 1269911) (lf 1269911)) (node (lf 5570617411) (lf 8412724216084984234060) (lf 5570617411) (lf 5570617411)) (node (lf 108203214782563297027211302) (lf 8560081961807954444302) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211559))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 1035951066443415580) (lf 3959808043) (lf 3959808043)) (node (lf 14027432133) (lf 124808529051668) (lf 14027432133) (lf 14027432133)) (node (lf 1957999) (lf 7674674279463350894614) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017453136398098436) (lf 8926396444) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 131404458745999) (lf 15301640244) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728709) (lf 1022420481317765168) (lf 1728709) (lf 1728709)) (node (lf 16712130791) (lf 6936723459416915230756) (lf 16712130791) (lf 16712130791))) (node (node (lf 963853893275631750) (lf 15436128358) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638710399019) (lf 138552156323916) (lf 34638710399019) (lf 34638710399019)) (node (lf 53332287299617) (lf 1153003977374351372) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195139) (lf 1153040264211398712) (lf 3195139) (lf 3195139))) (node (node (lf 10625756950164750401552) (lf 11543085084) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13758963909) (lf 1008923970718351446) (lf 13758963909) (lf 13758963909)) (node (lf 62129454243913) (lf 720660604922314772) (lf 62129454243913) (lf 62129454243913)) (lf 3424567))) (node (node (node (lf 1630343) (lf 3359091) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 837764092583657516) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858300615) (lf 140754333909014) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040714415) (lf 7674566195271317061658) (lf 16040714415) (lf 16040714415))) (node (node (lf 96216999387275) (lf 94565516541959) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524526737) (lf 125351842578484) (lf 97318524526737) (lf 97318524526737)) (node (lf 119311441649815) (lf 1022421581634715708) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956185305) (lf 6936768496512700645414) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14563942553) (lf 1026932871938015237) (lf 14563942553) (lf 14563942553)) (node (lf 1548349) (lf 139652339056726) (lf 1548349) (lf 1548349)) (node (lf 17248821465) (lf 8560009903114404757516) (lf 17248821465) (lf 17248821465)) (node (lf 3326221) (lf 1153040264614051902) (lf 3326221) (lf 3326221))) (node (node (lf 88255274378863047984037892) (lf 102258474139676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 9298276032309361573990) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899561) (lf 1044923081459761172) (lf 136904835899561) (lf 136904835899561)) (lf 3424579))) (node (node (node (lf 1187973) (lf 3473789) (lf 1187973) (lf 1187973)) (node (lf 130304007577765) (lf 1135002771930923054) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 1022421579755667488) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 6936714450018637217824) (lf 811091) (lf 811091))) (node (node (lf 11879456911) (lf 125353251864628) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286613) (lf 16912449590) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691900407449987498008) (lf 140754334285892) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2072701) (lf 1153040263003439142) (lf 2072701) (lf 2072701))) (node (node (lf 18143888187405) (lf 1008923973201428566) (lf 18143888187405) (lf 18143888187405)) (node (lf 16912982188) (lf 136354743648356) (lf 16912982188) (lf 16912982188)) (node (lf 57731139018789) (lf 1044913185855012878) (lf 57731139018789) (lf 57731139018789)) (lf 3293463)) (node (node (lf 127005338427555) (lf 13825064988) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399365) (lf 1022431474018287628) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133264657432618) (lf 846777889042399252) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3490125)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 12416524455) (lf 113257214492700) (lf 12416524455) (lf 12416524455)) (node (lf 44535388921925) (lf 140752723230734) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389501029) (lf 8560009908611962896406) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403045515) (lf 112159112134684) (lf 10403045515) (lf 10403045515)) (node (lf 61026184060967) (lf 1008901981559586862) (lf 61026184060967) (lf 61026184060967)) (node (lf 1008921229322158224) (lf 1022418281623388198) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023543) (lf 7305793446681575456800) (lf 2023543) (lf 2023543))) (node (node (lf 83417800140907063963435012) (lf 14362001413) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279136281) (lf 139650460008506) (lf 66524279136281) (lf 66524279136281)) (node (lf 2072781) (lf 720652908340871180) (lf 2072781) (lf 2072781)) (node (lf 17114783983) (lf 1153040263674527792) (lf 17114783983) (lf 17114783983))) (node (node (lf 12819030159) (lf 1117018060839911524) (lf 12819030159) (lf 12819030159)) (node (lf 13624729795) (lf 9150621000632472748108) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 7969840194643703595022) (lf 128108608413863) (lf 128108608413863)) (lf 3457321))) (node (node (node (lf 565253) (lf 3309929) (lf 565253) (lf 565253)) (node (lf 12550774955) (lf 1035953265466703900) (lf 12550774955) (lf 12550774955)) (node (lf 14027432077) (lf 1022405086409916438) (lf 14027432077) (lf 14027432077)) (node (lf 7584210991) (lf 1153024868766679062) (lf 7584210991) (lf 7584210991))) (node (node (lf 918813498284261508) (lf 138546786828293) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715651726) (lf 16912449588) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48934106587159) (lf 1022431476434206768) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781975) (lf 1153018272636338212) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410071) (lf 16643981319) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550600218) (lf 123159127523406) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 193520556703776) (lf 6936669403027247153164) (lf 193520556703776) (lf 193520556703776)) (node (lf 3514795) (lf 7305793462074738245692) (lf 3514795) (lf 3514795))) (node (node (lf 87650737709102135901454371) (lf 1135001672419213340) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 47834058006599) (lf 1035953265466703962) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454227529) (lf 855768595756695572) (lf 62129454227529) (lf 62129454227529)) (lf 3359035))) (node (node (node (lf 598023) (lf 3252619) (lf 598023) (lf 598023)) (node (lf 90671650296583557193433100) (lf 113261241024556) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 131405666967751) (lf 1022420479841370138) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577312605488510992432) (lf 6936768489915630878746) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1140973581) (lf 11677319173) (lf 1140973581) (lf 1140973581)) (node (lf 97318457409680) (lf 1135033558256894004) (lf 97318457409680) (lf 97318457409680)) (node (lf 16577650887) (lf 140752723607612) (lf 16577650887) (lf 16577650887)) (node (lf 1153058410315186392) (lf 7674674288259443916838) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 50029725442059) (lf 1135019265209892940) (lf 50029725442059) (lf 50029725442059)) (node (lf 33539064438813) (lf 917594) (lf 33539064438813) (lf 33539064438813)) (node (lf 17248821409) (lf 6936768482219049484300) (lf 17248821409) (lf 17248821409)) (node (lf 3260687) (lf 1153035866970128452) (lf 3260687) (lf 3260687))) (node (node (lf 774711505958748292) (lf 6040240156) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5973286983) (lf 1022395190134030348) (lf 5973286983) (lf 5973286983)) (node (lf 9150634525732254580904) (lf 882795691481792532) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3260741))) (node (node (node (lf 1253521) (lf 3383707) (lf 1253521) (lf 1253521)) (node (lf 103915460010125) (lf 117659421818926) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412305) (lf 1022435873407041568) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023651) (lf 1153012774809681952) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 112159112134710) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025198314593337380) (lf 1035951066443415606) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384969) (lf 140752723689542) (lf 14564384969) (lf 14564384969)) (node (lf 1711436586065690684) (lf 1153022671488221232) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10478020867438799912972) (lf 1117010364258517078) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 69823216705583) (lf 136354877866086) (lf 69823216705583) (lf 69823216705583)) (node (lf 130307766132933) (lf 1153006176531857422) (lf 130307766132933) (lf 130307766132933)) (lf 3490077)) (node (node (lf 1035923583082487942) (lf 15301640220) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638077641) (lf 124804099375118) (lf 15638077641) (lf 15638077641)) (node (lf 1941707) (lf 855787287454646292) (lf 1941707) (lf 1941707)) (lf 3457359))))))
set_option maxRecDepth 524288 in
private def p29771 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42266ec81711ab13f4613486129c9f37646ac81711cb1353625285128e231bec7e887108fff214c3ff4d3f8f7e35340b88e4e8f7f05ac0bb8d3e8e031c043df508785e61a42418c6ef046e0dec19d47b585fe20c442987b4a10b0814657505da0ba01b2841c06d20ba02da409c81310fe208429c4837906e219c3fe508190a620c283fc50909751d1e42f874700d941f62479049a09201b2827c06d209e0752417c82f10ce21d2155c2ab03f541ee404876f90d61dba83cc8391031258e22584c312c541de83a8a5b06ba295283ac36106ce2aaa839c06d0e8e217c3d682d0a0e306c4832d0650ee541be185829b14e541b6405876590da1d9282ec74f0e892ede3c281b6974f042c0954b0997762e9c1e08bb6954741745848aa28f6f219c3db506b8d3a216643388590cf9203642f880ca0d31e043acc86b0eb1419e406906590be1e1282fd05f16392c261bd8b08a0c71abc2648fdf0b251d3e436874ea0c3055c080808aa0bf0df457b505d86fa0dfc53b505b87fa1b7a82cc1030115415e3a7886d0ee1415628686e2a0a71404299505180da075c827c78d0e89413627d874980da1d244075049a0921d1a825c80d2093217c400504780a20b0a3c7c85f0f1d411607c808a9037056404547178d561294289881b10521f1c443833f0bde1c5a821c2f105de104a80bc6f30caa405a820c7c90faa207281fc6f30d7619343924fdd8dde0df480c48459fba1c92402c867100917de31e847b0bee21142264fdb8faa1f2241cc853107121f6377837d1fb51c4643e87bf0ceb1bac3888675067540f67c8886ea0771294288503981120b8a81bc87310451fe643f87f89fc315ac7f050358d52190438750018782164a413c827200140ce31480af1f1940c61148332a05f0fec045477b90d61dea816c78720571d240365029844e1782422c84510e61fea3dec81f0f79409e25284caa04b167c2ef4fdd8d060d32423c63b0e1d205642385f68e7b1cf443847418dda21f444087410e7a21bc40a8fdd0bce1bfa811c2450c25408637688272002204c38787410cd221bc37c501f90fe204a800c6ed0a2a144c2f690008e2b1bac38a50198d5a1c4a413c6e910fa22043a0873d10de205480c473f8e7e209a7e6c06d1f9a0c9a80cc5150a26179c33686f8896318ec356870e895f189c80c870e85bf12bc258803685b70b7c04082da8833192437586ad07021c4220bc419082e00da80ec22b0bbd165e2b58596a03710447f950199fca1bfa80bc3870e494056110821b0b0d404e2b7857303f5210e3a088430bed1fde2fb886f10fe210a3d2c7f710521e92808c73f1035403e312900d8dd6402c37c8f8590de1d04409887d1f09402e20586470dd619a4336870f093a1442804c8731029104e20a8413006d127624e8814a00f0dbc3198288a00b16bc2ca50039fc6220a800c6730e1d3ffe2b88573006d3ff6355870e8feb214c3fa4ffb8c3a11ec20280af08553fe632f8ff790e221cc4264ff59ee2212a7f9c6351f753fc620486eb11021cf440a887d0e8221bc37c866d0a213fbe37587109fdb18b43094feb8ada18ac2c34fe981b209141c282be9fcf091415f4fe59fa221f27f1c867106d0cb619685f69fc30f042cb4fdf9072214c40347a981fa0b82152c7170f520a927c4cf890e2d3f7637685110cda1bf27edc2ed06753f662f485f50cc60a642284fd7846e0bb41a1470f8dd61c3a7eac5110856204c43f87ee9fa7204c7e8c87f10dd1ea63d4885311093f3e0fc865103f93f363dd874990921d227e5c39b07a13f26021821b0382078a7e3c101037102f6020827901793f163b2886d0f053ace07381ae9d033acc74082171d0d3ace10982151d213ab67e18eb307d63ab27e1c3ed07d23aba7e0c59f07ea137a2d0c56f0b42184a7dfc1c103c13aa602b839f08220f3a753c56d0ae20eea750c21d04360a2274fce9f07ba0f6c7504e9f9d4e0f8c74f4ea39f7e3aa41ed8ea29f7f0f841f38e9e88d311a41cf83ce9edf11a47b74fbd842a084474082751ce93eee37a823f0c253ee60ac84011f653ede32784110c253eb611d8fac9f6b010414184410181137e02a84de9ce708541088e729f67015410f808a9f63084c1904001801e000410781d489bf07f401a83d289b7137c26d86909f5f0fc422e849e9f5b194415e4fab80ae0fd40454fa99d6a196c7584fa784f20b8a7d2c56f0de61aec3484fa39f3e02fc31a82889f430ffc36c85e09f3f010405e478d90da1e327cdc0551f353e7610d8055038207f27cdc1fd003e022a7ccc055043a07fa7cbc011000e000403683c30e861f9643587e48e031d0443787009f2b1ba43df87c70e821cfc437881b0a26145433685e70e013e4e378862b0e153e4643f87be9f1f3e0c29c449d8e7a220224bc497010612727c6c479080a10aa7c5c4790a7d1f0637587c10f8e1cf439f888110361c3c2f6851484cb18a41324f899efa0cfa2c2c56d0b093e1e3b9885f0eb93e16375864708161c3c33985109f073dc44104f818ada0ee42c64f7f8d36189c1b386fa9efb22047bdc8730f81099605782649ef30ba419d4f7788f214e27bac6eb102620543a0873d10de220437c85e50e1d0cb6439884486570cb4042832a9ee70bb41a04f7190fe21f27b7c39f07ad3db620283c10899176e03f808505c517662ec80890bb5) (ReplayFast.packedGroup 6 0x446e07d8446a233087c0ff51178b5a161a422c5f90c02211288ac0830775444e0aa8330a22301fc25042818502184a887c62f0b1944361748340a217195c3095109847e0d32824c3eb042e1236824848ca20f1a8434990fea20b187c34c86f8a207026c7cf50ef8d6e43ba880c5d1217943fe7ba85110bce17b437c8fe50e1d43f641188210e7a3dc437c85e50e1d43ee7b885110bda1c3a87cd0810af143de01682f2a1eb16b41de85a4a1df17442d285a90bf2194480a90ef03f143ce7f286faa1e307140ef50ef8382161a876c39b079d43ae32686bb07e610042d250e98c9a1aec2d585a50442178a06bc24701ae0afa873c7e70f960eb2872c22103f1438e0e481f8a1c3402428850df86d21bea86ec3ab10c31f4c036481f90ce1b1c40f8860a1b7091416150d98c56161286bc6e108021b8a86ac73d10c5434e11685dca1a31a542d886c8a19f08a419450cd857e0b0412181fca19713244028816a1931ec43a250c7848a0d32721ce4309863d5a862cfd30df5430e39b875aa1831dbc39d50bf8c4a1be285ec62d07721612857c47910b942a634990838c4a3fc4831cfd30df10cfe81e833ea0771ffc40c5019899e143a800c73f0a713fc62528fd9881214427ebc22303cd3f5611585dc9f7b102c2884fa788121452169c7450f620b4a7d1c0f501153de627686c69ee708ac2f047fd8ffa20142644f6d87360f4a6a6c039210517de20285f6974f192c7ec42a58dd60a9243fc6ed1fa921ce2b690a890db15ac83144af8dd212ba38bc6ef0e2d21ae0208fa290cf1abc80048458de62112432c6191fe1217e10b8fbc90bb190c7b6485b886242ba3dfc1790f7d215e3778f7890a7012c5d342ab80aa0aaa428c6eb1a99141e35c850690931bb481d484182a20ca241fc37b1fad20f63759018906703f47d3433f8dde0cfa2bcc5690af1047e01d811e8b2715ac2c941d7807a075a0ecc03d03b1075601e81d4875b00fc1d643ab807e0eaa1d7c03f075d02d601c80b4816300e405840b3807202ca05bc039016d04b6025812c8257012c095412f809604ba094c04b0251048e01d81228197012406540cf8092033a066c0490199034e02480d281a3012406841f1809a07c20f9c04d03e507be02681ee824b00ec09243b1807e0ec20edc03d03b507d602681f4824300ec090482d8dde3dca1e2c04f07890f1e02783c68787013c1e143c9809e0f22389c6eb0e2516562b585948fe321cc3f8482990e620b23a5c87f0e95207e43f88328e73212439c47df90921f7a3cdc8490f351e4642487908ea721243a947eb909220f23d7c8490f5d1d7e424875e8fd321243f547dd90be1f723ccc85f0f311dce42f87728ecf217c3b347d590be1fa20dfc7d5037d1e9e3ea87a68eff20a43bf481590a6205210cc8530431204642988508733219c1cc47e390ce21923d9c8670f651f4e3e987e290071f4c42047ed8fa620423edc7d310051f5e3e987ec8f9b207c41f47b1903e1ec23cec81f0f391e4e40f87928e6f21b439b47cb90da1f6a3cfc86d0f951e5643587cc8f1321ac3ca467d90ba19f23a6c85b0cf91d2e42b867c87331f5c1cc42198f3e08620dfc789037d01b63a6806c8e8b1d2c03647438e8a01b239dc74300d9006639d80188e731ce400c47378e6e00627c4c37f0c921bac0b082371f111f263e487d511123fba802c6390ad6401219dc6ef06750d0e3778342867b1bbc19e43418dde0d0237cc6e90df11bfe37486fe8a2b1bb428a45118dda1442289c6ed0a25145e37685168af715a42bd457d8ad215f222bc05708ad3f3e02a8fce817b03f405e50158ada40527e5c0571f95401e11f90069fd3195c7f450958c8e3ff27b7c0571edd11a602b84689f7f086c7df4fc184423f027dac0ff1f693e861168fa083f301540fc41fb80aa07ea0fec05503f9080602a820087a7015c1e943d780ae0f5a1e8c05707a10f3e02b83ce87ab015c1ea47258de61c920ffc05503fd078602181e086ab1bd41aa40c38082030a05fc041017d072e2b981ca874715c41d140db80a2036a2d5c56f0b5504de02981368183010406040c5808203122c3c56d0b0d162e2b6858a8b5315bc2d445a78ade169a2d2c56f0b49077e02181de83cf010c0f341e38086078a0f2c04303c90eee02283ba869b1bd41a6434f8dea0d3a1a8c6f506a10d4e37a83529eff1ba47bf45898ada16222c6c56d0b191c2e378870aa027010c84a4ea780aa404a6aec0451d4d096612c82551ab9028e05186129df33be432d8ef4a1772e1c54482c714d90e861e9857107421a4285cc691023a42d285bce9b1e9614dc7a650b58c1a182c0548ffea1673b5c77d83091c5d42c6019802b083542be22c85450931115e22b839f07a142b633f86dea157188c0e98260a15315cc30681e305153bb6202847908a136966d2829d1dd9429e730816d1ac542966fe816b1cc5428e35c85010dc5428625684baa13f055c0dc45078a0e139a84ec68321371b7c370909982b20ca225bc4b70d21425e5c083c116a94256039802703c5424e28586de8e031ba438050378ad6191435890928a831504438d03710e1424e0f685948e231ba438850918d32187c37dc6e90df5423e69f8dbc9d831ad480b4eb79d8238941848eb68f47214c3d1508d9d9a381417c8f2aa11705c462c46fd8dd21bf27bcc2371ef1)) (q (ReplayFast.packedGroup 6 0x1763f4880e80b7308460f804f009a36a46c884dd0b3e168c02d86df0dc2135c915405b983e30840268d91009e36a426e85a3244e016c8d98dac80b723ec2ba804d1b22482c6cd8c1f1842013c6d484dd0b46489c2cf8daf0b1e017c02e86c50b9a1fac407902500b604da47dc04d1b22482c6cd804f1b5213742cf8daf1f92362493a8dad0d8a23ea93ac04d1b22307c610804f1b5213742d19227236549be7e4926d09bf18bc2c244dd809a36440278da91842307c93781fd0062072426e84df026d46ce0a991b2a4df01346c88f9d1b12013c6d48089010a49bc6d684d707a600cc09b526f809a364410f8d9b044236bc27486c50dce23ee47d82f91af1016e02d805f029e054c6c38dad24de13ea812c04f1b52016c02f84bd09ae13e46d644e58442409226ec4dd09ca1a4249fc6c5127d49ce3c281b489bf021c04284dea4e3087c0fe526f809e36a429a85371b560fc48d584e1006604dc03f8faea4db07040ef526b81fa3e7a6c5cd8b05420a8c76b4d8b9b160a6c0cd8d929b17066c6c55269843a08ac2d4518b894a462a933c2ef04920d32872c5ab21ca169272dc58d044e16126eec48308fa2a326adce5b1ab605c46ee523b8d2a48ea88dc10322354996080909ea403055490052638d5a3fba930c19d06a5497e22184baa1ff1aac25290fea18b43147f8525d894a3f4a433c56b10cd3f4e37c8fd31f79496e01881f8a3ef08448fb481f8c7a15ac2da881ea4b321dc408865c976f1d1c5db52578b7a1b1a92ac09906a13ede2b78fb6a4a703a416680b10e9e1eaa928cfef0bde0cea927c7e3109d493635f85a4a497089c0f352498ffe1132923cfbd202221e437f5245839a1632921c63b0c36120c32e52418b5a42f291fc6190dfd48f62c184ba905320a442648638b7a15ec43186c8a47716f42bc48639052218a87cd0f910d148e630c86f8a46f1a6c1ae86fa9feb3fd438752359fea1972871c5d521c616aa919c115022e48c63688690a45f0a8c0f7522d81c206ba42ec3d3079e3aa442e522b82a21b54914c137244f045c08a8690a44b104432b91dea4471f5c3b05221a4121cea90fc10b024548762fc8607088d44ae2ee912b0bc5486e22284350c254866177824906a5485e3de876aa42b0f6c1c8812123ba0eaa909c7930fc1484615a91dea41f16440f8520d8c5e161a905c151043e0cba904c76f025115fe01c80eb0e7510e62bf8439077511c62cc847107a1481e2cd84d507a5481607380390096042c3a18765240705dc09052018db20cca8ffc10d02d604828fec7d70ef147ee1c883aaa3f301fc05f42cf8e8a1ec416751f7809a00f40de905103e21e243c5873b0b7e075a3abc3ab0fa61d5a8fac5e123e7021428751f180fe143a8f7c43f094147b607f849ea2af02148ab51eb8252004c0f751e982aa06e28f3c22905c147961fa83d4a3c7055c8ed91e1810606e28efc635227947763e9876ca3b7055c2875051807a16dc2d79050a3b30224040849ea3af040417080850371475607d909e9ff318647fc51d387c21d1a8e8c105093e473e04482e0888310cc2208612a39b083c01e804b027e40aa8e5c1470216130c09651c98a1e1adc34851c7896a1a428e2c46101b5470e08c8099068e05a28e0c7670eb946fe08c8690a37b042c09051bb838a078a8dcc4b30d2146de10d81f88eab01a4032806b03aa1e4c3b58755236b047c00680b0a35f01a4032800f002646ba8d9c4d7026d46c636e832ea35f02c48ac8120a35b04340b88120a357117427083cea353026405f51a7811e033405991a58e9e1d6a067c08f019d468e08a81368cf3133c1e746758dde19c440a87c5110a19d2338c6710cf246867f78f7d9efa0cea8cfc09b233b03fc05f519b8446078a7fccff90df1466620b885ca32f08940f05195827a461c087875d0ee604aa8c9c1bd03b207cc2ba858f0bbd40be022902e986700ec01f8c32a3232afc8c7ca6d06b22c728c6c0d90719462e35284ed0991462607180e11d09461e04980cca30b03bc0728d809e270fa41f18f129bbf00ec01f803d1bbd460e1f48d02a30333ec65685911a19173e3a287cd0b9d45fe86a86fca2fb021c1984f6d87de3db28bdc7e3110545e60de81d4a2ef09d40f0517598760bf464c517386be271a52dca5b06b20d6c4db4a5b94b60d944f543a180ae0e828b8c02f1f3d45be1b489b6a2671ab4899516d8e2a3e0c29f516b966611e45a151698c1a1a428b3c23f06a145967f286fe9f473e8c15f516381f60312819c7650ee1217632786128fdf11e4819885d0ff21fba8b0c2112055457e1c38245202e1a0c1aa515d8d261bf28adc0b122b31d4c3b4515780fe0b828aac24506a9454e204842ca2a340ac40784f8a29f18cc1b7870aa29b19cc2f68510a29718cc38551498d4244ca152c64905490f3632786bf079a16928a3c4010bc545160e9869d0af5450e1ae8856908b2114385514184760a3289fc23b057d44f611d8612a277074c17f51398816192c22a5137868e1a4289ac49d0a2944ce37c8fe50e2544c62f88510a25f025c01b512d8c4e1be2895c6b70b552a863248aa08e2f058438b50df8d36437a862c62521893dd67ba8826a253400c81b51278ad61ac442c512584960d42891c3690d361bf23a5c74b10dd40b681681aea2431d1c3ae511f8d2642fa88ec6110519) (ReplayFast.packedGroup 6 0x4b46306856d0ae60a3414484431aba02240f152cf831e0b0a570cae115b930a69678c2f05ea30a2967c2f705f23232966cc7318ea0bdc61352cb8ab64a1a8bec56f0ada08b48be85dea59310fc05f52c7853a270a944c56d0ade4a244ea52c58422082c64352c387d60f9c677504f837a413a960d2c102f205bc61252c1985e05ac62f52bf8a3e46a250aca150e852f1607380ef17ed28ee5e28a3aa36b1d948da4a158eca0492509c56d0ade31d46408be7184e31f463c817d084a285450985b114210cce31981d10c1a4a6c144828f045215b42b892a70666056477c844307754af6495928707fa12ea95dc03b007e30c2958d2b117e205dc61752b182f24ac295cc02300de02fa95bc76902454ad668185371a194ace04b80da9d433a840fe52b182f62f825b3c65b16cd49ee1f9927aa55f30e429b8c36a55b31e40b58c60a55731f40b58c64984730d42618c22a553293468852a7810e022419952a58b5e2e1283dc12b20f613d2951c5af16fd4a862da85bd147d2b862d78ae0a53f16c456d4a4d926a293294ec31b13b1074628d81d0a53715b42b98bbc978b15b42b78a370b6228d25e1cbc3178216f45e24bc38b6216d45e152998d824a5e2b6856f0bb14a566678ccb084a2fba949c31b15dd4a4601580bea51f2c2462c89c715560584559528b88c20f42944c9d10b62273a942c57718f124d62b789350b6a2802939c13d025547be3ef8774a0b705641995025809e012c6264ceb8cfe1a2c2b7857109ce23be22e83d083a3074438386c10ade15b42ec8d1111de15b42b78b7d0b622dd249ac56d0ade291c2d88a4091df15b42b785b50b7a2dca448c56f0ae607f20e8c63303a21c1c9398ceb112224d482d863324e61c1c675889106de23bc0209289113123be3839053126a4a34319927319d6074433f90250dc623bc8f78a0319ea326c28f89f509064a1461b50558bea145a477c70724e619fc675893520a6409461e928f251623bc82a808aa51f18cc0e8870719d649cc448893520a6409461e928d0c1a08ac8f7828b190605ac9458abb0a3e2ab405f848301323192946c56d0ae6089c0f1528b8ada15bc2ee822719360be466a51ef8c1a15b42b785dd1faa47bc828c2270515409636e8ef98d1612ea49ac63324e61c1c675889103a219fc306856d0ade093437086df204a0224039807b0406087c114822520a64a048f78c83193633d46888577126a2dd45b989ff035606b482881bd1df23272944c90f003a006c0b4892702c23164612817717c94a0e2528512a04b49cc383867f213533ae383863300ee409464187070106414c6758cf4a0a7147c6ae4ceb83a21c1c2b685730102078c3199283193601dc81292731a1e30f467589c713fe0be42bb8cd50dba3442675c08303a21c1c3198077204a4a0c687927b187a49cc301860b02d631ac675819b08ea414a942c56d138e27fc17c8577199e1b74681528380ee020407f810510e5416e82d84011a1d49f62c8865b148d49ee2b78571099e0f4a5b3c29d059d22465b3927c911f223c448808a9a1f343c6838537190549e621b83f7077549ce383856d0ade17645bf8b77170a16bc6884ceb8cfe180c5ddc19d0e492d9e03b8079037129362b6856f1493290c52685af14912bf6298852f07fa47c424f492f8ada15bc4e989d10b5e273a495c3f701fe10ec25042eb9ef60cf20f5c56d0ade01d403985dc83a32db457e870724f209e45dd82eb0c6619fc301860d0ada15bc0e886e121ae177411082bb2505074655a827904fe24b412681eb0ade2da42b68b67125e24ac5b585af03a2416c94341d18ada15bc68886dd21a60f646758c71191232fc66080ef03a2052c3a3927299d733ac63e8c9519ce3404076927a99d703c46418ceb1936343c93dc37f03a2052c864d0c9059949e633f927917760bac319927b251224c49425289925a15b42b7808110e63f545b38b6916d62a0c2d7837f19d14a1693d82eb177624b4306856f0ae618cc9449281250a4a0e33f86e117760bac1109282a5030564045822925014a2633f856f0ae642b4371822d250b07ec941c56f16d22a0c577837f03da328a93ec67f03d6427c371527b977619fc2b6856f0c6649ec16a9284a4f7180c306856d05163f2415d4bbb8cfe18342b6856f0ae618cc93d928324fa2eec0f1828b250b3f5484d52838e1a0dbc1c6928324f6180c305928501b211d4943c0ff23dd4a162b785710a5a0f4a941d27b0e1a19fc345856f0ae20f4429981a30a02139a5ddc3790c1a18cc5dd82d525030894145527f8bba426a93ec70d06de0e3293dc67f24f3021c044832921ad416e33f83ff20b549de3c4873a977b08940f14bbb8cfe1b8c37082eb06ae0204113909f13fa2ad45848c3d05d205ac19e90a30f8e2d645a6901110a12c266398c6d05f2309a175c36f162507ae81291e8837f08d40f581cf05d606fa57ec36f162627f493b81610e0e19fc301856f0ae615c45848bbd0e4a0e2c298852f15fa080454d8bbb07ae07b46534b09977a15bc298852f161149de5b6867f0c062dc43938725033a31aa93ac22d065148ae2b6856f010e02142ee50258102040407d88729b1302040dc4d7d903a3f6c19e4c218816145247dc3ff0fd7041424f47498c761a847f744e587ea139202dc04b00b635f226ec74909e9017e2fc8601057d))) (q (q (ReplayFast.packedGroup 6 0x472e1c891cb23de0eba369c15708cd1676012801d006200ac16f8ded00ce3bec10b8f0b041e3aec1048ed70406078c2c184bb03fa4cdc0338efb041e3aec10b8f0b0b063c0c2ba8025003a00c401582df04123b5c0358cb71976163c2cf859d0ba23c14348839102320ebc72f87d90fa61f943b683c723fe12f48ed8e8280cf019c78582111d7600c410181df03c618bc1058ed703f208ec14690bd005647e41944067804a0074018802b05be080c6f680671e0a4ddc76b82051d764de491e81e280cf009400e803100560b7c9aa8e2f04064de478484c30976080c9bc8f09004a0074018802b05be01ac0338109196e32ec19586c10da613e4348880b02321d9472f812123fe4d8c7415371872201ac0339371243e15d43b487df075d4dee2c781fca6e3130c0358067243e1d8c3b4876d0fca1f7c3f684f509f21b049b8432f8da60cba9bcc15923614dde2cf81fca6eb14dc78383f108ba0f3a9b9c1f91dad4dc6035820307220f0c1e383ab0b1e11e42ef83ff1e0d4dbe0b8934aa6db0fd41e9536b82b210049b4d3370a1d4d9e0ef84df03c54d9636d8f0ca6c705c46af80fb26c3110c05f535fa6ba357a9aac20326aa210477d5059804a00741fb9058a6bb10749adc0fb017d4d561018031196e32ec10482171dae3c2c9aa81fca6b305ac7415357823e3f167e281aea6ab1674913533da67a364a9a9c0fb1f3d4d4620e8425269f02fc6af534d81d61094059534b812202ca838c13d20e204aa9a4c22d01154d1e212934589723c0a9a1c13f042e04a4192c32526831ef43bb528982764bac944533f811e037c066533d85663c0299dc0e1034a364a99cc3f3079d4cde2a68f0ca66b025c07980bea667026443551d3809e474a998c01d004a022a997c01b0046022a8dac74f2369485e90b8124a65b01fc0408328a657012c816467987fa117433c5329801a02ca993c6b90d6e0f4a992c04f072243722adc3ff0ab61282991c5db0476455a990c22d0bbd4c7e32785a6a3ff050c8ff531d823605a298dc09b013a184a98cc03b036e1e0c3c287650e8e002409053178b060eea98ac2a3019549b610d926ca627112c0665311853a032a1b6c03b06d94c3e01d814707d20db2986c3910b220f12985c27b05b54c260798f9e88cf010407d808a88b7116c2338612a60f0ff42b084a0a60b0f6c1c883c326070eac3e587e6a6030e2c0fc42b18d261bea154c2a90562184a97fc3d901061f648fd841d017d4bf6261812aa5f7043417c811e84cf095c05a425f84be17a413350678362419c27a52f9807a050402583ed22c14bde107830706414bd61ea83d7010600bc06d52f388de0f3a978c205037a0762977c22d044a161a976c4ad0a0212ea975d03302414ba63f4902b000a0f0a050c0a10552036a973c1b11f8a0482972c3ef08de43b2971c2ad03f600b406d52df807e0f9481552d38126032a3dfc7bf1a3a05bc693433385120a3c07e80be83a318cc0e883330056147c306856d0ae64b4405f808101fa4b4a394c4c318a50cce28f83330cfe15b42b88729251e0fe41fd808701120ca437252b9813e3ffa394c63303a21c2c19987270e521a2c96f92b90db612ea96bcc670a6e319295cc60d25ae19fc301860b0ade15c4372850b0a020f4c96892b925963ffc04b84750a654b8661489c6a5bf1a2c36b84baa5bb014403782c305c130a66148c8b19920bf461652db81c2306296cc3d925962b7296ac65b18f94b1634583a509754b0e17b8145023d4afe09d9289821604a2842c56d0ade2ddc5ba8ad78b6a2dca56ac56d0ade2b5456c85b515ad2b769618cf307c6340a509d2c5210a326242fc2fd22f11e7e0a5814318710db6815876902410cce0e8824d0dee0ccc42f9297257e4a2496a8a1302922b745268cc301da4b641b6879f0f0606ba96cc2f718754b560e892c0a513074495f885f2582074419992d504ea4a5c5098a4d2512337296ac63303a24b46306828f1aba0a3295fc1d10c1a18cc96892bf051e088c14652bfa5a2020495f52d18ada18cc0e8860d0ae64b4496c80fd25a94b6695f863303a215b4306857325a94b5e0218041051d4b560f1828ea5a318342b6857325a54a2664c82f5138d466e073901d812202c256eca4d19b9284e5268cd290bf15b42b7885f14264074199863303a21c2c56e8557142618346ae828f01fa427c640851f25a135762b685732335284e2b6863303a22b743858557066618342b9828d05124a340f18081010a147c8d481b918e631d46408c59184e05cc17b928890bf15c42b6863303a22b746ae83330e1618342b9808910be284c969c1e30511284e1fe84010112020c2ab856d0ae6478464092d122ee284a968cc7518e618341478c6d23520bd462c8c2702e64a2242fcadd07fa0fcc20083d9011215c42b6863303a2357438585570666182c2b9841d088e078c8f08c7918f62c2463683911902093442f857703b6484c1d651e1810e478277cc0f101c630626aec3f9251d2b76199863303a215b42b785730ae23be4968928f0112357415585710ada4a3c1f783fb0112021c041856f0ae6146c0dc8c7318fe32046378c7b03c630a4362859115b94a3e28f83ba9abb18cc0e88ef925a218342b685731aba466c1474d5d8d1a18340e8834d0c660ccc77c92d104ea03f422191a91aba021c28d81b9251d) (ReplayFast.packedGroup 6 0x364a12ecd5f015a04246f681210ed21d4c3b1876f101604c475d803b00ce00ac012801d006200cc65a8cb719760db41ec8f130ab64c3c1f283df1e0a0b7c26d92270d2238bc08c8e5f26ee024476b80b1037a097439c8407084e1fcc1cc84a70255136e65b8cbb0d06166c26d83d28ab737b4056880b0212019c1b68f09268a00cc1ed83e30ab63c121d4c41d07b215d41d483bb1e053c4e405810900ce0db41ec81210ed61ef43b48753004a00740198cb7197602cc048808f1cbe364c089811b023238bc3488f131e12481c78283dd1e0e03e404581591df60be497b81991e013c4e084806706da0f640908033261e4dfc7838f0508c2166c1e8486b88021b4a24ac0ff087e467c43540ad82623aec6f6803b00ce042401584950b3a38bc09d80ad1d0605ac0bb8e5f1abe046c08c8f131e12471478291cb24660fa41f28f071e0610dc8ce52338276012c01d8067021200cc8158769101e1dd4091927305f212f477d937509f64806360832aa397037407791a9087e3c1a8e2c04b07be130c97e87750ef240ac3f681ad09e93c4e741813b009600ec0338109005632dc65d923109723c0c7898f0507b6471405f807f01ba40ac99b87750a1e12f493951c587b6107421f932501de3c1a789ccb7197600cc26ad2070d2102b66f684950b3a38bc09d81311d7600ec0338cb719763c4c72f811b023247146af80ad266203740818f0723963c2491885590a1e4d1c25c86911e0613541f193251e09472e0818f0701ba04ec025803b00ce04241f4902b0ed2048c17c8efb24023c32056cded026212542ce8e2f238a357c09d804b1d7600ec0338109006201fc0ab81551e123bec17c81230ed21e4405691791dae4dfc9bb8f04815b019c056902b25be0fa47818f07052310dc2ae84a0850f0a1c3008290a38b04ec75d8067021200ac012803108ce03ec7cf815510d6093477d823b05f2048c3b4879122f24dca789c59d1c5e04ec033802b004a05c46af846701f63e7c05f843f26c6055c0aa824d083a3c1c7818efb1e260be490f87690f221f7c0ea80170755167601281131cbe05ac0b88e831abe053c233449581060f641fa83ff08020fec7828f071e123c0c0a384951c5e044c19793591cbd12562008f09028e0fd478283d902124df42ce432f8076019c01581131cbe05c46af8187017e364c20e9232826337b401d8067005600941978e2f0226397c24a81311d06053c8e291cb02e2357c23380fb030e02fc21f936307ea364c20e8f071e063c14919c0e52649472e6f6832f1c5e471440581311d06053c24a8067021200ac012801d25fe0db478180dd01163eac1ff8f051e0e4854075841d269d471665b8cbb028e05148d8cf091df648cc91384d926d5202e01891b08fb3013c1b64131865e38bc012801d10161f6478383ff0262022a8d8c04f009a3c149bb8ed68fb30cbc71781131cbe37b4077885d1e12054c20087d890bb03bc0b58143021214dc973480b9bda0cbc71781131cbe05ac0a1849500ce0424019808301ba0db402780491e0a364c27092f28fb337b41978e2f0226397c0b58143092a019c0848cb7197648cc99b836d0a1e013c26b8f04892b0cbc7178115022e00cc65b8cbb07b24dc478292ff1e060f941f18f091e0e054c26b933107a60f3c24a91c8865f00cc8e58f0525fe3c0c19783e507c63c242adc6791e0d11c60ab810326610cbe8e58f051bda04ec025803b00ce0cbc238807f01ba1cec3b791b10a0911c609d804b0076019c00e80331f56156c3ba84712055156e0ac850587ea049c0848033099e0f4c2cf90b3025111c60ab8e8307ea03bc0708f071b2611841e78505093d0cbe8e58f0525fe3c0c1fa8ded00623c249bc857503be0cbc77d84710b0215d41fa813b009600ec0338109005600cc65b8cbb0ab60ec43ec87cb0fa61dbc40587430eda487c8e2826f017e217425e812d063613e28e2cd5f051a03ac06f823b1e0e47146c9455b8056107405f8d5f084a3c1c2ad8f0c88e304ec025803b00ce042401280dd0e7601b4815836d0ede1fb43e987690762487c9c28e8302ee357c07f8f07025214dc18d84fa865f00c40ef857507ea04ec025803b00ce0424012847100da0db43e983b1083a4e0c03f93851d0605ac19781191cbd4e1603f84670206357c2128f06865f32dc65d816b1cbe046c1978690a70704ec033802b003a3eac05f81551abe4814741447187ea00740198cb7197603747d581551d06039c07780e11abe3c1c6c9826f08c211c491ec4410935472e6f6803126e2472c784923d270304ec08480310722078c2ba83af26fa1f629bfc1090ec64df63b792fca3974dc48e58ded0062100497f8f03267a4df40f1533d824e009400e803101ba022c0ac81571df642cc741830703f2038499e537d8aea0e4409d804b0076019c03687d3075d4dc61ed92ff1e05472e6f6813b009600ec03391cb1e12100497f8f0307224dc403687d326f215d41d753798062078a9b8c025003a037404581571d06039c07780e11abe3c1c6c9854b08ca47b29aad1fd078d4bfe01891f8a39700c48e5923d9e0647e62c181e28b3b04ec025806700560ffc1fd8f071e0615fc97f8d5e80cf00c4101806b26aa38bc0338efb041e085c75d8f0b0b3a0fd420083fb1e0a3c247818ded26e20c5c8e5c1e30aea472a8f7cf870251)) (q (ReplayFast.packedGroup 6 0x3c0c02487569e27034442e814f1b1602b478581311e120fb40348ded00ce04240158025003a0db4090804f0092001c00587691e0a364c3a987df01ea022c1f78f03269a4d7c1d5485d81a2044c72f81311e1237b47418f1310ba3c1a789cded01a2044c72f8e8302d6362c06880ad1e1604c478483ed00d237b4033810900660db40278f0507e246aa6c5c0d110d706846c9880b81c21fce0c58e8287330fc423083ce856b138412e40d1815a3c2c0988f0907da01a46f68067021200cc717804b01a20db41cc84bd09863c1412ec25d07e20ad4783439982420e643b1455b824241b427c42919e020c1c77d40d19c5e012c0568f0b02623c241f680691bda00ec033803101a23c14261855b1d061fcc781829101ba03ec07a810323a61cec6af8d931e0e1d743f2844b019e0f24149859126e51fce0988f09015a3c2c1f680691bda4e049bf8ebb243e0be477d846782aa0ca2148c4671e0e0fdc1484467815a3c2c0988f0900d2119c6f64779a6c2357a233c3ed00ce119a2adcf0b1e120fb42ad40d19c5e00ac068808307e20fbc7838f0326a21de415ac0ef056a3a0a3bcc1311e1237b402580ad1e160fb4034803b00ce00c43abc7430f960ec42ba857703c63aea233c04b0076119c3ab8e8288cf03bc2334757809600ec15a859b8e760e663b78852856b03941cc40d19c5e012c0568f0b02623c241f680691bda034425e855b056a3a0a2adc03b00ce00ac0b581770a9e397c6af8f072396119e29b84dc856b034425e8e2f009602b478581311e120fb40348ded0076019c0848025003a04ac3ba877920561fb406e808b02aa3bec36284f881a338bc0688033009602b478581311e120fb40348ded0076019c3ba902b04bb0f3c22e92f31e0e03946c940d180660f3c2248e2f009602b478581311e120fb40348ded0076019c0848031025211749798f071b26039439d8759230e034472f829303f23b5c185819d1e0104c603480ad1e1637b401d8067021200c401981311d06097478283f3056a3c1c07783eb08ce1674717804b0e761d643b7812b025212f41e783d30892193c2ad81f90526034406c8d928ab742cc2d381590daa4da2233c0ad1e160ad478383eb02623a0c077825d1e0a0fcc0348ded0076019c01984cf079e11242338e2f0226397c23784f79b260124238d121230d119e07780670212012c1b642b584ba3c14019867884bb04c47418069015a3c2c6f68067021200ac02783e108e23c1c1fe854f056a38bc0a9825d26610ad60158ded02623a0c2388f070a9e0ff403480ad1e16019c0848025003a00c465b8cbb08ce0374073933d01c2022c6af81291b2605643bb87711df61e743b2811f05f23aec7da81df04de116c95982930ab60ad427b455b87fa48f2233c1311d0611c4783802b1bda119c2a7c1771abe141607f92c889ef3b5c2c881f489cb3c3426dc6cf244d11c60568f0b1bda00ec034806702623a0c07791d30eba00c4233816b1cbe066c0ce8d931e02112c068829303f2362a233c04f00ce02b478583e100d237b401d8131205a3a0a098c069015a3c2c6f6803b00ce11c478381311e0a06140c78e5f1b260394049844b23a60ace3ae80cc826304c4717804b015a3c2c2388f0707d6055c0348ded0076019c012801d006632dc65d83f308ce022c6af80dd20561da48d68e5f023604641f98157099e0aca098c157006632dc65d8117022a04c478283f309ae0ace1e9854f239104c60568f0b08e23c1c03481311bd9097606e836c8263044c72f803b00ce04c40c38d9301ca474c3ae918680d337b409c8069028604ec0a381451d0638bc7848efb0226397c12e8d5f02e2024426d8f0309ca3c141c882b31e0e11c61fe847089cb32dc65d83f3077f0efc91344db822a32dc65d83f9238e0efe36a84d926d10ace2128757269909766f6813b1c5e051c78481431d0601a409c80ad1e1600ac012803108ce0fcc1fc83fd1e0a3c0c783839102624d749818391261a0f149bd8ed68263112c0d08d92815b37b4012825d015a050c0a38e8310d63c22056c25d101602b40988ebb1bda00ec0338109004a007426d84e51e121004159808b26d2037407980ff097a364c78392eb10a638bc08984d71cbe3c1404983dd22424c4a159c401101600ec03381090062054c0ac8e2f1df60be408f87630ed21dac3ac876f0f121e443de850525ee3c1478084f70ab64cf40fc902b05260acc6c980d1077e214a2adc109023e48243b144f79dae42cc8c944e589b6097440580ad1bda019c084801d02421d8c3b487890fbe13dc2ad841d08863c0c1f292df23f60ec41d58f050aea005c1fa8fab09ca177c76b858f03e207cc149859b1d0603840778d931e0e1184959459b829e0554859455b9bda02b4405825d252213de033810901ba03fc9878f0689b71b0405681311d7637b4033810902421dac3de84db1e121b7477d82f9064d136e05681091bda04843b687ed0d820974019855b1e060fec26d84fb09ee0f7c1f484bd1e0a3c1c9b6843b0ba20eea26dc55b1e06097440580ad1bda019c084853509b64c3c4958f0689b713a426d825c8ab737b40568109024213a43b4825d1016019c96f84db81ba00ac012801d006202fc16f925e894f135c9b4425d9bda32dc65d825d0276051c0a291b11c5d09766af825d01ce037c7418399831e) (ReplayFast.packedGroup 6 0x13ea405c03f0fba1d1c00583aa8fe703f408c4755a35e1d523bcc2f902491d5e08181b88e9b03fc21f91a88e9743a42ec46798bf2182414440a78206427a052c0a7014a184a2bed31d0d2113de053841a88bf166422f83d089cb0e6c33c44d9838246da263c465094f03e424c44958caa0e2c3924471880a109a1dfcff70cc50ea686f82e70e950cf61f883d0865f461c08791ee8583020c8f842b98582182415c42b59ffe0e6c34882ef006d0ace43b90810af906ce1ad833c823302647cf41178c3248da060c0b9048202a2056c3c10b6221b2034c10b2511019e09d91bc804b32dc65d8069011202140128e2f018212f40338f0909ca4da2033c06707be02b47824067823200947178ded00ce042408b8f05009e06cc435836c836700947178ded0226397c0b587f2822f030425e8119004a38bc6f6803b0226397c034808900ce00cc1e78449022e06cc27b425d8e8e0aca0d9c03300d2022406084bd25e5045e0198025056a38ba060c119004a38bc6f6803b00d2019c084803303663c1405680c11e160884113822d1dae3aec77d804d05f2048c19787688183045c781825d01823c240d98f05015a04640128e2f1bda00ec0348067021200cc090855b0ed21b1477d821f1dae0134197c2b5205509760128e2f1bda044c72f8069010200ac0b88778822f03040128e2f074a045c25d41158d8a0be456540c183663c140128e2f00d202140448033196e32ec26b9369264e489a056c0251c5e04540348085011200cc65b8cbb015a3c2c1f683e71e123c0c26b9369264e471a056c033004a38bc08b8115015a3c1c03281191bda044c72f80690102019c084802b0442089c1168ed71d763bec17c825d1e12048c3b487530f2245e4978824d07524dbc1f28d5f1e0610ec060425d804a38bc08a811700d202140448cb7197648c425341b3804a38bc08a811700d202140448cb7197606cc1ef83e11e123c2c918936909b2489a0d9c119004a38bc6f681131cbe01a4040802b03663b5c10d825d02d605c47418d5f26c61254781832f1e0d09760128e2f1bda00ec033804f023201a40d98ed704363aec10f8efb0226397c97d876910d640aa0d9c1b304ba364a17dc24d03c9097601281a11c5d06ce0128e2f1016009471781131cbe024c02781191bda00ec03387470eba4c540d18f00823300947178ded00d202140448cb71976051c0a28f09077e3bea012c757036601a404484bd010a04647849369004a1b3c78640259e263bec0d984bd00d2022404281191e124da4360812700ce04240128221044e42cc75d8ded05f20c8c90487b8804b01a40198089036612f40128d8b04363aec01e83cf08923c2c08c8f090096019c33c825d25e60bec7838d931cbe0fac23840259e163c4c77d81b3097a01a4044808502323c249b486c10102019c0848f0507c2009410d8ebb0dc237b42a682f902461da43b591cd0f7a0c8c1838f0103724cec74142fb996e32ec08d40259e0a32dc65d85a902363c2c76b85911e26049c8598e5f0366131c2628f131df612f40348089010a04647849369024e00ac012801d006232e465a86e11bda153416f811d05ca2bfc4f18aa902d60bec29e873f0e993c4e0d984bd00d2022404281191e124d949b44d8b879e4c7c1e9411b823646fa08cc1b3097a01a4044803309863c141e7846d07a6046410f822d0b4e4c9c19545a3811e362a08cc1b309863c140198069011212f41e7845d1e0e0fa4033804b04ba3c4c72f8ded007640ac3ba811902360f4c0938109196e32ec09490b30b461a42789c1b309863c140198069011212f41e7845d1e0e0fa49798d9308920974025812700ce04248c3875d0ee61d1c094803d1d76089410d90b28a9f159c0dc41b38a9e06cc7898e829f0318b47c04f139e26159c7864f1380d236260428d889b17037c059454f9e0e153c3abc13b1bd9153e2a78dec8b3709bc309454f8076012c034806702121d5c2a7885320561dc41f587651e16089c1168ebb1df60be4091454f81ca364c0d9818f1d0506ce0258067006604f40d98e5f023604646f6803b0a9e3c1c07780ad0b351d5e3ba88528a9f37b409e81090056153c97592728b3b0f9c81541b3821249cc3b787810b3a364c3ab8d8b1e0e3c4c23280e71abe04f47da81b2a0b306f40f74fb58a6a01a40408089087e1262789cd8b1e0e012c09e810924e61dd43ab859d1b261dc43a7806900ce41c429a8f131e0600fc81583db1e0a11848ec4f138a6a01a4040808908ca126420e843b2696357a6c5c04b027a042493987750eae019c07790710a6e3c249a2885d807e0f8c815459d8b3a1d5e0b58dec8b3b03848ca8449021249cc3ba875f0ee21f2c3a7813d009601a4040808900ce00cc83885350b3a3c141e784cf1e1214dc96f8f071e0610dc24c459d8a6a024c040808902623c1c24c841d0166357c21d8f0307220f6c1d544d587e6022a098c093262502b61ec83eb07ba3c2c0568f0481a305b401c80ef027a4caa056ccb719760fa426a8f0880d3019c084802b004a00746f6803b015a3c2c03481311e120fb406881131cbe362c42e814f0b3a3c1c081905901163c0c1f88f05009e4c941b6841d02e24d3a2cec85d1b1603440898e5f015a3c2c0988f0907da01a46f6803b00ce00ac0188f130b3a05c40418d5f26b6061c9b0841d1b26)))) (q (q (q (ReplayFast.packedGroup 6 0x18f423e865ca30b0e942d690d890630bb44184fdd96f616f45c447c1846e0cea33ec63d08fa46120ebc1d71fb90c3e41786f883af0c3c0eb86a706fa22047bd90090a3e1f044db89f513f63fc433e89f90a5a27da3e0c37d05da4e243e08a6283af075c18786330a361b0438693a38e661c2a7d3c1611f4d0c3e9d1830f06ba0d8c4e353a5a20a27fa9d1ca0716c60bb4353837d0f814e861cd83baa0ab3dec8049054a73f1d9c033539d86362afa967c191259d4e4e33b8fd8a70711f433152e98906186c33152418c8e4ba283dc14120f506ce0b081b2a32b07048ca51f9a48240da780c69723f11f060b087c11e01495e34a9256972311f42418b909587120c56150f38de24e4a33ec64721e619f49c188848cfb19f48794f01868617bc2fa8f00a70719dc9c145ed8bda281a444c657227d21f627685388be70fb43a345ed82c22d8a2f5cfdb11121f1c80884a51fde17b428b430f8d4e1a4c43e42eb8b6a219a0ebc1d70d2e0baa0ebc35706fa0bb435385f30fc61edc3d991a1066a0bac18d91f906020bfc2f586cb061e0c34105810b027606f42768371049a075c09542eb86ae0df41768ab31fba271c440816105d5075e3bb879d0f2607c486881d68bd70d5c353837d05da17ac2f987e30f6e1ecc18d91f906021b2c187810b02760fb425f907aa73717bc7f75399879a2df29cbc233272d43ce3238fee90fb0bb41be8e5f0df621f487953978c761f229cac3bd0899098e1b28231058e098a879ce5f21e521f643785ef1f2221f29c9c65722794e467c88856a49b194492648298b7a20a29c7c7b305fd4e368989238a717014c02881a6a7130d7c789538784661f2287ac4050cba43d4226513190ea21bc42c901f22614e161ff8498a0ab41541a153838dde08cc974c40525d116560f68594a7031a84423537f90a212747fe537d8c763ff29bcc56f0bb234428d0c37f0c9208dc8d053778c921c3a9bac0c705854dce325840510854c4e2059312825f419409753718c120a329b5c6470e1d4da63208596a6cb21e4891433f867e1bf29b1c23706812f062de8bc0a34f185c40a4ac7843a469a562cac715892b4e0e28690958f2b4c23d8ac6a6bf073417f45eb8dd617aa3e1ca3d220a28d233ec49d1f7917ce3e185f28bd717ac33e88591fb617ce44192508bd717cc2f5535da082145a9adc21d05b14d661b98f2aa39f020c8e75325a64a0d529a8c4310c254d3e2088446a69b1c740d352fd814a4bf269cc17d1a714d1e1c390c6a68b19342d2513d8c66074489e4f478e0e3d1a981d30302554cf64088824a67718ac2c65337808a010c2c6532b80de00da993c7f5084d4c9611f8376a63f0ddc1a8531987d61d1a98bc245070a0d4235bc6b70b494c4e3258814a61b015402b85aa8f3707bc3cd87748d47102421545958c7216d43518594a61317b421545898c5a1622843c033006a421a238c47b08e14c0e39c8774a5ff15ac3218814876b00d41da9232a5fb046c0b451858c2e16f432e4829a30a20a432e52fb8c9a1aec2d352f78bfe184414752f3808601041434263815e18a413152eb810a01fc16c52e98c5220521cec39d08354b9e1c3824506a12f5e2de8bd6a2ab0e1c8aa48638c2e218a971c17902f634c296ed31b017d0cce1998099051d4b4611582e0a59303f406252b38c7e197a948c6b70b4d4a260bd8d228797015c1e58036a4c7087c0fd525584560b8a5e6c5b5179948f68728607074548ee08282e2a46f396c2f08584a467163472d81dea45b09141c28354a1c33ff425290e11101489e04c80c2a427210c425457b8c3e1a642bd520f847e0a22903c23121551e86310856903a608c41b288430f420992902c3f5079d480e016823d0665450e061809b24a91e9e1b38231058e3dfc85587a710f543ce8798feea07b48dc81e9142a3f716bc81b51f986361a9c36451f582864c628ccc56f233147c60a192e68ab7051c2ad51ef87b64c928e5c07325b9472602792e8a1c71a0c871481f8d5e207a2fbc61b0bed21fe204887e8f931ab43e4486d87da21b28e3c13d25ed471609e9204a37f05249164671880247d22f5c5eb0ce121ce2fd88729e270bb478951bd8c76498a435c3ed10d51de60a28778a36f051497d413181ca04c2133c0e904cd46c60729312a35f0f9c98651ab82824bf242fc20510bd06fe2b481bea34f03dc971519f8286480a8cec0df234d466e105920ea2e70d648b9516f86ce45ba868c6a321a109d607e8274a32b089c8fc443987fe10e222fc3f508bd030620a80c0a3270fec98b518984424dda8bcc20522f1461630b923aa2ef17ec968512182da466a433c64310cd033e06f80cea1db088c8bb50b381ca4622840c0f12309214e09d885285570874155483f8dde20fa419c229106541c604b9308814303dc050405b8092016a836c0f325653f2e1f790ec88af0fc422b4fbf87de3f2a7dac0431f7d1f261be87c910f93c4e119837d06753c160b085149e0741041a04f018a2a3b5e24e8fee9cbf17942f491a0903708a440d4275844609d41714d938456178a6afc0ff018932ee1f38577017e3e7c20e824d0762484c5654cb987e211741ea405d80ba13d22d4c6bf0b5100c60188136996b012c0a0874695ff16140f04acb841615dc0de81d6814703dc06d80a1014521b610b814d829a1d1a435c14d0d8a) (ReplayFast.packedGroup 6 0xccc0e8851f20fe0d7c12d8b1f0d9a2fea83fc1d114dd0cce68794110e5a3374504860d0d1a17ec398917d06a6157c28c8c810666489c0bd8bfa8e5b1a2c383872d20fe1cc2a09cd1119ea15dc64d5285a50a3202a08cd0f0ada344467a8c9b0aee2deaa07c16502ce3ffa0bfc17f17194ee63118a8aa2fb2c7c9dc8b8ea05f1a2c83f4d0f83d64f8c116922b205e45f4345907f1a1d5036306868d24c20e32311c62315f1502e2b6856f07fe434aa04cb1f06f62be2687cb71280a45f436e868b097645f436c856d0dba343c1ff8571086e0eeaa02c56d0ade50148695407820647a2a02c08323d1500e07e932f1f3d422e845940182ee05b461253d78ada15cc9eb53ff992a2fa42128c90a7f315b42b7822d27f14ff692f83baa7f72fc466c842519b54fe61fd85dea7ef2f9c638825718d94cae2b9857100ee4caa158c2b10d914fd611081faa117422c61353f380f601dc16c443b88760eea9f8c56f0ae2135c1e953ef8a320eea942d28518d90c3e1878578a7db074c53753eb9936331412b8bfca7d3326c66a82f918794f9e1108ea6a7cb19fc345868d0d0a06240c190b8a7c715b42b793e1810602042ee4bcd8ade2f325ecc56d0ade2dec2d78b8297a72a2c1638a6e979b2f342de85af17b12f362b6856f179a2f4a9efc65b19894f7633f86e10dca4f6e2a68730a7b315b42b9827327af088c0f052d599024b54638505d98f22fcc63080e7028641729eac00d233d4ae608992b89f47180c3068fa31d4d4f4e37193d1880217729e7c3fd093d4f361ff866ea797039c0a18177035d381e7038df5054235e29e4c40908162c9a822c3fd2089488630c900ca00740d48019220a78f2a041638a62a78b3c7476882571ae54c96992834ea1830f9c86053c3a15e20dc43353c1894a441a9cdcd731cda05c470953758c8e43428d3c64d0d764c32886c36924a125be31781dd240525b64b7896d006d420e383873489ab015c26a41b385d206ca413d01f104d41560f493748cd319243344d6782ee359a2f5c69b21050d0e25285eb20aa0d0c440939a9fdf0fc41e94fe18d5e3f827bec16122191fde2b491a68e2315a430f87f721211c0643786fe885f1c041a04429885e179c214466f8ade15b42ef46698e2219a43378f7c8cd33fbc3348710a37b0df48de52518c321bea902c6ad24a147f62d585a7073e481288bc22703c10926177824906a93f863218fe0a04f1c1488b865e8c4b189486f44c9813200da181c4c9204e0f1418191fd025102b632180aca77f16f42d88b7ca77b01347ee53bb9fee4e227bcc6a51ef14ee61b18a08a6b73c5c2bb8ebea1ab03dc156935a82ff05fc57c42b1a1aa0ac292bc37f07022b8a87dd01f21f5127624e936a94b30d7c52c517b8d424e048bd9256a76b1ab457a53b38c761c52929c5c124a54e3e30f8fd2a6af050c9ab4ed79dae21428f5c40b23d52a6631e863f15312f462da85af17a14d7e1f983d2a0c71894339866920c63f629acc10105c54d268ac8066a6130ffc9a451eb8c8e4382885c63b21c121fe31480af10fd43e623e86190a7221c437c50d18d421c3a850c4b92439413e33686f89fbb08148274fa78ee61e648f5482f811e032a416c2790fe51dfe1fc804500a203dc40d477da1a216c487c4739843a0b0a0bfc17f15811b36061922704960d4a0bfc17f171e147c0bf8b8f0d9a146c5b846cd8d820cac18d817f171e116458f8535167228243608b890e66120c8a78f3514de357c0578d648c4707b45c145958a3e2ce2242c3650c4510b639c877d02c505fe0bf8a08863f3dfc1b381d3271e21d20bfc6930dee116458f86f50d822e24396861902fe10b4537823f0c6a1be418f8877169220e47db8b830b6a16549b4922515150c7e5c486190d261be443a87b310ee20445c4842d14de05fc30c831f271220b2216c36b08591206122910a885b2e2430c86930df621d43f1817f0d9a16b485e8fdc82ff2e2430c8693167242fc43b87f50f4620440bf8b7109061204537836b015e10ac217842d0bea0e942d68fdd04ca07342c54481905e2ce20bfc17f167110b6984865c82ff14d45c48693217e21dc3d187f50c32252c4a393b916ca20bc537836b015e10b421583a5090a12040bf85ad1fba196c2c581cd04bd05fe34990bf10f21dfc43a87e30d4e1b1c364817f063a420c26e482f8d2642fc43a87e30f660c7c366cf0115810c7e34985ad1fba18bc9d98ac10b0e0b9c1b4935e82ff1a9c18f86cd0296051c0bf44fd89fa42823e3c4a51f7915ee2bd882f2209116622c86c10e5a1f1a416c51916e11f1e0eb8b8f14120d8c19a93b326b111660eb8a0908b229bc1af82330a3e2d9459c8161105a1f1c8088fa690630584610445983ae282422c87c72022147c5b28fa7167111669da851b03ae1b044188a8b0a3e0cac9d98b3916e21b045c4873309063cd424b845921e54ed60eb93b514114ee62048b64a6b30cac9ac505da0ba44829bcc10b06d94da62b69378876b18b41da51bf82de46fa910c6a926d144f6378913ca28b15949324bbd838a2ef23dac04d24410ea634d83a8856b015c15a46238c4645140e987b4a76f050c1b64bcf8b622f3a9dac35b15814ece18d8ac0a7630ff424c53458d764d129d7c35d138d4eb60bb919ca75718ac99b53a980fe12629d3c617249f16f492b924f2713)) (q (ReplayFast.packedGroup 6 0x5cc08f813b1082312a1d0c0170eca014494d8c9108ce31e40a183a10082025c7ff810917a6336417e8179023d0e8601d8cff194a005c3c682d1253632441028187009a119c63c81430e8e1e145f981771d650b46677856d0ae603c407280eb197a304c5f98bd321da2f6466c8c91049a217a0c3c3d905a1005e67f803b194a01340c38c4b02762bd44778743002e1f9c6774017802e0a4c6528187189604ec57a803b009a23bc3a180dd021632841d08bf301d2479c65e4ca18ee20ff41f88ca319e1005e6528187189604ec57a803b009a23bc3a187e7002e33ba3f3c0f101de32f43adcc7908cf08a423340178eb62fcc0c388ef189632943cb87e707420ff41f883ff19e233b467984c32336164400b83c68743061c6258771021619fc34686850ade32846788ceb0742328e8d58cec9943152c94348ef8ade15c41ec82d114f2327467983e111de33b264ec22d0dba4f3253cc3d90cfe1a34342856f19e20f7c6758a7885a315b42b782d119dd1d6e3ad8c9d191e304a64ecc9d034a338a64ecca5030e312c3b8830b257d323e06f882e85a30fa456e8cf10dba4c820c3c1870346338a0c3cca5030e0a4c1cb829b182632f407b91e6830f32943d58c8f197a081c0c38cef01e233d416887b98ada15bc32d87b919e5061e67a8ca5191e32f4103804d007615bc7d08cf3185632743a180ed01c6061a64ec14318f2159ca034c8f84522102643c0ef01ca061e63c818718252bd61058af519e5154e2a98cf498930134105874295eb15b42b78cf50f731b642ec46239826188c41791c1023d07be6188947194a15bc0f78d5d03da324417c89d08d6307bc358830915ea312a358c7b9253233cc67a86c50d612bd60c4818719c60e5c60947b999ea1ee418a867f15ea451437247b9820207bc14992d08d63451467841ef8ada15bc6ae81ef0612312c62487b918f235740f7830519c630c464882f9028a4aec104804d0ada15bc5388ab715720abc60980e120563f743dd824d064e1ac462dc5b119e531261ec8c2b1faa33ca615c3d9282a0f84607d3f119d91ee66ae81ef0f130c1467183090312312a0f7cc31028a082464881bd05f207bc3c487b906412f6e13f907097b3025c9354bd3812e02f25e6d3d927ae3364126817b016129e61d08cec92970b0c4a382be8c47188c625810b1861188e0cb8c61021a30c22cbc37d14f10e5e2b7857305260a8c1008ca4871b03840768c0a866716c495241bf8c0618341cb4195871a06541bc8a8b066606fa1cbc05100aa0b0a199c6030c1a15bc7ce8d5d057506fe0df839715f20654306856d0bf615bc2b98333060a188c6468ca11d42165a311c623037e0dca199c1bf072e188c19983731991188e1c68a8b12921cb21c6caf9032a0de4306868d06f62c7c4a68949281e0d521acc65f1fee49420dfc57303a215b40f2819515f206fc199867f02fe165c37085ad06b106fe0df8707032a0de4306868d069a2c7a1accc8b19320c142628c86837f07442b6857303ca29bc560859706b21c1c646419595f206fc31181950ada2dec5c7861f058a0d5c848887710222e242b78b8317b20e324a3c56f0ae621ee10e81fc8e5b251c02a86030c1a0e148238946837f06fc31186030c1a1cb415e84c5129605fa396c1bf0e5a069443d494b86664f724a3c68d282121ee301860d0576131467441bf837e2a2a0cfc19f02391ac69f192548c8b055c2ac8fc68c4715cc0e8856d03ca188c2cb8c8e8c4706fc31183851515188e0ca81d106e113162b78573044207f20cac1bf098a065466b459795824fb45bd43198f0206ba0cacac1066615bc0ca8ca11f3a30a20cac33319920c641848c49032a06240cf8c5f18ea303c07092d30eb21e0496081ae898b0e5c0e88ac114de0d94504439795822e3c1b48a08871b18e432f41bf8ade15cc1498201037e0e349dc8ca2837f0a4c306868d098a0d541cb856f0ae608043118c5b1412165c637818d1812024c0df82da8b2f05ac61544c5929a2524a074397852615bc9dc8bd2837f15bc5c186b10c8a251c4a5856d16f615cc149820118b62f6c1998c9f03a22f345c78ac110ee21d443d869905ce06fc18c88390f6e0c4c8938597021e13141cb930297a715bc5c186b10c8a05fc2b68b7b0ae60a4c1008bdb066619fc5e981d1179a2e3c560887710ea1a6417388390f6e0c4c89390370b2e13142d68b570a021b925e9c56f052615cc1008bcf19392f362b68b7b03a22e3c5048ac10c3e437a199cd0f06662f4c5e6850921592f365e68d1097ab021c044832897a7151c1994bcf97a62e22199c333179e2f542b6857107de4a3a5eac33319fe343c2b78bd528420fdc1fc8b83283a460429b8b70a8430ccc8298bce97ab2f3c1998bd520a5507e0aa8329010247a25eacbcf03a20ccc67f8d0f0ade020c04483f705c647a4a0b92d517a95076a0d8cf8a82f505c63d4bcf866612e468787311a2242b45e6cbcd0ada15bc5c28bcf17a9460e8c183ed07d634028c1d1831a1949e62b6857124f1506e6818591195550660aa8fc6a82f31bc2c88c80996332c468842b38c3e1a641599104a82b0f9c1f68cf0a4e332449788ca499ff15bc2b99270996332c42c88cfea823503c916507f80561412199d29b06651cb65ec8b888d9b08a491d433397122f645048d0f19325044346872d19ba) (ReplayFast.packedGroup 6 0x3ec301860d0ade15cc0dc8085029e07f46258ca5057641ba0f7c19f030e05c40bb8c6118f2060c00b819f030e07640b88c6102ee31e40f78ca5197a332c301860d19c60aec14d830514e507be301860d0ade15cc0c18181057e08020ecc19f030e005c665856f0ae607645f9817703de31e20ecc017199615bc2b981d903df1ac443d8ca483b3067c0c38c79255a05e44168cd8833f005c6658213041e32f46ae8c90830f061c6778017199605140cf8c4b021607645f981db023e1da40ea87910559076e00b8ccb0ada15cc17c82f71922336413f81e483b3067c625810b0096061c67780171996051401d8bdd0ada15cc07581d5023e0be417b8c911aba3f2494681e5197a32946798add049a0744184865b1a9a2c0c1678b0708420a7c14a871083ab042c0258cef002e332c0a2803b0ade15c43b187690ede40ac1ec8add07ba33b41e984bd025a0c242628ca4833f061c67780171996051401d856f00a6067c0ed87bb0ed2321c1688c1300921d0c3c6839719220be48db811f18c2042400981d503b20e845f98257197a27440f783232532316a1d0c5730ae201042644397830e33bc643819f05a2304c00b8d5d197a01246658145007615b42b98fc9251a07946528cf3049a2d9a168c18719de321c0ed8769033e014c00b8ccb028a00ec2b6857305a232f41d08c9100864ae4630810d023e0bdc7e4928d03ca33646528cf3049a09fc6248bf30e9e0e5a1d0c1db0ed20b4465e818719de321c0cf8053002e332c0a2803b05f246dc08f8c610012004c95c874300821e345f9825703a90b4600b8ccb1aba32448db819318c1076e0c38cef0f22076c156c0f101ca0b4465e8c13194a081610e82ad1d4d076e01d818719de067c00b8ccb028a40ac0268ca5002e332c2b68fc919220be4449419f87b20fa41ee8c0f19e1061e0c38c61021a005c6658145033e047c3b2878303b631e41028cbd01da06ba102c0171aba061c630810d199605140cf811f0ed61ef43b48791040a15bc1939299128e33cc93885bd253d076e00b8ccb03b61ac44a38ca483b70e84648818718c2043400b8ccb028a067c08f87690ea632f40ed8bf304ae0e5a0edc1db08cf10fc6af41db874232440c38c61021a005c6658145033e047c3b587bd0ed21e44102856f049a076c8bc8ca513a2119c2628cf288cf005c66581450b620c9a1d0c18718c2043400b8ccb028a067c08f876b0f7a15b46ae8fc9197a32943c48fb0872f024407480b0833f061c6308017199608140a2803b0cfe1a2c34686850ada15bc2b9857105f20bdc6488cd9008635740f1928d202607947e4827f197a0224679824d194a2fcc074804d203a1d443a391d3185633b494590b8830f005c665856d0ae6067c63c8103072e0be464881e3251a02142a78186872f067c63c874d17e60e8400b8ccb028a066c609818319c60e5c31143a181be15720cfc19f01c214720cfc017199605140cf81ae840b15b42b78203042e33cc1ff85dc833f005c66587850f0e1ebc0cf8c91002e332c6ae8cbd0426051401d856d0ade15cc2b8928d03ca3f240f18cf3049a329404491d3059a33b414e83d108c2304a0cfc7830eca1de20c3c67f19e61b845264017840a32f42b38c7901da119c0a1819f030e005c30685fb0e9a2fcc1d091b52536324414582fd19b20ddc3838cf48acf061c0818566840b061c082820508ce31e42b3c1550372159c67a4467833e061c0bb874d17e508160cf80170eca15b42b9820517e6010404c90ed105a324466c82fd08ce31e40a1811f0212042c7ff8053189508160cf820501ce037c63c855d8302304a102c19f002e1d3c10280b1011e14760cd8c12840b061c12686cc833f005c3a78c61033e2fcc0b8851d040a32f228ec0e907424072102c75b18c2067c5f98187002e1d3c890824d07421b3465e419f840a061c28e929b192215740cf8211281633ca2aec1870aba32746798c2b11dd157607f804119e2505453c83df19e60544676822d1f55081602682048a3b061c07f855d23d1067e630810d002e1d9463c92ad0286047c94d8c9105fa33640cf88331979067e63c814318c200ec07687470eba067c60992d3053a081667f8ca4833f0104345868d0ae615c40288097006e068408e4187802e1e3401d868b0d1a15cc2b88cef030e33fc652804d05a2081465e82070a3a31e40a187e719c61ee414e8c1300a2210457a8041012e067c01b4af59082147467f8ca5040a32f4103804d030e00ec5f983a120b921061028cbd19fe329401d804d002e1e3416882070a3a31e40a18cef030e1f9c67187b9053a066460947b999de1ee40c390728fcf081c026829b20e61ee63dc8cf48a3b14740aa8553037114761028cbd19fe329400b878d05a21d3c07d80f517e6304c1d0808f016205c40c28c60874315b42b9824d04ae465c6484205840a1d6a16cc549037108161d08c1305b22fcc04780170f1a33fc65282d1009a061c677874f0076050c5e681771922168c10287470f0a1d74066847903610b661d08c130452005c3c68cff194a0b4402681870076180c306856d0ae643b407e8c91040a1f9c13c882d05b2318414982c30126147463c81430e8e1d74065451d82aa06e48b183850a3a0dd23f3c5730ada43b4648822919fe329400b878d0eca336417e885f049a49ac04c8c61021a))) (q (q (ReplayFast.packedGroup 6 0x13222ddc10d0fb116ce4d383331339011e023856d0b6616c42dd888b00d916ce023856d0ade265c44685c500d9168e1f4848b209613d2246c56d0ade177221dc0ed01ce2fb2155c04f009a329a0c4c14b029233420c1c0ef25b5053e686872919f9051e2b6856f173a2e7c2de8b9a8153051c0c780a8820315bc56a82ab066616f456d40a9802e02a42d18147031204042af856d0ae210ec054814717fe2f7c0b88185180504062af927909722ffc022868b0ada15c48f086950776305492f8183182204040a781551802303418380688203306460e856f0372020403781011f46302c93e8c08876f043c83d4189802e02a42d181470b6612e41fd855d18161c44606856d0ae216b402286030c1a0edc947818318220afc9f38c0905360c1453b81d914e9060e2af818903064f94246854e8b67063c0a3c5a30152005c602814707f6157438892790b651c4636c93f88b67005c2d180a9180a15b40a383fb0ade17746398c7d184e0514110822718de31b458485b3097231fa2d9c04d18e203c4613803b09d20fa41db85b31fb9051e93c8c8118fa0fac61386b117ce03ac3ad8711028a051c639877f18fd1c463888c6d040a31bc0268c81042200f402287430eca1dac8d68c588ed7081463780510ae615c404f92b9006e30fc08487b50616066463b475b98fa1ac45f380eb184e32041f5871118da084402880450c1a17ec96a93f70516235c3ad92b9187e159c0be8c750e0e0dda3adcbe7211626ea3a9cc7718da08146378109184e1a2c306868d187e0474185882d241231d41a687630f160bf442f811f06be2a92388cc81253631cc93c867f097231fc37286c51aba4b545c246b188864cd22d1c0a90b46320a2d9c56d0ae6093488b93f68b47063c60f42d38ada15c41fd93ee855715bc5708ad4837f0fbc9f740a9802e02a415581bf05a50b6630b8828837f005c06380450cfe1a2c34686850316061424682d9037e01c485c448d8cfe1a2c346868500de03ec85c41bf8c1a1a342b784491f7e06140c8835509721a2c33f818b09ce031c022868505b242e403a8073116a225c0df88a7111e22541e0837b19c910ee22191e107750c3e681844b19f90b4e2b784491f7e31ec225848c855702a400b82ab05a631ec2b6857107de0eec2b78f6d09c230fc221841d17ce168c3a8939f184d0b4e00b9279018e005c022867f0d161a34342856f05a60c3c02b8f6d24f613841db843a861f031c301860b0ada11d450d860b0c06031c23a801705a6005c1fd85ad20a60c3a169c2d9018e1a5461a803b19fa182c301847505a60394024856d0ae21ac41dd83f919f6051c1f5856d0ade287450d85af0b66478429a907c8d632fd401d82d307d6182c30180c708ea0394024856d0ade10742d184b9143a286c3a88cfb0b66051c3a34695808a19fc345868d0d0a15b42b7857100ae0fbc7b683bb24f6138492f843b830a42e2169c68b0ada15bc2b88cf907de3db41dd927b09c210746278c3724be019c5fb87690ea6168a155c0a9002e0b4c246843b24f2340c1f0860b077a180c06384750c1a15bc1558ce70d2a251ca0e8cab05860a8c54a469599ce340c06386030c1a15b42b78cbf057e0a845498a950b5e2a5a155cc370c16180c06384750ade15cc34a82ab283a287234acd030092031c65f8ef9042a159c0c48c4e8c472ed41998bb08acf04ec9bc443b8ada15c41fd83bb083a10ec3a885a30c4510ee2b6857107f60eec20e919d0ace10ec34a4623a4f2188a34ac7670ada0fec2b785dd21a6089c5f78be90ef22f82311c56d0ae20fec1dd856788862fda2aec56d0ade3f520a6c3df0299123693c8c7c861f076451142d38152182c1de8603018e11dc23a89f68153005c18780a918b2123421d8c7d01ca01242b685710972110c63f83b7184e0eec7e18147190200ec0b9808318ea0314126827f04f231c473992d505a512368458be681530c3c24680a88aa734449ef8d068153005c063860b0c1a02a4022867f0d161a3434285490316047485c932b0a9f01c40dc451d8316139a264c0450d161a342b780571eda42d4270811c891b005c16cc4430ada15c41dd808701f60b6221dc56d0ae20fdc21d44218ac6029a0ecc69903b10e862b685710132110c88a9360872f014c08983a0861f005c93c8185002e12e406380170c06182c2b7830f08ea14b47b6430f98fa31fc18780170cfe1a2c2b6856f1f7e31ec22583970742044c2738c3f09862e845d183b71902505c2d88ba519fe1b921dbc68b0ada15c41fd93fc872f15bc00b8fbf18f631fc613856d0ae22f9c0be8c75072e0eec20e8be718fa0fa4613814701ca00ec1db8c27007615b42b78fd50bba434c110822718de31b458493f727790ede0478c7d08960fa4072804919020edc96a93d918da08442bf875923610ede2b6856f175e2ecc2d9848c872f0edc64183398a8e0c8e3838520861f31f463f80c70c06182c0298057059e30fc23a896318f50b468d280b0859f19fc345805300ae139a156c30b11b90a7e028912e83df0a2c1bb41db87fa143a00bc0171861076630f830e83ab15b42b78bc2833f1a5430f877c830f0ce418589d6824715bc2b88fee802f067c0c3829f255a07bc5f98c790e9a076465e80ed002e332c0ed8145032e312c08581d502450a7e2a981d9197a064467181ef17e6) (ReplayFast.packedGroup 6 0x2a400b92790ada15c400283fb0776110c5e2841d05a615bc4588a35115e14dc6678bf7042606fc1ef84eb19f2062451241b18152005c93c856d0ae200141fd83bb08862f1420e928f05a615bc46188bf147a14dc6678bf7042606fc1ef84eb19f228b40c4c52d1f7d051e2628004808f4a6c6444005800a062494d8cff142500160028c3901521e7c0c481b1008e005c93c8d0101de460c0868c67028e0e845fc4147800a02a400b92790f3e30e468080ef036200ec6868cfb23a61e140a381b68363051c054801724f2001468080ef230615b42b785711f7e0fbc22483bb0a321074221879f1872122c5fc83c902ee20044568746828f001400b9279230602a42b7814717f206c47b684e118a2471495741b18312051c0028bf9002e49e48c18047036106fe00b927901521e7c957874302ee1d3c059800d06d906c6054801724f23404077879f255e47140868c51032e4b5a0a3c0a9002e49e40028d0101de06248c1856d0ae2110c3cf92af0776020c1f78047021a46a496b4005802e49e405484c90152001429b8189002e49e48c182fb008e052c2b68571028e00ec3a1806d0e9e1d943eb87ed03620eec04185b3021a13e496b86c1037e46a45fb41bf99f2467c8e28015189e0f1c905941c8363005c93c80a90a6e10742218bf702ee4f5405941478152001400b9279255d02363a1874f0b4500160c4801724f2460c17d8047037e02a40a58005083a051c04683c90e8e13743c281d517c2308c0cb940103610756023814b0792413426e810d03aa24d40bb8bf50986065c5f141d58d822f94a008a4c811b005c93c918303120bec2b8856d000a10740a381d50776020c02381bf0152052c18a86030c160e8499a80bf08ea0234159803b021a1d1c6318c030eba46c2159c14b0ada30d46128bff089604c43ae8761101a1d1c3ed84f509f600f44b4848f09821b0c43141d5808e02a40a5801724f216cc61b803b09b9051e00b92790152060c99a8bc4800b005c93c80a90992005c93c9183031206fc17d8005008e02a40a5814705660f240ea87430e9e168c61a9279186e3094225819b17fd075602380a902960f2403687db0fda200c0ea42b3802e49e42218c37186a112c99a8bfe828f005c93c9183031206fc17d8005008e02a40a5803b00da1d1c3ed87ed10061e142dd81d50886137482685b30d8212442da814683ab02a40a5801724f215bc5fb8bf50922112c32d8bdf17fa2fb42a380f704520b8c10282e109ea075412681d117d60a4c1e091f70b9a0acc5e345bb815206de0bb81b68b4705b49a543c9807600e45f0404799fe0aaa002c0a90296005c93c80450ada0f242d185b3091620043ed8767101a13ec0238005186a00ec8ff806d18c6012481292b9182900163ea91d3000a0f142d8898d0a32255a2d9c0a90296005c93c8cf9009e130c627819718ca30dc086c16b0219168e00b92790152132606e8183178a025c9b043c9829613d440487e5099203bc076818319f232fc1e482052835132627a880f0b46472467c42fb802e49e4054856d0ade15c47df83ef1eda11241dd84bd083a110c28c84c9178a0bea264c0170ada15c41f783bb088649e40548537255e16ec5fb42fb829613d42d187ed17ee30dc01c8177115a01b20dfc0a90296005c93c856d0ade15c468192b501de06fc7df83ef1eda11241dd84bd083a168a0dfc0a90296005c93c92b5037e2fec17d8d0301de460c67e804f00722eda0dfccfd009e02a400b92791a0603bc95a814b230630ec01d86948313005c93c9183015215b42b88189099206fc2d98d0d1a062fec95a80ef088630ec1dd803b07de33f4027869589ba1d0c0a78765072e47fc63445b3802e13240df80a9031249e48c1856d0ae216cc6688ccf17de30b429b80ef088600ec1dd83ef199a013c26e874309861d9462391ff072e31722d9c01724f216cc26481bf0cfe1b94054818923061ac400b927901521c446808c3917f203bc1d086950e864b5c3b291fe8e23005c93c80a903521b143888537255e2fdc22183a1266a4aac96b8183021b04341b64711802e49e4054869516da03bc0c18519266a2fda2d9c67f0dca15b42b7803b18721b142d946b1802e13240df867f0dca012449f8bf90d62306a34ac0a9002e1d0c03687650fda21ac61c8bf923fe0e8463344c98c1a15b42fd856f0ae6080c2648215042e08441058cb31916327c0f093d91d411326101856f0ae6334c10481fd195d06fe26480a901ce005c93c9183037e0bec8fa8c3a85f702a40bb8c3a837f02a40df82fb02ee30b217dc01724f206fc26480a901ce00e433f86e50312460c34a8ccd009e2eda0dfc4c9015219fc3728189002e49e48c182fb187202a40738039002e15b42b886c516da06fc826804f18690bee26480a901ce00e433f86e50312005c93c918302ee1a5417d86c511762eda17dc2fb19f51a562b6857107de0eec28c8a3a899302a40c4801724f2460c2b792b5255e1324668821705f633ec7b684e1238a314217dc217015205dc07380390ada15cc02791d30e861d443b2919f0ef2003464b82fb01611326054801724f24ad4957817701ce00e40c491830a6e333c10b84c90b7633e402787430eca019c0cb8c4e8b7702a400b856f1eda13848e28c4e899302a40bb801724f2039c055856f25ae16ec67c8fbf08de)) (q (ReplayFast.packedGroup 6 0x1a4c30c82b124723fe443a825701d2083416687e30f5a1eac364878f0e9e000405a42b18d260bf417c82b0853f15a48354111929214c408841f380f2011403e81f2822314a41698043053e250c17d84ad022225fc4b889890f8e404443c9105133e3e042904111853e250c34982fb095a010c181896712c22594854894f1f020442181c29f12861a4c17d84ad00860cf44bb8983060642a47c08954867b0a7c4a182fb0946011434980430222162c2c685ad0c2a1be47e993bb130d0bee1698079008a01f417d84ba860725dc4c18967131e12949c741118a5e04444b5897909da43e44cc41118dd215a4882887510de21e440287e3203e1cfc19e896112ca13b435284a51ef2462c42484cb0a7a1b2c42c85c30b620e5409e811106050cf630f892124ba249a17dc52f0a1d0a7e9d582d3053e260c4c48965130a14bc4ba84ed0d4a4e9c4c3429fa7560b4c32a86f300f201dc00e801b0042011403e852f0716143c1e784bb0a3e128c34786810d1606e420d8495227a1c1c38190e9218e184c0b4822f015a0bec4508913119605841af829e85f71bb42058fbd0c7a206480f87f71042263c4cf8979172221f2056c01d0036007c0108991170a25b44bd8999134613b405642d3808a4bb435a84950a6214a43938043008a24844938919125a24e44a184a50c321f1c7e988190d32204449993890b5a162a168c6150c3e186499b8998855f1294923429f8082423a0f9c6810d7a143c25d41ef9cea0bf474541d98a261454252840912a106de6be85128333349c6e6816d1b79061e04780df05a220ba0c1c3ef2741048e0b282f12459047e7e7913f03f10456072885c819341940d740618de21bd41b9405d85f2380a00cc05d00c2011c00c8c3f01ba48ac0dc405d8032017406e80050ada15cc62980c9189e03940788c01188a025c10290ed188632ec62040c980c2011c00c8c3f00ba10fc8b181d10a4101860238019187e157c62a40198032037400283a50d1612ec0ab80598ab206e200cc05d008e1a2c3468061003231f40728c05023a045200cc04700c23164087801920fe017200cc04718b201742b68573022a3014071809318e243b40ec8c6d128e0bec002804718f60e44640805900c600fc6379417037a006439b87d70f2e46bc06481f080c3011c0308c7d0e9a0172030c05d008e01842b6857301ca03c46028c71022a43b40cc8752822b01042b98571053d017602e8065a58a001202ec11501d6017468380eb008e31f40749145197d017606e805d213e0ff402e811501be011c06e8c0508ca127a02ec11500ba152c075804718fa1594683405d822a03ac023867f0d160174273852303de048a02ec115008e047c0c1806500ba154461f40658aa231fa02ec53501d2037c023806100ca00142a88c0518e231ec0ec82050722130ca0b805d078d060e08a80eb008e048e2a48c7c823f045406f80eb0ade15c409183d708de306208ac11517ea011c5f3927b031e2f7c0728bf702460fc46754115808e2f9c08a818f17bd04565f1804717ce037407280e317ee2fb42a8811f037207645fd8be10cfe021c0aa815719d635745f786e517f204545f4411f81ca2fdc0718bed008e2f9c2a884c324ca2fe2023c04701ce060c5f18065178a03845ef81b7040a2fac0ec8bfb05a62fd42c8811f000a0e4402880dd0ade2f840c384c317f20ff440d8d5d17de2fa417c83091551061e9aa8852823f00142b6856f0086047c4ca4183808e039c07081a117bd047e2bb8be8808f06dc077804703062f4c1028cdb1956047c0f981a1030d07ce2b9856d21da325461b885f049a1fca0c3c0ef008e313c0db8183040a32ac5e98cdb0c1a1a34632835302de06940c38ce6823f03bc0238573036e15b48768c950306081465580510082025c7ff810917a6018406e860d0d1a1e2c3c88769023e313c0f98ce7055e066406d853106a6463208fccdb072e4b0461b82fd023d07ce030830b2411011e0db894701c2011c0f982fb182a00140db81d9183a15cc2b690ed180e15dc03280631812164419e92010b9a20ec3c686cd049a2b2a19ecc1b183a19fc2b6856f0dca30343628bc883e7038402382fb182a00140db81d9183a15cc2b690ed180e15dc02080dd0ade0ff40f98c01128e30242c88997103630341848b0083e70ff400280e1008e0bec60a8391036e076460e85730ada43b460385770082019406e805302a6206c0458c0d043a30242c881f30fc20eba0f9c1bd00ca018c3ce87930f9a07cc978831b0b990bee22e81ee85a711840f742b38d5a0bb41a141ef8ade15c419e41d987fe15720eac391078506fe3cd8128836f03b4077838d087632fc023c0970a09005e10a82170422011c6594005802e12e4002418981ce051e8ff91590b4502a61ee902a800b005c00283fb0ade15b47ea8017000a0fec2b6856f21a6051c054801724f215b42b8800507f60eec2218bc5083a4a3c16985ad0c0618342b781891a0230e45fc8cd1195a330401d8177042601340db81bf07ba33ec7df846f18360af496341b7946a076451e4189802e00141fd80a90ada15c41dd8443251e18342fd81892562123411381ee83632fdc0bb8c368313005c93c800505a616b4054856d0362076451a8189036d06c62b8856d002e00141fd928f05a649e40548a3d036206de29b8cbe8313) (q (ReplayFast.packedGroup 6 0x7e497d401d8846000400f802100fa007432686bb21ca14c429783ce803b1c24383800100ee01ec170807d00f24eac2ef801f090a007417981f90846146c37880410042010c28f81f309420dc40e8828b0d22182430884a3095a1c946c581a508ea02b49d5893d12660c0c48b448586de01e49d5848b127a24cc49b889911da23f446386970b620b9c18d8484891701ec000801f03f201e421193ab00fa193435d85e30b4d01e603c84230d6a1c9c9d5807b00fa0e2481f927e88cb1a7489d407988461c9c35a807b00f20ca4371801f003a0bcc37884b306e20744348405d80ba3ca417e8dfa8877000403b804300f6093416381d305ba3af2211c11112910c0e20e851b275601dc03d807d0b7a178c2508302879307b47f04397a13a1a42088c343022224e41e488c7058e4eac499800100ee01ec170804311da074c1cb8ebb06ca22621cbc357072d0f261a18111000201dc03d82e10c920104021863325e6401c1458357121e08bc3e488fc878f05c473043a185d246821cbd3ab049a000402193f311da24cc0e98ebb0e0e3afa088c1111285017617a805c808b010c0228588852f0d7414b438d800201dc020804300f618d411f82e105150a5e1bf83c682230a5c088886f1ee224e41e48846852f04444378f7112724df420c8901022221bc7b88939008a4bb49c0890a8223044449c80432472441434d88f11f0223da088c43b022221dc1d090be822301dc03e8111127210742508041071a120c37b870d08761cac6b980451ebe108c0218ed11a0a18ec1cb86190dd6000440888150cba198c2d685770b16267c47482970e9110ee1c689390c760e5c9be8001008a4bb421d4397890618640008043008a221444088110e7a197433183970dfe16b416283570b164bcc47482c711a50e360888045071a2db497688ab08ca220439e862511e91196088848b12ed0e36088800111ce24e4349923910de3dc420c89048223044428c89168223119449c86190c760e3416892390d32261408888a9119e0dac37f438d871a42fc34d88f289174df449c446590de3dc449c863b071a11947fe897488cb21bc7b889390c760004168843b91ca106448043c98002011435086ab11d64bb447243c7846e19a21d0c6930d3623e21a1c00111c10a7e173829e867b211c171cfe52471094e300844683b318ec32f411180860114887400183b2000419e82528003000402292ed0222010c48389011f020d0a129c1d91272094c1d0893284a70444022800125da01dc03d824d05c6250c1e391bd04a63fa448743c791021cf47bf88ec8743044431d8001008a4bb40218f810b1a18bc46688c905a2233a1cac04b0acd07661ca81d90002044402292ed0a32146c882898b1302257c20490e10c7626b20ecc39503b20444022800125da2404882890d0a3e0d0e47f89030812438431d890883b324b403c801d008a000497681370686220444390090e7e44141d080010a3e0114976892703b2227c7f888a483b3011400092ed03b2056c0208161078e12ec274853d02da05ac3df87071a650f1e251868f1fb248b448843a19316011400092ed1302402403c84a50f8e144c460897302b6058448a83851fd203647e381a6868704443568342872f1a6485f439582220e54356886f1ee20d0a1cac001008a4bb44378f71022224049be89088687211c49c433da75624ca129c919212a2482000c001071a249c1a1833d04a624848548942871b011427e43438a36000219ec2530002044428d8989135e403c4b8833d0a4625fa19ec2d10c762e12168c40921c1094e00082530a322572129c00102220cf428c89592756257c16889532782094a19ec0010a32044428d895312be4f0430f825392a24034291894e8003094c000891684a7094c4934303808201146ba8f61084a3daa169c1d30af5094e129893d02220b4c18184e922f62642181c111008a102425d84ad12ee438431d899085f73ddc7c1937485a70444129893d1272188431d85bd090648d49c042b18ce6211a129c2b10002044438686eb00ee0104021804500fa0b4c5b6899f12ba4eac2c6872b0c2a18bc5c284a104a62362169c11100860114169898f275616344c9862f13221a4c17d88d085a7044415880010e1a01dc021804500fa24cc9d5858d0e56185431784a105a6257c464895b0d260bee896886f1ee24e02169c6eb0082010c02282d305f626b4129c63b090635cc7688f5f1a0a1974211825324250bee35080450d26447c43a886f0fc6407c3638f7909d212ec25184ad1fb225d2169c8db11aa447c31d848324b10ac602180450b5a162c499400182221c3428f872f0a3e250c088800100863e04158892702220b4c30f900d12310b4e088896b201a18644cc42b1856216b40218f8105a64f0417d897913320f342da899485f716b42de85b1273225ea169c9870b7a2612158c5ad0a3e010c7c0899f135e1a64158833313520f344bf90ff13110ac628f89af00863e044cf89710c3e40344c4400180f601f40218f810bc604440208d751c2a00044cf8b850c2e18ec28f89af131222e40b890208003010c03d807d1f02178c70a80411aea147c0888001135a2664349861f0df2261c45b886f02e2209a000c0431da638540208d750a3e000470a80411aea23040b881771ce2061475a4001822218ec350841d0526) (ReplayFast.packedGroup 6 0x1f1c336c52f13f10ece1d980368cd7189c11886e90816192c3358815103221dc7de866d225919ae33b866b1fa5213e4279388915340fc2948670914f280c452ca0513fa27e44fd83d313e922864ed89e113ca27744ef89e308fa1d2244fc137034d170e25285c28f9b129486587c68e5b1f349ba44818e5a120232ec61b10221fd421391850cb922662098ff28a4705540818522912f15b49d243598d1a0d6244acf911ee20bb41be92048f9308cc1b087c8911f44a420c432d895a13fc25d426f8dda120c2048663109a40249c9832c8003014400041df84de070e0e181de876f0fa41db488d8c16180c23a488b889604c491183c490f7052c83348378cae20da428c1610682410442848739b7e39440bb8d40907b00b441e486b839207f23c5c2370f151b463ec86810da212ea431c48310fd217e07b808a865f0c2419747b982361ee242cce931e6e14dc79a484184661e2a41ec02b05e520ee02a8221011520de06c90cc905f22149d946a38fea402439f86a290533e3c9d94827838a079240dc11b0d221ee687b81688c7318fc31e863915291e9e3d38d4f1d2a05f46e747a78f7205e43d3480f953e11ec548480d890611e450f480b9472283c23d8a189013096c402c57714cd200623e89ca80ef01dc591847d16411ff67308e6d0cb639c23f4c13b065d1f9e15081868fc33e640e547db82c24dfa3ecc56d0c561bc437186e1096612e49189233038a16323ebc68f05e604d4273475b9ef640240b08f050a2617d43ad47cd910e1cfc7c543a186b60e823dccd671bfd1a8e204861b09061a8c28a47b58a7e21c437f47af8782492440c47ad80fe0ca23d5c2f102ca0d3a3d3cdcf02f634a23cfcdff1bee0c146f346a786361a9c365479ba02a07e23cbc6b5207e4f4c3704793810e44423c7cd33084a384a2b3c4ed1ef216d42b346c78c8218ec55046a38a7e05b435145f78ad60f042fb456781de1b2c363856720911e3631e847d0f19165e92b859714e51c5659982c714f51c4e2b68690837f1e3c389871520224532007c2071f4e1d74065800d001e06fa253c3f108c2129a3c8c4cf0a651e3e44393b3107a2bca19fc161067d1e3629c933d0cb91e2e7f881611e051e2616392b28eff0b7c1d1477d8c3245949be4761807200fc3b04779844a0ca23b5c6b509291d8624184288eb719ec1a044f5807a013493b84f484bb003400180e504b9058e08781628ea707fc1008089006a0f423a4c6af0782190c20584a50ffa1132000c00120891cb6000872c8e5f0004a07472b80024f9226ac00109a90f2e00083ca8e53000440d42b580020ad2388c00125011be600091988def000443946c9800242e2361c0012085105e00084168827000420942df80020b7a358c0011f651a960008fb8806f000401b408b8002022a312c6490c491a566b582571d991a260ff911904421b9a339c2c1260d19a632a864d03f5197e09f81288153013c054414d809e0532312c6ab1dad0c7e34d831e89031bd4240411580920452310c60723f9187e34d910c83ab0f6c0ea402187e600822efc63b15311626256858887531ba41d445c38dda44c22ddc035247916ce37592408b4f1bb498945a3807e47ba2c9c055239511c630d847080230004200822b20c1001e212880b0ea202cc0038011003902a607780a88b17109424544fd89fa0dac1b48a54867f0d8c19f458980ae014c28086b909cd159e0a581490d9515767f8903b215d14ae0b591b68a470004984408d8072023227ed16f138d0f0e3af87e9019a00441e144f9828a0be419044f5841a0a6c82c44dd87220f6c1d744cb87c600fc07781490e85132601c80df0e75131607380ef1ae509f66af80bf04fa4c6a24dc3c12315020e04180810bc11246352863d078216d4247c593106e1132246c0d90cae0e1486d448b81ce168a242c3e307d63d62227c03b0072347a21dc6170d4a13b492744238c7a20443ff847b21e90f4e2418ff1203e208443e438d8c3a08c4163826086b30004344904320450d0e70281771ad500ce017803302d10b861f283aa852b18d412080b9051502b60bc92c280fb00f48b0407b828204aa03bc48308f62c92022c0010116206c11586e080873a3c6c1844b1d19008626b91b300660f4a00fc307257d007601f842507c6437200dc5290e69000600e8001003e01ec211801b00ee16b402189ad12be01144d085af004226aa021c01b122e010c463800111c223b403b85ad008a24e43d3893280ef24e41a1801b11da007431f8943122e1a6c30c8043118e0d9c16383588087000403b807b05c200741c680428083365c78782a31db1006e0568919068624e4020861b11da1ba434d86f908f6186c325840500ee01f4056841d0936108c00d800101b6007c03d887710de1ffc40886630cba16b421d844f182e0ef49b99345052a07ec6c7443b88f6186c000801f00f60a6414e937303f232a2181c611088d04461639206815b0444056894885bb0dec81e40ad8a5623b4020869b0dd224e4490892711fa129417386b32719010e1b992f28083250c00ec0ad003a000403b807b0e1618cc16e88e1118e24e416380ad003a010402181f39e1a358c12d8ebe815b007421193ab000201dc020804300f61c9c170828700f601f42f1800111c224cc47688c7127a24e42de843a80f305dc0b58d3a8043)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e4441542f59d7a3c2c17a8efc804b00944b6c65b12d922de45b8b6c92e32dcc5a78b410e922d6a3bfc77f006d16d64b485bd0b6a18643498bb9177e49745d644f5808225c4479891709e9010615c88ef101e1c54020466582a61994287808907f200c49b3493d8dae24f24bac9171c2125c648b8eae8533094414c818689eb3ccc7a98ecf1de63c6c0a484f483df07bc6e38dcb05ea37324b1c97112c6380417c8ec892e705141b6497192c60bdc17a8de092db0174765496b8c3249644b2496997a22f5c5e5496795922b7c5688749159904360a1810c92cb1a6c92849639d8637e417e8f2492c3013c02680491b1925767988f3f05ee38224a1c27305b524f6200902892734364200892c8eab00ec01f80391a5519ce9b391bb128515862b086728b8f1d542e345b78b6e12147b183db1eb924ce0cd87e69217242c6d8813f1b951d2e562847d158516fe20085e30e9602142df4917927a2b5c5bb4903a3b248ea2edc5db12b923f62ec80cf0b723bf447cc0cf12711e1e2b785d925a91d5607688fc8b8f23f407880e91aa9049647c8e8112061d5432d8d551d1e387407489330b8e0e5208ac8f70fce06bc3c187870eca049448b8e11022a382a4afc03b007a00e469047559cf63a447438dd705f21d524aec2c12072143a4adc005050e2fb465b8cc31012322247cce8112063a1447c8d4892b311f42418b268b7f0fcc80c448587ba12122dbc5bf0b8e16dc5e4495784063e6c461495592aa3cb472083091dd525564aa8e37060a38aa4aac30706163b7a4a9c53120d925468008854929f15c4843493d8b7a4a8a49bd26d09be3f2208ac1151aed04960338124924f012c493492d8bc21764113933a922b012c49648f381da23ca488c6552199240e49b8dd48ea31d444794125922a049247bc14311ed04be09e812f035d23961a286908ea303c447240b787ce15dc48880b6819f08541068213127e3b12058c08f00721d1c0678751058e02c2003c477127a240c1ca80071a6924e649f8938800f0e540038e3091f311dc07588f89293209c0f289438ae61a4249fc20324de230a49ec3e307d63c5249cc20f042e3af249bcdc90cb6375a49ac10b24290c9e107832692673a046ea8e79064f0be419344c9873e0f3a067c4c90eb2033a496c04f009a38a2493c04d009235ea490cd5d04462b4c9b3491980aa08740454915922a388c17e8e3483df07bc17b82f91ced245e48b8dfb0422376a48bc20f042e378a48ac2f705f23892488c9110ea1244e0cb84e692231f741d8490f8c02090c11d8afe921b00ec50a48ef91de23c64788b6c921705140a1813b1c3524266638cc50d2117061f183ae8b7317242e085b91791217e028885e8b1739846b1858b1e2d240e6f88df31a4637ac4818dee920f015404549058dae1cd2481c149042e0f9c003490192023dac1f08f6492030fac1ee8f6691ff037c0758d9491fb23f407380ef1ac123f66a480eb1d09199e3338d8101be35223f3c7e711fa03ac0728d1491fb355406f8d848fcf039c07780e11a310cbe3f3832e91f33a147438e1907d60e5247bc149027a36ca47ac05101e6022a479d0b321023652478c5b5178123be45b85bd1721199e07380e11a2d1996200850e87f7199c2f2866487a30fec1cd81830ba20f42048c09122b523b6109832691d72dbc3c68b46864f051490b832691d3120c473c47b167d203e6ee880f151d23960718d848e2b1c5452e847b14bd1c56163871508f629f2470c143035d02de12b80b6900b095c40247559aae03a43aa48dd81c603a468a47559cf6387c6ab820d04ae1d541ca4319819a1d6418c48db9c2a233c72448d981fe128246bc153026d132e3b284ca91ab1b942868501026d234e2cb8a8a8017050c8ff810d0ed2002c3ef83aa91a3050c0b58fc523fd233e28784bd119b214c81980668c1f0fcc26b81530a1d17f630785fd0de21484465c4b92235232662c8c73184e31d417b8173138d231e2fd860b088d112e225813124460752059c0eb0e761d1c3ac8751267e11e405948c39186231c10a82071dc1231e4618ed504163bf2461c209042e084c76c40cb835e41a406548c1a3ba137245fc217263122ee2a2843d0f250c8609d8307003e4d0419048b9a24a00da3dfc19902f61efa45bcb85090611f45c948ada26a43423c7c64f0dea0d3437c868326190a7652d89c682eb05cc0ba8d1e833334fc0cc400f853a003a2c2c16d02d634ca1cbd349016100762a4801d02aa1c9c35a86f10f1e1fa42fc86030c9a16140dc93e101021b7c25983968fd30644392478f803a055439386b5097249d436f46d19b32112c78c401d830a1c9c35a86e309721c9c35a86e302ae1b8486b8191207e1c942fc86070ca610847e3909f0a5e062c0c780dd01f6446c9f083d500b61b4412686950fd21e3c3f3801d1a36112c6b847e79af2112c707401d803a0f1a34acf1d1ae636ac7aa939b0fcd09661f1800683e707cc12c86948fd3202c40689f4865f37f46bc8dc51b6a37a409f832e8f1f1c9c35a862b0b0a1b8c210849523ae14c40c281910316147c3c783c70fd235cc0b88e6c878f0f1c6b1478f9c1a381c3c78a8c8fd3016c00e8d371a3635946b68d47060e1fa200ec1711cc639ac7348e17042604fc1c8801c8b0b16140aa9274902713b440987c6915727e47f889fa8dd3) (ReplayFast.packedGroup 6 0x1b5c00c805d030e41c49a6832724d6500c16d809b0e710c9e3798377217a143428484b3061e1a34120932505f90c3e3799228830f1c74284896900ba4e2c23b80190dae1b6c367872706ee143436084e902ea12cc25c8253064e1c7423b938b04a605d43798921030e30a4914934d061e435497d43278dae25a485e86cf0db6142400c86f305f9094e129834e861f4d3486a832711410bf64a4829d12da061e40089cc80bb11dc28489690de6006436b86db0d9e1c9c38e8377213e03d48a2818b010201bc07d84b309721b24878825300ba0a740c3405d80ba20aa02fc0f5057e017c308911a80bb296c6ad89790cb60172129c6c304a60d4215dc60d12950a3e4db82c71385090696088c8843b25e417e82f71d710866349881e83330c2400740cfa1d6261c9a240a9838219a204ec27b1fa1010e47c80cf1d72084477e40198aae00641e28557003223dc021855700320b0405f809d04821bcc38d86130c661cd2052c30f1839006605287270a1a1b3c36d850b0dae010c25c85570de61c7438d80a9032e061404c880d0a42107431a843501760664346800524f64aec96c9025003244240b493310406168c8158ce5186a33344c58c4c83333eec97e40a98e3a029439386db0aae010c8b389690176427c054856f11924b044e38a0713d627e44fd8a01112e1a6c17486af0b8502a62ab804312d202ec84f84350e361bcc8ef89530d9e1b6c36b86f3269a136c46a40a58e4e143436d850b0dae12cc2ab8043257a12e413f8ddf04e209e4379871d0e3602942b7868d24f64b643118197030a203496a8339083a02ec4ab8019204a001481585a30b261eec6728c93199a313417c91c6814b486c19c4043843a02940218557114d02962ab83c480870664162871d135a155c15d90eb043a143c0ac813923b626842598fa50c9a469c35d856f09721d54379870d09d21e9c0ba811b03360f142b08521008624cc381880b014a455c991833524ce3eec01b8293051e1e3c16191bb26ce11a41c781cd03d215d42d683830f2a1e040da80a912a20fea054c8b70e960e0c49887cf0fa20c6c78087dd10d2170410c80a912b90f1628f8734808726b415d90eb0aae08748ed81750d7615bc379811b03361c743d381990a1e05644d0864d234e163c25c870d09d215842908703101602948ab9323066a499c7dd803705260a3c3c7936708d20e3c2d68e9f00863a5c6ea817d1aa9010e45b874b070624c43e7831b0faa010c1e28e8c833326b42ab82bb21d608748ed864d0d7615bc2ff87350e06147c7dd880b114a05d63df819902ea34e46db49ad8aae087484149ab80f236e24d4cd3d02ee36ea4d3c16b02da34ac6968d25134e348a048c9a9135626b40b88091235926b67258e531c9a269c72a49ab9b92374c6e589a71ba126a66a88d531a9635244d3c2130b450a1e4a783ce843b12cc15d8fa521d61b5c28692fb03920a1c48c821d05ae07e2143c9a705761b5c97d87270c9a15bc2ab86f30bfe0a1c26c91df0a41269e15d86d7268a1c9c32690eb0aae14842b786351d523eec1b949a3a5c635a40bb8e028577155c15d893d8dae19c215dc93d0e320aec25c84b30aae268c28f87350a1618d4379892125ee111c29887ea934724f415d85570e361c6425c84b30de6248497b89690e6a44f426449698aae1c9c290493d8e320aec25c84b30aae1bcc143893d09be25a433989a1811247ca4b4c7270de612cc38c82bb050e12e449e84df0bfe155c33989a10c6a111c29891d88b27001461a8c2d0292168a2a0c96911e218642a086fe886305ac0b68d3085771c1c2ab82bb0a161cd215dc5310e361c1c2ab82bb23b2125c3f584310b251bde7518c7312e6309a2c9c3730dee3fca15dc71b0e321c7438384b909661bcc4d18635088e184430586910576164c20ac6c306e50aee259860b0d22105430886350972155c145893d126e071426f82bb26ce404c04080851b12104c06d850f09b6046c0d349a38e0e26862ab85208c5f18bc91b49958d3a265219fcab715662aac55f8699067d267e115885e933b258c4e34999940a4a744e34995940e27ac4e3903d1385264e0ac92a70a1d264693d888c931f0d6c1b48b1c923b0dec48e497192c6259e4b88967155e2ac4559869924b926364b1897112ce2aac4e383630969262e3ba801e87771bcc1c483ba931305247e64623a64a0dca2dac5fb0c1a0a3a148c9690b6a0a444b485b511e243e43114987a5f60f3c01a81f8930b1e7c4aa88a093072e445d48b9108f62e5a4c0c5fb0c1a0a324bfce0102d639924bdce830cb63a5a2ffc5ff2239242e2fc937091ef074439a42f5a1d60bd2406c8f71215202e37992fc8f3f202c406847d141516869508a4885030fcc1ea426d84da0a02264d157239e143a17ac6f325f64d1426485a085231a6434d8ad884af1d2c477871505e9061e148865b1b423b2c79d8d690542095c0c3429185221e7a4b6c96d12f33aec77d82f91bd924c65738aef15d2186c3c6491d95ce120c57740259056009483b8b4708fa2dba148c2911c5d1e7e71780691bd90c9e1939077231d0c9e75b879f064e38d4791830b1db9166e48e847d12610a0e141859a92ef2bc45768aeb0e922ba22bbd0b105e512d67648f490aee3d021ddc4b5129e0eea415caaf08fa2ad234ec6190c2e2de22bcc69d0af2)) (q (ReplayFast.packedGroup 6 0x69410e903f078907ee00380290a8626841fd837508361c240fd826d8a62150c25c84b313421bcc2df86710b1a40fc3268fa5038a0e242bb826c83f714c420f841b0e1200a42a1800713420fec1ba84b905821bcc3fe838321b223cc21e80bf263600bc016864d0caa416c99c81fb0b6e23f44b0810c887b001c1c1821d114d107e014854323c50f163cf85a11ed50bce1e28df4821b0bcc08689748837150c29043fb87fa152c3c9850e878b385432d8e1284db09b487843bb84f24b221d9d35b1e410e4e1fe84a086eb15bc2b693d10aa50d2e11390f0860703dc02242f3890a043416fcdf50cb638520f5ceb11c2605ac73640d58ffa0e0c0b58e1280ef203c03b823703d5009e04593310bba009c1798712805300a418180d50a1a142c01482df0dba1ad42988509000e40fc39286031076031424b84950de613a416d909f067206844c2805f0e2a01e603c8e8885bf0b7c181c38906e10b7e00385310a1a142c35a86e10d624bec284909f018a125c274938b008a0eca06ac0290d6a001c04080d5034a1c9481f860905be1b749f087d901210b7e35a909a81ab02040148509000e14c424b86b5092a142c379832727c603540c883890e460b6c1ba8107018600bc016931b26724c04315912a81ab143435a86f30e4a182419c801d01234c7c1ba40298d6a001c24a85310a1a142c0148051031e41b40d281a10e4a17e4304809101160114388828b044e1b82048c0070a6240fc14086b50e4a180c30386090bf212548368051049a142424b850d0de613a404080dd01ee035414580a906061b749f08583101a07743bf898505be1a44178805f101e01dc4748091134e2474439430386521b82014c3fb0606143428583c510761b742d685090a621ad4379834b03461c8c01482030baa089c2eb8007092a18e4493880d07120de424b83570de613a41b983bb03a218cc6ef84b30d22253c172883d083602fc30987e7045e07ac02f802483d7203c03b874b13061f0437786170f8a15e43fb83e3083e0e4c86e402990761354045932f225600a40f5841b04da12e4887434b8a1a001c35a834a882737d40b58e6087f70c0c284909e878b142400386b50dc2427c298850d0a161ac497d84970de613a41a78389213608a41b981d109661a4441e80bf07670e0c10e839f8f3e00921c1cfa91d110d3e35a850d06971bcc39281a70c0648a2181c32727c6001c18180810d6a1254298850b0de60d2c1c48723096612e4348894f107a4ce420d90e304da443c2ee434b8a1a1ad43798339a452069a193c007061f1ad4040909a8607142400e852085fb12cc25c88c70d210aee881921a84af111c29040078a62001a020c13f033100663008302800f1534003804100321c741608f9f00560464838909f11ae069a129c54d2105087603c805f0cb610c40d88dc280f326ac03c816d1a4508667e583b921d106c60bb8d448083010428f80070aae1cd2020c54d008104965038a0513ee27e410c8a0080bf017c0928d2f02da3702092c16b02ee350a02fce571aaa05c46ea4041800e0b0439a909f0e0e01040cd8175114d010600387350e061c1c25c84b30582427c4c980190bb61c6c38c871d13421584274805f032e01042b9856f0ada1e1c44881e1127a43344c28257036101060cb82c1213e264c2ed89a10de61a44405834b21e20bbc30982bf0b1a13dc0fc85bf073e16ec46180410b6e255427a405f800e0b0484f89930ac205d49a6879f0cca267202ec97b1d31009650089fb13ee1d244fc40078dae25a485e87270d9e1b6c285850900321bcc38e871b00ba0ddc003811923da41c404c87f3010201bc092844502d2202c15d81e7004a017a092c09924ce0b7c397921b06961a42003c0190dae1b6c367872712d21c7438d805d06ee142485e8007024a240c7eb8963157e2adc27e84b9096904962848377000e42f437984e9024a087425c803326724d144c6843d101630a434e8966843b07944a4802d2639049693381e5024904de20983b30efd0496259819b024a45a41a641258d1a0d2c15f805f087a4d4202fc96314aa2abc55f8ab30cd629c2003c185032e001c0cd805f000e0b6c0cd86f30966049415d8690824b1a343dc405f85b60a4c85e8fd70e1a0cd486382e500be04564fe847d13ed017e23b87e7101a20ac3d3895f03de268c1c187cf0f2a1e040da847d12362d1c5a08a5f117e0c7a003c185217a1bcc00384b31292017c17e400788ee06142e38197101a42f493381e50972010c0cd805f024a001c32d811480bf20ac0f789a30cb625e410e928880bb1c744b487270a1a1b3c36d86d700320ddc02e805f04a641c49a681370a12142c8f690bd0a1a1bcc27484b309722524187856f1319094e02f805d00321b5c36d872706ee25a485e850902ea094c4818fd71339094e25c84b300be1bcc00c86d70db61b3c393871d06ee05d402e850912d242f420e850d1292010c4ce93cf01ba03e49a68137053a468c3488005119233746178c5f07ce002a09bc7ab026d061e34e89708137499c3d588b880bf017428489690de6006436b86db0d9e1c9c38e83770e3642f40d4909f01ea10848a2818b010201bc07d84b309721b24129805f1292258c04d81c924b6104c223861514aa2ad455f90750f69026e4aa8aa680bb25a438d871d0e4e143436786db0a16) (ReplayFast.packedGroup 6 0x67481f8124821b0bcc0bc83310672196c78640a98de6470c0f7871f0d2100ce00e819b006600a42948afd000e00740cb8531033a061481f8671217a147c20e84b9050219c44d084e920b61f9c086829103ce35d475a8daf1c923854126808f02ee0e5a019c529003a0674003801d00520fec05481850a4240fc3388531006613dc25c90d9064e07ec16f88a6864f132432a913d0bb50b7e018817705e507ee75a88ef1d6102a62a180291326001c00e819d207e065c01489a10a620a04338819b030a0fec25c85211272453c0f385b70bb6010c018838305060bcc0fd91c51c8d00a62848028806f4a34970402980520ff494380370dba02a401483fd003a001c3798531033a125c24f91d90f2e4f8c7c084b321e248c20eec603237102a601b86dd00520ff400e80070d6a1bcc298819d092e127c47d91d9207e1c943cb851f00de4f8c4858cb91f02077408d813702ce0dca01bc00700521ad429891d9213500a6003801d05be067435a87250c061bcc1a7801d064e14c40ce86b5000e40fc01486f30e4a180c08d82810c0e026434784b91f3e05a41d1806f006d00a628686b5000e00740ce87250c0614c481f828105be1b740cb8495064e100437984e9005202a41a7c4b3246102a635a86f30e4a180c08d8607207e02648e18679044e02a40e28797069e160c2cd877e869f25544bb433f82ee358a15dce891b0e0aec710800f1cfd00de0b382ef006d0ce67a581791c250cc67a781791c290b7e16f8007003a067435a8495064e001c35a87250c0618243799093217a1434370802909661a4419491c3177a0204999432785be0074003819d0d6a0f1216fc01d0d6a001c0ce87250c0617e437984b30d22148438583470f7100762a1801c85773a4c71083091cfd0a0e81f89108477196c7af421982d605e473341ef8c6a09c430941458276051471c40db81b63c8206ac3830ffa03540b582de83631a3434586c8822b03b446e40cf8c6a12e4223402582e205cc6b5401d804a033c00e838b099104361488ed31ed63d9c79c8f611b5e3924107813f01ca168a00ec01d004a001c81f8671217a033c16085310a3e107437984e9213e13242ed81b10caa08ec15d867f2435033e003802513422bf41ba81ef058214c400e86f3021a1c843918191071604548758219019e16fc7c0862d09b216ac31083cf088e0a0c8b8411589d219c408a410d83de009457e89a10a62001c274903f0ce2043432a90cd031e0452086c007207e0432187c1771a8d0aee14882419aea385475a81891ce107be00e81ef0e421a0c28f8622821b00944d081ff000e19c457e87fd003a42f429882810582107484f8383120204344a9803102da06242d08e14821b19c41c187fd1342069c013896102a60cc425c88c3021907be00e851f083e06c601291e3003a0094003903f0ce214c41408725092a2bf44d0841d099224041c187fd036204e40a98159034e254c0ff84c500622454461808c8363180c379850f07f248744a98338830f3924719865b1c8d036e76d85911e31009e4798750804b036c0d8839f000e1ad424a850d0a1614c400e851f09d2061c1bc8723034606941c4830f25a2009c286850b10761b7435a86f309d210f42d5802502ea090415d40278a3e18d4286850b10761b7424f86b5000e1bcc21e85ab004e175c1138289045e13a4012833f03d607bc846908102f20cba013c50b0a1a1ad437984b3004d0c3e24f86b50dc21ac497d91e70229061e24f80070d6a13a481f938b0e4a0114045830f0b5a1b742eb82270cf2009434e84310d3a061c475882b06d64232187c49f0229036e29881b1073e001c00e851f083e036a14ac073026d036e35a84950a1a142c28f86f327161c94022808b0c12180c187822701220a5406d8338861f1ad439286090a1a142c9c5808b008a125428f86e1044a0d3c048829501b506c628686b50de60c9c9f19229064e0e7c1878007003a106c35a84950a62069c1bc8723071206c2218ca650f1a297a0d8c50b0d6a1bcc0d88431087a438c2598fa4887b0f3c259894e88634f8c04086f327c23e040ef921a8363147c2748175004a44044ca41158362009608a8024861f143435a80070de60c3c9f19229000e007420d851f034e107e1c483728837020428686b50002069407983c5a1421c921cfc0070d6a00743f4909f050f181c2fc88ca84db3c7477a8f351c8e36ac071813f001d09a618583091e5d08764738b2c83f7260c38a83b2805303f43d480730089007600e8029000e14a40fd85db229614820fdc529003a0b0484f83fb0052001c2908f930b7e06c4453401d8d6a001c24a853103f6142c28480290de613a425985211f26007438586330bf217ec39292310712087414390e2843b4f841cf80c502e907ee28686b5000e1b840fd92fb043e0ca20fdc0070d6a142401481fb092a14848a582da83f7001c284802909d2148400e8531092e0e7c0d8c3830ffa05bc0b58e048063358c6ba865b1ae500a60fd80290a86106c003926509720fec298821d21b200c40d281a1207e2b1c003903f07762684274891720b6261472784310362371210ec543252e19c4136903f07164c2a018c9a10bb6132413d82690caa0e2c16182f5034e07f40a9803083f7107c20d87090052150c00389a107f60dd425c853104da0e0c86c81fb266a))) (q (q (ReplayFast.packedGroup 6 0x17e3b9885280673bfc7198df506423c42018c3dd1115008e1e38df48027140412980130a02003401184b900be00cc35f8030806700342808013004612e402f84ad08024a1c25e803280bf46a49138081050a09fc2c691468067107c25c8099083a470c0b4857d121204240898c3318ae342c6428cf701da49cc025813d07c61dc43ba87cb20560ec41018575228d008e00685010972008c200892d0bb218bc1bb4023801a140c256801308021afc20f805f0a421bc4384811b25fa05a4304864f0046027c114803306e1017e28f83728027140412980128063176431683968027003420085010b5a0d5c0099287095a12e42698031266a14840d3802709a214b402d86f10e1224b41bc869105ca02d41a2858d1bbe178c04082030442031496e8fad0c6e0cac00e880d00ed00c628184ad0802147c1bb827f1f02178c03984cf0062047417883728063100428f837704fe02ec13880b9039604dc177837280270034200850109a6140c0098e591bb2388484488ce8027134c280800d002608b482d40138972140c20084cf0a5a004c264805f0b8e00c2009c1fb097210740c0801301da02a403e89a70426168c7344031901a12f400981af00621e043b780b1084a39144678e0c80bf087402f4181883a06220a3c5972812234a095c0f9072504561ee902c81ab05dc6b240b7867e37d205ac22704fe43c2009c80d097a02d47448d5901d2004a05ac0b51c66358c73080e70ac502d607680b7016a06ba05bc0ed1b6a385c0a38d36816b1e043b78853025615e40878d1c816334cc4298d368063171c7238eb10ac639b200ac32f02d6385c7318d7f03323972009cdd91ab2396412c8e20801b00c42108031099212e428184ad04ce140401883fd250e0d5c25e841d217a147c009849f23b2037405886bf016a00540068d371c9238cc7228c57058202dc3398e26801b0ff4943800c816b1afc30785a50b5218140e481dc816300c428082670a0612e485e84bd09a60ff494381810029004e20e83fd250e11dc27484bd08920f3406a8115052a02d42a080b109ae004a06ac41d07fa4a1c23081d501aa064c0c0c4db00270b04006c00d0025035612082f50b41005600a8e20816b02d475a403189a612e428184ff0706140413382f3030e233c01891d5266a12f4179818710a61dbc3ba813b007603548d48081004e061c025905b008608ea018c2f3027612f4429876f0eea140c27f88cf009600ec25c803105be05c43fe818106620eb411dc39504750e0e2698267083a12f40c384cf0706110c1798853120208ec3b887cb07560e447b28f670cb63c621c1c267030e140401884ff0a060bcc1c188cf030a05c43fe4383897a061c17988530ede1e0401893cb07050eb6101905b00850e562bb873a84cf140412941ef90a60f0c3ba41d5870610c422484f4816307bc0588d631e323c5c0ea8d9883df35d47b38f6103aa36ba058c75503de08540588267028634cc7068d7903ab075404792230199099e02d87471f2e1cec3ae87e5019a07546d340b180b6383c6b8807d1b52050c05840b59aea38549d68dae80fb383c0bb8d70802b113c0258d591bb23ad47448ea50276214c10a80e92181004e09e804b1bea358c7908f1710a6039c0bb83e70eea01f41ca8ebf04163f2476d400d81da04f420e9287001a35d470a81770b050036076813d00964a1c21b8755083a08542c285911a6638341f387450e861cec3ce874f0f961dbc095800d0026005405a8267075a09341638de50b5e3ed40f88de88b2304f4025885302ee1dd42ce8d6e8b0b03b409e9287083a10dc2c285831a65161610a80ed027a214c1ca876f07ce1e047598d6e8b0706bc2bcc7810f061dbc3a79329025515de42e83e71ed5158e09e810f019204aa12cc85320ae4dba0e4c1c91f9d03ae07582588ac3063439545578ab217f22a5c61d0f11142e30c938889f3083c27c45098276487a247c643091d0236073808c856b1bd415a44f7975611ec5cc44f59d564c14752429588920f342d082951ae9136e2d088da899314b424b41899d12358c6fa81891cc11316081849e896b134c0d344859e2238cc1838efe887b167c3a9443181f24f3a021c93f0085107e37a913688371bd41a3872f0d21000e00192728827214c3b7878111c108ee7b0823b1e2d0a568ce8dae83973e0441d914703960a52083c1830ba63db2019c10700650b5e16b82d501150fee52e8a611fe2298a10ec95904390f167fa8662874727d424189fc873f41dc8c84397880248dc2ec438b8206158c9e7437588023dca1a7c4131d1109b607280f11b31007600e826c868715648ea433981d203ac78e433181d223fa193c3431d350b7e16f8382861f393c17ac585061e3712160cd3702ee36d208ac1150ccd0a460bd81791a6508a62aa849683f7050c09e8db483df0f9c1f08f5a824b11ec4fb40a9935205b40b58d248067414404540298452416a00ece471dea0c2479a4007803a00a400380a9006504360e18612815306744544033803a00cc04c8029000e13a42a18505058206149b084b32352046420e8435088a147c29880a9105a09ac00e803300520b0408c84df030a065c00384e905ea0a0408682911c923d9c70a83311ec204f449a410d9bb23ad47108eb11d563a9447885b9027612242d140a98aa60e0c054810d0a62) (ReplayFast.packedGroup 6 0x2be45b28311262e2a2c31f8595094a1bb4359840909063fc440c88170cba0f0a188c36f129a2d9425286ed15f21acc319819502b605949418819102e0f0c28f8b3912de102424184170cba18dc7dd42fd85fa0f1c5c742fd847e1bd45c78ac116ae2d9434d84a5218a2ce431a8fb717120c4430c82fd15f1082e10585ce86ff0dfc2114375a6fa0dd223dc1d50c92123c9e382c708f5123e5a88b5f05a22cca0eaca8b150e29fc54081d514f511ee5378a6105a22972239cb8715ee2de45c091fb151111ae5598aed06362d8220ac415156111561bb82db179e3c3220ac69b224643fc20a444f96be10be2178b5085fb2e0c17e8ac0886343fc9e08396885f43fc34d8aba88470cc41df441590de3dc4575841914fd0a7e359829e879b2be435983c2878f0da456043c395820a7c5bd43bf831214a418143a986d60aba1cbc69b15790c0e1818b8f06062d541cb830307510eee57b829f16f10ec6544838115ed0eb624e8c2086070e5c1818397075a2cec04c836915610eb68f590ff0d362aba179c3c105e50e5e1cb8b628757190c1e087ff1072115482a8fe0872f2d945a58b3d072e2acc84a88810e7a25945af43a9a3d62d1a181cb4915820c0c5ab439786d22aca1cad123247e2b3a015c0c3018a41c4015807f113d0e4e32882be87072c6458881d516150d7e531835f270e2bb21bfc51b03110dd69c08b5286bb11ec32e426384c61e947fd4243846e0dfc33a41fb848607ea1a3caa3171e17b45aa8a890c4a2d8a198c527031105460a8922886231aac3578b8285e73f84151913885d70e847c48ab2813b027438b411d963a17b408e8b62843b225472f870083af12fc188418993fa075c29882f305d606245b6851f16b22dac59f8b4d16d24f2410e849085e7075c0c48b59169a1aec3268b6b167e147c3e3834516590bae0eb818905d60e2439380a30a62453c81f8b590dda2dac59f8b6915062994198840b0c3a08c497f881885d70bac29881d685d72d3458981d703120bcc5ac834716da2dac0b084a516d22cfc20582ea868f1c9c35a8495068d0bae28b907905d50bce5a681d70a62075c0c486bb0c9a2dac5898b59167e0584252840b0a2e2064179851f16590d1e5898b59167e2bbc5418161094a102c9ae883e868b0bcc40c4331969a1f1c59f4303894a0c0c7de42f78c5a0bda0c4cb6b16de062430c81d70a620cc219fc6fb10de407c0b085150a2617d433d842e86632d345ac82af167d0cbe24681f70df10c86327929086331acc1d44303a0224d920ebc1d716e10bf62b583a885ef0ee491942f586360c7a0ebc1d716d50b56208848083af075c31d851f05a9075e0eb818916de2d645b58741108d0bce30d842285c70f0424742df82c221442f7937e85bb1a4c17193808577381474d816b1ccd05d63838174802b005415d42d786de459a16acb59169a0b44596404181c6010206bcfcf01ad0b0610e8b6a857b264429942b3843a45aa14ac005074a231a142c91716ea4efc5c2427196a209c45c3427b966e2d8c7f88b54810f021c03f849e84e32ccc55d85eb16bd099e5aa8b0f06ba2ac212cc67f0dc9092e90c8351049604da120c3070cbd08ee17b935681ff03fc6af9103088108ae0a5902c8453186430e89be8447038418c422183ba27ca0fdc1f705790776349914883af1aac3568afa83ab1024885419383262aec808888726f9072e31d937e83934e5c57541a794b645cc52a419986b62aba0c9cab31fe22ab20c4cb6f13fa0da455a418789fa281c5368365157d060604393a882d3455c867411da0be0acc57b40f78d5a2baa07acb6d15de116458940d5970a2bcc18d8aba817302e409b40bb82fe2c4457681d716c102d631382dc816316c42bd40a995d20c6c55740a38e4e3b0204ec37d15e502668058f850df901f63159244802717a486f400d801a004c2b793d90a020dd42978005074a1ccc9b49413210901166588996802714b429784cf09a6133400986f1008a003427486450e121c1c27f85010a06147c25c83bb013a436403e809904e640c47688f351202384c6b98eb11c8e083c8e2409989d21404009851f001a1bc427f84cd0e1212e404e90d900fa0eec3838645099e011416d924d013101f645b807d22f6260a050c0d51bf9027611583751b261afc2c6869104e643c204ccf6b1ae63ac470981770b41018602883028027003404c84ff0a02140c39a806100a2267c1e684d108e611ac00982d706ed004e07b805122ae250c8e782db133e09ec009809c8133133c268800d0a021cd428184ff0a5e018402880f7014206940cd899f10be024411182d524d209ec0514061801a499402280a9013212d403085208153134425680a88147004c32c80a280c301841b9834709a20bf2054c06111ca0dca03ec07d09ee11f45ca4099905a475425a4045801a0ff429687ea802f18641df923e8027344c0228587122d0036133800d0026154c1fe9287000a10842698d1117fa320c00b83e718aa471461e4013801a12e42fd856f0a020e5a006c00d00261c1c48240138026061404c409f85f23afa04cc4b9095a14040098157001a10848ea81b9010203d42ab8083228e1afc34880990a421c242c690f1049a14b40c8821d0d2902662ab869100de108425c851f050e006431684150c2501f624184f680ef369414d82a11b21)) (q (ReplayFast.packedGroup 6 0x3fc440e8fdb02462c340cc81a682471c9c8a78a5f10c62d0a07bc013167a2d2400b8b430c760b44057c51f164d0276057809c802f005c5588017157e004c1df8123002e14d407b8ab90782190c55987c7081620643ff844d10562aea07bc013077e048c00b80f715661f1c40c90110ffe21e42059105156e057455e869324722aea0aec5d115764d1431e847d2729048e0098017155d01b60b0883120824d8a00bc01300da2cec1df853516aa247c491869b06d2005c5a9915d10ea21bc43c87b30fc6407c39f8b4b18423ef40ae815f094619ec2548aeb0d4e0c6c78084e909e213cc18082ff02d6084425d853f0a420e941dc847f08fa2d3c0cf8122802f01b45aa8013077e248c48f8b3b0d822d441b4869b0c7a186423e90f9002e25ac3da83ed042a06b40d59150834f08dc7be406d80da004c1df81a716c61f1c40c8817203e1ffc41081c91716204c23e8b8683932d8c20584a50dda2e1c31e847d089a14e41de9097098243bc1dd406d834e004c1df912310de407c3e380f716be448c43a886f203e1f1c494892510f21cfc3db887710220da434d80070c7a186423e850b21f221f43da80170b5a0fb42778b61035a085435a806d0e761b944018759062a072c0e486b315d9072e41c87ff07823f842268453081a4c420e4cb6107da16b45ae85cd0c9a4a442b48aed03d20c6417381d6834f004c5a38013224621bc80f8b3d094a21242f385f106322ba20c9c40b1159048e036874310061cdc0e785ca823b16b428540f78606004e2988012813b1c1c6b9407d94b6069c555401381ee147c04e833103da048c198809d03da03dc009819300fa076207bc331002604740e580f6823b2d5c17e8b648027075428f81c90026075404e826104ce263c12f811c8393004c0ea86350822027419884490dea08fc2408fb7039209865a5826116a10726363841d0d561c3c44188870fc61cfc13284ed0a7a099c0e4853884cf2acc2188abe83931aac0e48697128a25042b38b8084cb2e2c2188b6083ab093404e83310026099413d86330a6a4e8c1ab81d502472d445948b4b02460dd20eac3830326075417482df16bd099629a82650c660dbc9d1426584e20cfa0f6cb8d16ae2d9459c83d31711072635591230d3621bc87f8f7126ee2a0204ec1ed013a10440098b5116962ac41308a6106ca099407b86310902072458740f796a2298455883650c762d5407b84ae84cb07b45588013013a2d445a5833104c229841b2853505b629fc163851f0e620ddc78642619562104431a826121e612045aa8b0f04ce18641884261882a147c5aa41ed83da0cc4009809d0a3e072e29a8731030e0ddc12f8b63170e072c0ad826102c24c5c58e426185b642ec786425f8efa113a0f6c09d0a3e027431a833100261aac208841d0a6a1cc412f835704c22d8c55f8b87128a2504252898f0c764df40e590fb0dea08fc24090e1110a220c0ad816f10423edc544840f10721edc90c83530a7e14f45c083b115ee11cc10082e50912121c27781ed061a0c5c1dc90dd1ddd098631a841106d20d8c5598abb155643fc9be86f5047e120434c88851f6e29c455b8839157247e4553425f866214d439880130d560274132837319c2337c912825f094a43ec4378261068e2c72132c6350d56104437a823f09023edc363870f110a220441c873d04c22a245c08af723f211ca130c77d085e0e5212fcb1105d62a02015d22722c600aa118c98f15560d8c55f409d80260cc404e8b4b16522d4409184b115d5048e44288810d46221a04ec0130662064c091809d03b3296c0ec8b1916be29ac1a08b3283b318ec1c187db06bd027612681d516322d7c1ad809c83ab1aac31d937d0706221444383a10fb6204439f892512522cac92192e90906085429c853f09d613bc0d690c88247004c13d8193024601f60ea8b5f14d62ccc1b28ff10c5202bc20488190fea1e8c8a983a500fa2a1c7f4848d058a49b412f81d326762dd203ec3650dd6192411887a104ca01f45ba41d5866218ec9be888511021e8c408900907f618741b281d503b24ba42d68b2b21c217d413090ab039a3fac59741d5858a3fa423d41238de208fc31981d51276123c3248641150e2df4091832e83ab0dbc0e8863306621aac31d937d110622043db900906424dfc8708ff102b617d42018ae705ae4c5c7dd82e706f207543278b3103da223c8018313054a130c32d882886434df4443873f110a204441c87f50c760dbc11f8633049a1aac492892916562bb4241861b24864ba429c853f0b5a0b1410a84eb09de06b47f49007051a432403684d901561f4c190842b08522d7420381ed200a0eba1a0c2e9108109ee009827b067f2d2c5aa8b2916a22194831884684f7004c138c19304e24df444090090e7a187c13d401386622d5c5b284a5002629bc5c488631672147c17eca6f1712187456083650a6a0ddc5c78731247e1a6c22a886f067e407c58f9283036f056c98b401385fa004c58f8ac105d20d6c3778b570de206541988b8916ca12940b081b70eb64a0c1bc884d1032205c40e87f51fb60d049b185e90bde17d454580d9244a222459c82c50906109c33083a50b5a137c1e6401385fa004a04fc09f1dfd0c4634d833e802745f45c78b1f15822d5c1748b6502c24a0c7ca9011068221e400942fd86620bf41b78b571712) (ReplayFast.packedGroup 6 0x3c050914f002614b429281ed08ce06cc05481eb08fa0352050c0130a5a14bc050805d03da004c296852f02c102860ad80bb02fe06640d683ac80fb452c03e400f801e0174009852f032e062c26984e301421b8c10c40a18026003c27081a3032e1494297813500a6017429090a304960512007c00f00ba004c29785250a5a02841ab837306ee09e406091d724ca0614916868302461b8c0c040c18142003c00983570a5e14b402e817921460602050c0130a4a14b4007805d097a02848eb91e1030a063c0c882930fd607a47028e3f1b463d2c733885301ca0302050c0130a5e1494296800f00ba05e40be852104ea03f42218435088a12b485181011f02051437a80a10c26497c19687910a0624646c985a90cb206dc0b84187a4c20d320bcc17903da00544168f2a828b004c296805d06e6061a007c0130a4a003a050c23f220500560508e92801f017400990a3002a47846c4805d002614bc2968185031e062c0c884c5033e0d5c1b983770492060408f8eff1c72366c77180e304d237f40a2800e833f01740f48e671c7e368c7958f0d1e7a072408782a1048203067c392d2802b017400984bd0a5e14b400a819d032e066c060835706ee09340c08e931dfe3cbc71c8d9b01da0a846fe817710a635943bb827f0f623b1c10682cc81830174009852f002a14b4060817f035a056c02e81a702f33a4c0bc8dfc830f08c40604015802614bc10c801503d2004c02e852f041503060c08f2a802b0174009852f043214b40d181a5057608c40c386f5047e4c5c90c8353281a0bc4290863501820a34907819f2436136432c83cb00290866009835700ba082e296818103db4294749418182fe02a4235809917164e740c041e98462459c0c341d98e9a05f2080d36927d204020b9c21902e639620bec327052235640be8dd882df05bc6e241d7877212ea04fc09f1e3901de03b8f111db60a8c6cc409f9e32366478b844b1cc100ce019809f1be90056013880d069e00540f540298db600a20eac59f27e905860bf81ad02c1073e18386c5268506ce5b69293156905c60bf81a70d421ab40d9416188d6069c0b081711555072e22192ec8393038c0788d9c838b48b412282b9072621aa0d9c6a9160906b635093b4834f11ac0bf83ad015104ce09983288007012c3c087850ede000c3a3415d81f205720cfc43f11b224ac196415d88c205720cccb0d168a116457441838fc20a2a020c0411e11060657b8aed15d2026457c409b9e4a38ec783809b1b3901067938e3d1b3e01047734175843e3f3a09cc537076d026e0208ee480bb004c0c085250e661ae428084ad0136068c2738191033a069429687310e0e147c24b86c10e061bc4976806502ea12dc1e881830dca15d47f592ef038a09d41948199004e04e41c2879b124e01740af819f02de05e46e0419f9cae05cc6ea405d892e01740af897e80bb37347568e7d00ba3a6401d820a8137004c29281810e621c1c399819f0f561624280851f095a1ae497681ab0136069c1cd851c8357140425686b91226059c15a41a785ae450c0ba419f8026060429287330e62066600984ad0d721bc44a785010e0e147c381852d0a4a4bb403284b7103620f40cc86e507a2464c3eb84e72406062c061817483331c0ca0f8bd502ea4a3c05f92ef0f590606297801282e32c6c18d8ae282bf0acc16040a981522d120aec3f1093d048e6fe8e6302e23592086d24b044e18b408640af83021d5a04ec18503220b5a036c06f0a9d00ae9758fc6802f3f8c2f3884e80270dfc00b80af00562d4c5a8801316762d2c55881230e4e1ad424a8a7f00da2984131851f165101b68a7914b161e0d5c174806c80570dfc00980af16762d2c5a88ab1002e14d423e8533013a147c594849702ba2c3c1c4802b1089027600980170a6a027428f8496813b005c28f80af16a2004c00b86c10a6a2d2c59d847d156214cc0038b2902ba2c3c1c4802b06562bac18d8f2506ca1c0c53082d72212059c3478ccf0e363eec1ce84ba80572ca41b78a61005602720aec63d08160d6c418875b103221341ae867d169d03de7a38f68815f0dfc057801702ba03dc559840b0f8e206440b901f0ffe1edc410815f0e4e1ad424a8a710c962aec23e8007089a1b8c1de83c1062a2ae4326903f0b560de41c48aa703d22aac35982ed0619057e55e8199157503de0ae837f015e005c009815f0a3e1ad43938535033e0e248a78725207e0acc31b80f7094a102c3e387af034d067e35a8727092a14d4159819f0dda12943e38819102e207441c8fdb035a13a436f85ad10ce06ac81f85d106f206cc571829f162906b63e3901f104220747ed88190fea102c3a4853b035640fc1bc819d03662c2c58c861b0856001c0b68e6e83572c5c5988a8506b60ba43c5419f8d6a2c445af8b2b15021bbc1ad863d000e101411b86df0bee2d742e8903f16b60de43fb87c510ad066623e887c82bf05741bf80af0a6a005c009819f0566057c59a8b8516c215743e3819916fd057e276815f0a71069e5988a6908f221fa0cfc51f002d066632686bb0689057e412882320121f1c5b08b5f165610ec31e840506ba2d6a0aec37f024714d4009853281ef2cac53187ef16b902be00b837f00262cf407b8b4516860f4c05740f781ee004c557837f002e1ad4393849514fa2cf4252851f164e)))) (q (q (q (ReplayFast.packedGroup 6 0x4b3c0308279005502be05d80af0cfe0744345841b06e102be05d80fd018203540828119002219fc301860b0d161a3434280650a3e04ac9d886c909a602ba05dc0fd023203ec008873501750306008800f01f6030438392a88183046407d80fd0182003c0028bd3105a4f640088a4d106630ec6408d0318d2326460e8cd30a56012410784ca8213003c4fe40fd824603f40e880110ada15bc2ec81090ada15cc0f24123823203d2084c0110c1a17ec144800f149a330c66e8c9922ea09544d840f5802203d207ec06501f6003c021801104a503ee00892968177004405d92a881d7001468180eb17f502e6008832a80db073403640b1990605ec5fe406d802215b42b78a01140e27fc0588a04808700449544037861232ba008c0430a92004403680428023010c01b8421006e02e4021867f0ab203ec07e914500221b8207ec0b9006e010c2ac800f0c1a15b42fd857323aa362414681e1021205aa07dc04328321b7436d85530bf6010c007860d0ada15cc8ea8d89051a07840c0403781f6096405c800f006d03ee07e80430abe1b6405c860d0ada17ec8f4941901f60a340b8895b02e6042605c8043001e18343468561069a05ba07ec1230cfe1b7ca0280428173010c0a98065008619fc05c81770dc215948ea829501f9018633f868500c103f62b28322817301942b6856f27a2010c2ac8d8880c3063c0c581b0808702e40218061001e357497040f1841e2432022c005074a15b42b79413008903a6002856d19be34445fe8809193502e6021806502b2433a021c17d017210fc030860d0bf60a3403280fd0dae15cc2b681e5026600141d280f1008603a420e800f0ade15c4614816125da168c9af892f19f903f603080f10c1a17ec0be80b9087e0a3433f856d0ae61b8488b85fb0c1a0a3461481f314a903c6030860d0bf605f405c843f051a019436d86dd01f902e60be841d00c201940078005074a15b42b785730ae203c414a92ed26be06640bf81350dae010c0ca8c2903ca404c49b80b90556042437b93b70b2504d60308065000a0e942b7857125da4d7c0bf800f25c219fc2b6856f026a1b820cac00f0d82001401f892f1126334c4c48c80830300141d2856d282629020bec065030201840ca83fd0ada15cc0be81e5259626020bec06503021b6c030817c832b01940c086d7000a0e9407880610db61534007856d0ade15cc2b8804325da4d7c0d381e304360aac00283a515ba067c9668005007e06520d3c06503021b5c36d80610a9a003c614819f9392274c4e6892f0906340a0c0c18100ca19fc370819f07fa17ec030860d0aaa236414680fd82e203f20cfc0650a0215bc2b8806526be060433f817f0dc1060603286dd0301066600283db07c633e20cac161205901860cc870700ca01842aa850108ee0d5c274800f0ada067c0ca800714722904527853910e242420cfc56d033e15bc81a8a3f146e289c52585390d561a6487e419f9102221c39e873f0a721f0a0ccc67f02ee1b849468177001e4fa44e3416182860582030c0650a02003c03080071405018633f817700c21b8438393db00c905860a48c2c80c3019433f86030dae06640b08bbb00ca100436b819f0232140433f850d00c20af20cfc06502ee1b5c0c0c181033315b42b7813482c3003c0bb80650dae06642b785710a024d7c0b080051906341c64d8c3d18d6335410784cb236d06660bb80650dae060600786c10cfe1a2c3468909187a33549f488ec81fb18342fd828b000a0e942b680fc82ef15bc2b880650a024d7c36e86db02ee003c00283a50ada33fc6589413147d05fe03286dd0db6003c2b78553148e33fc658417d985205e600789c682c3058410282aa826716d4002856d026505de00283a50cfe1a2c342856d044a19ca0b9c0050ada2fc4646880519b903a60238c7101d22f9a0b8c005074a17ec2b9822515fd05be30685fb05120a72078c04718fa03c4638416b8b6a00141d2860b0bf6111c2b693fb191a28444e481d31371058602780491829054e2108064828b001c5be4135844e4f42099cc6d18ea2f9c4048c80824700141d2902e8233150c032410188ba126207ed41327d6299a07ac56d0ade1cd4142936881ab09e4233407380ea01cc33740c1800a0e9430585fb04ad02ee6418c3d02d605dc635882d17f902be0a9860f03b611d2054cf550a6e3d5a04ecae908fa2bca02ec1031f5d007615d817302de376200ac4630989003600680068027070c7f681e6801f003c0098015003a02a4195401d803a0dc400a8185001e01740be932d0231007602e8015002602748a7801d03a21bc435c84ad1035027604e8013003a00540c2805d02fa0dcc054c16503564bb204ec015003a003c009932d039646a200ec32b001d00560098525001e507c009852d001e017400a832b0d72140436f822d24ea04cc256851f25da0f4428340158026003c02e832b0a4a0c3c256850124be1482007c0130a4a017400790a3002a06440c5818f030a14b4054809d003a36249ac401d9b1209240e281f90a3e02bc0af801c8153004c02e800f0a4a428c00a81a90a5a14bc0bf8199017606b49b58881110e402439f80f510623e2c28f8b0a8143147c964401580ba004c050852d0a5e05fc0d680a902b6069c00a40a98142017418740a1801e0174050914f0152147c91340a980ba) (ReplayFast.packedGroup 6 0x3c467400b804237d40048e330216080c360800b004f000c0ce8e608013000c7308009022646ca001c003004d002e719813f062a3c4424283250481000e0158003087e00bc6cc80e10056000c78e841d0406110c78b83e3001637d2017c02b0006002402c907102ba10d4017846f20d900be78e80d90042016466380a5015e0adc76d8f11060a0274577402b800610740ad80211ac605bc74480790292122c3a787831d65000e00480210102022402c803900b636640b781011d1203840a4815b040602040448f1d009a00ac0018449230e1d743a3803b1be900ae7448d6300f200aa001ce89018a02fc01783cf097a000c2708e32800703840a4810f24e6000c3ba91bf239a3c3413f8ebe809b0fac1f183e91e423c5c78f84cf020d00e6042808100b200e40dc8e888073002402c84a71e3a4cd46b18203034238cc0a780d080130024013c16f1d11002605b8f19009e008410181490012358c853803901ce009c08a8f1c804f0224040820300423c6402680b71cc200246b190a7004e366402c84c6804f039c01c814901b6009c78e40db87ba00aa013c04f00b2126422491870eba1d1c0a683db1e3e12e478b4009804205240d4804d1e32080c0448059250e4cd478e8d99004e0f743688008804f013478c804f0042080c0448059250e4cd478e8027001e0f744b98df4816f065c0268081235202dc0c28e88816f38cc0108315033a12146fa80b700d102360d08d98809b3c6402780210406036c6b18039011a3a240c58e33027e013478e833907ba40ac39d81850eea1d647308131021e3664120818d1e210136010808d1d12062c719813f01b6358c20e8f19086e3c5c02680df031e3662046c0db1ac6107478c802104060524073808d1e3a10dc2d18f16811b3c6402783dd011a15fc730875902e24cfc0b9c19b1b3105c60cd86d081b7107478c8021087e110c78e8f1702e2036c74441719e3200840c58e33027e01340c7826c826b063c36840db829203bc026c2030b45008677f822d0042036c1128ebf007a020404480850d623b6c026816f1d1205c478e80ef040604d4007902c82e30084044805923da3bfc112822d004205c41d98f1701b63c840408089010a1ac476d80590892128420e81731e320e4487391ae82e7020402c8fae82e3016449540db9e4201641f583e71e3a24ac78b40219dfe05bc74482251d7e00f40408089010a1ac476d804d045a3c846b1802101b6068c0ce81a51c6639846cc817107d60fb41f383e11e3a3c7c78b84e51e3105c607382030102022402c873b01a202343ac8f1d083a4cfc224849881b73a2409e81a31c6500860b78e891ac6089475f803d0102022404286b11db606f411682031e2200846cc80db034238ca06dc16f01b63a220a9c19b1cc1036e09e8d6301ce37d405b8153035d00860738edb009a3c8404782a3262a1d743cc922f03e20c2c2c780db1c66008478f814b0be505be02c8d8880470164943802282d74b947e58d9904da11248c3406780ce37d20b0c45d1f95054e3c1876500cd05460cb8e32829f0fa41ee83e31e3e3c6478b846f099e3f2a09ac1431be904ce08591cd05f24ada095c00f1411048e9d78a068237195439241199f3a07047e786b68093043c18581288057023c02480e7007200ac5db410d86ce1192082c52f031103fe393914e81fb18f442140fb839a409a07ac00f138501b6504806d13f503c61e087cc80b3146c02c401d83b20072009c6af05c50016002801281d7001408640e9800a054206bc00501fd0356002841e8197001491440c3800a2262060c00504f902ee002901a8173001422d40b3800a0aa2058c005023502be0029210814b00148ef40a1800a48c203ac005088101ce002861280e30014348406f8832277a036ca03244227da030c37d13d1016628c852900b2149c2928a07141227ec0308a0d23d6282a032c9eb08b22762030c9fb201e27da02cc5350a4a108a029d0171385011e06292c90102011a028c2152191011e99a80c3018a0ae401680d6808b18ec3238a1e8087192412140158aa2005201bc65103f500ae02480b28053186c137401181c2032a004c00904b900160028071002201bc02c806480230014038806f00ea0044014803700ca143c28f800f0a5a4ec40154037805203d2015c05100ae223400880730ada15bc45e88b3116a228c2d880a480530044002807300ae01542b685730a8e150c2a280290aa600ac0228d1119be43b40588a4c80571514008800500e6151c2a180290aa6015c02a93d9008900a6167801100e6015c029856d0ade25f44cd89a50666053a002c0fd000a062c08c9419128e00ac07d80110ada15bc0078d5d005227544e789d1138a16c4669803718a500a608c94191851001601580fb01fa00440078005005207449eb84670d9a30a452689b119ba326412d8bfa805304640088735000a03f4015800f01f600a46ae917701d100a6082856d0ae643b403283fd0e524b82002c0fd0056003c07d8011000a0e942b6856f005207449eb8043052a04cc05c8c2902c227544e789d1139216c494a93ff041e03aa021c1d1014100a607e802b001e03ec0368005074a2b7400780110ada15bc0148c29112627544e789d1250a16c40238161187632640788cd28053003c021802900c900ae07e81190c0618340578185128e)) (q (ReplayFast.packedGroup 6 0xdc501406f80de00e204bc389141101be007806f141248b40078655014614a48af852f13fa1c14033803680df003c1b7828f05b601ba04ac00f0a622822037c7070001011e007806f06de26dc01c8097245a0dbc383800f13b21ab44fd861d070a18ec28f804713ea102428d89fd0746025416280271fd2197424b88272789025e01c836f001e270c16d828f136e271c4ec861d0c760d5c0008419110a1e8c4088111071a03ec4ff406f801e280c98b800f1386003c037838113b101be007851b0a3e27f4037888510221fd44fa863b09064ba49218761105245b416582c911360fb4115406f837e01ba04ac48300b502463998f92811b1ab402d408b90221fd430d842b0cc602ac1629140810f025411b823508590216393876a81031074290405f80be148a03cc05f026d01c602f80c280cf017c1ac40638116017e007889c80b718ec1e240579c5a3bc42618ef680ab191c0c9404f8d5e13b4078404d8c7a4e0a024c6b50e4e1b7a01eca050636271a01cc00f140500de4fa8a0513f20f4c4fd4033938626ec4f289d313e202d45274031945e4a0c515402f8502479436f4027903222141588510804702a474e402185b6000200fc501000d002e1ff807f10b6021c45d846300e5002646081208007166423691e48003002c6cc81530016366400f8f1d00123a240108d6301ce000c3a780011e3e008c719813d00b2043c0b6848b083a129c78c80c92355007e01080030e9e000478f80231c66002c6cc80091d12007c730858b027212f426192e51e3100860008f1f00123a240138f1d0a6e0082013c00b1b32009c25e80011e3e008c71984c31e324b9478b80030f9601642538399005710741c782e08043016401080278016366499a80011e3e002474480231c66007c7308139087e3c7200fc00b02e5000e0058d990006025c3c180011e3e002474480231c6604f42828f1d01de14dc0da40038f060024744800b1b32358c0738003033601e2001c0091d12008c719813d035d00060048e89004638cc09e800b1b32066c00f87830002358c03c8eb28003002c6cc80091d12000478e81a5004638cc0cd8e61021e04f400f8771025212140ac8f1100923b6c0a780ef0096000c07988f509aa1a941fc8f211e2e00fc3a182111d7e046482d401f8eca002c6cc80091d12066c73091ff1be900060048e89004638cc0058d99000600040ac8df51dfe042c0138f11090a007c3bb87710ede1ef43b2878109f202b49e58ebf1e1a2f6c6b14027801606946cc4023811a002e013800b1cc2008c6fa8003032e38cc08590990055009e0058e6100123a246fa800f01c2009c25e8197082638ca013c00b1cc205440058e6100123a246fa800f033a009c0178d632386008c6fa8127001e000c66384b300d201c424286d520b500be0a1808f044500ae786800f00123a24070823b1dfd008e0058e61033a00ac29784bd00123a240118f1d0e9a358c0478f11032e38cc78f814b001e0384008812f07022822015c00b1cc2002474480231e3a1d346b1808f1e3e052c0078223004f002c730819d1e22003c063800300b211242998283138640fc15181ff1db5008e0048e891e3e003c07080590a6e0fa443d8021897a0622005c15b00123a240708df5069e002c00cc7650f062382005cdf5001247fc7444009831638cc0c88f1100163b6c18580090eba1dcc95f8df48013062c719818f030a39840c88f110012002c76d80191e3e3664151809300b24b4c06980dd04da11249e78f1c80330c2c6cc82a3097a050426180491e321ddc3ba879d0ebe4b4c031826d03ea3c742c78cb88017002425e818b1c660614730810f0322063c6cc804b0006016402a800b004200d40dd8037038e070415f88371d7e0f5c01e8f1909863c7c0ab838b0032022c78e828702bd0086005829300aa062c71981851cc2043c0c88f11031e3664001802100463c7c0ab86d31ac6323c3ae877304820ca477f4023831638cc00181410322063c00582931b32061473081fd023e0e4c12393531ac6323c3ae8767235a37d2010c00b052600240c58e33030a39840c78d990322012c00183d900423c7c2618f1907e20fd41f78f1d1e423c5c136803f25a61d744368cb51dfe08440ba8ebf121e0afa010c18f000606147308d9907fa0fe41f98f1d1e2e3c641c8937b0061002e00181f9030a0644124800a8033024c1fe83f91e3a3c5c09883912185002e0c88f11000607fc81f814680130614730818f1b32024c0c58e33021e0644788800b1e3e01ec3ba875f00123c741368131262a4b4c0668f191db60a4c224843d030a39840c58e33021e002c78f807b0eea1d7c0c78d9900123c7413681911e22024c98a8edb25a60a4c79092f909b23afa004c1851cc2002c0048f1e8017062c719818503223c440c78d990006055c01080190206002a00cc185031e00847308191031638cc0018f1d0046015c26786d308d2358c0138f17084a2ca406780190a3e4c7c048839f1e19009e267816b0eba017c6fa4023831e3c74136818b1c66366478c813507ba07bc6fa402187fa0fe41f9809e8017241c0458edb05720a8c1564009831638cc087807b0ee21d940ad805923c2008c0334003804e3c446fa80091e3e000c7308021062a080c0cb8e330066042c11381cf1e410026042808900b237d40048e330016) (ReplayFast.packedGroup 6 0x27a2015c51f00120182012c51f066a0e7a004c3350a3e00241cf837d05da1ab410e4009804a0cd428f89df13b60024015802d8a5a27e2015c6ab094a43ec43786ff0bca179c87040258a3e00944ef833500120262012c6470f9226da002d1010009007635a86de80170b6c01b800080130024005401980b2148200ac23d0305002e4eb89e906c226ca004c00906c62962004ca5706d62b92001c0030012010474d400980060374670818f1b46039406f80e31e9635ac78685510012478400a400981ae030413580748007010c71f8e05021604ec00c80251e9a010c71f801d09863d1425e80091e960fa4702813b0076012c67087692056002c79581330412084c10b8ecd1dd23c347a781c10b3e0754001802d1ede0a9c039400b808638fc0258e05007604ec0128f4d00123d2c1f48769205600742618f45097a002c85b85352832000410a820700b500760128f4d008638fc702810b003a1d8c3b7807a803b010c71f8e050276042c00cc00f024100260218e3f1c0a042c09d80091d36007400c4009801614d4004805d1e890026015800b0a6a00947a680431c7e3814085813b00960f7c2618081007e040c0198f43001e00947a680431c7e130c1ef8e05021604ec2ad9215001210742e293851e9d00ae0158043004a3d3471f845d1e8a130c2248da31c0a07bc0128f4d07be11747a2403387ee00ca015c00b004a00ac7a28049008d00ce101803302aa018a024c0251e9a010c71f84c3031e00fe70280431c7e0074466402b801638140218e3f007e233401f846f0a6a00947a680431c7e3814085813b097a4b947a181210ed21f7c02380f907e20e640158498807f009401f8047831e42da01fc01d033615441f880468017002c02484bd06fd002e02480251e9a010c71f8e05021641ec0128f4d008638fc702810b02760fa41f283ed07be002c7a58f431e9e3d1400e805f1e5600fc09687710eca01a4846850880d310dc8c9403f808638fc6708309007e3ba2024c049008638fc4668e04809300947a680431c7e3814085813b009612f42618f4502421da4034930f25be01247a54069808638fc702810b027604843b687ed004a3d3403584fb00fe3a6c03486c104060c748898f2a80ff010c71f8e05021647c2012c543010601fc7a58e051cce009474d80ef11a10096733807f1e96381404383430049021e73380431c7e3814085813b024201a43b187590ef6063c0c88da31e7a024c043837b02c5021e07292d28107061403f8f4b008638fc702810b02763a6c077800f00310206007836c808f399c0238e0480ff0204210807e8103029c00e407f9c0a3a6c02080431c7e042c09d80198032048202dcf4f1f823ba2024c1611e85010607380411ad5011e94380248087062c0cb8e671d36010c4688e0480673cac10780331d99010e07081a11b45010667080ef01da03847a58f0d1b464cd48388635086609ac05c80b320d900ce7958209042e3ba48ca8f4e805b09dc2c0911680170f7c1f28f4507363d0a002d0bd0772001434384bb080218143168e5b08221784976850d008e018c9a780f308ea0ed49b64005800a01fc31683b91cb6146485e8f8103860bdc0168f9f00164d3a002c51f0c5a0ee472d8519217a3e042088047269e41c40ef82f70696010c002802d0cae3e7c9a9926b01064bb40c48779006612cc0504033801e0ee49768f8124da42f41a581d70d02032c1bb8187073e00cc020809b0a6e3a0a019c9c300660b1c11489b1137e270414b89b4808f0ffc249806280871044379865301d500fe1cd845f087246242cf81c708ae01ca01bc28f1405003602c80810086003428d89fd083a14bc01b400d8086281402c800d0086024409289f713fa01244fb89fd0cfa212c7b89375118a186c2028125109a1fc421588550e7e1fe4804863d05b20e9c01f85bd0ad21e34228853f09e6023c5198fbd0a2a011c255808700210126202863d0c36291445788b10d424dd417d872d110a016c27884f301da1fd43ff881108e2113492184dd0b922182006c00d00862812006c707024a107402c8497001a107424b812513fa341468489f714124dd40248884801b27f41ab800d01ee13b43364049880a18f430d87f50ffe204440a842b1dda0a640264043808601644fe4043811a27dc202863d024a010c4ff80491412197404e40498a6a1c9c385800d009216b42e88a01278619b2021c535011a27dc202863d024a186c02187270e16003402485ad13f61bb404588190fea1ffc408842b1dda198414c87f6811714bc4554043811a27dc202863d024a282404589eb013e08cc11b82390086025c19b882e813f1bac3fb802713f5010e50484050c3627ac02182330472027404bc4050c361fd4408842b2486494c026408b8dd615a4202863d0c3602743fa88110fee022c215804d06de09444db408b812e26dc202863d0ffe20440458ba71385025e30d809f13b21ab4258805b110a09443fa8f8c811b27dc092861b083a18cc31589b713fe15a404b8a0900b2125c04f87030e123d2c127808d13b1027e2d9809d910a12c44ec40978e4e18cc04b8085051e000204bc08505b5025631682d480df194c05d40478dda102c07e4029808e003c04b806f262e147c16b8351045e180428d870b13fa02745e78a511466285c04a85df005102764fe852f0e4e))) (q (q (ReplayFast.packedGroup 5 0x1cf408b89c6804f14c44fb804513d6280c30c89fb00be0aba012c0530043016435e8189004a008435d86b50a62003c4ef89db13c6013c4f34025804a1ad40138693072d009e39080250d6a1af43418027170a48e4437901f000a08fc1aa800f02b600c2013c721004a008435a869f0d0613b40138005801e0012013d109001e00f4365835722fd009629887210e3e008435d86b500c20094007834900c6012402180470082102c01340258e321a0c012805480c7003c0248043008e01044e183c91fbe126a030c7190e421a0c8aa8355047e002202ad3470011008635e800f13f1002602a8020800b002400240118012004202fc00902450176004869c8033002400c405b80124c7a02ac0092175012e0048a88809300245294047801228c2022c009140d010e0048a4a80830024511403f80122e0201dc009168d00de0048b5480670024290402d80120dda015c00916c500a691c887710221ffc30c847d1fa62e9c33b85a6804f0eac403849a804b0e248844009801205e2006cb0d14fa0dec574400b88fa0092004c00d004e003c0048a0913f6280c31d805913fa147c4fa84090c36002c87083a525da27e2004c00900521c9c00789eb13f60ba4298808513ee270c11b802b005a206440e87ff10723f6c19d8379207e14bc50082f313f100b629886e913ed00ae1ab807c80530034013c00f14090026006800f140a1ad439380ff001100360078027140614c400640278256003c4fd80650052056c013805513ed009e007805913fa1b0409586a113321a5c01388830fc61b2c276802c804f4e04501400d801a147c4fa40258816004a00fc6af01e1006e32a8fe6800b00142904011803640fa005c40909064c9c0134009a02e002a002c9fb136e009427e89c71efe21d43d9800513b2271c34d82e7007a043417f81cd1f0227fa002c025138e3dfc43c873f10de407c43b87ff00121a6c28c89fd13b20b9c00f89ff000a280c00889f6803f1ad4169831f0b5a0c54372801f14050046205847d0cd643e431e851508a214fc049814b002100265048009004a1c34015800500d900ae01289d913f627fc3568699220a43fc19e886f1ee21c3c022852d14510026012800913ce0b744f24009804a00244de82dd13750026012800913861064442888110221cf4882912d0d26290c85e85ad0a962e12004c9fb00120094313802b00660de450286ad004a1a4c16e91071eea19ec0ad824905ee271c17a8a40806727cc4f793c1201a27e429689ec805700cc015822080670774517402ba01a44cc0ee86991442025452140258a3e281a004c51f001228c44df8025005606fc4408f7b1e26) (ReplayFast.packedGroup 4 0x14c402c80390a5e001c1498009001e0e24008800304920cac4cc82011e5e3b8c151829b1b3600040c791d110b1000e01083890e4a17e42978039052614c400e80110006002402c800702ce066c0b28185003e005c0118033054201e400082ef24ce02f41398014803f0a4c8ec91d103fe01da004c0590211000e149800909fa000a00dc3870035004e0368044801b003429786b50e4a194c59d8013000e2d42009c00d0a5e2d44006852f0d6a01645a680370c322d2c020884d023a1b7a006c0130019007681f92f507ae0f5401a8089239e07f403b40138d6a14bc3928653000e13a40098b43003e2d7a009d03f0a5e0514006c0130019005e0188d86801b1ad4371800d0a5e046c81f86f30d1203a4023801700020a6c02b401782d21b8a009c00d0a5e1ad43928653023640fc97a83d707aa479401a86e724c6473c03b400d8a5e1ad43928653023640fc02c8043000e003454e8a91003a219c41a90090f8e2a6a006c00d0d6a046c2978043000e40fc36f85ad150a11f4009801710cd003635a811b004a14bc02180070e4a194c81f86f3005e1b8c00680e9008f390c7a84025801e009200ec5ad0039010e35a811b150d000e01680028083402439e904f1f7900f602c8004806336b429b8daa804f27e40138a09008a27ac501937d1102)) (q (ReplayFast.packedGroup 3 0x1e1228655070e455402d863500cd001600086f50b5a0e1c0018357048a1954010803902b6035405884a303360b0c00280710079001602c81f70a6214bc0828005005600ec01b800b007d001630c923f10ee21bc408901f0a262d649c48b3c800314c400089c3000a001c02c8a82800f000454080390c32000447188df14fa18f4205847d00821fec411884d089a114429c853f009a142c29783df01c2052c02883a914fd0016000804a8007000400192e701e9000e00080030caa03d2001d26700b2000a000c0390002151c2988105001e05e402289fb0d3600a44fb400382ca00640388004800300041c4800c8003) (q (ReplayFast.packedGroup 1 0x14b400940018032000400380030336006a001c001070e000c0168001000e001401c838700060d5c0378273241a0174297800f008a27dc4fd82af13f1) (ReplayFast.packedGroup 0 0x1e01140018027138e1a6c4fc8001141243fc4fd40038a5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29771 : (runProg 6 (evenMask 217) (s29771,get4 s29771 0) p29771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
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
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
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
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h32 h64 h74 h78 h79 h90 h91 h96 h106 h109 h110 h111 h120 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29771 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z969 u91 91),(R (R (R Z4833 u32 32) u78 78) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1864 68),Z6034,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2741 117),(R Z7131 u74 74),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z169 68),Z3882,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1120,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1120,Z1120⟩,⟨Z2042,Z6342,Z2042,Z2042⟩,⟨(R u121 Z2937 121),Z7423,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4334 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1311,(R Z5494 u91 91),Z1311,Z1311⟩,⟨(R u106 Z2271 106),Z6654,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3183 u46 46),Z7643,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u79 Z733 79),Z4614,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1571,(R (R Z5645 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2599,Z6934,Z2599,Z2599⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1006 68),(R Z4856 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1928,(R Z6100 u64 64),Z1928,Z1928⟩,⟨(R u53 Z2759 53),(R Z7201 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4006 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1137,(R Z5303 u120 120),Z1137,Z1137⟩,⟨(R Z2082 u120 120),Z6410,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3000 57),Z7462,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4434 u32 32) u96 96),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1415 u32 32),Z5521,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u110 (R (R Z2398 u78 78) u109 109) 110),(R Z6734 u74 74),(R u110 (R (R Z2398 u78 78) u109 109) 110),(R u110 (R (R Z2398 u78 78) u109 109) 110)⟩,⟨(R u111 Z3256 111),(R Z7687 u64 64),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z4686,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u65 Z1700 65),Z5719,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z6999,Z2658,Z2658⟩,Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3800,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z4890 u78 78) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1966,Z6178,Z1966,Z1966⟩,⟨(R u53 Z2817 53),Z7259,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z277,(R Z4042 u78 78),Z277,Z277⟩,⟨Z1180,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1180,Z1180⟩,⟨Z2197,Z6474,Z2197,Z2197⟩,⟨Z3052,Z7512,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4461 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1472,(R (R Z5602 u32 32) u96 96),Z1472,Z1472⟩,⟨(R (R Z2480 u46 46) u64 64),Z6770,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3341,Z7742,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z840 65),(R Z4767 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,Z5838,Z1782,Z1782⟩,⟨Z2679,(R Z7062 u74 74),Z2679,Z2679⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3858,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1098,(R (R Z5118 u32 32) u96 96),Z1098,Z1098⟩,⟨Z2010,Z6262,Z2010,Z2010⟩,⟨Z2882,(R Z7342 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4202 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5412 u90 90) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u111 Z2233 111),(R Z6568 u64 64),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R Z3100 u122 122),Z7586,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z609,Z4518,Z609,Z609⟩,⟨Z1509,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1509,Z1509⟩,⟨Z2497,Z6823,Z2497,Z2497⟩,⟨Z3390,(R Z7817 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z913,(R (R Z4806 u78 78) u91 91),Z913,Z913⟩,⟨(R u4 Z1828 4),(R Z5958 u74 74),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2717 u120 120),(R Z7089 u74 74),(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3725,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z978 4),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),Z6050,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2745 117),(R Z7145 u74 74),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3886,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1124,(R (R Z5245 u32 32) u96 96),Z1124,Z1124⟩,⟨Z2050,Z6354,Z2050,Z2050⟩,⟨(R u121 Z2941 121),(R Z7433 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z387,(R (R Z4354 u91 91) u120 120),Z387,Z387⟩,⟨Z1349,(R Z5508 u91 91),Z1349,Z1349⟩,⟨(R u106 Z2280 106),(R Z6671 u64 64),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u110 Z3204 110),Z7647,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4638 u109 109),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u79 Z1595 79),(R (R (R Z5649 u32 32) u96 96) u120 120),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2609,(R Z6958 u64 64),Z2609,Z2609⟩,Z3486⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1013 68),(R (R Z4872 u78 78) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1946 u46 46),(R Z6114 u74 74),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2763 53),Z7220,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z225,(R (R Z4018 u78 78) u109 109),Z225,Z225⟩,⟨Z1158,(R (R Z5322 u90 90) u91 91),Z1158,Z1158⟩,⟨(R u57 Z2100 57),Z6425,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3010 57),Z7472,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4439 u32 32) u96 96) u109 109),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R Z5589 u32 32) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨(R u111 (R u79 Z2437 79) 111),(R Z6739 u74 74),(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨Z3302,Z7695,Z3302,Z3302⟩⟩,⟨⟨Z758,Z4698,Z758,Z758⟩,⟨Z1724,Z5732,Z1724,Z1724⟩,⟨Z2663,(R Z7021 u64 64),Z2663,Z2663⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3823,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4895 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1977,Z6194,Z1977,Z1977⟩,⟨(R u53 Z2821 53),(R Z7292 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z291,Z4142,Z291,Z291⟩,⟨Z1189,(R Z5371 u90 90),Z1189,Z1189⟩,⟨(R Z2210 u47 47),Z6494,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3074 u64 64),Z7525,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4466 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1481,(R (R Z5607 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u111 (R u110 Z2484 110) 111),Z6781,(R u111 (R u110 Z2484 110) 111),(R u111 (R u110 Z2484 110) 111)⟩,⟨Z3355,Z7757,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4787 u78 78) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,Z5854,Z1790,Z1790⟩,⟨Z2684,(R Z7070 u74 74),Z2684,Z2684⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3862,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1104,(R (R Z5122 u32 32) u96 96),Z1104,Z1104⟩,⟨(R u111 Z2014 111),Z6286,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2914 57),(R Z7376 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4230,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,Z6594,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7596 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4529,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1519,(R (R Z5633 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6846,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3417,(R Z7836 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z917,(R (R Z4811 u78 78) u91 91),Z917,Z917⟩,⟨(R u4 Z1836 4),Z5974,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2725 53),(R (R Z7106 u64 64) u74 74),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3732,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z986 4),(R Z4843 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1900 117),Z6066,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2751 117),(R Z7161 u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3984 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1128,Z5261,Z1128,Z1128⟩,⟨Z2056,Z6370,Z2056,Z2056⟩,⟨(R (R u121 Z2945 121) u122 122),Z7442,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u1 Z401 1),Z4374,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1365,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1365,Z1365⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6710 u64 64),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R Z3233 u64 64),(R Z7659 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R Z4658 u120 120),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u1 Z1663 1),Z5657,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,(R Z6970 u64 64),Z2623,Z2623⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1027 53),(R (R Z4881 u78 78) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u110 Z1952 110),(R Z6138 u74 74),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u117 Z2787 117),Z7230,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z249,(R Z4027 u78 78),Z249,Z249⟩,⟨Z1165,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1165,Z1165⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6446 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3014 57),(R Z7478 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z520 79),(R (R Z4444 u32 32) u96 96),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5593 u32 32) u96 96),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u111 (R u79 Z2447 79) 111),(R Z6746 u74 74),(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨(R (R Z3314 u96 96) u120 120),Z7705,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4752 u78 78) u90 90),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R Z1738 u42 42),Z5740,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2668,(R Z7038 u74 74),Z2668,Z2668⟩,Z3550⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3829,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1079,(R (R Z4900 u78 78) u120 120),Z1079,Z1079⟩,⟨(R Z2001 u47 47),Z6214,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2845 117),Z7298,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z306 u15 15),Z4162,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R Z1207 u32 32),(R (R Z5395 u90 90) u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u111 Z2221 111),Z6514,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3086,(R Z7556 u64 64),Z3086,Z3086⟩⟩,⟨⟨(R u68 Z580 68),Z4478,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1497,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1497,Z1497⟩,⟨(R u111 Z2489 111),Z6785,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3375,(R Z7781 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z879,(R (R Z4794 u78 78) u90 90),Z879,Z879⟩,⟨Z1814,Z5860,Z1814,Z1814⟩,⟨Z2694,(R Z7074 u74 74),Z2694,Z2694⟩,Z3610⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3874,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1110,(R (R (R Z5195 u32 32) u90 90) u96 96),Z1110,Z1110⟩,⟨Z2022,Z6302,Z2022,Z2022⟩,⟨(R u57 Z2920 57),(R Z7397 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4266 u90 90),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2259,Z6610,Z2259,Z2259⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7617 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z657,Z4542,Z657,Z657⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z5637 u32 32) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6868 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3424⟩,⟨⟨Z940,(R (R Z4822 u78 78) u120 120),Z940,Z940⟩,⟨(R u68 Z1851 68),Z5990,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2731 53),(R Z7112 u74 74),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3738,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z992,(R Z4852 u78 78),Z992,Z992⟩,⟨(R u117 Z1913 117),Z6078,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2755 53),Z7190,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1132,Z5267,Z1132,Z1132⟩,⟨Z2078,Z6394,Z2078,Z2078⟩,⟨(R u57 Z2951 57),Z7451,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4426 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1397,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1397,Z1397⟩,⟨(R u110 (R u106 Z2385 106) 110),Z6725,(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R u111 Z3243 111),(R Z7672 u64 64),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4678 u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1680,Z5692,Z1680,Z1680⟩,⟨Z2645,(R Z6981 u64 64),Z2645,Z2645⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3789,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z4885 u78 78) u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1962,(R Z6150 u74 74),Z1962,Z1962⟩,⟨(R u53 Z2807 53),(R Z7247 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z264,(R Z4038 u78 78),Z264,Z264⟩,⟨Z1176,(R (R (R Z5347 u32 32) u90 90) u96 96),Z1176,Z1176⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6455,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u121 Z3028 121),Z7501,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z546,(R (R (R Z4454 u32 32) u96 96) u120 120),Z546,Z546⟩,⟨Z1450,(R (R Z5597 u32 32) u96 96),Z1450,Z1450⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6764,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3323,(R Z7732 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4756 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u106 Z1755 106),Z5802,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2673,(R Z7056 u74 74),Z2673,Z2673⟩,Z3581⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3837,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1090,(R Z5100 u91 91),Z1090,Z1090⟩,⟨(R u111 Z2005 111),Z6234,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R Z2857 u120 120),(R Z7306 u64 64),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u79 Z327 79),Z4178,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R Z1229 u96 96),(R Z5405 u90 90),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2225,Z6538,Z2225,Z2225⟩,⟨Z3096,Z7576,Z3096,Z3096⟩⟩,⟨⟨(R u68 Z592 68),Z4490,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1505,(R (R (R Z5625 u32 32) u96 96) u109 109),Z1505,Z1505⟩,⟨(R u110 Z2493 110),(R Z6792 u64 64),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3382,Z7801,Z3382,Z3382⟩⟩,⟨⟨Z888,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z888,Z888⟩,⟨Z1818,Z5867,Z1818,Z1818⟩,⟨(R Z2713 u120 120),(R (R Z7081 u64 64) u74 74),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3878,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1116,(R (R Z5222 u32 32) u96 96),Z1116,Z1116⟩,⟨Z2032,Z6318,Z2032,Z2032⟩,⟨(R u57 Z2927 57),Z7405,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4302 u90 90),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1302,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1302,Z1302⟩,⟨(R Z2266 u42 42),Z6630,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7632 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z664,Z4598,Z664,Z664⟩,⟨Z1553,(R (R Z5641 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2581,(R (R Z6900 u64 64) u74 74),Z2581,Z2581⟩,Z3430⟩,⟨⟨(R Z964 u91 91),(R (R (R Z4829 u32 32) u78 78) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1859 68),Z6010,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2737 117),(R Z7122 u74 74),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z970,(R (R (R (R Z4834 u32 32) u78 78) u96 96) u120 120),Z970,Z970⟩,⟨Z1871,Z6038,Z1871,Z1871⟩,⟨(R u117 Z2742 117),(R Z7135 u74 74),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3883,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1121,(R (R Z5240 u32 32) u96 96),Z1121,Z1121⟩,⟨Z2044,(R Z6346 u64 64),Z2044,Z2044⟩,⟨(R u121 Z2938 121),Z7424,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4338 u91 91) u109 109),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1344,(R (R Z5495 u91 91) u120 120),Z1344,Z1344⟩,⟨(R u106 Z2272 106),Z6666,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u110 Z3198 110),Z7644,(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4622 u109 109),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R Z5646 u32 32) u96 96),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2602,Z6935,Z2602,Z2602⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3759,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1008 68),(R Z4857 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1931,(R Z6102 u74 74),Z1931,Z1931⟩,⟨(R u53 Z2760 53),Z7204,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4008 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1146,Z5312,Z1146,Z1146⟩,⟨Z2083,Z6414,Z2083,Z2083⟩,⟨(R u57 Z3001 57),Z7466,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4435 u32 32) u96 96),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1418,Z5525,Z1418,Z1418⟩,⟨(R u111 Z2432 111),(R Z6736 u74 74),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R u111 Z3257 111),Z7688,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R Z4694 u120 120),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1706,Z5720,Z1706,Z1706⟩,⟨Z2659,(R Z7000 u64 64),Z2659,Z2659⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3801,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4891 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u110 Z1968 110),Z6182,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u53 Z2818 53),(R Z7264 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4043 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1181,(R Z5352 u90 90),Z1181,Z1181⟩,⟨Z2198,Z6486,Z2198,Z2198⟩,⟨Z3066,Z7516,Z3066,Z3066⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4462 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1473,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1473,Z1473⟩,⟨(R u111 (R u110 Z2481 110) 111),Z6773,(R u111 (R u110 Z2481 110) 111),(R u111 (R u110 Z2481 110) 111)⟩,⟨Z3351,(R Z7747 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,(R Z5839 u120 120),Z1787,Z1787⟩,⟨Z2680,(R Z7066 u74 74),Z2680,Z2680⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3859,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1100,(R (R (R Z5119 u32 32) u96 96) u109 109),Z1100,Z1100⟩,⟨(R u111 Z2011 111),Z6266,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R Z2883 u64 64),(R Z7352 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4203 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z5418 u32 32) u91 91) u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u111 Z2234 111),Z6570,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R Z3101 u122 122),(R Z7587 u64 64),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R Z620 u15 15),Z4520,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1510,(R (R (R Z5630 u32 32) u96 96) u109 109),Z1510,Z1510⟩,⟨Z2498,(R Z6828 u64 64),Z2498,Z2498⟩,⟨Z3412,Z7821,Z3412,Z3412⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z4808 u78 78) u91 91),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u4 Z1831 4),Z5962,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2718 u120 120),(R Z7093 u74 74),(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3726,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z980 4),(R Z4838 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),Z6054,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2747 117),(R Z7150 u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3950,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1125,(R (R Z5246 u32 32) u96 96),Z1125,Z1125⟩,⟨Z2052,Z6358,Z2052,Z2052⟩,⟨(R u121 Z2942 121),Z7434,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4358 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,(R (R Z5509 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u106 Z2282 106),(R Z6672 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3206 u122 122),Z7650,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z4642 u109 109),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u79 Z1599 79),(R (R Z5650 u32 32) u96 96),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R Z2610 u122 122),Z6961,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3775,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),(R Z4873 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1948 u46 46),(R Z6118 u74 74),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2784 117),Z7221,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z228,(R Z4022 u78 78),Z228,Z228⟩,⟨Z1160,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1160,Z1160⟩,⟨(R u57 Z2102 57),Z6426,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3011 57),(R Z7473 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4441 u32 32) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R (R Z5590 u32 32) u96 96) u109 109),(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96)⟩,⟨(R u111 Z2444 111),(R Z6740 u74 74),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R Z3311 u120 120),(R Z7696 u64 64),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z771,Z4702,Z771,Z771⟩,⟨(R Z1734 u42 42),Z5737,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2665,(R Z7026 u64 64),Z2665,Z2665⟩,Z3546⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3826,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4896 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1984,Z6202,Z1984,Z1984⟩,⟨(R u53 Z2822 53),Z7295,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z302 u15 15),Z4146,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1192,(R Z5387 u90 90),Z1192,Z1192⟩,⟨(R Z2212 u47 47),Z6502,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3075 u64 64),Z7529,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4467 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1490,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1490,Z1490⟩,⟨(R u111 Z2485 111),Z6782,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3357,(R Z7758 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z859,(R (R Z4788 u78 78) u90 90),Z859,Z859⟩,⟨Z1805,Z5855,Z1805,Z1805⟩,⟨Z2689,(R Z7071 u74 74),Z2689,Z2689⟩,Z3599⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3866,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1105,(R (R (R Z5123 u32 32) u96 96) u120 120),Z1105,Z1105⟩,⟨(R u111 Z2018 111),(R Z6290 u64 64),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z2916 57),(R Z7382 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4242,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1244 57),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2247,(R Z6598 u64 64),Z2247,Z2247⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7599,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z653,Z4530,Z653,Z653⟩,⟨Z1520,(R (R (R Z5634 u32 32) u96 96) u120 120),Z1520,Z1520⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6847 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3418,(R Z7842 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z930,(R (R (R Z4813 u32 32) u78 78) u96 96),Z930,Z930⟩,⟨(R u4 Z1837 4),Z5978,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2726 53),(R Z7107 u74 74),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z987 4),(R Z4844 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1903 117),Z6070,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),(R (R Z7162 u64 64) u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z3987 u78 78) u90 90),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1129,Z5262,Z1129,Z1129⟩,⟨Z2060,Z6374,Z2060,Z2060⟩,⟨(R u57 Z2947 57),(R Z7443 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4378,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1367,(R (R Z5514 u32 32) u96 96),Z1367,Z1367⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6712 u64 64),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7662,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z742 79),Z4666,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u1 Z1666 1),Z5660,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2634,Z6972,Z2634,Z2634⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),(R (R Z4882 u78 78) u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1954,(R Z6140 u74 74),Z1954,Z1954⟩,⟨(R u117 Z2788 117),(R Z7237 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z250,(R Z4028 u78 78),Z250,Z250⟩,⟨Z1172,(R (R (R (R Z5344 u32 32) u90 90) u96 96) u109 109),Z1172,Z1172⟩,⟨(R u110 (R u106 Z2163 106) 110),Z6450,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u57 Z3015 57),Z7481,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4446 u32 32) u96 96),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R (R Z5594 u32 32) u96 96) u120 120),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u111 (R Z2448 u109 109) 111),(R (R Z6747 u64 64) u74 74),(R u111 (R Z2448 u109 109) 111),(R u111 (R Z2448 u109 109) 111)⟩,⟨(R (R Z3315 u96 96) u120 120),Z7721,(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4753 u78 78) u91 91),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u106 Z1743 106),(R Z5743 u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2670,(R Z7042 u74 74),Z2670,Z2670⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3830,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1082,(R Z4901 u78 78),Z1082,Z1082⟩,⟨(R Z2002 u47 47),Z6226,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2846 117),Z7299,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z307 u15 15),Z4166,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R Z1208 u32 32),(R (R Z5399 u90 90) u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u111 Z2222 111),Z6526,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3087,(R Z7566 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u68 Z581 68),(R Z4482 u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1498,(R (R Z5622 u32 32) u96 96),Z1498,Z1498⟩,⟨(R u111 Z2490 111),Z6786,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3376,Z7785,Z3376,Z3376⟩⟩,⟨⟨Z882,(R (R (R Z4795 u78 78) u90 90) u120 120),Z882,Z882⟩,⟨Z1815,Z5861,Z1815,Z1815⟩,⟨Z2696,(R Z7075 u74 74),Z2696,Z2696⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3875,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1113,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1113,Z1113⟩,⟨(R u111 Z2023 111),Z6306,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u57 Z2921 57),Z7399,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4278 u90 90),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2261,Z6622,Z2261,Z2261⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7621,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z658,Z4546,Z658,Z658⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R Z5638 u32 32) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6873 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3425⟩,⟨⟨Z941,(R Z4823 u78 78),Z941,Z941⟩,⟨(R u68 Z1853 68),Z5998,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2732 53),(R Z7116 u74 74),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z999 68),(R Z4853 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1919 u109 109),Z6082,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2756 53),Z7191,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1134,(R Z5285 u109 109),Z1134,Z1134⟩,⟨(R Z2079 u120 120),(R Z6398 u64 64),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2953 57),(R Z7452 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4427 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1398,(R (R Z5518 u32 32) u96 96),Z1398,Z1398⟩,⟨(R u110 (R u106 Z2386 106) 110),(R Z6730 u64 64),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u111 Z3245 111),Z7676,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z4680 u120 120),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R u65 Z1689 65),Z5693,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2647,(R Z6991 u64 64),Z2647,Z2647⟩,Z3503⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3794,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4886 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1963,(R Z6162 u74 74),Z1963,Z1963⟩,⟨(R u53 Z2808 53),Z7251,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z270,(R Z4039 u78 78),Z270,Z270⟩,⟨Z1177,(R (R (R (R Z5348 u32 32) u90 90) u96 96) u120 120),Z1177,Z1177⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z6456,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R u121 Z3036 121),Z7502,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1469,(R (R Z5599 u32 32) u96 96),Z1469,Z1469⟩,⟨(R (R Z2476 u46 46) u47 47),Z6767,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3327,Z7739,Z3327,Z3327⟩⟩,⟨⟨Z811,(R (R Z4764 u78 78) u120 120),Z811,Z811⟩,⟨Z1761,(R Z5818 u109 109),Z1761,Z1761⟩,⟨Z2675,(R Z7057 u74 74),Z2675,Z2675⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3840,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1093,(R (R Z5102 u32 32) u96 96),Z1093,Z1093⟩,⟨Z2007,Z6242,Z2007,Z2007⟩,⟨Z2878,Z7310,Z2878,Z2878⟩⟩,⟨⟨Z330,Z4182,Z330,Z330⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5408 u90 90) u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u111 Z2226 111),Z6546,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3097,(R Z7577 u64 64),Z3097,Z3097⟩⟩,⟨⟨Z599,(R Z4498 u120 120),Z599,Z599⟩,⟨Z1506,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1506,Z1506⟩,⟨(R u110 Z2494 110),Z6796,(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨Z3384,(R Z7802 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z890,(R (R Z4802 u78 78) u91 91),Z890,Z890⟩,⟨(R u4 Z1822 4),Z5903,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2714 u120 120),(R Z7084 u74 74),(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3879,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1117,(R (R Z5235 u32 32) u96 96),Z1117,Z1117⟩,⟨Z2033,Z6322,Z2033,Z2033⟩,⟨(R u57 Z2928 57),Z7409,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4303 u90 90),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1304,(R Z5474 u91 91),Z1304,Z1304⟩,⟨(R Z2268 u42 42),Z6634,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3180 u64 64),Z7633,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z666,(R Z4606 u120 120),Z666,Z666⟩,⟨Z1564,(R (R Z5642 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2582,Z6904,Z2582,Z2582⟩,Z3441⟩,⟨⟨Z966,(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),Z966,Z966⟩,⟨(R u68 Z1860 68),Z6022,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2738 117),(R Z7126 u74 74),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3719,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z973 4),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1874 53),Z6042,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2743 117),(R (R Z7136 u64 64) u74 74),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3884,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1122,(R (R Z5242 u32 32) u96 96),Z1122,Z1122⟩,⟨Z2046,(R Z6348 u64 64),Z2046,Z2046⟩,⟨(R u121 Z2939 121),Z7428,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4342 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1346,(R Z5500 u91 91),Z1346,Z1346⟩,⟨Z2275,(R Z6669 u64 64),Z2275,Z2275⟩,⟨Z3199,Z7645,Z3199,Z3199⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z4626 u109 109),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u79 Z1593 79),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R Z2607 u122 122),Z6940,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),(R Z4870 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,(R Z6106 u74 74),Z1937,Z1937⟩,⟨(R u53 Z2761 53),Z7205,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4014 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1151,(R (R Z5313 u90 90) u91 91),Z1151,Z1151⟩,⟨(R u57 Z2095 57),Z6418,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3002 57),(R Z7467 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z466 u42 42),(R (R (R Z4437 u32 32) u96 96) u109 109),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R Z1419 u32 32),Z5535,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u111 (R u79 Z2434 79) 111),(R Z6737 u74 74),(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨Z3259,Z7691,Z3259,Z3259⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R Z4696 u120 120),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1712,Z5722,Z1712,Z1712⟩,⟨Z2660,(R Z7008 u64 64),Z2660,Z2660⟩,Z3533⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3803,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4893 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u110 Z1970 110),Z6186,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u53 Z2819 53),(R Z7271 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4047 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1182,(R Z5356 u90 90),Z1182,Z1182⟩,⟨Z2204,(R Z6490 u64 64),Z2204,Z2204⟩,⟨Z3072,Z7520,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4463 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1474,(R (R Z5605 u32 32) u96 96),Z1474,Z1474⟩,⟨(R u111 (R u110 Z2482 110) 111),Z6777,(R u111 (R u110 Z2482 110) 111),(R u111 (R u110 Z2482 110) 111)⟩,⟨Z3352,(R Z7753 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4784 u78 78) u90 90) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,(R Z5843 u120 120),Z1788,Z1788⟩,⟨Z2681,(R (R Z7067 u64 64) u74 74),Z2681,Z2681⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3860,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1101,(R (R Z5120 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u111 Z2012 111),Z6270,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R Z2884 u64 64),Z7356,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),Z4218,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1235,(R Z5429 u91 91),Z1235,Z1235⟩,⟨Z2235,Z6574,Z2235,Z2235⟩,⟨(R Z3102 u122 122),Z7591,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4522 u109 109),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1517,(R (R (R Z5631 u32 32) u96 96) u109 109),Z1517,Z1517⟩,⟨Z2499,(R Z6838 u64 64),Z2499,Z2499⟩,⟨Z3413,(R Z7822 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z4809 u78 78) u91 91) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u4 Z1833 4),Z5966,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2721 53),(R (R Z7094 u64 64) u74 74),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3727,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z982 4),(R Z4840 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1887 53),Z6058,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2748 117),(R (R Z7151 u64 64) u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z175,Z3954,Z175,Z175⟩,⟨Z1126,Z5247,Z1126,Z1126⟩,⟨Z2053,Z6362,Z2053,Z2053⟩,⟨(R u121 Z2943 121),Z7437,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4362 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1363,(R (R Z5510 u32 32) u96 96),Z1363,Z1363⟩,⟨(R u106 Z2284 106),Z6682,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3211,(R Z7651 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z739 79),Z4649,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5651 u32 32) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R Z2611 u122 122),Z6964,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3776,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),(R Z4874 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1949 u46 46),(R Z6126 u74 74),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2785 117),(R Z7226 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z242,(R Z4023 u78 78),Z242,Z242⟩,⟨Z1161,(R (R (R Z5340 u32 32) u90 90) u96 96),Z1161,Z1161⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6430,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3012 57),Z7474,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z517,(R (R Z4442 u32 32) u96 96),Z517,Z517⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R Z5591 u32 32) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨(R u111 (R u79 Z2445 79) 111),(R Z6741 u74 74),(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨(R (R Z3312 u96 96) u120 120),Z7699,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z773,(R Z4714 u120 120),Z773,Z773⟩,⟨Z1735,Z5738,Z1735,Z1735⟩,⟨Z2666,(R Z7030 u64 64),Z2666,Z2666⟩,Z3547⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3827,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,(R (R Z4898 u78 78) u120 120),Z1076,Z1076⟩,⟨(R Z1998 u47 47),Z6206,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2843 117),Z7296,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z303 u15 15),Z4154,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1203 u32 32),(R Z5388 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u111 Z2216 111),Z6506,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3076,(R Z7530 u64 64),Z3076,Z3076⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4468 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1495,(R (R Z5618 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u111 Z2486 111),Z6783,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3359,(R Z7762 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z864,(R (R Z4792 u78 78) u90 90),Z864,Z864⟩,⟨Z1808,Z5856,Z1808,Z1808⟩,⟨Z2690,(R Z7072 u74 74),Z2690,Z2690⟩,Z3606⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3868,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1107,(R (R Z5125 u32 32) u96 96),Z1107,Z1107⟩,⟨(R u111 Z2020 111),Z6294,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u57 Z2917 57),(R Z7387 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4262 u32 32) u90 90) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,Z6602,Z2248,Z2248⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7604 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z654,(R Z4538 u120 120),Z654,Z654⟩,⟨(R Z1526 u32 32),(R (R Z5635 u32 32) u96 96),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6855 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3420⟩,⟨⟨Z935,(R Z4815 u78 78),Z935,Z935⟩,⟨(R u4 Z1838 4),Z5982,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2728 53),(R Z7108 u74 74),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3735,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z989 4),(R Z4846 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1907 117),Z6074,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2753,(R (R Z7172 u64 64) u74 74),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z3992 u78 78) u91 91),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1130,Z5263,Z1130,Z1130⟩,⟨Z2065,Z6378,Z2065,Z2065⟩,⟨(R u57 Z2948 57),Z7444,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4414,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,(R (R Z5515 u32 32) u96 96),Z1394,Z1394⟩,⟨(R (R Z2319 u46 46) u47 47),Z6716,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7665,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z743 79),Z4674,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u1 Z1672 1),Z5662,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2635,Z6976,Z2635,Z2635⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1036 53),(R Z4883 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u110 Z1959 110),(R Z6142 u74 74),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u117 Z2789 117),Z7238,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z251,(R Z4032 u78 78),Z251,Z251⟩,⟨Z1174,(R (R (R Z5345 u32 32) u90 90) u96 96),Z1174,Z1174⟩,⟨(R u106 Z2164 106),Z6453,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z3026 121),(R Z7488 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4447 u32 32) u96 96),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1447,(R (R Z5595 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2454,Z6752,Z2454,Z2454⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7722 u64 64),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4754 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1744,Z5744,Z1744,Z1744⟩,⟨Z2671,(R (R Z7052 u64 64) u74 74),Z2671,Z2671⟩,Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3831,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1087,(R (R (R Z5075 u32 32) u90 90) u96 96),Z1087,Z1087⟩,⟨(R Z2003 u47 47),(R Z6230 u64 64),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2847 117),Z7300,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u79 Z309 79),(R Z4174 u120 120),(R u79 Z309 79),(R u79 Z309 79)⟩,⟨Z1209,(R Z5403 u90 90),Z1209,Z1209⟩,⟨Z2223,(R Z6530 u64 64),Z2223,Z2223⟩,⟨Z3088,Z7567,Z3088,Z3088⟩⟩,⟨⟨(R u68 Z589 68),Z4486,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1499,(R (R Z5623 u32 32) u96 96),Z1499,Z1499⟩,⟨(R u110 Z2491 110),Z6787,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3378,(R Z7786 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z885,(R (R Z4796 u78 78) u90 90),Z885,Z885⟩,⟨Z1816,(R Z5865 u120 120),Z1816,Z1816⟩,⟨Z2701,(R Z7076 u74 74),Z2701,Z2701⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3876,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1114,(R Z5216 u91 91),Z1114,Z1114⟩,⟨Z2026,Z6310,Z2026,Z2026⟩,⟨(R u57 Z2922 57),Z7400,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4286 u90 90),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1299,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1299,Z1299⟩,⟨(R Z2264 u42 42),(R Z6626 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7622 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z660,(R Z4590 u109 109),Z660,Z660⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R Z5639 u32 32) u96 96) u120 120),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2560,(R Z6883 u64 64),Z2560,Z2560⟩,Z3427⟩,⟨⟨Z942,(R (R (R Z4826 u32 32) u78 78) u96 96),Z942,Z942⟩,⟨(R u68 Z1854 68),Z6002,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2735 53),(R (R Z7117 u64 64) u74 74),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),(R Z4854 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1924,Z6094,Z1924,Z1924⟩,⟨(R u53 Z2757 53),Z7196,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1135,Z5293,Z1135,Z1135⟩,⟨(R Z2080 u120 120),Z6402,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2955 57),(R Z7460 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4428 u32 32) u96 96),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1403,(R (R Z5519 u32 32) u96 96),Z1403,Z1403⟩,⟨(R u110 Z2388 110),(R Z6732 u74 74),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R u111 Z3247 111),(R Z7677 u64 64),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z4681,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R u65 Z1692 65),(R Z5698 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2648,Z6995,Z2648,Z2648⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3797,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4887 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u110 Z1964 110),(R (R Z6166 u64 64) u74 74),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u53 Z2809 53),Z7252,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4040 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1178,(R (R (R Z5349 u32 32) u90 90) u96 96),Z1178,Z1178⟩,⟨Z2189,Z6462,Z2189,Z2189⟩,⟨(R u121 Z3037 121),Z7510,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4458 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1470,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1470,Z1470⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6768,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3331,(R Z7740 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z814 1),(R Z4765 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,(R Z5822 u109 109),Z1765,Z1765⟩,⟨Z2677,(R Z7058 u74 74),Z2677,Z2677⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3841,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1095,(R (R Z5115 u32 32) u96 96),Z1095,Z1095⟩,⟨(R u111 Z2008 111),Z6250,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R Z2880 u64 64),(R Z7331 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z334,(R Z4196 u91 91),Z334,Z334⟩,⟨(R Z1231 u120 120),(R Z5409 u90 90),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2230,Z6562,Z2230,Z2230⟩,⟨Z3098,Z7578,Z3098,Z3098⟩⟩,⟨⟨Z606,Z4502,Z606,Z606⟩,⟨Z1507,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1507,Z1507⟩,⟨(R u110 Z2495 110),(R Z6805 u64 64),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3385,Z7806,Z3385,Z3385⟩⟩,⟨⟨Z897,(R (R Z4804 u78 78) u91 91),Z897,Z897⟩,⟨(R u4 Z1825 4),Z5923,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2715 u120 120),(R Z7085 u74 74),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3880,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1118,(R (R Z5236 u32 32) u96 96),Z1118,Z1118⟩,⟨Z2038,Z6326,Z2038,Z2038⟩,⟨(R u57 Z2929 57),Z7413,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1305,(R (R Z5481 u91 91) u109 109),Z1305,Z1305⟩,⟨(R u106 Z2269 106),Z6646,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7641,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z669,(R Z4608 u120 120),Z669,Z669⟩,⟨Z1566,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1566,Z1566⟩,⟨Z2585,(R Z6916 u64 64),Z2585,Z2585⟩,Z3446⟩,⟨⟨(R Z967 u91 91),(R (R (R Z4831 u32 32) u78 78) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1862 68),(R Z6026 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2739 117),(R (R Z7127 u64 64) u74 74),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3721,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z976 4),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1877 53),Z6046,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2744 117),(R (R Z7144 u64 64) u74 74),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3885,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1123,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1123,Z1123⟩,⟨Z2047,Z6350,Z2047,Z2047⟩,⟨(R u121 Z2940 121),Z7432,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z384,(R Z4346 u91 91),Z384,Z384⟩,⟨Z1347,(R (R Z5504 u91 91) u120 120),Z1347,Z1347⟩,⟨Z2278,(R Z6670 u64 64),Z2278,Z2278⟩,⟨(R u110 Z3200 110),Z7646,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4634 u109 109) u120 120),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1594,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1594,Z1594⟩,⟨(R Z2608 u122 122),(R Z6945 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1012 68),(R Z4871 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1945 u46 46),(R Z6110 u74 74),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2762 53),(R Z7214 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4016 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1156,(R (R (R (R Z5314 u32 32) u90 90) u91 91) u96 96),Z1156,Z1156⟩,⟨(R u57 Z2097 57),Z6422,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3003 57),Z7468,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z493,(R (R (R Z4438 u32 32) u96 96) u109 109),Z493,Z493⟩,⟨(R Z1420 u32 32),(R (R Z5587 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u111 (R u79 Z2436 79) 111),(R Z6738 u74 74),(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨Z3291,Z7692,Z3291,Z3291⟩⟩,⟨⟨(R u79 Z752 79),Z4697,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1718,(R Z5725 u109 109),Z1718,Z1718⟩,⟨Z2661,(R Z7015 u64 64),Z2661,Z2661⟩,Z3534⟩⟩,⟨⟨⟨Z88,Z3806,Z88,Z88⟩,⟨(R u117 Z1065 117),(R (R Z4894 u78 78) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1973,Z6190,Z1973,Z1973⟩,⟨(R u53 Z2820 53),(R Z7282 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z281,(R (R Z4138 u32 32) u96 96),Z281,Z281⟩,⟨Z1186,(R Z5366 u90 90),Z1186,Z1186⟩,⟨Z2209,(R Z6492 u64 64),Z2209,Z2209⟩,⟨(R Z3073 u64 64),(R Z7521 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4465 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1479,(R (R Z5606 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u111 (R u110 Z2483 110) 111),(R Z6778 u64 64),(R u111 (R u110 Z2483 110) 111),(R u111 (R u110 Z2483 110) 111)⟩,⟨Z3353,Z7754,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,Z5845,Z1789,Z1789⟩,⟨Z2683,(R Z7068 u74 74),Z2683,Z2683⟩,Z3595⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3861,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1102,(R (R Z5121 u32 32) u96 96),Z1102,Z1102⟩,⟨Z2013,Z6274,Z2013,Z2013⟩,⟨(R Z2885 u64 64),(R Z7361 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),Z4226,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1239 57),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2239,Z6578,Z2239,Z2239⟩,⟨(R Z3104 u122 122),Z7592,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u79 Z639 79),Z4526,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1518,(R (R Z5632 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2500,Z6839,Z2500,Z2500⟩,⟨Z3415,(R Z7832 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R Z916 u90 90),(R (R Z4810 u78 78) u91 91),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u4 Z1834 4),Z5970,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2724 53),(R Z7097 u74 74),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3729,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z984 4),(R Z4842 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1888 53),Z6062,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2749 117),(R (R Z7157 u64 64) u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z3982 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1127,Z5251,Z1127,Z1127⟩,⟨Z2055,Z6366,Z2055,Z2055⟩,⟨(R u121 Z2944 121),Z7438,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4370 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1364,(R (R Z5512 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2293,(R Z6686 u64 64),Z2293,Z2293⟩,⟨(R (R Z3232 u47 47) u64 64),Z7658,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z4650,(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1659,(R (R Z5652 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2613,Z6965,Z2613,Z2613⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3778,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R (R Z4880 u78 78) u109 109),Z1023,Z1023⟩,⟨(R Z1950 u46 46),(R Z6130 u74 74),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2786 117),Z7228,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z248,(R Z4025 u78 78),Z248,Z248⟩,⟨Z1163,(R (R (R Z5341 u32 32) u90 90) u96 96),Z1163,Z1163⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6442,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3013 57),Z7477,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4443 u32 32) u96 96),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R Z5592 u32 32) u96 96),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨(R u111 (R u79 Z2446 79) 111),(R Z6742 u74 74),(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨(R Z3313 u96 96),(R Z7704 u64 64),(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4722,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R Z1736 u42 42),(R Z5739 u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2667,(R Z7036 u64 64),Z2667,Z2667⟩,Z3548⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3828,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1078,(R (R Z4899 u78 78) u120 120),Z1078,Z1078⟩,⟨Z2000,Z6210,Z2000,Z2000⟩,⟨(R u117 Z2844 117),Z7297,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z304,(R Z4158 u109 109),Z304,Z304⟩,⟨Z1205,(R (R (R Z5393 u90 90) u109 109) u120 120),Z1205,Z1205⟩,⟨(R u111 Z2220 111),Z6510,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3084,Z7555,Z3084,Z3084⟩⟩,⟨⟨(R u68 Z577 68),Z4470,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1496,(R (R Z5619 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u111 Z2487 111),Z6784,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3373,(R Z7768 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z873,(R (R Z4793 u78 78) u90 90),Z873,Z873⟩,⟨Z1813,(R Z5859 u120 120),Z1813,Z1813⟩,⟨Z2692,(R Z7073 u74 74),Z2692,Z2692⟩,Z3609⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3873,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1108,(R (R Z5126 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u111 Z2021 111),Z6298,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2918 57),(R Z7391 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4264 u32 32) u90 90) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z5436 u32 32) u91 91) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2249,Z6606,Z2249,Z2249⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7611 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z655,(R Z4540 u120 120),Z655,Z655⟩,⟨Z1535,(R (R Z5636 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6862 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3422⟩,⟨⟨Z938,(R (R Z4818 u78 78) u109 109),Z938,Z938⟩,⟨(R u68 Z1848 68),Z5986,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2729 53),(R Z7110 u74 74),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3737,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z990 4),(R Z4848 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1909 117),Z6077,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2754 53),(R Z7187 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3996 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1131,(R Z5264 u120 120),Z1131,Z1131⟩,⟨(R Z2077 u120 120),Z6382,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2950 57),Z7447,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4422 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1396,(R (R Z5516 u32 32) u96 96),Z1396,Z1396⟩,⟨(R Z2320 u46 46),Z6719,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3237 u47 47),(R Z7666 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z4676,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R u1 Z1674 1),Z5687,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2639,Z6980,Z2639,Z2639⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1038 53),(R Z4884 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u110 Z1961 110),(R Z6146 u74 74),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2806,Z7242,Z2806,Z2806⟩⟩,⟨⟨Z254,(R (R Z4034 u78 78) u120 120),Z254,Z254⟩,⟨Z1175,(R (R (R Z5346 u32 32) u90 90) u96 96),Z1175,Z1175⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6454,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u121 Z3027 121),Z7491,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4450 u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1449,(R (R Z5596 u32 32) u96 96),Z1449,Z1449⟩,⟨Z2472,(R Z6763 u64 64),Z2472,Z2472⟩,⟨Z3319,(R Z7726 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z784 u32 32),(R (R (R Z4755 u32 32) u78 78) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u106 Z1749 106),(R Z5789 u109 109),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2672,(R Z7053 u74 74),Z2672,Z2672⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3833,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1088,(R Z5088 u91 91),Z1088,Z1088⟩,⟨Z2004,(R Z6232 u64 64),Z2004,Z2004⟩,⟨(R u117 Z2848 117),Z7301,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z310,(R Z4175 u120 120),Z310,Z310⟩,⟨Z1211,(R (R Z5404 u90 90) u120 120),Z1211,Z1211⟩,⟨Z2224,Z6534,Z2224,Z2224⟩,⟨Z3095,Z7568,Z3095,Z3095⟩⟩,⟨⟨(R u68 Z590 68),Z4489,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1500,(R (R Z5624 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u110 Z2492 110),Z6791,(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨Z3380,(R Z7790 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z887,(R (R Z4799 u78 78) u91 91),Z887,Z887⟩,⟨Z1817,Z5866,Z1817,Z1817⟩,⟨Z2707,(R Z7080 u74 74),Z2707,Z2707⟩,Z3625⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3877,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1115,(R Z5220 u91 91),Z1115,Z1115⟩,⟨Z2030,Z6314,Z2030,Z2030⟩,⟨(R u57 Z2926 57),Z7401,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4290 u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1300,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1300,Z1300⟩,⟨(R Z2265 u42 42),(R Z6628 u64 64),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3158,(R Z7626 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z663,Z4594,Z663,Z663⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R Z5640 u32 32) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2576,(R Z6899 u74 74),Z2576,Z2576⟩,Z3428⟩,⟨⟨Z956,(R (R (R Z4827 u32 32) u78 78) u96 96),Z956,Z956⟩,⟨(R u68 Z1857 68),Z6006,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2736 53),(R Z7118 u74 74),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),(R (R Z4855 u78 78) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1925,(R Z6098 u64 64),Z1925,Z1925⟩,⟨(R u53 Z2758 53),Z7200,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4002 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1136,(R Z5294 u120 120),Z1136,Z1136⟩,⟨(R Z2081 u120 120),Z6406,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z2999,Z7461,Z2999,Z2999⟩⟩,⟨⟨Z461,(R (R Z4433 u32 32) u96 96),Z461,Z461⟩,⟨Z1404,(R (R Z5520 u32 32) u96 96),Z1404,Z1404⟩,⟨(R u110 (R u106 Z2391 106) 110),(R Z6733 u74 74),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R u111 Z3254 111),(R Z7681 u64 64),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u79 Z748 79),Z4682,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u65 Z1698 65),Z5699,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z6996,Z2649,Z2649⟩,Z3512⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3799,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4889 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u110 Z1965 110),Z6174,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u53 Z2810 53),(R Z7256 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4041 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1179,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1179,Z1179⟩,⟨Z2193,Z6470,Z2193,Z2193⟩,⟨(R u121 Z3039 121),(R Z7511 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4459 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1471,(R (R Z5601 u32 32) u96 96),Z1471,Z1471⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6769,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3337,Z7741,Z3337,Z3337⟩⟩,⟨⟨Z833,(R Z4766 u78 78),Z833,Z833⟩,⟨Z1770,(R Z5823 u109 109),Z1770,Z1770⟩,⟨Z2678,(R Z7059 u74 74),Z2678,Z2678⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3854,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1097,(R (R Z5116 u32 32) u96 96),Z1097,Z1097⟩,⟨Z2009,Z6254,Z2009,Z2009⟩,⟨(R Z2881 u64 64),Z7333,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4201 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5410 u90 90),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u111 Z2232 111),(R Z6566 u64 64),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R Z3099 u122 122),Z7582,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z608,Z4506,Z608,Z608⟩,⟨Z1508,(R (R (R (R Z5628 u32 32) u96 96) u109 109) u120 120),Z1508,Z1508⟩,⟨(R u110 Z2496 110),Z6819,(R u110 Z2496 110),(R u110 Z2496 110)⟩,⟨Z3386,(R Z7807 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R Z911 u90 90),(R (R (R Z4805 u78 78) u91 91) u109 109),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u4 Z1827 4),Z5954,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2716,(R Z7087 u74 74),Z2716,Z2716⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3881,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1119,(R (R Z5238 u32 32) u96 96),Z1119,Z1119⟩,⟨Z2039,Z6330,Z2039,Z2039⟩,⟨(R u121 Z2936 121),(R Z7422 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4322 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1310,(R Z5489 u91 91),Z1310,Z1310⟩,⟨(R u106 Z2270 106),(R Z6650 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7642 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z678 u46 46),Z4610,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1568,(R (R Z5644 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2598,(R Z6931 u64 64),Z2598,Z2598⟩,Z3456⟩,⟨⟨(R Z968 u91 91),(R (R (R Z4832 u32 32) u78 78) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1863 68),(R Z6030 u74 74),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2740 117),(R Z7128 u74 74),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3684⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29771 ok29771)
