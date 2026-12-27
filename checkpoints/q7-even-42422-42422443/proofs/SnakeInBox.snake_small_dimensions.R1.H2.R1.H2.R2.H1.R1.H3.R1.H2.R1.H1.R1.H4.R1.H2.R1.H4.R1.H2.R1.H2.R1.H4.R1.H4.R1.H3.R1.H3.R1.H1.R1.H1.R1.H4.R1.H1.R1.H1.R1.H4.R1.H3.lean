import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s33080 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375481) (lf 90117) (lf 90117)) (node (lf 125906229436579) (lf 126454441230420) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663171) (lf 140751984681048) (lf 1663171) (lf 1663171)) (node (lf 7315497005) (lf 1153049058291286042) (lf 7315497005) (lf 7315497005))) (node (node (lf 1253521) (lf 11678031992) (lf 1253521) (lf 1253521)) (node (lf 103915728511141) (lf 125356003328084) (lf 103915728511141) (lf 103915728511141)) (node (lf 16174948557) (lf 8117396131735627300876) (lf 16174948557) (lf 16174948557)) (node (lf 1108019663920054450) (lf 1153049059096592422) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 11879456911) (lf 139654889267324) (lf 11879456911) (lf 11879456911)) (node (lf 134702591025317) (lf 138550948364408) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810525) (lf 1153042460416114702) (lf 1810525) (lf 1810525)) (node (lf 3383707) (lf 1044956072446328924) (lf 3383707) (lf 3383707))) (node (node (lf 12416458905) (lf 1035945568885194780) (lf 12416458905) (lf 12416458905)) (node (lf 8338874188302428700867) (lf 1022398488668962828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288199) (lf 8560262109091584475156) (lf 135805324288199) (lf 135805324288199)) (lf 3178821))) (node (node (node (lf 1138823) (lf 126452763508743) (lf 1138823) (lf 1138823)) (node (lf 783718705347707014) (lf 126454441377894) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 121510062301381) (lf 6493920523659648335884) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194343) (lf 7674674284960909033504) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403045515) (lf 112162669387852) (lf 10403045515) (lf 10403045515)) (node (lf 97318524477583) (lf 102266661666868) (lf 97318524477583) (lf 97318524477583)) (node (lf 48933972369429) (lf 1153030365653811212) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023543) (lf 1153029268558086192) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 94563637493788) (lf 10403111059) (lf 10403111059)) (node (lf 7986421783) (lf 1144040762880344140) (lf 7986421783) (lf 7986421783)) (node (lf 17248788697) (lf 693635712783958036) (lf 17248788697) (lf 17248788697)) (node (lf 3293455) (lf 7969930297422576746566) (lf 3293455) (lf 3293455))) (node (node (lf 837756402512576650) (lf 17046634524) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1630279) (lf 140747421278228) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 7305658333195195957270) (lf 66528037642341) (lf 66528037642341)) (lf 3178833))) (node (node (node (lf 1220741) (lf 17046757404) (lf 1220741) (lf 1220741)) (node (lf 11342766245) (lf 1135009372222488620) (lf 11342766245) (lf 11342766245)) (node (lf 44535523106831) (lf 8117243009348296425484) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192074417) (lf 8117459193125526880288) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 112711552868493) (lf 117656670355540) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030849681) (lf 1135006070466347060) (lf 132503030849681) (lf 132503030849681)) (node (lf 52232641372183) (lf 7305586271203111387150) (lf 52232641372183) (lf 52232641372183)) (node (lf 1024123) (lf 103366441812024) (lf 1024123) (lf 1024123))) (node (node (lf 810731505810817156) (lf 918833285130780700) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416614552) (lf 1035953265466703956) (lf 12416614552) (lf 12416614552)) (node (lf 843875) (lf 6789149498030877360148) (lf 843875) (lf 843875)) (node (lf 3244315) (lf 8560280156475442823248) (lf 3244315) (lf 3244315))) (node (node (lf 88521357582479) (lf 126455515431014) (lf 88521357582479) (lf 88521357582479)) (node (lf 8486466157489704943750) (lf 1022418282294476848) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855486620552901755048) (lf 891816090379272214) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342685))) (node (node (node (lf 335877) (lf 17046945799) (lf 335877) (lf 335877)) (node (lf 12550791339) (lf 113262181335118) (lf 12550791339) (lf 12550791339)) (node (lf 1712209) (lf 720652912501719052) (lf 1712209) (lf 1712209)) (node (lf 9445818464107209818288) (lf 1153022670682914852) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7600842263877932630150) (lf 117655797940229) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339638579221) (lf 138550948364372) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426865689) (lf 846777894545326094) (lf 66526426865689) (lf 66526426865689)) (node (lf 141304358953199) (lf 8560280143281303289912) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 2214797335) (lf 1080976068271767580) (lf 2214797335) (lf 2214797335)) (node (lf 138551150198964) (lf 1035953266674679908) (lf 138551150198964) (lf 138551150198964)) (node (lf 134705812644005) (lf 882808890990297108) (lf 134705812644005) (lf 134705812644005)) (lf 3227943)) (node (node (lf 12013838499) (lf 112160789921868) (lf 12013838499) (lf 12013838499)) (node (lf 14027399365) (lf 140752723574840) (lf 14027399365) (lf 14027399365)) (node (lf 1958091) (lf 8117288053041151606810) (lf 1958091) (lf 1958091)) (lf 3211625)))) (node (node (node (node (lf 155655) (lf 3473785) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 17046945876) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388872717) (lf 140752253313116) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177901) (lf 7674593220167616217120) (lf 16175177901) (lf 16175177901))) (node (node (lf 1646745) (lf 17047076999) (lf 1646745) (lf 1646745)) (node (lf 130304812916909) (lf 17047076948) (lf 130304812916909) (lf 130304812916909)) (node (lf 16174948497) (lf 882808890453426188) (lf 16174948497) (lf 16174948497)) (node (lf 8121131093) (lf 8560118009296671146032) (lf 8121131093) (lf 8121131093))) (node (node (lf 14026940557) (lf 10603888668) (lf 14026940557) (lf 14026940557)) (node (lf 134702322458773) (lf 8855365009061525962828) (lf 134702322458773) (lf 134702322458773)) (node (lf 68725718491165) (lf 6124994653782087483412) (lf 68725718491165) (lf 68725718491165)) (node (lf 3260681) (lf 7674737355146901635140) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 1035953265466703900) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 103363489062924) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 140747421237268) (lf 135805189808295) (lf 135805189808295)) (lf 3293509))) (node (node (node (lf 1204363) (lf 98964972404764) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 1135039058096914544) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323533) (lf 7305577262904345001996) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718439) (lf 1153022670414479392) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624369291) (lf 131953878687856) (lf 13624369291) (lf 13624369291)) (node (lf 1071953480082866342) (lf 8855355988668131672116) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 64327403610133) (lf 8560262104693537964044) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986798679) (lf 8560226095687728234544) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 98967723868188) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 139651801841742) (lf 1515577) (lf 1515577)) (node (lf 17248788641) (lf 846764700808249364) (lf 17248788641) (lf 17248788641)) (node (lf 3227925) (lf 1153035867104346182) (lf 3227925) (lf 3227925))) (node (node (lf 15944730714125) (lf 94568603877420) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821732469624815622) (lf 1022405086678351898) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 6789194535126662774806) (lf 66528037642313) (lf 66528037642313)) (lf 3342673))) (node (node (node (lf 122887) (lf 113260301967438) (lf 122887) (lf 122887)) (node (lf 11879653541) (lf 1144027566593130540) (lf 11879653541) (lf 11879653541)) (node (lf 114912858300615) (lf 846761401736445964) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303419347177) (lf 936836689732173856) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 918828891447050372) (lf 131950321729620) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1080961229026328744) (lf 1080976073238118476) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 119311441649815) (lf 7674566188674247294990) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436586065690716) (lf 1153029269094957112) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10256777027746147745798) (lf 139650056749084) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916399648923) (lf 139653412601940) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892579) (lf 846773496901402644) (lf 1892579) (lf 1892579)) (node (lf 3178785) (lf 1153049061915164752) (lf 3178785) (lf 3178785))) (node (node (lf 87971601793166) (lf 17047077022) (lf 87971601793166) (lf 87971601793166)) (node (lf 5973286983) (lf 103365905178672) (lf 5973286983) (lf 5973286983)) (node (lf 909421) (lf 7674737329858134196246) (lf 909421) (lf 909421)) (lf 3318163))) (node (node (node (lf 335897) (lf 139649520541740) (lf 335897) (lf 335897)) (node (lf 1417261) (lf 131953879007344) (lf 1417261) (lf 1417261)) (node (lf 12396576851988690042896) (lf 7969741114352389636108) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 679987) (lf 6789194543922755797030) (lf 679987) (lf 679987))) (node (node (lf 1140973581) (lf 139653278638180) (lf 1140973581) (lf 1140973581)) (node (lf 11363716797751741530132) (lf 117660227403862) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12691900403601361141784) (lf 828740403070435342) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 17181958382) (lf 972885284268736580) (lf 17181958382) (lf 17181958382))) (node (node (lf 3825410069) (lf 1026933971449659420) (lf 3825410069) (lf 3825410069)) (node (lf 466993) (lf 1144046262049177700) (lf 466993) (lf 466993)) (node (lf 9003074085041039229124) (lf 103364025892884) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457325)) (node (node (lf 8338730055520019054755) (lf 112160790216780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638077641) (lf 114361826566224) (lf 15638077641) (lf 15638077641)) (node (lf 1663147) (lf 846773497304055834) (lf 1663147) (lf 1663147)) (lf 3391851)))) (node (node (node (node (lf 548875) (lf 3375485) (lf 548875) (lf 548875)) (node (lf 8412526040113556504708) (lf 117658348355670) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344237589254090412032012) (lf 5903597691702104670220) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980484301) (lf 7305703374689027883040) (lf 16980484301) (lf 16980484301))) (node (node (lf 1006739467) (lf 1035926877187244037) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 1080990366083973222) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933395) (lf 103363489021964) (lf 5704933395) (lf 5704933395)) (node (lf 8389566517) (lf 936852088397889584) (lf 8389566517) (lf 8389566517))) (node (node (lf 1204243) (lf 10604183580) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 139651667624012) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2072797) (lf 7969669061156398088212) (lf 2072797) (lf 2072797)) (node (lf 3195149) (lf 8560226106682844512324) (lf 3195149) (lf 3195149))) (node (node (lf 155033018785802) (lf 1080990361923141660) (lf 155033018785802) (lf 155033018785802)) (node (lf 97926681115943860034904068) (lf 1044959917515800588) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076843046387410583718) (lf 6789122477532624715798) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3227975))) (node (node (node (lf 1597587) (lf 126452897726492) (lf 1597587) (lf 1597587)) (node (lf 3825541159) (lf 139654889455740) (lf 3825541159) (lf 3825541159)) (node (lf 8707854109071898132676) (lf 666609716973174796) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718383) (lf 990895282852692000) (lf 17114718383) (lf 17114718383))) (node (node (lf 24740957921293) (lf 1035940071326973957) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071952929991475342) (lf 98964100251700) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762974708232082422267924) (lf 1153042460281896972) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114783959) (lf 1153042462697816112) (lf 17114783959) (lf 17114783959))) (node (node (lf 46732801187861) (lf 11677630492) (lf 46732801187861) (lf 46732801187861)) (node (lf 466985) (lf 1144046260572782670) (lf 466985) (lf 466985)) (node (lf 17248690337) (lf 8117288049742616723476) (lf 17248690337) (lf 17248690337)) (node (lf 3162391) (lf 8560280150977884684358) (lf 3162391) (lf 3162391))) (node (node (lf 51129505521685) (lf 1135001674701570092) (lf 51129505521685) (lf 51129505521685)) (node (lf 127008023060679) (lf 1022418281489170468) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205353373736) (lf 846777895082197014) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3490133))) (node (node (node (lf 1171591) (lf 126454441230343) (lf 1171591) (lf 1171591)) (node (lf 15637815465) (lf 1144039661221216300) (lf 15637815465) (lf 15637815465)) (node (lf 131405666967695) (lf 1153006176397639692) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057660081) (lf 990879885260718112) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9961593089371192508422) (lf 138547391594580) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 434227) (lf 113262180597838) (lf 434227) (lf 434227)) (node (lf 1108004270019068102) (lf 1153011674090078222) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 141304224653501) (lf 1153030368606601272) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 118208171532435) (lf 117660227125276) (lf 118208171532435) (lf 118208171532435)) (node (lf 103366643761306) (lf 138546787582036) (lf 103366643761306) (lf 103366643761306)) (node (lf 57731139018789) (lf 1153018271562596372) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293473) (lf 140751984640088) (lf 3293473) (lf 3293473))) (node (node (lf 1297054836503805968) (lf 112162669576268) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 7047028805) (lf 140749300523056) (lf 7047028805) (lf 7047028805)) (node (lf 909355) (lf 8117540252421261557782) (lf 909355) (lf 909355)) (lf 3424613))) (node (node (node (lf 1187975) (lf 113261375709262) (lf 1187975) (lf 1187975)) (node (lf 11068532859376786292748) (lf 112161863663692) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12396716465226405969936) (lf 7674638245168773726220) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2007251) (lf 846777896155938854) (lf 2007251) (lf 2007251))) (node (node (lf 2214731789) (lf 131950321795184) (lf 2214731789) (lf 2214731789)) (node (lf 101716973740197) (lf 1135032462906196068) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832787611) (lf 1153029266276384782) (lf 14832787611) (lf 14832787611)) (node (lf 17249050865) (lf 108864268386374) (lf 17249050865) (lf 17249050865))) (node (node (lf 5973155865) (lf 139651801792540) (lf 5973155865) (lf 5973155865)) (node (lf 175925618933792) (lf 9298240003512342544486) (lf 175925618933792) (lf 175925618933792)) (node (lf 9003074083391570215076) (lf 8560172037099036901396) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473717)) (node (node (lf 88255274378863047984037892) (lf 963883580558852174) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302231115) (lf 127555966140515) (lf 5302231115) (lf 5302231115)) (node (lf 8389533805) (lf 8117396139432208695322) (lf 8389533805) (lf 8389533805)) (lf 3441009)))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 1138821) (lf 1138821)) (node (lf 96218610196643) (lf 125354929750116) (lf 96218610196643) (lf 96218610196643)) (node (lf 114912724082885) (lf 8117206980551277395980) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 792721501656055840) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 98964099989511) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 139654084280432) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728707) (lf 7969876222341210996748) (lf 1728707) (lf 1728707)) (node (lf 16980549861) (lf 1044938479454978096) (lf 16980549861) (lf 16980549861))) (node (node (lf 10134659219) (lf 810742494416699420) (lf 10134659219) (lf 10134659219)) (node (lf 3825623063) (lf 9298185946023162839116) (lf 3825623063) (lf 3825623063)) (node (lf 23488880726) (lf 6789095454835348815892) (lf 23488880726) (lf 23488880726)) (node (lf 3162383) (lf 8560280149878373056580) (lf 3162383) (lf 3162383))) (node (node (lf 10671579275) (lf 131949449314332) (lf 10671579275) (lf 10671579275)) (node (lf 8412634141899923931268) (lf 1022405086275698708) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755045) (lf 7969714098252183502870) (lf 66527500755045) (lf 66527500755045)) (lf 3440973))) (node (node (node (lf 172037) (lf 9060679708) (lf 172037) (lf 172037)) (node (lf 7046766629) (lf 139649655078956) (lf 7046766629) (lf 7046766629)) (node (lf 8707854107422429315212) (lf 6789077436038792790028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129454063665) (lf 7674728328156437577760) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81000833945388945089052676) (lf 139651668025420) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318524526761) (lf 1144031965176578100) (lf 97318524526761) (lf 97318524526761)) (node (lf 48934106587207) (lf 6493920524759159963662) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872496543863466164312) (lf 882808893406216248) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 83418980840616371656237060) (lf 131953073192988) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8120639541) (lf 1035945568885194836) (lf 8120639541) (lf 8120639541)) (node (lf 140752254009504) (lf 6493992585651732906004) (lf 140752254009504) (lf 140752254009504)) (node (lf 3293463) (lf 8117540284307098763344) (lf 3293463) (lf 3293463))) (node (node (lf 10478164982626875817996) (lf 112161864269900) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 7896134315035445444742) (lf 1022418281623388198) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789388489) (lf 8117396137233185439766) (lf 132506789388489) (lf 132506789388489)) (lf 3227993))) (node (node (node (lf 204807) (lf 10604306552) (lf 204807) (lf 204807)) (node (lf 11745468587) (lf 98967724130356) (lf 11745468587) (lf 11745468587)) (node (lf 936862535504150670) (lf 7305631306099873546252) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 141303419117745) (lf 140748226543648) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 113810124972175) (lf 1035945568885194757) (lf 113810124972175) (lf 113810124972175)) (node (lf 12550824099) (lf 117660227125332) (lf 12550824099) (lf 12550824099)) (node (lf 1108004270018969750) (lf 846773496498749454) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1153060609204256956) (lf 8117540271112959230008) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 963857191877664902) (lf 138550948364316) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 139100906021045) (lf 1144040763551432790) (lf 139100906021045) (lf 139100906021045)) (node (lf 134706081112293) (lf 8117396136133673811988) (lf 134706081112293) (lf 134706081112293)) (node (lf 3227941) (lf 140753058463838) (lf 3227941) (lf 3227941))) (node (node (lf 1335331) (lf 131953878876272) (lf 1335331) (lf 1335331)) (node (lf 13490512069) (lf 1022425979412856888) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 6493974574551758274586) (lf 1941731) (lf 1941731)) (lf 3408231))) (node (node (node (lf 1187973) (lf 126455514972165) (lf 1187973) (lf 1187973)) (node (lf 97318390292621) (lf 963883581632593998) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174948559) (lf 846777894411108364) (lf 16174948559) (lf 16174948559)) (node (lf 2023603) (lf 1153022670817132582) (lf 2023603) (lf 2023603))) (node (node (lf 5436088337) (lf 138546787581957) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447589) (lf 139653413290086) (lf 103916265447589) (lf 103916265447589)) (node (lf 14765670554) (lf 8117504219226196017166) (lf 14765670554) (lf 14765670554)) (node (lf 3260675) (lf 990910677894529112) (lf 3260675) (lf 3260675))) (node (node (lf 14563877015) (lf 131948912214044) (lf 14563877015) (lf 14563877015)) (node (lf 13624713411) (lf 1144052859253260390) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 8117504222524730900500) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440961)) (node (node (lf 99517145063587) (lf 1135020366399242318) (lf 99517145063587) (lf 99517145063587)) (node (lf 13758980235) (lf 1044959921273897028) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 1044938477978583066) (lf 7315693645) (lf 7315693645)) (lf 3391859))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 155653) (lf 155653)) (node (lf 99517413531813) (lf 131951999451220) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663115) (lf 140752723837016) (lf 1663115) (lf 1663115)) (node (lf 16175177957) (lf 6494001599448057430048) (lf 16175177957) (lf 16175177957))) (node (node (lf 1384593) (lf 11678048376) (lf 1384593) (lf 1384593)) (node (lf 97318390243469) (lf 131953073193044) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432081) (lf 828739303558807564) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 846777896827027504) (lf 2007157) (lf 2007157))) (node (node (lf 14026940559) (lf 11678236700) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025301) (lf 17047175288) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718556749) (lf 140747018584078) (lf 68725718556749) (lf 68725718556749)) (node (lf 3178761) (lf 140752253845596) (lf 3178761) (lf 3178761))) (node (node (lf 14563942553) (lf 1080981565829988380) (lf 14563942553) (lf 14563942553)) (node (lf 1613893) (lf 1022401787203895308) (lf 1613893) (lf 1613893)) (node (lf 135805324288167) (lf 990873288190951444) (lf 135805324288167) (lf 135805324288167)) (lf 3195205))) (node (node (node (lf 1204359) (lf 8926461959) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 1135033560538775654) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306155323589) (lf 6789068428839538032652) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114734831) (lf 7969822190140798730272) (lf 17114734831) (lf 17114734831))) (node (node (lf 11476787339) (lf 113262181015630) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221927) (lf 102266661961780) (lf 131403519221927) (lf 131403519221927)) (node (lf 51133264076869) (lf 8117504218126684389388) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147495) (lf 8560181059691454447664) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 1035922479140667420) (lf 12013723795) (lf 12013723795)) (node (lf 417815) (lf 1144046260438564940) (lf 417815) (lf 417815)) (node (lf 14832836769) (lf 1153006176934510612) (lf 14832836769) (lf 14832836769)) (node (lf 3326223) (lf 8117504250012521594950) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236565) (lf 139654889177116) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630687948871) (lf 140752723279892) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227497) (lf 7674593214670058078230) (lf 62129454227497) (lf 62129454227497)) (lf 3211601))) (node (node (node (lf 1351813) (lf 98966650126341) (lf 1351813) (lf 1351813)) (node (lf 11879653543) (lf 139650460385324) (lf 11879653543) (lf 11879653543)) (node (lf 52232238784527) (lf 1153003977374351372) (lf 52232238784527) (lf 52232238784527)) (node (lf 141303419363537) (lf 8560181050895361425440) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 774698310208405636) (lf 125351037140999) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030833321) (lf 139650057306164) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311441748167) (lf 8117243010447808053262) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 1044938479991849016) (lf 2072701) (lf 2072701))) (node (node (lf 98966046916740) (lf 927840484519739420) (lf 98966046916740) (lf 98966046916740)) (node (lf 101716906541208) (lf 125352379449428) (lf 101716906541208) (lf 101716906541208)) (node (lf 811075) (lf 846767999343181844) (lf 811075) (lf 811075)) (node (lf 3277083) (lf 1153042464845299792) (lf 3277083) (lf 3277083))) (node (node (lf 87421577519247) (lf 131953073569904) (lf 87421577519247) (lf 87421577519247)) (node (lf 1646665) (lf 828759096714264624) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 972880883672088598) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3162463))) (node (node (node (lf 204817) (lf 17046945927) (lf 204817) (lf 204817)) (node (lf 11745452171) (lf 12483674196) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434573) (lf 8560009903114404757516) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445818464106941382832) (lf 1044938478649671716) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7600842271574581174406) (lf 117656804851798) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 29140480991253) (lf 17047175252) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691760790363645214744) (lf 7305739393590442262542) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 140754603131118) (lf 1153042463234687032) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 3825410071) (lf 112158239719452) (lf 3825410071) (lf 3825410071)) (node (lf 138551150198956) (lf 9298194966416557129828) (lf 138551150198956) (lf 138551150198956)) (node (lf 128108474179749) (lf 936852086518841364) (lf 128108474179749) (lf 128108474179749)) (lf 3309863)) (node (node (lf 11476983971) (lf 963882481047224396) (lf 11476983971) (lf 11476983971)) (node (lf 14564270277) (lf 140749837393976) (lf 14564270277) (lf 14564270277)) (node (lf 1958059) (lf 720660609083113498) (lf 1958059) (lf 1958059)) (lf 3228009)))) (node (node (node (node (lf 548871) (lf 3539321) (lf 548871) (lf 548871)) (node (lf 6641602578041397330052) (lf 1026938373388664918) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 51132727140365) (lf 140753059471464) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484325) (lf 8560036935707285307424) (lf 16980484325) (lf 16980484325))) (node (node (lf 1646761) (lf 98964972666932) (lf 1646761) (lf 1646761)) (node (lf 130304007577741) (lf 1080981569990950998) (lf 130304007577741) (lf 130304007577741)) (node (lf 8855378520966094717072) (lf 936852085981970444) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8121131061) (lf 1153022671488221232) (lf 8121131061) (lf 8121131061))) (node (node (lf 11879587985) (lf 117658348077084) (lf 11879587985) (lf 11879587985)) (node (lf 6936804533563976614036) (lf 9298086866831360507980) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1567303803253391388) (lf 6789077440436839301140) (lf 1567303803253391388) (lf 1567303803253391388)) (node (lf 3293449) (lf 8560181070686570725444) (lf 3293449) (lf 3293449))) (node (node (lf 1270030489893355530) (lf 1080989262411497500) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 97926090784102505085681668) (lf 1022424876948422668) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394310) (lf 1153049057888632852) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342661))) (node (node (node (lf 1335435) (lf 98959536390151) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 139654084149360) (lf 1384489) (lf 1384489)) (node (lf 121509793800333) (lf 7674512144379207122956) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 882808891795603488) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 17047175301) (lf 1155085) (lf 1155085)) (node (lf 8781442908838841073806) (lf 1144026467618357300) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51132995510293) (lf 1153040261258608652) (lf 51132995510293) (lf 51132995510293)) (node (lf 974951) (lf 1153035865627951152) (lf 974951) (lf 974951))) (node (node (lf 7748434236364146507923) (lf 12483674140) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 466997) (lf 1144031966921408590) (lf 466997) (lf 466997)) (node (lf 17248755921) (lf 7305631310497920057364) (lf 17248755921) (lf 17248755921)) (node (lf 3277077) (lf 8560262136579375169606) (lf 3277077) (lf 3277077))) (node (node (lf 51129237069845) (lf 963864888861179948) (lf 51129237069845) (lf 51129237069845)) (node (lf 98531217821735768226848774) (lf 103364428587034) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642281) (lf 846773497035620374) (lf 66528037642281) (lf 66528037642281)) (lf 3375445))) (node (node (node (lf 188423) (lf 10604306516) (lf 188423) (lf 188423)) (node (lf 12416524453) (lf 1026915279752036396) (lf 12416524453) (lf 12416524453)) (node (lf 114912858300559) (lf 7969687071156861091852) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057856689) (lf 8560226086891635212320) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 918828891648401540) (lf 8053751813) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1080961229026328720) (lf 112162669264972) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 135804250415255) (lf 8117288046444081840142) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020088513050675347548) (lf 7674737348549831868472) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 87421443301523) (lf 112162668904476) (lf 87421443301523) (lf 87421443301523)) (node (lf 103916399583387) (lf 131949449314388) (lf 103916399583387) (lf 103916399583387)) (node (lf 1859779) (lf 7969786154746709934100) (lf 1859779) (lf 1859779)) (node (lf 3211553) (lf 990910671586295896) (lf 3211553) (lf 3211553))) (node (node (lf 87971601760398) (lf 1035926880945750068) (lf 87971601760398) (lf 87971601760398)) (node (lf 7047028807) (lf 1044959919931719728) (lf 7047028807) (lf 7047028807)) (node (lf 893003) (lf 8117504223624242528278) (lf 893003) (lf 893003)) (lf 3342687))) (node (node (node (lf 598041) (lf 139649520558124) (lf 598041) (lf 598041)) (node (lf 24741897609229) (lf 12483674232) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901283135817486237712) (lf 6789194529629104635916) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 111830139851395718072385586) (lf 846773498109362214) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214731791) (lf 1080990361923141637) (lf 2214731791) (lf 2214731791)) (node (lf 11363716796102272647188) (lf 1135024766324801622) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14564384969) (lf 8560117990604973473806) (lf 14564384969) (lf 14564384969)) (node (lf 17114775790) (lf 990899682778251332) (lf 17114775790) (lf 17114775790))) (node (node (lf 5972893717) (lf 1035941170838618140) (lf 5972893717) (lf 5972893717)) (node (lf 466977) (lf 1135032458745413732) (lf 466977) (lf 466977)) (node (lf 9003074085041039229092) (lf 1044938477575929876) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375413)) (node (node (lf 1351717) (lf 1135019266887614540) (lf 1351717) (lf 1351717)) (node (lf 15638143177) (lf 118759873077336) (lf 15638143177) (lf 15638143177)) (node (lf 1071986468854513834) (lf 8117360110635189665818) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3457387)))) (node (node (node (node (lf 548883) (lf 3391869) (lf 548883) (lf 548883)) (node (lf 8412526040113757855876) (lf 1135024764445753430) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 100344827939109294114947084) (lf 6493893502061884063756) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484269) (lf 7674638256163890004000) (lf 16980484269) (lf 16980484269))) (node (node (lf 1812045835) (lf 1035926879268028468) (lf 1812045835) (lf 1812045835)) (node (lf 130304812884109) (lf 1135033561612517478) (lf 130304812884109) (lf 130304812884109)) (node (lf 1761491) (lf 1044938477039058956) (lf 1761491) (lf 1761491)) (node (lf 7852564565) (lf 972880885416919088) (lf 7852564565) (lf 7852564565))) (node (node (lf 1543675923) (lf 138549069316124) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 1144031966787190860) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16980353229) (lf 1153003977911222292) (lf 16980353229) (lf 16980353229)) (node (lf 3244301) (lf 1153035866970128452) (lf 3244301) (lf 3244301))) (node (node (lf 102815008776339) (lf 126451891093532) (lf 102815008776339) (lf 102815008776339)) (node (lf 125907840311491) (lf 103363623280654) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 846764700942467094) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260743))) (node (node (node (lf 1597603) (lf 131950455947292) (lf 1597603) (lf 1597603)) (node (lf 7046766631) (lf 1026916384095633452) (lf 7046766631) (lf 7046766631)) (node (lf 8117504253868195217548) (lf 8559955859918876213260) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040714415) (lf 103364831199264) (lf 16040714415) (lf 16040714415))) (node (node (lf 42333143965709) (lf 1035940073407561804) (lf 42333143965709) (lf 42333143965709)) (node (lf 1450033) (lf 139650057011252) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 140746884366348) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577781975) (lf 1044931877553291312) (lf 16577781975) (lf 16577781975))) (node (node (lf 83417800140907063963435012) (lf 117659421818908) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 991289) (lf 139651802136654) (lf 991289) (lf 991289)) (node (lf 140752254075088) (lf 720657310548230164) (lf 140752254075088) (lf 140752254075088)) (node (lf 3211543) (lf 1153042464174211142) (lf 3211543) (lf 3211543))) (node (node (lf 51129505521677) (lf 139649520746540) (lf 51129505521677) (lf 51129505521677)) (node (lf 118211393151171) (lf 103365099675684) (lf 118211393151171) (lf 118211393151171)) (node (lf 132506789404901) (lf 7305739397988488773654) (lf 132506789404901) (lf 132506789404901)) (lf 3539285))) (node (node (node (lf 1237127) (lf 126454441500774) (lf 1237127) (lf 1237127)) (node (lf 15637881001) (lf 1144040760732860460) (lf 15637881001) (lf 15637881001)) (node (lf 113813078204559) (lf 6493974566855176880140) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419314385) (lf 8560280130087163756576) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1216014781417381894) (lf 17046741076) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 12550840499) (lf 113262180892750) (lf 12550840499) (lf 12550840499)) (node (lf 972895731106496662) (lf 846767998940528654) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141304224522429) (lf 8117504242315940200504) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 711652314142883974) (lf 125356808634396) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 846779546229620890) (lf 17046634580) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 107598678076773038304280644) (lf 846777894947979284) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326241) (lf 1153049062452035672) (lf 3326241) (lf 3326241))) (node (node (lf 10805829785) (lf 113262181204046) (lf 10805829785) (lf 10805829785)) (node (lf 5973352521) (lf 103366441852984) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 1153040261929697302) (lf 614443) (lf 614443)) (lf 3457381))) (node (node (node (lf 1253511) (lf 11678031956) (lf 1253511) (lf 1253511)) (node (lf 11068532857727317475340) (lf 1080976072432812108) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027448525) (lf 8117360102938608271372) (lf 14027448525) (lf 14027448525)) (node (lf 2007219) (lf 7674674288259443916838) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 131950456012912) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740181) (lf 139653279072356) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832722075) (lf 7969885230639977381902) (lf 14832722075) (lf 14832722075)) (node (lf 141304291885296) (lf 140750777450566) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 10268893333) (lf 117653516222492) (lf 10268893333) (lf 10268893333)) (node (lf 1597507) (lf 1144046262183395430) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1153029266679037972) (lf 1892455) (lf 1892455)) (lf 3522869)) (node (node (lf 88255274414891845003001860) (lf 1035941174596911182) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893214411) (lf 127558584074344) (lf 13893214411) (lf 13893214411)) (node (lf 7584194637) (lf 1153022670011826202) (lf 7584194637) (lf 7584194637)) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 127004935774371) (lf 1135032461027147876) (lf 127004935774371) (lf 127004935774371)) (node (lf 114912724082829) (lf 5534689831825006821388) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211047) (lf 8560081971703559094304) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403029131) (lf 98965107179572) (lf 10403029131) (lf 10403029131)) (node (lf 8707709974640019669132) (lf 138550143058040) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728659) (lf 8560172032700990390284) (lf 1728659) (lf 1728659)) (node (lf 16980549813) (lf 140750106263600) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403094675) (lf 102266124468252) (lf 10403094675) (lf 10403094675)) (node (lf 466983) (lf 1144039663368699980) (lf 466983) (lf 466983)) (node (lf 23488880718) (lf 846761402273316884) (lf 23488880718) (lf 23488880718)) (node (lf 3211535) (lf 1153042464039993412) (lf 3211535) (lf 3211535))) (node (node (lf 12550660251) (lf 1135039055815114780) (lf 12550660251) (lf 12550660251)) (node (lf 1026930679425286276) (lf 828743701940862996) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642343) (lf 8560009908611962896406) (lf 66528037642343) (lf 66528037642343)) (lf 3457357))) (node (node (node (lf 303109) (lf 138547525812252) (lf 303109) (lf 303109)) (node (lf 3825606697) (lf 1144013272941756460) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898083468) (lf 846759202713157644) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312605488510992464) (lf 8560172043696106668064) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81000834017446539126980612) (lf 139651668041804) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524526737) (lf 1144039661758087220) (lf 97318524526737) (lf 97318524526737)) (node (lf 52232775721031) (lf 6789068429939049660430) (lf 52232775721031) (lf 52232775721031)) (node (lf 13872496543863466164280) (lf 936852088934760504) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 99516071190675) (lf 11677925404) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120639513) (lf 1080981565829988436) (lf 8120639513) (lf 8120639513)) (node (lf 140751985574048) (lf 846766899831537684) (lf 140751985574048) (lf 140751985574048)) (node (lf 3326231) (lf 8560262142076933308496) (lf 3326231) (lf 3326231))) (node (node (lf 10478164980977407000588) (lf 113261375897678) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8486430125394151096454) (lf 103365233893414) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388457) (lf 828744801116946454) (lf 132506789388457) (lf 132506789388457)) (lf 3277145))) (node (node (node (lf 598023) (lf 138549069406332) (lf 598023) (lf 598023)) (node (lf 11611234467) (lf 1080962878293278772) (lf 11611234467) (lf 11611234467)) (node (lf 1071971074416656526) (lf 7674566187574735667212) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 9445818464107210014928) (lf 1153049058693939232) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 113811198828687) (lf 1035945568885194759) (lf 113811198828687) (lf 113811198828687)) (node (lf 12550824083) (lf 126456320278612) (lf 12550824083) (lf 12550824083)) (node (lf 1108003719927611542) (lf 7674638246268285353998) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153060609204125884) (lf 972878680890736696) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 963857191810515078) (lf 17047175196) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 139100906021037) (lf 1144046261109653590) (lf 139100906021037) (lf 139100906021037)) (node (lf 130307766132933) (lf 828743701605318676) (lf 130307766132933) (lf 130307766132933)) (lf 3260709)) (node (node (lf 2617548835) (lf 12483543160) (lf 2617548835) (lf 2617548835)) (node (lf 14027399367) (lf 990893079735795768) (lf 14027399367) (lf 14027399367)) (node (lf 1941707) (lf 6789122479731647971354) (lf 1941707) (lf 1941707)) (lf 3424615))) (node (node (node (lf 1253509) (lf 126455515226214) (lf 1253509) (lf 1253509)) (node (lf 103915460059301) (lf 1035941175670653006) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448465) (lf 7231952416195958210572) (lf 14027448465) (lf 14027448465)) (node (lf 1859795) (lf 1044938478783889446) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 17046634501) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447573) (lf 131953878564976) (lf 103916265447573) (lf 103916265447573)) (node (lf 14765605018) (lf 1153035863346249742) (lf 14765605018) (lf 14765605018)) (node (lf 3416479) (lf 118759873036376) (lf 3416479) (lf 3416479))) (node (node (lf 10805780629) (lf 8053751836) (lf 10805780629) (lf 10805780629)) (node (lf 14161584323) (lf 1135039055815180400) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563297027211302) (lf 8560226080294565445652) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473729)) (node (node (lf 125905424130211) (lf 139651802447950) (lf 125905424130211) (lf 125905424130211)) (node (lf 13893198019) (lf 140752723673156) (lf 13893198019) (lf 13893198019)) (node (lf 7315693613) (lf 140750106083354) (lf 7315693613) (lf 7315693613)) (lf 3424627))))) (node (node (node (node (node (lf 548869) (lf 3424633) (lf 548869) (lf 548869)) (node (lf 125905692598437) (lf 10604183636) (lf 125905692598437) (lf 125905692598437)) (node (lf 1679437) (lf 1044959922884509788) (lf 1679437) (lf 1679437)) (node (lf 16980517101) (lf 6789149504627947126816) (lf 16980517101) (lf 16980517101))) (node (node (lf 1646737) (lf 138550143131772) (lf 1646737) (lf 1646737)) (node (lf 130304007577765) (lf 11677925460) (lf 130304007577765) (lf 130304007577765)) (node (lf 132505178579089) (lf 8560117989505461846028) (lf 132505178579089) (lf 132505178579089)) (node (lf 8389599349) (lf 7969822198936891752496) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805715085) (lf 112160789856284) (lf 10805715085) (lf 10805715085)) (node (lf 103915996881045) (lf 139654889685116) (lf 103915996881045) (lf 103915996881045)) (node (lf 51132995575837) (lf 1153049057485979662) (lf 51132995575837) (lf 51132995575837)) (node (lf 3211529) (lf 17181409374) (lf 3211529) (lf 3211529))) (node (node (lf 14564139161) (lf 1135024762163740700) (lf 14564139161) (lf 14564139161)) (node (lf 46734412161093) (lf 1022405085738827788) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608413863) (lf 8560280123490093989908) (lf 128108608413863) (lf 128108608413863)) (lf 3227973))) (node (node (node (lf 1335431) (lf 10603429895) (lf 1335431) (lf 1335431)) (node (lf 1035920284480454790) (lf 139653413060710) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724033677) (lf 846758103201513484) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194319) (lf 8117396142730743578656) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624270987) (lf 12483338324) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221903) (lf 1135009372759359540) (lf 131403519221903) (lf 131403519221903)) (node (lf 51133264076821) (lf 8560226075896518934540) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147479) (lf 1153030368069730352) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 1080958476085461020) (lf 14161207443) (lf 14161207443)) (node (lf 319511) (lf 139651667918924) (lf 319511) (lf 319511)) (node (lf 17248788689) (lf 6493974571253223391252) (lf 17248788689) (lf 17248788689)) (node (lf 3178773) (lf 936857580453101638) (lf 3178773) (lf 3178773))) (node (node (lf 18143888236557) (lf 95669055635500) (lf 18143888236557) (lf 18143888236557)) (node (lf 98530627489893313900199942) (lf 1022418280549646358) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 8117315072439892623382) (lf 66527500738633) (lf 66527500738633)) (lf 3244369))) (node (node (node (lf 1613957) (lf 98966650806324) (lf 1613957) (lf 1613957)) (node (lf 12416524455) (lf 918828890037256236) (lf 12416524455) (lf 12416524455)) (node (lf 52232104501263) (lf 5903651734897633214476) (lf 52232104501263) (lf 52232104501263)) (node (lf 141303419363505) (lf 1153030366995988512) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 918813498284261508) (lf 126450682986501) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 132503030833297) (lf 1144052855897817140) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441748119) (lf 1153003977508569102) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436586065756268) (lf 140750106329144) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 98966248267908) (lf 98961684070428) (lf 98966248267908) (lf 98966248267908)) (node (lf 12416516248) (lf 139653278367828) (lf 12416516248) (lf 12416516248)) (node (lf 811043) (lf 1153012774004375572) (lf 811043) (lf 811043)) (node (lf 3490077) (lf 1044949469739335760) (lf 3490077) (lf 3490077))) (node (node (lf 720663361889681550) (lf 11678236792) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4899528773) (lf 103365904982064) (lf 4899528773) (lf 4899528773)) (node (lf 1080992019110232232) (lf 103364160110614) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3244383))) (node (node (node (lf 335889) (lf 95669055447084) (lf 335889) (lf 335889)) (node (lf 12550758563) (lf 117660227846230) (lf 12550758563) (lf 12550758563)) (node (lf 62127843418129) (lf 1153009474932572172) (lf 62127843418129) (lf 62127843418129)) (node (lf 9445818463007429755056) (lf 140750106165284) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7600842271574514024582) (lf 1035953265466703877) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 31339638464533) (lf 1035945574522470486) (lf 31339638464533) (lf 31339638464533)) (node (lf 103972048106303450790821912) (lf 7674674275065304383502) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 140754603131118) (lf 140749837156408) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 5972893719) (lf 139651667558428) (lf 5972893719) (lf 5972893719)) (node (lf 1135011022429913260) (lf 1144040764490956900) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 130307497435301) (lf 972880883537870868) (lf 130307497435301) (lf 130307497435301)) (lf 3326247)) (node (node (lf 12013854883) (lf 1035940075085283404) (lf 12013854883) (lf 12013854883)) (node (lf 15638012101) (lf 107764756799556) (lf 15638012101) (lf 15638012101)) (node (lf 1859787) (lf 1153009475872096282) (lf 1859787) (lf 1859787)) (lf 3260777)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 8412490009117514285188) (lf 1035945572643422294) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 51132458639373) (lf 5460875833932270125068) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676941) (lf 6789194540624220913696) (lf 15906676941) (lf 15906676941))) (node (node (lf 7379454317793767374980) (lf 98961684070407) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915460010125) (lf 139652339449942) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 972880883000999948) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 882808892869345328) (lf 8389566565) (lf 8389566565))) (node (node (lf 14027071633) (lf 125354929586204) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424759972) (lf 1080976068271833164) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1567320846287667228) (lf 846759203250028564) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 3326217) (lf 7969930296323065118788) (lf 3326217) (lf 3326217))) (node (node (lf 1270030489893355530) (lf 125352379449372) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 97926681079912863791333380) (lf 1022435872064864268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394278) (lf 7305604289999667413014) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162439))) (node (node (node (lf 1597579) (lf 5637373959) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 138549069316216) (lf 2751782949) (lf 2751782949)) (node (lf 130305886822541) (lf 7969660049559096819724) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 936852087324147744) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944059559947) (lf 17047175303) (lf 15944059559947) (lf 15944059559947)) (node (lf 1071953480082866318) (lf 963869282075836468) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 102762974726248130400632900) (lf 990868890144440332) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974935) (lf 1153040263674527792) (lf 974935) (lf 974935))) (node (node (lf 1220629) (lf 112161863598108) (lf 1220629) (lf 1220629)) (node (lf 3825639465) (lf 1144040763014561870) (lf 3825639465) (lf 3825639465)) (node (lf 14564335777) (lf 7674566191972782178324) (lf 14564335777) (lf 14564335777)) (node (lf 3293461) (lf 1153040265150922822) (lf 3293461) (lf 3293461))) (node (node (lf 51129237069837) (lf 1035922482899238956) (lf 51129237069837) (lf 51129237069837)) (node (lf 98531217821735768159698950) (lf 1044959918455324698) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807456308923179341512744) (lf 8117360108436166410262) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391829))) (node (node (node (lf 319495) (lf 117658348077061) (lf 319495) (lf 319495)) (node (lf 15637749925) (lf 139649520140332) (lf 15637749925) (lf 15637749925)) (node (lf 131405666967751) (lf 8117261023746805940236) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303419347153) (lf 1153035864554209312) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1171471) (lf 8926462036) (lf 1171471) (lf 1171471)) (node (lf 1080961229026295952) (lf 1135019268766662732) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 118211661586583) (lf 8560009904213916385294) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436585663037532) (lf 7969885253729721565240) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 118207768879251) (lf 113262180548636) (lf 118207768879251) (lf 118207768879251)) (node (lf 103366643826858) (lf 1135039055815114836) (lf 103366643826858) (lf 103366643826858)) (node (lf 1859747) (lf 8117360107336654782484) (lf 1859747) (lf 1859747)) (node (lf 3244321) (lf 8560280160873489334360) (lf 3244321) (lf 3244321))) (node (node (lf 87421510402190) (lf 98966650683444) (lf 87421510402190) (lf 87421510402190)) (node (lf 5436416069) (lf 140749300326448) (lf 5436416069) (lf 5436416069)) (node (lf 909411) (lf 8560226081394077073430) (lf 909411) (lf 909411)) (lf 3514795))) (node (node (node (lf 598057) (lf 98967724531764) (lf 598057) (lf 598057)) (node (lf 26941055082509) (lf 138550948774012) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716465226540220432) (lf 846773496364531724) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023669) (lf 8560081975002093977638) (lf 2023669) (lf 2023669))) (node (node (lf 3288473615) (lf 1135033558256893957) (lf 3288473615) (lf 3288473615)) (node (lf 11363716797751741415444) (lf 139652339548246) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14564384921) (lf 1153022669206519822) (lf 14564384921) (lf 14564384921)) (node (lf 17249067261) (lf 140750643232836) (lf 17249067261) (lf 17249067261))) (node (node (lf 3825475609) (lf 113257751363612) (lf 3825475609) (lf 3825475609)) (node (lf 401441) (lf 139653278531684) (lf 401441) (lf 401441)) (node (lf 8707908163813707907236) (lf 140750106034196) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3391797)) (node (node (lf 55528894341157) (lf 139651668230220) (lf 55528894341157) (lf 55528894341157)) (node (lf 8560262142083443769540) (lf 120958896332892) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 1153018271965249562) (lf 1941613) (lf 1941613)) (lf 3285391)))) (node (node (node (node (lf 548899) (lf 3416479) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 139652339318870) (lf 1368103) (lf 1368103)) (node (lf 100344827939107644646129676) (lf 6789041407241773760524) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906480301) (lf 7969786161343779700768) (lf 15906480301) (lf 15906480301))) (node (node (lf 5033271307) (lf 1035926877187244039) (lf 5033271307) (lf 5033271307)) (node (lf 8707709976289488486564) (lf 139653413191782) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430134467) (lf 140750105968652) (lf 14430134467) (lf 14430134467)) (node (lf 7852564533) (lf 990895283926433840) (lf 7852564533) (lf 7852564533))) (node (node (lf 1812111379) (lf 17046945820) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424645268) (lf 8486529206778466173004) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16980353229) (lf 5903651739295679725588) (lf 16980353229) (lf 16980353229)) (node (lf 3260685) (lf 8560262135479863541828) (lf 3260685) (lf 3260685))) (node (node (lf 10671579283) (lf 1135033558256893980) (lf 10671579283) (lf 10671579283)) (node (lf 125907840344261) (lf 140752723230734) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 7305631311597431685142) (lf 1908841) (lf 1908841)) (lf 3293511))) (node (node (node (lf 7158066364012550996100) (lf 8053293061) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 1035923583350390828) (lf 3288670245) (lf 3288670245)) (node (lf 8707800064226900869260) (lf 1153002877862707212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1974385) (lf 1044938478381236256) (lf 1974385) (lf 1974385))) (node (node (lf 42334217805837) (lf 1035940073541779532) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703085) (lf 8855401024664405458996) (lf 7583703085) (lf 7583703085)) (node (lf 1761367) (lf 1153049057351761932) (lf 1761367) (lf 1761367)) (node (lf 139654554501334) (lf 140749300285488) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 83418980732527781374738436) (lf 125356003328028) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8120639529) (lf 1144052857642647630) (lf 8120639529) (lf 8120639529)) (node (lf 120960776274080) (lf 8560009907512451268628) (lf 120960776274080) (lf 120960776274080)) (node (lf 3227927) (lf 140750776680518) (lf 3227927) (lf 3227927))) (node (node (lf 51129237020685) (lf 98967724736564) (lf 51129237020685) (lf 51129237020685)) (node (lf 127008023044291) (lf 1044959919126413348) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608659625) (lf 7674674279463350894614) (lf 128108608659625) (lf 128108608659625)) (lf 3178841))) (node (node (node (lf 1368199) (lf 131951999639664) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123428) (lf 139649520435244) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 131405532684431) (lf 6789122472035066576908) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419314353) (lf 1153042461624074272) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1216014781350232070) (lf 17046757460) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 12148170915) (lf 1135020368278290510) (lf 12148170915) (lf 12148170915)) (node (lf 1108004270019068054) (lf 7305658328797149446158) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 139104664395965) (lf 936849883871707192) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 7895918115861830975622) (lf 131953878499356) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 102816283967642) (lf 139654889177172) (lf 102816283967642) (lf 102816283967642)) (node (lf 107598678076773038304280612) (lf 7674674278363839266836) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178789) (lf 140752253075548) (lf 3178789) (lf 3178789))) (node (node (lf 10805829777) (lf 12483543124) (lf 10805829777) (lf 10805829777)) (node (lf 7047094345) (lf 124807187726392) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 1153042460952985622) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3506533))) (node (node (node (lf 1384583) (lf 11678048340) (lf 1384583) (lf 1384583)) (node (lf 97318390292645) (lf 1135019267961356364) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178595533) (lf 792710506539778060) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023651) (lf 8117396146029278461990) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 139654083944560) (lf 5435957261) (lf 5435957261)) (node (lf 103915996995749) (lf 126456320426086) (lf 103915996995749) (lf 103915996995749)) (node (lf 14161633435) (lf 8117459183229922230286) (lf 14161633435) (lf 14161633435)) (node (lf 3162371) (lf 114361826525264) (lf 3162371) (lf 3162371))) (node (node (lf 10805780631) (lf 125351037141020) (lf 10805780631) (lf 10805780631)) (node (lf 4765294659) (lf 1135033558257041510) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 8117459186528457113620) (lf 57731273252903) (lf 57731273252903)) (lf 3424567)) (node (node (lf 88255274414894044026257412) (lf 1080977170870698062) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13758980291) (lf 17181409379) (lf 13758980291) (lf 13758980291)) (node (lf 7584194605) (lf 936852086921494554) (lf 7584194605) (lf 7584194605)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 139653278842980) (lf 127005338443943) (lf 127005338443943)) (node (lf 112713566560397) (lf 5682263784414951669772) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211023) (lf 1153018272367902752) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 1135006071070359604) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510375) (lf 17047076984) (lf 97318524510375) (lf 97318524510375)) (node (lf 51133264076883) (lf 1153029266142167052) (lf 51133264076883) (lf 51133264076883)) (node (lf 16443547829) (lf 7674728336952530599984) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013707411) (lf 918828887084204060) (lf 12013707411) (lf 12013707411)) (node (lf 466967) (lf 1035940072535146572) (lf 466967) (lf 466967)) (node (lf 192420910907470) (lf 7969687075554907602964) (lf 192420910907470) (lf 192420910907470)) (node (lf 3244303) (lf 140750642462788) (lf 3244303) (lf 3244303))) (node (node (lf 12550627475) (lf 139654083772444) (lf 12550627475) (lf 12550627475)) (node (lf 1026932878448541828) (lf 103364025933844) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454243881) (lf 1153009475603660822) (lf 62129454243881) (lf 62129454243881)) (lf 3490125))) (node (node (node (lf 565253) (lf 17046741020) (lf 565253) (lf 565253)) (node (lf 7046832169) (lf 918836590108311596) (lf 7046832169) (lf 7046832169)) (node (lf 1695823) (lf 7305586270103599759372) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510992432) (lf 1153029267484344352) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 81000834017453136398098436) (lf 1035941170838618117) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 132503030849709) (lf 1144040761269731380) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232775720983) (lf 8117234003248553295886) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496543863466033208) (lf 972880885953790008) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 810731505810817156) (lf 138550143057948) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716906541208) (lf 117655797940308) (lf 101716906541208) (lf 101716906541208)) (node (lf 1153042465383121056) (lf 1153011674492731412) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3162395) (lf 1153040265822011472) (lf 3162395) (lf 3162395))) (node (node (lf 88521357615255) (lf 11678236756) (lf 88521357615255) (lf 88521357615255)) (node (lf 8486466154191170060422) (lf 140752723427366) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461640) (lf 8560117995003019984918) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3293529))) (node (node (node (lf 139269) (lf 17046945797) (lf 139269) (lf 139269)) (node (lf 12550774955) (lf 98967724425268) (lf 12550774955) (lf 12550774955)) (node (lf 1071971074416623758) (lf 7969714092754625363980) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9445818464107210014896) (lf 846773497975144484) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 6420178585566483398790) (lf 1035945571099918422) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 837768498751226002) (lf 131953878499412) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1777753) (lf 8560081961807954444302) (lf 1777753) (lf 1777753)) (node (lf 1153060608667254972) (lf 1153040264211398712) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1253401) (lf 927853678659469340) (lf 1253401) (lf 1253401)) (node (lf 139100905971885) (lf 139652339007574) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307766132901) (lf 8560117993903508357140) (lf 130307766132901) (lf 130307766132901)) (lf 3309861)) (node (node (lf 11208532131) (lf 138550948642940) (lf 11208532131) (lf 11208532131)) (node (lf 14564270279) (lf 1044959920468590648) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 846764701210902554) (lf 1941675) (lf 1941675)) (lf 3457383))) (node (node (node (lf 1384581) (lf 131953073365104) (lf 1384581) (lf 1384581)) (node (lf 95119232770189) (lf 113261375586382) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178595473) (lf 7674674273965792755724) (lf 132505178595473) (lf 132505178595473)) (node (lf 1859763) (lf 140750106181670) (lf 1859763) (lf 1859763))) (node (node (lf 9731956877) (lf 17046741112) (lf 9731956877) (lf 9731956877)) (node (lf 134702859493557) (lf 1135039059975962736) (lf 134702859493557) (lf 134702859493557)) (node (lf 120960373571738) (lf 1153040261392826382) (lf 120960373571738) (lf 120960373571738)) (node (lf 3449251) (lf 140751985410136) (lf 3449251) (lf 3449251))) (node (node (lf 12416393365) (lf 138546787287068) (lf 12416393365) (lf 12416393365)) (node (lf 13624729795) (lf 1144052859924349040) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 1153035863748902932) (lf 131407277777095) (lf 131407277777095)) (lf 3522881)) (node (node (lf 99517413499043) (lf 117658348077140) (lf 99517413499043) (lf 99517413499043)) (node (lf 1695947) (lf 140752723771472) (lf 1695947) (lf 1695947)) (node (lf 8389501005) (lf 1153035864151556122) (lf 8389501005) (lf 8389501005)) (lf 3473779))))) (node (node (node (node (node (lf 90119) (lf 3449251) (lf 90119) (lf 90119)) (node (lf 125906229469349) (lf 138549069316180) (lf 125906229469349) (lf 125906229469349)) (node (lf 51132727140421) (lf 140752253116508) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175177933) (lf 846768000148488224) (lf 16175177933) (lf 16175177933))) (node (node (lf 1384601) (lf 17047076997) (lf 1384601) (lf 1384601)) (node (lf 103915728511117) (lf 138550143058004) (lf 103915728511117) (lf 103915728511117)) (node (lf 16174948553) (lf 1153022669072302092) (lf 16174948553) (lf 16174948553)) (node (lf 8121131109) (lf 8117396151526836600880) (lf 8121131109) (lf 8121131109))) (node (node (lf 11879456909) (lf 113260301500444) (lf 11879456909) (lf 11879456909)) (node (lf 134702859460757) (lf 8486430127586663841868) (lf 134702859460757) (lf 134702859460757)) (node (lf 68725718556701) (lf 5903633724897170210836) (lf 68725718556701) (lf 68725718556701)) (node (lf 3227913) (lf 140753059151976) (lf 3227913) (lf 3227913))) (node (node (lf 7969822190145161576596) (lf 139652338728988) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 55530505183301) (lf 1022418279878557708) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143297191) (lf 1153042460818767892) (lf 131407143297191) (lf 131407143297191)) (lf 3260741))) (node (node (node (lf 1597575) (lf 94567060045852) (lf 1597575) (lf 1597575)) (node (lf 1035923583082487942) (lf 131951999516784) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 121510062301325) (lf 7231790286609372577804) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175194287) (lf 8560118000500578123808) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476885643) (lf 12483354708) (lf 11476885643) (lf 11476885643)) (node (lf 792729753094504590) (lf 139650460450868) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 48933972254741) (lf 1153035863212032012) (lf 48933972254741) (lf 48933972254741)) (node (lf 991351) (lf 8117504237917893689392) (lf 991351) (lf 991351))) (node (node (lf 12013756563) (lf 139649519812636) (lf 12013756563) (lf 12013756563)) (node (lf 11437512781245633052694) (lf 1144052857508429900) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 14832771233) (lf 6789122476433113088020) (lf 14832771233) (lf 14832771233)) (node (lf 3195157) (lf 8560226107782356140102) (lf 3195157) (lf 3195157))) (node (node (lf 51129505521691) (lf 810742501530304556) (lf 51129505521691) (lf 51129505521691)) (node (lf 98531217785703672605851654) (lf 103364160151574) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738601) (lf 1153012774138593302) (lf 66527500738601) (lf 66527500738601)) (lf 3260753))) (node (node (node (lf 1105927) (lf 112160790339660) (lf 1105927) (lf 1105927)) (node (lf 15637749927) (lf 1144026467081486380) (lf 15637749927) (lf 15637749927)) (node (lf 100949364581849158054887438) (lf 6789095450437302304780) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132507191877809) (lf 8117504229121800667168) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7527046280383705464964) (lf 126452763508820) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 797232803100295312) (lf 112162668970060) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135804250415303) (lf 6493974567954688507918) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436586065756252) (lf 7674728341350577111096) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1237015) (lf 1026919677798285340) (lf 1237015) (lf 1237015)) (node (lf 101716906541208) (lf 126451891093588) (lf 101716906541208) (lf 101716906541208)) (node (lf 1876195) (lf 6789194534027151147028) (lf 1876195) (lf 1876195)) (node (lf 3522845) (lf 140751447769168) (lf 3522845) (lf 3522845))) (node (node (lf 87971601793174) (lf 138550143336572) (lf 87971601793174) (lf 87971601793174)) (node (lf 5436416071) (lf 124807187660848) (lf 5436416071) (lf 5436416071)) (node (lf 1080992018976014504) (lf 140750106050582) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3277151))) (node (node (node (lf 598033) (lf 1035922479140667397) (lf 598033) (lf 598033)) (node (lf 12550758539) (lf 126456320868454) (lf 12550758539) (lf 12550758539)) (node (lf 12396716465226540220488) (lf 846767998806310924) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 974931) (lf 1153035864822644772) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 125352379449351) (lf 1187857) (lf 1187857)) (node (lf 11363716797751741530148) (lf 1080981570796257366) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12691900403601495359512) (lf 8117396132835138928654) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17181958390) (lf 1153049060304551992) (lf 17181958390) (lf 17181958390))) (node (node (lf 2214797333) (lf 113255335444508) (lf 2214797333) (lf 2214797333)) (node (lf 138551150149804) (lf 9298240002412830916708) (lf 138551150149804) (lf 138551150149804)) (node (lf 134705543946405) (lf 990895282047385620) (lf 134705543946405) (lf 134705543946405)) (lf 3440941)) (node (node (lf 12013887651) (lf 1080976071359070284) (lf 12013887651) (lf 12013887651)) (node (lf 14564335817) (lf 108864268427334) (lf 14564335817) (lf 14564335817)) (node (lf 1859755) (lf 6789194537325686030362) (lf 1859755) (lf 1859755)) (lf 3309929)))) (node (node (node (node (lf 286731) (lf 3219847) (lf 286731) (lf 286731)) (node (lf 8412526037914533249156) (lf 1080981568917209174) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827939109294114947140) (lf 5534662810227242549260) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676909) (lf 846773497706709024) (lf 15906676909) (lf 15906676909))) (node (node (lf 1138699) (lf 1026919680013271092) (lf 1138699) (lf 1138699)) (node (lf 130304812884133) (lf 139653278974052) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839167571) (lf 990895281510514700) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 891816092124102704) (lf 8389566549) (lf 8389566549))) (node (node (lf 14027202705) (lf 126454441230364) (lf 14027202705) (lf 14027202705)) (node (lf 9002857885867424759956) (lf 1135019264605585484) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810637) (lf 7305586274501646270484) (lf 1810637) (lf 1810637)) (node (lf 3178765) (lf 8117504248913009967172) (lf 3178765) (lf 3178765))) (node (node (lf 155033018785810) (lf 139653278367772) (lf 155033018785810) (lf 155033018785810)) (node (lf 97926681115941660810297348) (lf 1022438071088152588) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8781695141208057757862) (lf 6493974572352735019030) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3211591))) (node (node (node (lf 1335443) (lf 126450682527749) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 17046945912) (lf 3288670247) (lf 3288670247)) (node (lf 130306960629901) (lf 8117234002149041668108) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718415) (lf 972880884343177248) (lf 17114718415) (lf 17114718415))) (node (node (lf 42333143932939) (lf 1026932874152804428) (lf 42333143932939) (lf 42333143932939)) (node (lf 1071953480082833550) (lf 1026919677798547508) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 102762974726248130400632852) (lf 8560280119092047478796) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783975) (lf 990888681353740336) (lf 17114783975) (lf 17114783975))) (node (node (lf 46731190542357) (lf 113261375242268) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639541) (lf 9298239990318203011150) (lf 8120639541) (lf 8120639541)) (node (lf 17248755873) (lf 7969714097152671875092) (lf 17248755873) (lf 17248755873)) (node (lf 3326229) (lf 990900775981645894) (lf 3326229) (lf 3326229))) (node (node (lf 18143888187405) (lf 94568604172332) (lf 18143888187405) (lf 18143888187405)) (node (lf 118211393167559) (lf 103364831240224) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807751456828358694338600) (lf 1153018271696814102) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424597))) (node (node (node (lf 581639) (lf 117658348478550) (lf 581639) (lf 581639)) (node (lf 12416589993) (lf 1144031964639707180) (lf 12416589993) (lf 12416589993)) (node (lf 114912858267791) (lf 693631314737446924) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419347121) (lf 1153040262600785952) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1215980696489771014) (lf 8053751815) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1080961228892078224) (lf 139651668459596) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 135804116066455) (lf 1153009475066789902) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719037) (lf 891813887597920312) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 118208171548823) (lf 12482936860) (lf 118208171548823) (lf 118208171548823)) (node (lf 103366643826842) (lf 139654083772500) (lf 103366643826842) (lf 103366643826842)) (node (lf 1876069) (lf 792714904586289172) (lf 1876069) (lf 1876069)) (node (lf 3277089) (lf 1153042465382170712) (lf 3277089) (lf 3277089))) (node (node (lf 1318945) (lf 139650057617460) (lf 1318945) (lf 1318945)) (node (lf 5973286981) (lf 140752723509296) (lf 5973286981) (lf 5973286981)) (node (lf 909387) (lf 1153035863883120662) (lf 909387) (lf 909387)) (lf 3391845))) (node (node (node (lf 79791760605869320014184452) (lf 12483674245) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 59926403915789) (lf 17047175342) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396716465226540187664) (lf 7231916387398939181068) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2007267) (lf 1153018272770555942) (lf 2007267) (lf 2007267))) (node (node (lf 5435957263) (lf 139653412601861) (lf 5435957263) (lf 5435957263)) (node (lf 103916265447603) (lf 125356808798308) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311374549144) (lf 140750105985038) (lf 119311374549144) (lf 119311374549144)) (node (lf 17249067249) (lf 972886383780364358) (lf 17249067249) (lf 17249067249))) (node (node (lf 5972959257) (lf 1135020364117164060) (lf 5972959257) (lf 5972959257)) (node (lf 3825606689) (lf 1144052859119042660) (lf 3825606689) (lf 3825606689)) (node (lf 9003056068993060733092) (lf 8117450179329202356244) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3424565)) (node (node (lf 88253503491431971867082756) (lf 113260301549646) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 12617277534) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 846777895350632474) (lf 7584194661) (lf 7584194661)) (lf 3408241)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 1035953269224816740) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100344827939109294114897932) (lf 7674485122781442850828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298240007367613317292) (lf 8117360113933724549152) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1812062219) (lf 98964972961844) (lf 1812062219) (lf 1812062219)) (node (lf 8707655931444491223180) (lf 1135039059170656368) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134419) (lf 7674728317161321299980) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 103365904941104) (lf 7852433461) (lf 7852433461))) (node (node (lf 1812127763) (lf 95669054701596) (lf 1812127763) (lf 1812127763)) (node (lf 3825623079) (lf 1026932873280389196) (lf 3825623079) (lf 3825623079)) (node (lf 192420910907470) (lf 6493947549655459119124) (lf 192420910907470) (lf 192420910907470)) (node (lf 3326221) (lf 1153040265016705092) (lf 3326221) (lf 3326221))) (node (node (lf 102815008776331) (lf 139653412601884) (lf 102815008776331) (lf 102815008776331)) (node (lf 918844288368394372) (lf 1022401787740766228) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454243941) (lf 7674566193072293806102) (lf 62129454243941) (lf 62129454243941)) (lf 3342663))) (node (node (node (lf 106501) (lf 8926461980) (lf 106501) (lf 106501)) (node (lf 3825541157) (lf 1135002775152721964) (lf 3825541157) (lf 3825541157)) (node (lf 8707854109071898132620) (lf 6493929530858903093260) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856913457) (lf 140750106132512) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 80999653353768227677749252) (lf 112158239719429) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7583703057) (lf 963869284357554228) (lf 7583703057) (lf 7583703057)) (node (lf 52232775721043) (lf 5903624714399380570126) (lf 52232775721043) (lf 52232775721043)) (node (lf 66527500640313) (lf 1153049059767681072) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 83418980840614172431630340) (lf 126455514972188) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825639465) (lf 1026938369496236116) (lf 3825639465) (lf 3825639465)) (node (lf 140752254075040) (lf 1153009475469443092) (lf 140752254075040) (lf 140752254075040)) (node (lf 3277079) (lf 1153049061244076102) (lf 3277079) (lf 3277079))) (node (node (lf 10478164982626875818004) (lf 12483674270) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 127008023109831) (lf 140752723410980) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789404841) (lf 7969822184643240591382) (lf 132506789404841) (lf 132506789404841)) (lf 3211609))) (node (node (node (lf 1630343) (lf 10604183557) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 1144052855360946220) (lf 1400875) (lf 1400875)) (node (lf 1071971074416656582) (lf 846764700271378444) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 132506789224625) (lf 1044923081460269088) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 96217938927759) (lf 1026938371710943318) (lf 96217938927759) (lf 96217938927759)) (node (lf 12148170899) (lf 139651802677326) (lf 12148170899) (lf 12148170899)) (node (lf 9076770979996205891734) (lf 1153012773601722382) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153060609204256988) (lf 1153035866164822072) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 963853893275631750) (lf 12483231772) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916399665325) (lf 1144039664039788630) (lf 103916399665325) (lf 103916399665325)) (node (lf 107598678076771388835266596) (lf 7969822183543728963604) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195173) (lf 1153049062720471132) (lf 3195173) (lf 3195173))) (node (node (lf 88521290481808) (lf 117660227715158) (lf 88521290481808) (lf 88521290481808)) (node (lf 7047159881) (lf 1022424879901212728) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 1153049058022850582) (lf 1958125) (lf 1958125)) (lf 3359079))) (node (node (node (lf 1646727) (lf 117659422220374) (lf 1646727) (lf 1646727)) (node (lf 103915728511147) (lf 113261375291470) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448521) (lf 1153018271025725452) (lf 14027448521) (lf 14027448521)) (node (lf 2023635) (lf 8560118003799113007142) (lf 2023635) (lf 2023635))) (node (node (lf 3288604689) (lf 139654083960944) (lf 3288604689) (lf 3288604689)) (node (lf 99517816152213) (lf 1135033562417823846) (lf 99517816152213) (lf 99517816152213)) (node (lf 14765670602) (lf 1153030365788028942) (lf 14765670602) (lf 14765670602)) (node (lf 3195139) (lf 140751448539216) (lf 3195139) (lf 3195139))) (node (node (lf 12416393367) (lf 126450682986524) (lf 12416393367) (lf 12416393367)) (node (lf 13356277955) (lf 139653412749414) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 1153030366190682132) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3350935)) (node (node (lf 95119098552483) (lf 113260301844558) (lf 95119098552483) (lf 95119098552483)) (node (lf 1679563) (lf 17181409403) (lf 1679563) (lf 1679563)) (node (lf 8389501029) (lf 972880883940524058) (lf 8389501029) (lf 8389501029)) (lf 3359091)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 127005338427555) (lf 1080990365010231398) (lf 127005338427555) (lf 127005338427555)) (node (lf 121509793849485) (lf 5903624713299868942348) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927759) (lf 846777895753285664) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624254603) (lf 139650057412660) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510351) (lf 139654889586812) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933972369477) (lf 8117459182130410602508) (lf 48933972369477) (lf 48933972369477)) (node (lf 138554908639412) (lf 8117450194722365145136) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 14161191059) (lf 927836086473162780) (lf 14161191059) (lf 14161191059)) (node (lf 3825524759) (lf 9298194953222417596492) (lf 3825524759) (lf 3825524759)) (node (lf 14832836817) (lf 8117261028144852451348) (lf 14832836817) (lf 14832836817)) (node (lf 3260687) (lf 1153049061109858372) (lf 3260687) (lf 3260687))) (node (node (lf 12550627467) (lf 138546787581980) (lf 12550627467) (lf 12550627467)) (node (lf 1026932878649892996) (lf 1044959918052671508) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66527500754985) (lf 846767999477399574) (lf 66527500754985) (lf 66527500754985)) (lf 3457359))) (node (node (node (lf 1155205) (lf 17045880839) (lf 1155205) (lf 1155205)) (node (lf 7046897705) (lf 102266125090860) (lf 7046897705) (lf 7046897705)) (node (lf 52232238784583) (lf 7969669056758351577100) (lf 52232238784583) (lf 52232238784583)) (node (lf 13577312605488510795824) (lf 7674737335355692335136) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 112711552835723) (lf 139651802259534) (lf 112711552835723) (lf 112711552835723)) (node (lf 132503030849705) (lf 1144046258827952180) (lf 132503030849705) (lf 132503030849705)) (node (lf 48934106488855) (lf 1153002877996924942) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496542763149099064) (lf 990895284463304760) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 83572884127876) (lf 17047076892) (lf 83572884127876) (lf 83572884127876)) (node (lf 12416614568) (lf 1135024762163740756) (lf 12416614568) (lf 12416614568)) (node (lf 827491) (lf 6494001592850987663380) (lf 827491) (lf 827491)) (node (lf 3195163) (lf 990906273539784784) (lf 3195163) (lf 3195163))) (node (node (lf 88521357615247) (lf 117659422408790) (lf 88521357615247) (lf 88521357615247)) (node (lf 8486466157489772093574) (lf 828759095103651888) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1080992019110461608) (lf 1153022669743390742) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3342681))) (node (node (node (lf 204805) (lf 17046945925) (lf 204805) (lf 204805)) (node (lf 11745452195) (lf 139650057748532) (lf 11745452195) (lf 11745452195)) (node (lf 1071970524325265550) (lf 8117288045344570212364) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8892402629997261095088) (lf 1153018272636338212) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7600770206283894702214) (lf 1080981567373705302) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1482805) (lf 12483231828) (lf 1482805) (lf 1482805)) (node (lf 66526426882133) (lf 1153018271159943182) (lf 66526426882133) (lf 66526426882133)) (node (lf 1139544861982818492) (lf 990893079400251448) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1677910037) (lf 112155823800348) (lf 1677910037) (lf 1677910037)) (node (lf 103916332548268) (lf 1144052858179518550) (lf 103916332548268) (lf 103916332548268)) (node (lf 134705812644037) (lf 1153022669609173012) (lf 134705812644037) (lf 134705812644037)) (lf 3162407)) (node (node (lf 11476967587) (lf 17047175326) (lf 11476967587) (lf 11476967587)) (node (lf 15638012103) (lf 140749837197368) (lf 15638012103) (lf 15638012103)) (node (lf 1958115) (lf 7969714100451206758426) (lf 1958115) (lf 1958115)) (lf 3178857))) (node (node (node (lf 1646725) (lf 131953073381488) (lf 1646725) (lf 1646725)) (node (lf 103915460059277) (lf 1135020367472984142) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027432137) (lf 7969822179145682452492) (lf 14027432137) (lf 14027432137)) (node (lf 1728691) (lf 936839988267057190) (lf 1728691) (lf 1728691))) (node (node (lf 10805715087) (lf 139654889250940) (lf 10805715087) (lf 10805715087)) (node (lf 101716973625493) (lf 139654084378736) (lf 101716973625493) (lf 101716973625493)) (node (lf 14094516378) (lf 990869989656068110) (lf 14094516378) (lf 14094516378)) (node (lf 3547567) (lf 120958896291932) (lf 3547567) (lf 3547567))) (node (node (lf 14563877013) (lf 17046339612) (lf 14563877013) (lf 14563877013)) (node (lf 14161600707) (lf 139654889177208) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 8117540251321749930004) (lf 131407277777063) (lf 131407277777063)) (lf 3547567)) (node (node (lf 125905692565667) (lf 125354929586260) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893197963) (lf 1044959922616074328) (lf 13893197963) (lf 13893197963)) (node (lf 8389500973) (lf 1153042461221421082) (lf 8389500973) (lf 8389500973)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p33080 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c62a38570a17f014485f509f8c12427a867c50f09ed1bd637a8016a19b037405180a5814a17aa865c06f02661c9c38250c99d6e3ab435b8e8aa18f2a5c15a8a36a18b125424b8034a18739ac741831f1b55430671b8ec506de3a6a85fc103089642ea85ec4491efd42ee05280dea173014402a82aaa16f015c26950b59bda069463b507f9abe068c6f943ff805a0ffc83f50b387ba0f8c1c04c4d834606bc62650b1830a0cf26c1cd83036206cc6184d839b0606bc65650af8c4a11d433050ad8d1a17dc3624fdf84c20b4c7ef47698fea1da2855ce651ada0b947624ba983522ea2854c62508f21172363c6c10d8d429e13b85eaa14b34dc63281a91bc9428e31284790cc13776310865c8f3f1fd43cf4c499892315c0d48ddc9893068c0d78c48a143130c34047d383da17ec29f869505a20cac2aa82e70fa61fd43b8509f807e010c15e8259052d42763b582e6a137178c3305083a10601ba84cc29f06a9425e037908301794256310858ca1273b9c73085511d9142463fa87d28e0f1ffc383806e8ea71ea40e887770ea5418e237906300dd419e037906703dd1f463e88807102d423e0bb808ca11b13240e5508b8f6a1cc64068730a113060483747f9902a1fe4335507783a241dc39a50878f6e1c9e4078726a10b0f3c2745083a0e61c12840c11302913f3e0bc81528e233f3c388507f877a117a83ec48901191dd640387748ff7201c3fd866a8edb20543b647b98ffe1ee283dc7490e33203438c50798f7241de3ff874ca0eb1e8c839c80f0e2141c60c1906f82160232836c10d011941ae388880f0e6541a61c184aca0cf1d5c382470980de1c243dd5063a0c61c1a832c7b920c71ffc3d2506180a20ac23acc7ff0eb1417e081808ca0bb0614046505b857a189c156437f89260dfc1dc50598c5e0ff482bc6eb20ab19dc27b501189f613e42f090108d9317fc36446e58c621b92829c6af0c521b92828c89b1545413e28884f6a09b043c04647dd8fea1f72825c1890fd141262ed84f6a08f085431e904585660aa2821d01109fd410636c8673069940fe08080dea07b179433d84fca0770e8c2bb503983360d4281bc0b50712105281ac3f3086140ce1f2808ca0631d2439ec80d0e7940be384806e9ebb17a413282671eb91fae2c285c28bab1fac2ea502d8c461b8a815c5110db640a633884f6a04f1ac4371502586aa408e33f82d905b6401680284fe9027126401a46fb8df6204a810c4630c7d407e13085eaa03b098431886eb0cf20d5280dc0db08b540661308631069a405e33c86eaa02b067c7bec4031efa099c0cf8352a027188c374500f8c4a3eda0adc12102b50b2e1aa867f09f10b2616580830591226e44d826114b9226e807889b05b23f7c4e650118cee1baa807c9cd03363df41aa500d8d821b2226cc2190561134e26c867709a5402e1ff83fb006915ee2a0857a8d9b17f434786cc9137100420185e91136225c803803505b60d52804c247048215aa802c4032009401e054819d200b100401a43f987f20fd401a500381560a5a800c2b50c793ffe2cb85789ffb152c2a680349ff720643cdc7f50f353fe628a86110db93fde1f880b508253fd60c9819700693fce31e8ff1902620543f74fef856a18fa7f6c5470d32182c2b54feb84c20ab27f4c5470c1e3eda7f3c19b0fd11f6e40387da86830d042ea4fe588c218fa7f1c10705991c063eb870110223f862f886c58d821b127edc5df0bae3f6a7efc19b06a93f76230863a9fb71a642b54fd9844218b41124fd780aa08843168f928e131fb43844fd586ee0eea7e9c0550afe0a8c1114315808609040ee820e86170c2c33983149fa31c9c7e7c80f0e95064624984f8831f0644006818e9f9b047c08e868080c301940308093016d3f2e169834c9f9319e433f84d09f8f01040be808c9f4b16141ef8fa48b0f15242c385ea9f8b0774106820b1f871a741874fc183ba08327dfc30f06161a7412685c29f7b015c1be83f307713eee1218241052938e671c8e3b079a392a71cc3d507a238e27dcc3d907b610c27dbc25d0bd53ed60c283eb1f593ece1f985ea9f63004400084a707153ebe008800109560e2a148c03f052210a40634fa580aa3e927d6c055048a023209ec11b02793eae08d817d02793ea612c86151f4f0fdc2f54fa5844a00cc1de4fa38302075a7d0c05707be02327cfce5b0c7239327cec5490d5e1a027cdc28d01853e6606180c51f2f185414a4f95820a075a061c03f01851d5e40787569f27090402a81dd04493e4602a8245044a00740464f8f80aa090c1134f8d8022001c000806f074a1c0c3c6c80d0f1911fe23f808c9f17182c34c86d89f130fa40464f6b8232050a37ec50507121a4c05a853f0aae1f4437e87678ece1e647b58f878ba610527c2c63308bd3e0e0ca819900693e062498f6509fe3dfe20083ba9efb19fc27f4f7b84ca099c7adcf5b09fd3dae3008f6a9ef30b4c18945698a8e15a27bbc34f06a219cc7bac5dd0dbd3dce39a87ff0e3934ee33884fc8efb04c469d46ff8dfe1df27b8c4931edf0ff427b4f6d87fa13fa7b5c0b504e53da61f285c49ecf1c6440687a09ecb0ff43f4c49309fd0d0640a87e8867f0d04043833e9ec71a142fe86c49ec31a2c19c86bc9ebf124c27b4f5d89fa3d6e24c849b006916fe0408087059d16f62de808b0b7d) (ReplayFast.packedGroup 6 0xd128d5c083235546e624984d48b931a8c34286bb1012200c3ee86fb0aee172436251b782ee0d128dac68f0d8946ce8d98ac30d2e2d4a8d9c6890d162aca8d8c7770e7546be86284d4a35b19e433f84d4a35702041a2481f81120d123d9c3d9103d07be0ed81ee8e8f1d1c3d951a982fe43428d3c25d06a1469608280caa34705d40ac51a18e4e1cca8cfc62b0bd5467607e80caa3371dbc17446d98d360d6416986d90bba0d4a8ccc32b232f0b448cac13105d1464e4c18b3b02622ad28c8c239205d463e34286c6a1d71a3c875518d8bf245b28c5c7150e55462604082cca0eb41d405d51878bfa40328c2c12102a9460e2f18354a303020409f517f8c561acc1db858aa2fb0fac2e3517b83da1a542aa51798d1e1b1a8bbc69b0db145d635187faa2e71a74340517184b217aa8b7c6310dd545b61c48556a2d70824189516986661af28b3c3490d01459680585eaa1db1a7487651638d661a02893c62b224d4586306915f8d3a15a28aec6910d95456e26f84aca2b305cc0a95157841215aa8aac6b30b19454e2a086ab0ff54546169834e96971a143478b4aa29f1c2c408514d8e0e1c728a5c5e9053145260bc8158a28f06041a2514585a60c3a8a1c6b10dd5450614785eaa27f05d40a9513d8e4e1c0a89dc2092273183c2b851378c6617aa89ac48f095944ce12e834ca2630b4c34042e18f5e1f243fd84af05c21af2897c5f70d1a1b2a896c25d1f9544ae04e80c2a19f0fdc86751298a1e14e2893c3b708ad44961bd8396a24717fc36251218efe1e9288fced1097e36fa2c8c58b0b22175c3169009223e08823d8c7b11035447e0ee856aa23b0ddc1dc511b8a2a438288cc6290d5e0f741f5858aa22f091c2e35115848e0882889c17d067944462538d88a21f075c29d510d87161e2c037510b8c161a6436b51098fee1ae4727c7d7100139167278e45097e36721cac60d072a15a2883c7dd0fed441605080dca2071bec401510184960d1287fc12121fb05dc0a950fb88f614ea87cc2f9067d43de34385990d7543d612985c4a1e70ab4157825f044943c6130834c81cb028407250ef8b323e662fc8f98a1db08241864c4d989a3d62875c5ff0d9543a637b871aa1cf1cc437c50e58d32182c871c5110dad438630886d6a1bf028406f50dd8bb61b5a86dc1210341436623983f308ad435e12382a8a19b18c481350978bfa1b2a827c3fd209d42263179026a103147c27b503b8bc21b8a7e2c2510b813ec609081529f330e242a94f8184a2171222cc5e108b1313677286b71ea1207e1bb83bc902b18bc371480f8dea1be2406c4df0d71201e01b9096900b014486643ff80420ffa3ffc0431f891ff601f8f988fef1aa481d47f580ae3e0237ec6010df91fce0d88c4c8fdb012c84047e7849e4222364c6c10d911f960bb833c89b3097c26c4145807e05123f1c3cf1f61154e29f8552826700e409945778a8215da0fac03b03e907c601d81f083e700ec0f941ef807607ba1c6c03d07190e2e01e838a871f00f41c740bb806e02ea05bc037016d02e601b80b8817b00dc05e41498096052209bc039026d033e02480ce81a3012406840d580920352069c04901a5085e0268216827300e409c4391807a0e4209ac03902690e9e02783a68753013c1d443a5809e0e921d6c04f07590eae02783aa8af315042bc47ad902a1eb23e7c8150f9d1c2e40f870a8faf207c3eb40178fda005a3c3c7ed0f0d1d6e3f6875a8e2b1fb438a47cd8fda1f9238fc7ed0e3d1e9e3f687a68f271fb43c947918ffe1f8a3c2c7ff0f091d863ff87608e6b1ffc39a47298ffe1ca23bfc7ff0f211dce3bf87728e8f1dfc3a347b18f9a1ec23cec7cd0f391d163e687448bab1fd42ea47cb8fea1fca3e4c80710091dbe403876e8f5f201c3d747778eee1f2a3e0c7770f811e2e3bb878a8f7f1ddc3df47a98eee1ea23cbc7770f2d1f0e3e487e68ec71f243b1475d8f921d7237bc80f0ded1e0e40787828e7f203c39f46f5901a1bd23afc80d0f851c36406875e8cd71ff4335470b8fee19aa037c70d00dd1c16385806e8e071c1403746f98e0601ba00bc6f9002d1bde37b80169fff186c2a08ffe8d971b043654f638d823d8a2aac53f0aa9155e29f85569eff015c7bf50bd80ae42f285dc051217542ce2a590b29f9f014c7e7503f80a240fa84ac549212942be30390ae86ff015c1bf505b84b2416a86ac6310dd13f4e1218fd29faf09047eb4fd980aa3f62804c54720113f5602b8fd482b7014c0ad4fc184823f027d5c0411f553e961238fa4827b010409e429182120a42869c09b1f35088602a822084470154111422580aa0892114c05504510ef602b83bc8783015c1e043bb80ae0eea1dcc05707710efe02b83be844f0154113420d80860832064c03f0191031601f80c483d315340f443818a960e020a1c041028504fe020813e81c3014407040e580a203922c9c5490b253dae0208f6a82ab014c0aa415780a6055a0acc05302b1038e02880e281bb014406e40df80a2037a063c03f018d032e01f80ca828301040a0415380a6054a868c041028915ae2a3856a8adf151c2b745918a9216422c7c5490b1d16362a4858c8b1715242c5420b8086082a109c0430425083e021820e8423010c1084399808a0e621cbc045072d0e76022839c873701141cd439f808a0e7a2b6c5470ad9)) (q (ReplayFast.packedGroup 6 0x16142c48d0524f2055c1d892cd228e33b41b486b719be208c83752cf809a335c0278cf7172a4b3c018802f02460894266808b07794b3e0ba804d19ae013c67b8b9502ae13340f28225259b090c1228cdf06d233b2266c4cd099e1a02965c04d19ae4b2c1b591b719d94b2e121824519be0dbc67652c98e964b1e3938132a58b04640b98156a587077410552c1820e030a95fc2d904ca0d3288ac593222a162a95ec571049a15a2942c6872509194607f91048c8f194432385ea839b014c02881cc9ef7066c8118f7a927f17a4132881309ed054e0a9893ea57724e41a952b983364ade1fb850f09f53dee0cd8355127317a47bd415382a624e495ac6ef2025154e1c48552a56706041a352978dde4a5a958c02f041d4aae38f87428ccb0d648bb46638cca175c33149038c0e120432d47f78a821fda0a9c1530cee19fc49f86eb0bc6240c1aa529182ea0552884d1231fe24002883c6cb22061ae249ec2d10d5a1c2a49bc5770d720e8426e84d0926700bc110415382a61a9c49d492f9c260da471046d58c3a15042cd91088b9305dc0ac4153927e17240a9893a8b93186430d86eb0d5e24da0a9c153126624fc36a893d2556441c497862f07fa416437585250d5e115c49b83330742166c2e45107a522441c37586af126e0ccc2a0859b0d76393c3fb51078daa24f42f892910bc218a427b89370a0215042cd91070d954aae2f8893f2522414c37489370c5e15042cd892f220e1b123ebc7d71021441e883881882a7054c49f86b10c321baa0a9c15309f213fc7b283f7125e24b423192aa82a724fc358815325564abe27b85e10dd54ab640c87cb0c754aae49f86d5127a17c435892910a021b2c40c87cb0c7624ec2cd9241126d054e49f90cf125a06740cd86b108c2118c497862f102a0ff47b8845b0a42441426a808102a5240e0cd8902a5531ac4953c62f0dd50ede1db86b309a14a967f3819b0bd20d52888c6110a261b7a78ecf1d22223d42950c3f70fd143ee0cd8f6c98130ff422b49358b2e186c8004929a5061ae248bc6b90fab393c2bb46d5a5421b5428886dd0c26181449c891705920ad474d46d58faa24ec36790fb0daa1a6434d892912620ce4495835b126a245c0f685fb25220b4429f82e70ee21dac3b990911016155c35e84a3093e302438552a38ede1f243fd82e909421af23eac7d525431bb449f529f8d764a763e487f0a5371acc2c550018bea40023eac7d512721814871529983a613b429d52978c46409a3eac7d50a221b6a3ead0e30c26245c3ea892aa1f71a8c87d89368cd71adc25645d58baa19aa87dd053127d1f56134863512760d6449482c906720ad419f8e8a8f3b075487d45538aa6103c3ce87d4a52b0f941cf529385a21c2a948c93b0d1224c281ac47320694a3e2008398a51b19e4186528b85a63de4186817d027d4a262f8900c8f9f1f3c3f752878b42155494186baa50b16842a952838f9e200a940c4930d01455e3079156a43b48741cb527f835a47b293ec02f005205348d7527b9f9a49928cfc3bd07723ef48cf5279824a048c3405277813203f406180c523b203741f9863322e149d61d292738f2e1c8a938c0ef01721c4c3bf8441074949be31682a8a4db05e42648154a4d7129c934c113026d10d62eb85e1086910ee21d85db086510be217841f0bd51d4e07c875308d1499e1e28375026a48f41c5526582f604fa931c575042d4986307856aa4bf05dc12283428ecb15d410b83ab0f2e1d927d9c39b072e18347d9525d806e03d437c525b8ab6108c1cc52598afa11541dd52578b02131c1de525581e200dc02581130e061c9c92752538bba17a421b5251830203fc819524f835e04d2926c115034604d2925c2ff028149262e292478c06170a922c69d0ae1490e3cb873a88bb129c1ba838a88b3116422e52418c521baa3aad21f0ea9462604391889ba7374c796523f8bae178421b51718c2a45c26e9c4c11ba548f63c5872e9eb318e47ac523b830a0d1291cc49309a148de0908fcea46b046409f4ff38be23fca919c3cb0e0d48c604582cca45f17c434886c48ef70dc431e87cb0ef548b62ed85e9052948ae309869b0dbd48a620d84290bd5489e11b803b0096058c817522587ee10da911c44f01c1488616b8342a43f1c3410b521d88e60ee290dc1270d0148660898134a42f04d48d087eca42b11ec1dc521383c2083a908c561041d483e26384eea41b0904110520b8ac6171a904c44f077d481e099800d016d48162648156a407046c09f52018b0a17128c5d18b026947fe2b1839aa3fb10841cb51fb822a06a409a51f98e3e1f1a8fbc09b018947d635984d4a3e70eec2d9848aa3e31c343aa51ef8eba1cb28f6c09101a202e48f5d0730e3547a630785eb04fa15aa8f3d18b0171479609991a10291478e17281330e561c543ad80b9001e07ca8f0c377072d477e04880d08e83045c0c681490e6a1d028eec55f0735476e0c6873d0e1d476604c80fd01bd475e04e91d5821203127f9cff30d95474e125820ca3a30b4419582e6a39f058466381170e3a1cd40a45033808a40ca831c3d301f2418a8e6c563073d472e25687ad1005472635386baa38f1f442a951c581da03ac70951c385f60d1a663c09701a111b607c80ef198d119e233806708d94706312845aa37f05f418951bd894a04d28ddc0890116) (ReplayFast.packedGroup 6 0x11440bc81751d26383c0d187ff258d114611f8e99045600bc1188e6b044a16147478031046e39745e3858324f20c548ff8e8d06ea0b7c2b981191a9201b4034811108a23a4c25381370e4a1e341d487ff89763a5a228c031046e397411f8e99178e08ac01782311cd608942c1927923fe3a342b083290232048c3ff82690b0a3a3c6a481211bd20fac2778451272e4e660d18e0ea72f12d49639395a72a3a0a963c1191a9201b4034822b022200bc5e38231046e08fc7358e5d1d3208942c285830ae63a3c93c8375062a0ea416f92c70f1d1146011801b011a171c23580ff021a18d46368cd91d221104228539582ee08ac1a25393818a31b29c8c125005e49e41789210a71f0894735538d894e4e2e1cb8e8ca7130ddc1ec8396a3f303bc22180d123f2146a9c3c0f5081202e29c2c09301714dbe0b3936ea7070f1c1d2538182c241dc0a4537f84a602329bece91089e33629bdc0e90812110c8f65379837a46129bbc3e301194dd604880e901a14dce1ee83b8a6e349dc66c536f82264c329b6c12102ad4dae041834521814da604c80fd01894d9e0e1932ca6cb13041d253638a563a6a9b0c24d1f414d7e7b98cc690c7218c42f808ca6bb18bc374535b8a5e3a6a9acc253068d4d5e00880b8a6ab08c41168e8305fe39729a9c11b262d48ce0279232a6a3006c011808c83c3078416e43019f9a04fa178c30105e21a029a7c3c7087e11a2903d073240d4d3620680b88af71fe43ec857aa69710ac1cb510d809e0dd488653498b7e09648c4534784a6170a9a2c14105e60c0c340534386ee1ecc1dc93418c561632926c16724993eae17d8faaa67f027404f85eaa67b158c1cc533b888603428ffc3e523fd4b0e12092c2a673110406853378106022c063802d072d4bee01c92faa66b00e40b583d325f54cce0e09276a6630dd42ba83a6a65f024420480baa65b05e48c2507581fa030a235c03f020a0232228c3cd01de1024048907508d5112e22584510bd54cae34286c4a4570d74915532986f60e72152c45308aa17aa14fc29f054a17aa993c115035612ac9335325878602143c0845d080a0312991c4bf02914c8608a82e502654c7e13680baa403021c0449200a4170f949055079836212940e8907909c50c562b08314a32300ec0b2804b07ae464298ec11503564c6e0b584a52633239c09a531782fe04fa98ac22d03b607ca989c253049615aa988c15f022606ac90b530fa34204d2051c0a3053e0382986c1b11fa307447e881349f13043c7c4530b807a0f3c817530987c247f2983c097019d4c1634d8699041d4c0e1b58c78a6030a5414d810701894bfe0508ffca39f03ac8e752fd8f1a0e9a5a0c59b168102f620480f501792c762cb8b1ca5f740bc3958134a5ef010c01f829a9327179c33e85470a9a19bc14c829513264bda97cc13f061d4bde187820ea46b05cc91a52f5810e080c868481f8a92151c129881f0b8533461ba8cd0a5e7109c06251bf867e46fc1a2506783b6419a978c17d2405481e3939206a5df008403880c4a5db093c1a252eba5aa04fa974c09901c133c6309866f19e24b9e28886dea5cb0c4c19f52e3a4fa0232970c73702914b7e04192dd81020d1a871c08901160d1a678c66f0c2633c48714b4782f643425a1cb430b2e2d1a96dc165097a4b660a4908b09c5334625d8cd0a5af046c0a149898b3616844c447118e220742902c5470a9a481296ac02901894b4e0b0814899fb03140148140931726442cc898a98072fec2538c029333151c2a5839a9327010467e498d931a26642cb8992a5a305f486852cb8a8e15245a28b4f0b2e2d22678c6d319e12f5e5d8855117ad2eb660281a71759497e0c2808d049e092c14b51578332455a902c24b041d455e0ca8ffca243179433d84fe975b2eb460281b103662e7c5c88cfd8236026c7fe4cf18bca19ec27b4cd78d321b7a662c69d22ad1fae1ef87ea80b7012c02d8cc48e131c242714cd187a610fc1d288c3a24211a244cc5d70bba0ab2446c3c906ea129c1d484e50f261eea411c60f0ad10ec60bc9204861305e42648b9480b7208c0278cf71186132467e83b1061232fc02d8cf106ee4b3434e855f1132341202dc309197e013c67b88c3099233f425a804d19ae129c02d888d2596153c18a8cd105ca497c676405b894e12d4004805900b60b7c967c13711cf1cbc3df84e286130ec40278cf71186132467e8823009a335c7b5830906061a746688ced259a33c44738d050fd7091c3f548e78d6e154447352cd86ee0e6a1d8c04f19ee230c2648cfd096a013466b808b07620f7c1ed83d91f2608946828cf119a200bc2a892cb094e32fc932853aa597002c02c805b09c60e3c467c7870f75230e0268cd7009e33dc7d28d05259633f4461808901160f640ab8cf1023232fc25388cf0d6e0d1467648c3a59633f40278cf7009a335c7d28d051186055c0ba817302ee32fc67686b7119e129c2528cf11a020ddc1cb84210a75230e4118031023232fc44c869d073633c425388cf11861adc2a88ced0602334244cc823009a335c92f8ced0d6e233c44c84a705ca33c4668856707354b2e0278cf702f22e561ee84ee9047013466b804f19ee2e54411817909920f740ab803124f216241de506f8b120892667c3fd08b5208e9658ccf02ea33f40268cd7009e33dc0298b95259e))) (q (q (ReplayFast.packedGroup 6 0xe146d581211bd2068c0b38fc306620444011801b005e2f1c90a8fbf1d220fa4046817902963a4c25393bd25f603c4075937118d94ef6027804d1d1e41bc7354fbf870a36ac0908de91a9203e49118e9302f20fac7df522381f2068c0b38111244548566a483851b5604846f481a302ce3f0c08880850102039c90a8e911f7e3a4c911c4a71fa13efe6a48167070a36ac5e38fc30246352401c8331005e0c242778e8f096a132c027927927223a5c37c92111f7e10fc3c685730755485607381211bd2068c0b383310222040c66c804925f645ce25384ab1d26147c74a4fc3870a36ac01883c3277a3a3c9ab8e8d079e0f347498e9102f2132490a9350870b3524088801b0062051c9e28e8f07be4d5c7468fc3079e0f347498e9123e6383c9ea8fa1030a0e1466c844f27a20eea1c2c15f079e3a4c00d811100620f3474883df23e6383c9ea8fa127a61cdc38f873324ae019c014802f178e0e146368291244610f4224844d198e17ac6f4827d0252049c10591730419488e00d8fa107be00c4911438581220e129eac3cd1d22019c0af81030212336463681af01220e1496ec74b03a10e160d7806720e61c9c05c8385249d47ce0c1810d26a13f0e9e28e8f26ae3a341ef8d4902be012c01c8331004600bc01891f324ae4b7404080e70df21c1c398871327aa4f3c707846b021a03fc6368e9119b24cbc134820b041a0b5c7e153d58052008c00d802f178e4e7486282f106854b760af804b00720cc400d80311f424f4c39b92dd205d4f4e0c18e0f030a4f3e088814725a612d47d290c2a5bb060c70783df01f203ac7488cd9089e488e27683b8a3e74f1474793571d1a35240178e93094e4f3c9e9820b23e63a0c96e855d0a9e129c1ef815f009600e4198802900622f1c9ea83910f061e2c3db87030e5e49ac911827d018a467c25a832f09c9488e636829901ea03a412c8e91244633629eac029080a0314636840d08123a5474885251d354b76253815f009600e419880e700de40bc3df872b24d60cbc27451f3805e082c2a7815f009600e419891f300de1e2c1c8840525ba4f529ebc08108d6043463684091d214f560af83310052006c7d080c5030231b492a8e0ea3e70f7c00d8031178e039c7d081811c1e03c407c80eb18da3a4466c827d089e496491491f2a7a74f3c2b0854f1a924f1474793571d1a129c0af804b00720cc4014801b05be0b5c104926b061e1cac3c3902f0722039c2028fa1018e060463680f11c1d4f3e9e28e8f26ae3a341ef8d4902be012c0a38039066200bc10782df05ae49ac395902f279e3efc9e8c58521854f3e00d80e71f4200bc10783df00622f1c0c08e0f0b8603e407585811d223364178844f092e0ee29e2cd4900624ef49e28e9327964b229e6c0f51d214f2e0af8111005e0dd425393c924d60b7c107854f071e4f1c3c053c982221c949e3c73126454f169de8d4907d64d5c74693c52783008c00d80e7278202329e2c37502be012c0a38039066200bc37c878d27824f14112834521854f161f5857307524f0e25a84eea78306149dfc31d1d054ef61e293571d194ee62608e96a75f490c1d45357806247fa964d1ff1d1911460af804b066200a41f483e51d223a3492e932518d90cc622883311d0541e60c1846a91cf09f421780c48aff15fc11186270b89223616f833e8b13158c2e1445188a236ac11580310b123a3c19f82df05ae223483c8d4925920c4c8ff88e6a59341e46a4888d067e0b7c2c48e8f08a236ac115803125914d562b98224a5931a749d488e79d1a239c9dc5079911a0cfc16b822b005e2f1c08f830326aa1a047ecce6b0b060892473c4bf00da01a493584a711cd223619f85891d1e11446d5822b005e00c474c92c9047208cc72e8e6b05fe08946a485730d664d5c10693af1d263f643048615111a4ef27ecc5891d1e0cfc16f802f1d3208e472e822b046639ac1108fd905fe35249ab820d275e3a4c12c8299228e383c2288dab097e01b40348065022200c45e3932320f21ccc74a8727085e49ac9dec39d1d194eee0df9276a6af00bc2c492c904563a641198e6b044a1acc2b9833f08a208e472e82ff1a9219b47478dab26ae3a342b48603111a4ee691d8e92911b01a425f888d094e16ac59d53579d3208e472e833f041208ac1a2802f0b1208ac74c82331cd608942b9833f08a208e472e82ff1a920b7c7478dab00da01a4032811100620224040818503020e5c7498e0f080a12fc9d88c6d035e04cc392872b0f1a1c549ab83a8a76300a406148cf919e138a964c22b1d3208cc73582251fb2162a837c585044916260348065045604440178bc7275e3a4c9d8906f1a92451c19f8e0f05be0b5c18993b91d3208cc73582250b121a040948de903464b240e853b988a236ac0368069006247fc74684a724d61cbc3df84e308a24ede6d593b5897a3a5a837c22b005e2f1c0be8fcd06864d548378e6aa7634ec419f53b3844239aa9d8c6710cda2f1c178869d1cba08b411c8e6b0fd63a629d7c22b24754eb62158c6d275706a49c253a987ca0e6a9d3c3df07794e960d48c6d274704149d0c42b01894e7e9cb8c6ca73b06149cac3eb09dd11462289394a737008c00d83e120d94e5e20292c7820a0312228c1191a9204846f4822b005e00c41188237047e39ac72e8e99044a161474791ff1d1a) (ReplayFast.packedGroup 6 0x13246f48e8f012e0f1c8a69338870f1d240e8426f8046475c1378e0e84d702540588d4906620444018812f026a1c94395870d0f0e0e1c202826b1d1a0f3c22e839107163a3c2a7801507be1fac2e18e6b0ae6085a242c1750302430a1c3cd490162485404a8031025e4b54198811101ce042499a8e9084d70444018812f026a1cbc3df92150662008c2128e91266a0f4c07380f909c640cc7078175276d04be25384a51d1a3a541f2934a812b3524058921518da0254097826b1d2605ac8f18111026a1cac336833100621214403838725f64cd498583c91d223a34747855f0772171c23a8398870f4d44749816b01e203d40748e0f1d2233640ba83870baa3a3a8f1c33102220f0c1f493cd25f5201e636809501623524097826b1d2619b4011801b25c61216088816b026a1cac90a83310062039c99a930b1d223a342af85c7090a0e62135d21506620444011801b00620fac8ee8e8d04d636ac0af81350e4a1cc4403808d09de039c25a92fb079a3a448f992d31c1d201e0af833103064f4c7078e8f078a4952135c3eb242a0cc40888023003605e404680e704d64bec1e283091d1d09ae0908de90126006c1f5802302f20234035816702d2383c74191f327ae03fc9ce8e9119b212d42648e8f06ea49c2097cd49178e04bc0af816b02d236ac7498e83259249e2097cc6d012a02c46a481110046006c018813504d6039c07880f501d2383c7488cd907d247cc0468e9302ea1754747844f025e0e1a2ead3c91b550e1e011801b0062113c93e83b884d731b404a80b10222352490a833100624bec1e1826b080a0e1c1e7938a870f35240588c6d012a09ac202921502220cc497d83c3026a1c9439880311d264e2c1e1811100622f1c1e283cd1d1e3a4492b91f324f2383c6d593cf25a612d49ce4385880a0f0c2a7838707323a32135d21502220cc497d83c3026a1cac38a8023003600c45e380b9012602446f48cd9024204a40938dab0d0209ac74992571d1e0f1c74891f30206383c046826f830a0dac741426b82220cc497d83c3026a00c499a93c91d223a3c227812f8b020eea04ad21501620e1472e8d4900720cc4088803117922f145e3812f1d2605ac25384a9094a12847468e9507ca0e6c1cb855f080a108474880f507a640bc3818707100e1cac83987a504de09ac09980b905c6024c04a8de90252049c34086a10baa11c430e8468825f02c41c28e5d1a9200c41f5812f1d2a12ac74691dd07360e5c2a7840507d602c41c28e5d1a920cc40888bc723fa36ac0af91e7030606147078e8301e2478a8f3cd49178e0fac8fe8dab02be101405883851cba00a4011801b005e4d4427780e7218a4dac3408127244237a4741809323ce4c829b5c385005e19e43598313044a42c486151fd82f2475693c8fd9899613ba097c3eb00622f1c0978dab02f213bc29183090996147c7078e8f24f23a5c748816723ba10fc1e38e8d08121d4a097c15f007204442918e0f01e204bc09982df05ca3a0c228c18526b104be02583eb0662044401887250e561cc4817812f27a63a3c1e283c71d1a47f4748412f8a46383c27784b525a502c61c28e5d1a9202c4097813123aa4dac63681a9036a37a474a81210252049c6d5939908a2012c01c8331005e00c45e384a7271a3a34210839b1d22153c2af80f507a61a043818757262a3f629b5c0290046041406291d71d26129c2528e8d08563a528ebc3eb20f1475609780390662044401480311c1e068c0d781b11bd231b474a812126e236ac02584511f863a4c9a58e8d0ffa3a441e6902f0e6e4b4c25a939d0a4243023fec109084e475c3fe4fc3894e4e342158e8c81630e1472e8d4900523f0c9338dab0162383c0d181af036237a46368e9526d63a4c9b8939107a60f3c7488e8d084247529c8c15f009600e41988111205e1cac09b82df05ca0cfc741537181ce03e48fb84271d214dae707815f00720cc4014803126963a349b88e8f27220314040936aa7230f142028427221a03e4748537182be04449b593d3030a1ccc741872705ca04da9b5d3510a424daa058cd491f86499c6d583851cba4dc463681b51d2a02c49a893912733148c7495391821a3a44073815f009600e4198811107a640bc395813725670b7c17292b31d0502c66a483851f86499c6d5937118da06d474a815f0096397401c8331022200bc0c181811d263a0c17281370e561d6c05881ef1cd64f248378e8e81630cc4058902f07a6149c748537182be397419881110052008c017846b020a030c0c087fd04d23a0c12c82e5026e1cac3ad81ef2765499e01181211bd2068c0d48e0f18da05d42354fc3810a0f0c1ef83e907d60f947478e911d263a340b584511b5604847df93991bd111461f58e9302d60f7c74783c302224f1c2284fbf80720cc40148bc7024237a40d48c6d2666031466c840527790e166a48039066200a40118bc7070a36ac0908de91f863efc707817526e24e4493381a9035631b474a846b020a4ccc0628427274a0f7c66c84051d223a3474793bd81de44329c8c03123fe3a3425384ab1d264d5e2918e94a4cf35241c28dab26e248547df8e0f02ea3f0c19881110052008c00d935725f63a34073808d1f420fa47478e9124ce03d42029392a6e32f1c0b581691d263a0c9c892c989964e7290ac02f27793efe01892c91a92)) (q (ReplayFast.packedGroup 6 0x1ffc70780f901e23a4463683e11f851ffe073802902ea4e6c9d08bc888cf119c74780e70632025474c80d91d260f5c0588d490222008c00d9083011a499c0bb8e830d6e1ffc84350838632420c2338e8f063204846f480951d32036474983d701623524014802f07c23a341ba914d18da4c943c692172443475c1d4521781b23a4c23391df8ffe3a3a8a6c0e701e203a48fd8e0f19b21c940e080df0f1a10f43ff83a4a1072f1c74880f901ea03bc7078c6d26663362233c0e7063203647498d49005200c48428467029a05449a883db075e3a4406f9082a10b129c2528e8d1d2a0f649c48fc308422f269e68c6c88cf0c640908de9016235240888bc708ce04d492691fb24ce383c636933307b64532446c0ef1d21119e0738319012a3a6406c8e9307ae02c4011801b0e5e1efc2338e8d07b202340bb8e830b631adc2744467863204846f480d91d26352401884671c1e488c0758e9119b212161ed844f0771119e39787bf0e561e1c3d3831901ce025474c80d91d260f5c058802902ea4d441ed8e9101ea03bc6368cd9210a4e5c0e091d9072210f42d084668633025474c80d91d2602c46a481111b56121418c8e8d094e4ed409a872f0f7e0f5c2714319890a36ac04a8e9901b23a4c0588d4902224ed48ef8e0f242e0f5c44693b5009616c418c488d809600e4198811107c23a4407c902f0e5604cc19582df21c63a0a2d8c4a51d2a0f5c01c833100624e347e18405084231b474880f124ba48cc817878d0e261e943dd80b908e2139c008859b07510c662528e9507ae4ed40258039066204440188e8f07b23f0c63680f1063240bc741872b111a04ca2bdc40508d10c6674783d907ae00e4198811100622f245e286b7210e12a4250938d0736153c18c84a51d220c862108e948633012c07a87050f8616bc2d88319063e0c8430d857aa10f04d484384e4a42b1e5c03751fd805246ba8f9c3251cd5477e6d5831d228e3a0a8ebc5730aea4e3a412c405017112166d5804b012a3a6406c8e930162352401c8331090a3a3c25f91d71c1e47cc746882501ce041407f810d246631b466c8e910e3a11048ef51f381b23a4c04a8e9907ae02c46a493cb27923974959926a904b352401488251d2246bc63681b523cf149c74a51af884a0312412c0951d32036474980b11a92012c1eb8331005246bc2528e95274231b4412925ca3af3a6474983d7005206bc0d888c323ae31b474a83ed010a4e82242cdab012a3a6406c8e9307ae02c46a4848507b23a3425393b5235d478e1c882df0a9e15441078e5ca35f138c3da88258e621fb2242cdab0096025474c80d91d260f5c0588d4900720cc40148023003600bc41284b523ae383c8d786b3044a478c39b902f01ce12128f1c0b10fda35228ebc039066200c40d181af036237a46368e9526e23f0c38448259b56475c4124485890a02328ebc0310772012c04a8e9901b23a4c1eb80b11a9200e419880290046006c39b873b205e1efc073808d1d2e12f48eb8e911186113c7078cd9030203a47418c6d0d6e03142728427094a3a528ebc3d701f2383c27381810d6e3a0a8a6ce91210703bc66c48259b56036474980b10bab0444137d3b50291036605880951d32352401c8331022200bc0188bc704de383c2ea8e8f07ba4d8c74880f907aa036493381af1b5631b402586f90e321cc40a484b5077210f4412822101a6336406d9276904b430c0c284ee81b3025474c93631d220f541378e0f01f2175474783dd0162352401c8331006220941dc843d210636ac09081791bd24d4406c90b199b201248a68cc6a10700e419880f92105209607c84c9210636aa06cce0f01f2352401c833101b2209483b5083809641de81788078e9e07422eac0b1012a3a646a480390662175474883e7100e36ac09081791bd24d4407381032466336438e8cc71fb3111474b48078baa3a441f393c104de383c2ea8e910052352440388c3835e06c46368e950fd7042497945d58662025474c80b11a9200e41378e0f01f248cc3a687eb1b5604842ea8de88fd7013c04a8e990796352401c80b1066209bc70780f90df21cc43f54807809e0cc404a8e99079602c46a48039205e1cac088813305be0cac8588e828fd74ee43f645d583460742137ce970baa3a3c1378dab012a3a6422e8e9107aa060c0588d49098210fc3f583e31d1a0dd41d287970e761fb23f5c43f0982012c1988023003611ac0468c6d01ce03fc92e8f8d19b21c6499c45d584de36ac02580951d32117474883d5030602c4198802300360f74235808d18da039c07f925d19b21c64048933b1d2d09be09081250a4613e2135c04f024237a41ea8039066209ac63681a9012603d4841938684d704846f48029272e4c9c9ab40b19a920574035816702be05ac0b48e0f1b563a4c74181211bd202c463681a9012609bc74683091d1e0dd41358e9108bb0f9c8f9426f80622f1c1f18fd924f20e6c34e834284d710249c387130f0a0e2c2559356816335240b58e9302ce383c031806b02ba025474c8029004600bc23583dd07c60f9c7478e8d1d2202c49cb88c306ea4cc41d393551cd502c621f8e96812b352401180950162059c0b58e0f23ae3a4a058c095242a02c46a480390662008c00d826b1d260fac8eb8e0f04de023427780e701fa042425a8cd91d2241dc3f68dab0242) (q (ReplayFast.packedGroup 6 0x36ac0b0811b1bd2012c19881110062053474784671d2a4c24746803d079e4c2c37c87370e321c422eac43d0771119e0758161022200c40d381d127021d2425a8719077210f4663414d812a383c0a58cd901d600147488007023236ac0b0804b0662044499183c90e6e40bc98580371d1a31b4084814c84df0254707814b19b203ac0028e91000e04646d5816100960cc408883db07ce0f847478e931d1a4c8c9858736829700147488007178e040c0a68e8d08ba3a4c1378c6d08ce1ccc3c185d51d1e0dd49b483cf080a109c0a5838a8bab040c014803107b6113c9b483bb25d2106c31691710185119e00380051d22040c22e8e93023236ac04a8e0f02c21752137c007023236ac04a8e0f02c2046c6f480f1034a09bc0e8445d8046006c0bf83e7011909be0a68e8d007a001c08c8dab012a383c0b0804b06621d343a7870726160f0c749817f26a105360028e91000e04646d580951c1e058408d8de9005200c498483e11d2a069c1cb91af080a31b4078814c800b02547078007023236ac08d8de9023e04741988111005200c407c80b108ba31b4137803d1d1a001407e84671d261f949da93808fcb069c9d08e9488cf008c00d817f26ed001613780050fca3a640188007023a047c05880951c1e03e408d8de9005e33642338e8f0ffe110438e877f23ae0e9a233c26f007a3a3401883d9072e09bc01e8e8d07b204441988007023637a408c8dab012a383c018811d023e02c422e8c6d01f20584202842b1d2a069c3a98467270109be0188007023a047c05880951c1e03e408c8dab02c2046c6f4804b06621be438c826f260e3362137c007023236ac04a8e0f02c2012c018811d023e02c407c83310df220947478111023637a422e8c6d0046006c07e826f1d2605fc416c3dd011909be0888331000e04646d580951c1e00c408e811f0162058402580f90df21cc41374825800e04646d58111012a383c0b08731277205223ffc09726711f960188007023a047c05880951c1e03e408c8dab02c2012c19881110ffe1be439887e502923a3c25a93231d2605fc9ca47ff806200f401d8e8d23fe39723f2c3df02220cc4003811b1bd204646d580951c1e00c408e811f0162117463680f902c2008c01787190e62052425a906f0772430c21e8fc7198e03f466c40b187860f541e38e9901623a3a22ec1a5012600dc07c816100961be439e818c81632f1c1e683d31d1a1f947494095800e047c08e802300622f1c0bd80951d2202c49a8846b18da11741ea83cd07a60f1c74c8e8d1d263a3c3f2d1dd24ae1a0222ec11b1bd204646d580ff19b2024c01b80e700960cc422e8e8f08824ce418c871d1d2a1c1c0b2939888bb046c6f481191b5600dc0258331022200c422e8e9302ca1be438c87310e23331c0a48467887a12d41dc445d823637a474b844326ae0c66205927e816302c406cd35b1d2502c61e18007023236ac0588e8f07b23a349da80d88297128c74a40d9823236ac0b2811102921cec3df84e309463a542948e9a8163001c08c8dab02ca02547488111278e02c474681191b5605941e180850096046c08f83310052497463693a109f102c61ba81191b5612fc0b281111d2e10fc991924327050256003817b023236ac02583310046006c22e810d27363a4c0468e8d02ca0f0c1f483db007a3a6474784bf06ea02c43c086f9012a128c8f340b1805e1e349104095800e00a4017838b071e10142a785511cba083c17f8e83018a1adc63680b312f5001e19881110052008c00d8d490072025474c80b101b23a4c1eb8319024237a4233814b02ea001c748810d2736023474683db094e3a3c027910d25f610140d49392800f0c640a5817501b23a4c6a48007094e3a34388804f00923a3c66c83d901fe4d42388c0291a920c640908de9029603647498007094e3a342528e95274a119c04a8e9907ae02c401c833100621c0c8398711010a04149c68c6d080a4e12388cd49022200a418c81211bd2052c06c8e93000e129c74684a51d2a4e9405880951d320f5c1988467007240bc395813305be1c0c839802f274231b404980b704d2082c72e82e50fca3a0a003c14b08ce0c640908de9012a3a6406c8e9307ae02c46a4803906620444014802f178e001c93381a9035602146368e95258e4ccc9d0840519b23a34024902f0e061cac3c191e3026d001e18c814b02ea119c04a8e9901b23a4c1eb80b11a920cc408880290046006c97d8135009e0124003800b0e563a3c66c87150f0e03fc04683d91d1a4e1c9cf838a8297119c18c81211bd2025474c80d91d2602c46a48e0f02963a4438892231d191c460908de9034604447e881211bd2068c01c83310e220f6474792330e9a0742388c4a51d2a04846f481a300624e347e1840518da053604987110171052e6a48319024237a470781a308ce025474c80d91d260f5c058803906620444018814b18da024c3ff83e1029a1c0c97d9073104a4e320a6c023003600c402780491d1e336422781030772053404647ff88ce025474c80d91d260f5c0588d490662044474684a7105a4bea0a5cd49063204846f48e0f0346119c04a8e9901b23a4c1eb80b1066204440148023003604243ff8e8d094e4bec02780491d1e33641ed844f011a052c06f47ff821247f2233c31901b23a4c6a4803108ce129c2528e8d1d2a) (ReplayFast.packedGroup 6 0x9ac72e8e831d260b94967800504de3a641238e6b009a0054747826b1d2602c45e480071b5604646a48039024237a4045833100624214097938d0e0631b42029073275509be00a8e8f01622f240038dab0232352401c81211bd200140458331022200c41378e93070a3a342728705049609047418e6b0d6e01348439085271a129438184051d2a41cc9d64705870a3a34272826f1d26005474780b11792001c6d581191a9200e40908de9000a022c19880311cba1c14842938d094a101474a842b18da4eac38987290e0e4c840268e83048a39aa382c3851d1a13941378e93002a3a3c0588bc9000e36ac08c8d4902224c62272c0071b5604646a481211bd200140418029035606a474a93a118d90e1638280071b560e140a8826f1d2604646a484a7002a3a3c0588bc9007204846f480050662044412582411d0639ac35b804d09c91c160038dab04de3a4c08c8d49094e001472e8705048a3a0c18586b705ca2ac2382c0071b560e140a8826f1d2604646a484a7002a3a3c0588bc9007204846f48331022239ac02687fd09cb421c27281a31fb21eec7078cd9205e1c1444647fd9cba154400a8e8f000e36ac1c284cf02a209bc74981191a92129c1c1859513fe15b42eb86030b1a280c2cd8a00870b09bc74980071b5604646a484a70706165400a8e8f000a022c01883851f2219b459e86b71d06092c72e856f0aa22cda1c2c26f1d26001c6d581191a92001412282411d06397418586b705ca2ada137c01504d63a3a058c0071b5602c474c83d706123a4a058c031000e36ac092812301623a440338bc9023235240908de9000a020c19881110052091c12682531cd6397474182e504d63a4c19081370e561c543ad81ef262a09a41c293ab079e31b47468425018d09ae00383091b5500560038dab000a021c0458031178e00541e483c507963a4c7468e9923ba475200acbc9000e36ac08c8d49024237a40028083005209bc7358241048e3a6400a81a3035606a47078e9518da4e943fe8e8d1d223efc253826b1d2500560038dab02323524002826f1cd6091474182411cba0b945e481211bd2022c198803126421c94395878d0eb63a5c46183a5002a0dd40f98e8d0a9e0e6a461c04f000a020c014843d088a336446180de9fb3001c6d581191a9204846f48bc7035249dc636426f84de336400280830052013c46180df000e36ac09080871eca0562233c0071b5604646a481211bd206a42338c6c91872f240038dab0232352401c81211bd20cc40e08e0f03463f6483b8e0f000a020c01480f901e2230c7484fd9800e36ac090812509f109be7ec80071b56013c5e481191a9200e4198811104de00541d2878f0f1a1c9c37c80eb01de383c7488705026a0c842968e928e0b001c6d581191a9204846f481ab23cd09be0278bc9000e36ac08c8d49007204846f4800501060cc401490c307560e942ba83751d323a3412682531cba3a0c841902f0e0a1cac3ae932104de06a46365083800a020c01480ef01d2420a861c0071b5604846f48097009e2f2408c8d49007200140418331022200a43c7878d0dee1be41ba80ef01d23a34841ce91235e31b25e4c0071b5604646a481211bd20014043808301160cc4014806b00c605ac0b48e931d060914184824b04a639ac7478e5d1d3215d40ed84ef096a054474b876519b2025c22280d124e60eaa3b2c0df087a1d92003c007000a022c25a808717923eee2778e929f230ee49a083bc825304a490d4bc9a76a001a473c66d25c9036620581b5012b024406c4007812a001c70785311d350c86002808b0062129c252938d06423a32461d2f318d9036607480b8812b001c7078e91012a059406c411d8c1a15aa04ac04b000a020c1988111005200c404a8d49023a047c05888c302921cdc398902f24ba00ec63680c325ea3972461c0050106044401480f501de31b466c80c326d23a5c30a81490e761ddc1928e6b1f760964070843d0a2d1f9600a81f08e230dd49c14095800a020c38887e501ea03bc6368cd925d202548f94825887e4e0a04ac005043a02523f2c71100961fb439b80390662052c8178e8d000a022c01883d5078e3a6474783bb0b6a4ea2388c43d0222052439d87770a2e3a5a233c005010600a45e381ab0186239c74a426f85ca07bc13480c2829b021c04181d6812b021c041808b1f224efa003c04b066204440188161000e37a409481270236352401c80951d2203e4058902f0e6e4b4a04ac0071bd2046c6a48161022200a446192d30e661cc43938749026a45cc7468005011600c41cb842518da03c40e8400782c2012c088818925a61cdc3c9809519b2001c0a68e9104de019c233843d089e3a3c1d280110e81119e0e78147000a020c01481c701bd117691480c484df012c0b0811125a61cdc0039380829b012c0b0811125a61cdc00380f92701052e01e83cd205d001e0028083066200a401881a3034a069c6a48c6d1d2a047408f87e5018a3a34213803d1d2203e4003409582224b4c39b8161009600140418331005200c40758467034606940d38d4918da3a5408e811f0fca03147468427007a3a44003c0b1205d001604a8e0f000e046c6f480051d220534749845d021231b40d2817f04de052c66c81191b564f0c233c09702c21d020a6c26f012a383c0a58cd901d6001474880070232))))) (q (q (q (ReplayFast.packedGroup 6 0x28b434489b1145248348de8a22a6874a748f351bd8c36166c800d00123cd01e601891bc80331bcc9a1825d03360b2c0e6901d06aa14a47bd86790392006403c92a701c14d5612e860f241a18c48b7866d26960aa47c990090ad63da67b48570a697183c140856b0ae24d161f28f80a6871bcc906819b039a0d9c7bd869d00fe01f402280430b8a15ba94fc61b254e1a8451b8a9b0bea1a24199859b253d4d061a28310a67b081c7c982a926770ac499cc101059d4cd63448330a0034a74800533192724092997c571257a082a80dc63320354be61308354a517026c0644f7985a63de28e9c69b257e0b4c896834f1ef34a2c08d8f7923a60c3a945c2d325160834043824b25f14c9e3048660a51b19b4946532584c23f2a95dc19b25754c8e94e931ea6430acc331531f8b42479a802c67f05ae401298cc4f909f6126c2018034a61b126420084f6a3cf1a9c8f352f583fa07a2979c60707ee433c974c67b0bd54b9624491f6a5c7073c29a447f890611fa967c5ef0b4242443e59233080e18ea966c2530b8d4b2612c86090bd5403e30483fd201d4ace24990cea057144436e85db20554a7e94f863ca2f700ac12d93008d2b17ec34a85a123924a0c8bd50418c260974820507d890e41f25a0c5a11681472619791c89d27059c74948cf879e233a7e8c1671fa1001e1ec8006a50b05f49a2493f84ce24fa4c9c5d9132548761ed921c8dab1aa436a51e98a8e47a2831c16f20c53efe1e98fbe956f1a3c55b48c38be2230a93fc117270147e604b91f8863303bc18c51598232456289ac3c9226916c61eb85b09d2f05a474b4b3780a62cda93ec16926411ffe07787fea4e303cc98f526b81de4cea2bfc2470afd499e1ec9342a4c70594991525b81de4cba927c167249d47b607491eca4a3094c92852598466498a924c3eb2491483e1f5920ea1ef1a8c87b51d7820e475a8e6c179239916261268588a10f0f7c8434fd9849a3f6292bc3e924b515f61ef857c8c570d643155211849a4842905c24d241549561f2933ca0df091c837524b87c64d2a920c6b122dd07be11681eea46717bc942522382fa492a910c3df24b11fde30f87f6a1d7141c87551c581de4712236c0fb08d91fb60af87ec828b05ec0a2492b82a624aa8a7c0fd229d41d604c9074a43705ec901405b8092016a90cc3d92599485e07e92e8a41b1abc920513b8d3a44ea88ec3d9223942f61ed90bc9faf07747eb4fd587b23f527e0c0431f8147f631980db0561336616b8cd8a3e706bc6a951e786661aea8f1d171083a0a5a8bbc16b26310d761ae9176a3bf0fdc7af505d849e41728eec399005a031a8ebc24905060b3a8eac249041547362658156a37b0e5c08e839aa35f0f4c07d86f8a2e70424065515d87ce13ba2c4c3e50b11453e04c91d90c6603728a6c633220944d625d843f0749443602581650e0d430e105915f04190296119855103b607c2051c10101c2028c05250b180220342843c5850775421622180d2a107176c22d506d87ca47327ecc563041d3f0e08a816b035646f27dfc44308d13ef6304865e9f7704fc868802926a2080c06145b182e216c27d9c10707093e2608091049eeb3d9c2344e998bc617a422f4e9785ca04e2749c4ab26193a46084842723ed3a3e2eb85e305293a3608180e09cd709447c44e5d8152029c2f5457d8afa11341dd4dab821246ba66cc2d50069335e0ee920c97933d6c5e3c19d00692cde0ba906c919f233c1c54805853e04044024ab78a0644d2473c3f1081d230e15a9123111b3fc431f47fda2ba0b448a742af87b60eea153c2af0bc60a9a3d9c62f0c6218a453d47178ce21b7a382c60b19ad18ae7e5869b1ee90c8619084308bab07fc0f44433886610dc30692cc89cb03fc86f446782f604fc901811f09f9112608283858136030a198c6a909be1b52190c615018610ea148c6210b1509be0c6873d0e4909ae1e68375087e4d9212ac15f243104be81780d58f76139a058c4590f664e247de862b08b500561cb938906f2115a003d11d06ee3eca002c0050116021c00a84b51f76005425a8bc9000e36ac08c8d49007204846f4800501160cc401880b101aa0c849c684a51d22101474a8fc318da03d49d587130e2e1c1c3d4804f08d2175474740b1879202c474740d5802a477c00a84b51792001c6d581191a9200e40908de9000a022c1988031077210f406a812f21610906383871d01a104be06a80051792001c6d581191a920cc4088812f026a4bec397804d0f7e39ac2748245048e3a0c35b8e98825f001c6d581191a9204846f481a31fb2070470740d5800a005425a80071b56021c06a8e9101f203bc7078cd90382056206ac031000a022c00a84b5077204bc63680071b560ef42b9862b179204646a4812306620444014802f178e11242278cd904d63a6406a824b0482119c1488e831f2204d42f586b70cda1cac13e830f0f9a08442a785ae81ab005401880071b5609ac0908de9012e001404584b5077210f45e481191a92044472e8255048a035212ac005011600c400a84b5000e36ac08c812304aa239c7c8426b8062001c6d581211bd2025c002808b002a12d41dc843d179204646a48111049a094c72e80d59d060b9409b87250e320352097c0f501d24df200acbc9000e36ac08c8d49000a044400a8e8f016209bc74c824d04a6) (ReplayFast.packedGroup 6 0x33c430986890566256c09882e90ee21dcc3cf880b23ce1af42ca859b0c7218dc26f8af915da18b4359917f0bd60ab42c58ad707de03341d0844695e31a2419986a70c260a540f591d31fae2bca552c01913ba29ba520c01913be277600c86ed0dde27745808afd0d12290490691bd15ed27764ee86ef0dda00645788aa48d531aa43fd4aa596022bf4552833914da1a243188259241a1bac57b86b11c9e2bac10a933523fa2b529a2d13b198a4d148f14813a56e433c0cc819510254bd616a92f4a73718a4357858c95e31bbc3768b0115fa4e6c318825915e21bac90686750d622bdc8b88aeb07e64cd456a44af89be12ba9dbc62f26714a8e34492a2a76b0f8c1cb53b387ee3b6a97ac25b25e94ce61f99338a3c70964824861504b2151c89d820923c52bc657890498a8e183c89d9049273d2bc65808afd159a4a0c57853ad84be087c0f452838d120e2498f928324654e6e3768a6ca48b49149cd856a93bb006437689dca74b00b401881a0a73f44ec662939b87ca0e5a58cc5f30bde2c629ccc47327270fcc21b516b8d3a45aa00cc0190de21bbc47f89011ef64e4a9cbc21f27214e4e00c86ef0de228c27d3c6071f4d4e463599094a0074b7c7d142ed85da06ec0f59002a71f02d43008270a71b0fc420a40c7820e031a718cd67191e06bc718538b98da383c0d78d48a703093c1635357836a38c24cad33513290d4e12e82d306ae0d4a896c3572259408630e9020a67b166c31e4ac186660cac560533988e6116a974c93925d14cbe27c84fb0cfe4c8e2f4835296f7483416982c90b7e18c48b792030cda4c8a5b3cb7b16ce16645b84b758b422dd2991d2ed06224cf4549504386aa178c2f49042a603107421685eaa5d3408c1a952e79be238940d28c80a53f46242bf52878a2248aa8e9c5ef250d46ce8f59374a22b4cfc06250f18e3246ba14dd30101360a6a863c251059941261bc85eaa08f041c06550398bae17842184a9986f20e7254ac3e3261a0e6a50dca1b152a06c454c4fdf86724c7c1688f7790061db41744ea9840200d26f4cde91c1d3a8e9979039072d3a161bc83969bd331b40d28de89c2b01bc3d484689bd7141405a8c729bcf15ac2b783d906ee18341cb4dd9810a345e04481d696df252419c89a095332a540d58dd8952b345c0d38d24946f26844c38a2d8d4a137c35e4a238b2a07ac2b54a1b9c2e35340d18dea8efb379c0d681a7035631ac70681451a8d0b2e6ac8df103523202133c33306562b0a00cc2cb00321bb49ab8a3704ba3aa200cc2cb0032099c12e834d0ce61df4518861325cd1df612e8351069a44b40cb8e150ce6184c88893012426020c12480c50531099e16592bf0032099c5b78a57153e09849928351158a08440f689a325ae1df2133c26721e219cc33f851120921b7a3eac057076a00d2198c08b09dd099e8e98a9d067e0ccc1338a99153a16f454a859b1d85099e4e4819b23a62a7419f89c915323a1495f83511eee0d3c0e6911504ce148429482db006a0ed419842cb80320b2c75187d504ba3aa44e38631145a28a450d86890bde168490686eb14461a8430d91e710121f743e58fdea08b066c80e4fdfa08e3ffa766c21520893aa60cd8355136319e433f86eb0bc213fa49ac10907091f561b387d51fbe28a450d89b1145a1a249068a23264624d2549cfc105520ac412493388fab431c54d8a9705921a2490685bd15264a7c351861b0b3629fc7598ecd0a52149470d8ea906d610fc3ea86ba9d9b3f6c4e34ea38596385648088ff1ef628c20aac17902a9337666e84451d451ad62df857f8216075a27ac251059d0cc61648a8d09be15fc1b4836b1c290b2e376835923660d6c36986d10d9e00647ed89c9145628bc130833305960d240cf819d1d0a3b349868a2f13920cc476d85e507fa13d4340903f0d6a015410f80349d0b3a144344edba5d213da198c9c90c6618b41984ecd89263dc427b85e10bca40fc34082150d66393c5124db79db636dc2608ecc96cb166c5b24e8591d21a5444f457f9d0a0db47114019803215fc7eb537d80a601440e55377a71215a41ef9362a22b4afc1a8834f0bc619e488a457f8afe1b4c7ed5371821e0b3a9b5c5b5049215aa7edc19b05970b2c2f484fa8aff15fc7ebc5110e090cc650a8a25066227ea2bfc6ed0c161a64369835906b62724130857f0cf219dc1aa904f033e3da49c0903f010a022c9be82cf01be43ca7b4c6770bc213da2bfc26106b60d6430586990a8e15fc042808b20720b3c01582d906aa1a0427a85eb0c6618b406f82a71fae3da47ed457f84c20d6c1ac860b0d32151c9c085e10c6618b49c683550d0212649b5857f201207a40fd9371054e475c167810f247d4dc683a90df020648fa804c60b0d323f5c80493708aff18b4130860b0d32151c997857f26ee0114153805127154e3633f834909f94e2e1aa86810252067c40953818a8e17ac1fe83f70806100481f8397258615c281fc2a9207e0ac29bed2c30b0615aa9bbc6990c1640e47c091d51fb54dc62e28fdaa6d70e5c9b1d2bd0b8a15a22bfd2c30afe3f6a81cd32f01160f94105856a803300649ab936304ba40e29b1c019146f1bcc9069019152e2a6c5498689237a28da9abc6f32032271a00cc6f300324d5c9aa89c69c9f1a8c30d859b0af2393c35d535b8f92479a9abc0190de6)) (q (ReplayFast.packedGroup 6 0x20867f28e868ffb15441c647b387aa1c1a355c1a918bd1aa61c488e68c3316541c185688ba30f5423440478032011c36186f28b9f015402b85928b9b17a414b42e98c364cf2023c04705d216a657d88f311e23dec51342e9808e006417489550d1e141c36388170f920ccc5168ae70af31ac4191c6eb0c6229a2174c04700320ba419188170f9215e4920901d03360ccc5168a0e8af3270c0cd9043039a21f481143238d1e448c363850712490ba6023801904ba44b4906868f0d820ccc19f8323102e1dbc2bc916f14b60b440db82e90a8204c44c843238d1e3d8c36383230a0e18c449542ed82620bb20dbc6a7036d15e63e48a2d0d4e19e43588355156a464c96b82d117364a8a191c68f0d8e4cac28085070bda4ecc4b041b785a24a8a023c0190d1e011c0db920d15ea186c1918a3f1186118453586310dd619dc8678acb08c62b4c71589da864706dc906868f0af20c8c2478ae90d621bac3188a6a8af3141c4ab43238be21b2c40c87dd102e1b0457a861b0d56454c1688aa314d618c412c934515de165c7ff8ecd1fe506de19185f10af246d440d8745241a0ca436185cd0b9e16a43188261203a40648b7818906ce0d243368b7b05523e4c188812d06d606da2e7c83710723dec48845cd8a06141c4b1893b219e19dc8b74579a25a0cac44d43238af217c48da8817241a1a3c36086c30b52098480e916f2032066c0cf86770d620d9c867815b16f6032448889af144228444f482b5091e1aa405a8323186d16a644088831ef627122bcc25d0be21a3c89685a90c2a143c1fb8edb0c621b1440b876f0af116a6896920d0be21a3c8da8819102e42443b78579203a40640cd9355143228844f485971f3115e63478a5d232e24aa023c333008d138630d859b0d4615e2207c6b12471011e00c868f008e13842078a2d237a4acc9068ae489c31a3c90684e10b52205c3e48a2d0a1e4acc7ed8a0c8b5317c499544e18be20ade15b91bc8827183c2b64047808e006420780190d1e46f4516915b0c62418a207c5f1056f200c37d932a808f1a9c00c85f10d1e011c2e686cb102e1f2451691bd23ce1af42d485ab09c2103c2f886cb10321f2c3b482b7241a173c15a938f0ba2104c31f45cf946a41144d642b78be21b2c40e86ff10321f2c3cd920d12460ad41b882b703a21d3420988c31282186438386eb0d62236a2e6c68f0a06141c99c88170f9246f420740478d4e00642f8868f125a1b2c40b87c9145a46f48f386bd0b5216ac2708047081f483445a88b31ef62792023c0190d1e17c4365881d0dfe20643e5879b0d82011c1b8912d241a0adc209863f1dea173c2e68519081e1f1c24f930b0ffa2252209d20d08c61ecc37586790d62410c0cd8a0c856f1194078863f0b9e104a023c0190d1e17c436588190f360adc31c89411dea483428c87c50e0e011c4108f7b10a13bd677a8357067e3b7c2928ed49deb3bfc2928ef497b72f6c29485251c912f6e79f85311ca1250601e8037082d24b6353868f0d8214042818507125a0d5c362833f1282205c1688bda925b40644965339a2462472989c1cf06e14b9e08a8132a3a700e401e84b2a37b166c35186baa2b748345334a35a41a28d2831d20d0dd61ac457250098c3a18f2354c5410d51111e133833f088e35640c48b4721a2050c973808125a927767e68142819b0ff427d4019819a277400c8b0284c7098c12f8034a003118c4734e2b87fa406a066c9dd003203347154fe586d6385a7efc3f120c53f5e3af851c97b71a243b787c925460ba435e84a517b53dde35990bc9c9f094c6624e2b960a1bc457f479f8d121e7a6f8c1311eee28b63448a2c9bd70e0c5e1c48f22b52efe30e84b095ef18cc1fe85ea95e30e249194aa5873610ea520ce2b035e3582406c029027d1f3e1b78e348f5b18cc22b443987ee10e42188109070a4ada3cfc6a510191df663e840718f51b3e04480870b8d12c6231863a872b18742d085ef0712118c91982ef8f9e18ea10fc189256d03360668019043e0d7c10f80cd13ba18d437980190d9e1a645218aa70d2a2bca138c1a31be1087e4ee86350de60064066869b0d9e1b4c36883330d1222ac4568a4312b60ad410f82ef04e23a1c16485bf13be1df480085950b42166c5798af90ad60e549b591d7060a02342588c808efb186430e8ad701b64ce2258cd59035e042c7124271856a17d435383330d120fdc9598aed091e137c35e88091006202c3b487cb0f5a1bfc1b881b1036612c413883830ba23f9421842ef92b6290c56780b50a0a32048238e86843f03344ee801914860ad431a86f30d361b3c45688ab0da61b448d582ef05f21dc43be8aa513be0fdc27b930d256e126c0cc8385006a10e421b825f03d20f8476d821f20120e6a3bec95b14862b3c0658dea8ee316fc97646cfa2220ccc31a8a43159e0ad49418af30c16256c05a86cf1d06411c63c46cfa3564c4c06582cf18d9111e6f892d71ab1047e08f84f8819b277431a86f30c261a2400c833314824a1c553833f05a22a9412c80cd088e1dc4367828112b604c47ef82e915e61dcc2b5880b0ef316548f34771a50e2a9c199895b0262354c5a38637a5ae48d40e344478032277431a86f3250e2a9c16886a706662f0c5df8af125461b4c3bc8e8712b60dc40d8877d25ae351a066c259250e2a9c16886a70666) (ReplayFast.packedGroup 6 0x1866344861895f72bec81342ed8d3a0bb280fc6770dc53bfe2a48efe8b231acc2c850058a263ffe81486d692531a241c4892886071a241814ff38be21b2a7f4c24f1f8d3f7e1d9838091e7180c2d988f29fb7466c40b45918ad24e242c84fbd85aa22541da8f829dff124c8b148f391e6163a77ac02f03413b6e7c982a89253168449492329d9b0d647e585dd0cc93aa60c481909cbb1a248774deb8336408c9524619891e1862647c09b258d17ee05a83890bf642443cd87691f32105c9c7859508c24c8262fce5d034130de8a185e11ebd2f0e2f182989737180c2b44b8fa42e07225c6c609053110e621c808c971718a42f54b7b8cde151c7e0830c96df140c84b4b5da712134a5abca99265213fa595cf5f0bc2409a58dcefd1e0e1adc7624b138bd2100420192f700692bee2f087e889fb0324945809f09f92bd60cd819095df46c428b4ae98d621a0228cd1b10a312b969458c6485db10e417642f585ea1a02565c19b26463f9a4d7c333135d236e46d87e89587068c6b24ab58bb63d7a551d295073e0f8432d4a5d89be3d3a52dcd871e9e129c78d4a5383364be2131d03d04c613f2527c5070d8d28fe0988d86946f072c0e380a101c12646313901e92773bf477684a71ad9248e04880e9017523c631392c891371354269849507750b1e12182c690c318c480f485d8d621b9a428c085246120f672a8d87035e32c241bc89b06a91de60cd90428d870d2c2f546bd8b66197a24cc4df008d098e24c849b04c617aa333c6892396011a324d0e7029117b635392928ae318a42c544af87c60e7a21cc045008615c2176cea92489087e34487af0f921afc35e85950cce41a42b440478d4e45a200cc0190d1e011c37782ed08721204303850f07ee4acc218843716ba0e0c055848f1342141c363881710361ebc3a284ad09ba087c97181b888730bb402386ef1606006417680470dde1b0c21c8a9d04c20d440cd8a2e88731a3c59285fd0a061b2c40b876f134244b48cc8ac28607123c25742ed808e1bbc00c868f0872256c28386c7102e1ebc17684810c0e2972176c0190d1e011c377843912b6141c36388170f9220643cd88370d862b3c2fe8333145a0bb45768493032213fc294852507de100c2f683631486032462480b5184a31e420a92d105fe0bcc181892304a646fa2f6c62712750bb60c48019008e1bbc21c8acf0bfa1a3c4ad85070d8e206c3a288170f921dbc40c879b212220dc31386c3146a17b4176836314864a2c05a8c8f0376149425389df082a38ac1f88ad685db0624567895b0c4e096415e82ed154e4124579916d1f3207ac2ca829725ca3ef22f6ca2d15da2b3c4ad86090c92180c1b18a4325162bcc05a90f7071232244788af88873011c41b862704c21de42f684810c0e143c1fb84391f4e10dc2a58547207a4ea47d9865e8bdb0ccc00c8779106e09843618351107a293c29080190d1e011c37787791322206c3a288170f92291c41b82610c4e062494584f30bda17ac2a585490a8e0e7442e8861016a2e340dd84a7171517b60cd883d0032011c37787790c6a17b4301885090c32c6c87b8b2090bb294487b8a5290a306243478991102e1f2440d874510321e6c8488a470d4e479c35e89b310ba27b44308a3f143a02d411c8389082a06e47ef8416907b293c00c868f008e1bbc3bc8991102e1f2441b82610d8628dc1a88841107a0984313819f033a13cc7fe85eb0c92180c4c790f7132e1acc9cb8850949f0ccc00c8779106e098436183510ef2011c37788370c4e098400c8a4715461a3c4c888170f9228b455a8a4f03362b2c130862714b52b2e40e86ff102e1f2435391e70d7a165426e865f0a6a0acc9894a4f9ebe17ac5898a4f207a02d49458b8e956b006434780470dde264440b87c9145a20643cd85db0bda19343018f5f16ae2c4c5278389016a10541f88b2b1c562852551c3330032011c377868f0ef2264440b87c9146e2ad40c84a5b8cb242fc1564779808e20dc3138609057a1de4240850f07ee3ea47de84311fd2152c9d44779808e20dc15e86270dde00643478a47225a296c40b87c91596099c55185250ef23ef2551ca2d15ca2a8a565c019008e1bbc8968a5b102e1f2441b82610c4e0af485c909f0d1e2dbc51b8ae51596067c0ce84f31ffa4b22572c2610c4e0af485c909f0c1206447b88f5f0336067c803905b207e4da40ee8296906f011c377883714dd2a36287922494bb143c1fb92b3086237ac5764837808e1bbc00c868f106e2974303850f256610e41c1892b0a0e1b1c40b87af17862a3252ec33300321a3c02386ef106e264440b87c90d8628b4546849314ba13fc2f48350906f011c37788372572272241bc019008e1bbc8968a5b102e1dbc34788369597097441e884120492ad60cd891495472ae4098844694bb066c4e44a478a06291a52dc68f0d8e3d8c523c50712c928fe34789ed143a17f48b649af935e205a51ac6a70d7926be3e48a2c9323448c7b18a468cd73e641c4866a928315048ba461989be1e7c30c84ac9277479c2ca8fbd057a29ba41bc837125524b602b90c5099a04aa492d33f0191248e1c1838915e6180c8af48f3a71215a2478d3892535236e44a88b58bca1a02459c3d7025d226e12e8366912b0b54802488399b21a02428c7d50b150d461aa835105a60d9a41bd19914bd))) (q (q (ReplayFast.packedGroup 6 0x3e642d385a500320e2416f86831dda0bf41838ec91ae619ac19d86b709223c5c2918e3d035e20fc86542918cda13445ad829116b12dfe2308f1b15320e741cf90b30a6522e637188b9159d2c36523912e917719b457c46e38cda18a457c8a81117617dc31485fb0d0619b437186ef161a4cac566cb7f102d22ee45c869b159922e690688bb11723dec4f64c898a02141c7b7895c948329046444ea383fa3a8a7eecfdd20353fb626f8ab787122dbc3d88ab6922f166448b4af195e23e1e3e88b6e9f0b13b426a44b18b4212c25bfc7c9263d2d461d9845689a319c433684d094ab0ff48c64963820e47da2fdcb7f16a6006458189a10bf62c9495c8a2e8bf72a045a885f716fe2d4c28386830d9620643cd909112c610141c4869303d63a8c52a85fb016a3e1a751c25d1d453dde15982ac9da30fbc27f4ea38c120d4c1ab829a96ff258c5b5c66d16812d464b1869b0cda2dfc5a0c6ef20592a76338866d09b528862cb8a20953702d464e4a278bde140c1c48a2716dd258e7158a9d0d3619b44b18b5116822a6a542c0191029258e542896314092d0e087848a944f3fec80049638032289c281850712c5289e54e866d102a289c5408a850d061b8c3188a7d13d217dc1c490010f3620643654a27950a289a54eca2f150b2a1454e8b030ce6294a542c66d16d645bc00c8a8495031a745a18a810d3a2d0c5a2866d22dd38ae33890ce9be338ac2928f6e8b8f0f7c12685c68c97192c2f54c558bc61baa5f1d10316dd2d0e34e8b43151e00645b5c66d0dcd2d0e34e867316862bcc5298a1c968719b45a0c63115f300643714adb8d4617c42cd9106958b17c427087d70d952afe5a08b42957b19c433692ae9577166c2cb8b6a957318bc22b4aab8142436a551c3dd0779299e08d80a1034128ee08582ce94470fa49bf46bb86721a2c35d48f3856a4082405c80b00322b6a405caf921aa299a3fcd02d0cee433a3e9c0db20363e1423b83bc8ee7181436b476d84be2bda3b3c2d10d2e1fe237ec0db07fa3e0c1d98f848d7b090c0f1829d044108b61169066819f02440674591850e3eca2c7c405271115ae7568d51094e3a8224ec68b0ede1f248e88a232189111e0bd813c843f1cac09b41b798aa06d46934007867e0ccc3449225036e111c553835b000e165424e91e71012424410f80190a2a3b8a10fc94914762aac05a8f991576182c34c821f019200b40158ea2843f321c3698c80800f111c0db9225154e0cfc1998007043d12768b680192009087e00c8ee6800f25241ad8a3b066612742b586fd0c161a640038abf0b362af42c7856907062524555916d0b221d9c55c84df043d001e37e86990c1615a49618333000e2af435e9389003239e42ba8ed08ecf02d430087668d7b1a642c7c0192235001e2a392c30c424e442c788f3000e4474132847523aa1af237ed2c314762aec2d085990dfa2afc55e8aab0c0a1524109821101164e442c7803304ca467a2b5c0191cc1127619981eb1fda2aec2d085990aa22afc55e86050c42006476489031545111e0db92250d120cfc19982d1088e16542b5835b093a46548e8892703d607b47f6898e893b0b4434483330d4e1dac3b9880b008e00645f18bdf0e1612742888ee28ad70b44344833312b604c48ca8773101628b457680191eee357a223c68923ce200c3b6833305a246544ad835b124e1f4c4c7801921c906de34483330d4e00640db844705a215ac6f889a28ad712d43609168888f1a2456289490a0e28b488186c6836f48941b380190d120cfc19981b7158a2ae44a485070d8e3b8c40c881721221f248f3804709ba16542498f770a1e357c55584a71d924e2476884d10cda1acc55e8e5d0aea2aec73c860f1f2615aa0dbc2d100321a2419f8333036e268c5af8131232a4acc3b58773164e202c2829231088d3dde5a3849323523dac96b84d50a76134c7bb84fea4631a241998be317be357c02385ed23522d1c0a1849f0a7600c49848ec8836f1a2419986c117be06dc40b86c70a0e291c9598986a44b0cfc19980191d8944de1309136a2eb181c8ba51e582264bea8e5c59521891d56116875496f719f45bd51c98d1e293a8e0c3d10ff946fe0d79356a31b11e48e04fbf81de3efa842c0ef21091af630186bc8d271a4c8c64b6f8d1e2dba7ccc6931f312c662f88b18a0830d6c82051b580a2494281dc6ed20750b8634582e08ecb08cc3b251b18b2a16642c58b78a337020c2e351998b322da2728ca370202072a6c1cd831ca234cc0da8c60a07714448cb86d71ffe19b481d51978bae176c8c9d0550dc515c63578570a00b0fdc3089004a2eb1204330516d92921414555516989be123c3448a2d10061fe45ef8c01030a0cc41a150e18d3643828afc08922bd459634d911aa2c716cc2b6512789260ff47b883b70a3e449a8afc0810915456e04b8740a2a7044c8f250218be6408235ec6210d79448e3129164a1df059496c50e783ba3f6236dc69b0db5437626e8536a18b1a2c8e450b9891a13fa834c053029e41f2831c25324910d76309835ca0b7166c3fb475583b61d540f950498c0a1bc436b504589f213ec33890dca07b096415550298bb6178432e4285a74a0eea13ac275050a17aa812c4030189163e310858e872718341fc839300693ef624986b31dfe3ef426844318d3a18621c9c3930861) (ReplayFast.packedGroup 6 0x21404185c09613186c8844af98a922be2583c2b514992be656d85a10b2e2dda56dc5470a922d945b64acd8c722f3a564c5470a9a0a0455bc24904192a7e006924e952f048497f4a9180324b2a545c5dd0bc61972543ca871bca06b46324a87834e06cc6284a7594ea34dc0d98c3494eb06c453a4a8187ce417a53ac1b518c9295e7558e6704da329a41bc837069d294e2eb9082949f3f6c36549b18bfa1a142cd92ad212d22e6336867111711dce245851f0ee519ae33592b3115124a679f8cff08823cba454c07300ee13ba453c3a31e65228623984588cd722b44d888a9114201c403b89290cd6228c2458463149e00644534a4f80ae0144524ccfb088a3ca2335c05700a219aa4f2c68515b524a62e7880b136222a4450807100ae0154028807500ee24a433588a2925310f4231848b1e4a39fc2ba892893634ad445649a58b2a2e6a49bcf471e6a110468149298b8a3d1248bc6b1092622e2335c3fd0cd5240631783f308bd173e31486af0b9d23fe1ee83e708ad23de9868f83263123d6021936091b70f741d884c900620ee245dc60f03fe45ea45cc05300ae136a41fc24914750c8e191883e916b43a406848838c2a40d2191c3231406006486a89c290eb006450143238ef20c8c3588ae70ef221d48678ac920762bf42d483331ec6205c3e48a2d15b921d63bc8677064521ce00c8adc8ef3066c4d88778907f2bfc51588f711ea3dea416c0c50196182499f480388161e6622191ec8eeb05943a046e580ae20b236fc6130dbd144e1fb851309f51b8e3f485e122851a8e7758d67094e3be234dcfd509a51a4e03787070f2e1c7485883a6896307f42584683826235ba335c62f08bd199e05985e50806220a2e5c8b509fd105e05984930d62236a208c4170b9610422fdc5490a8e170a2e3c2d904ca0d521abc35706a60b4c8b592f121d9169e059804300820c422d2c0b300fa010c020807b268112c61008fc10b26171c2c64291856a2692059c5a50ce2433c2d386670bf612c414884df0d4a02cc540869b0d0619b45a0866b12522adc349466b816619b45a085fb09620a4426f869b0d0619c45838b0b1612322456d4667896202cc3368a848b4f17ec258829109be123c35280b315021a6c338866d219e1b8c1c48929156e169c7b785010ccd169e5a08b2e8b4b2a042fd84b10522137c2d38683156e162c3358671219e169234ecd6509563ba22d3c0b316d61a0c54085fb09620a4426f858b087a02cc34d86710cda169c1ca90cf0d39169e26f85a70d251a7634d88b9163d19ae05986730ef219aa349cb710b162cba335c0b30ce21a4c2f084f70a0218a4317866b0bf60a4435284b109be2a0434d86830ce2433c34e89291fda2bf234ec4df0932200c37d912f1616162c58f4693816622ec258466b96d602ca30fc25d06ae3e5a148c0b30c3e19b4816861f052202cc336866b0dca2a2a335c0b3096217ec540869b0ce2433454b90531522166417e90cf14e5187e00c84b085231a6c2588019052202cc2fd8a810ce219b43729283219e29d2116c04d0459169e3148af88b4b22e44f244d18b321fda258ca81096217dc26880b30bf619b45a08add2656205c3e485fb15021a0c98f44b18d3612c22c5c6a50746187c48b44b18cda02cc2588b4116991346059866d22de1342272c6ef20a5134643a88731ef626f2258c66d0d3602cc8b78a87052317ec5408683159a42b2059c2910d362d5405985fb15021a0c8568491a6b6205a19dc61d09610c9e351893685fb3e1c7cc429181662a0434d867105fa202440190910df63e64867829085fb1a0c05991e70bf50a465868b26816717ec54085a101660c9c7158b230b322dcc5a785951fda2d6c8bf8291166102ce1938a810bf6166471580b316422d2428183890d3a1a0c338833b165a18947b783fd08f2333c22b899726d2486400c8a4f1e26327440c881701ea42443d782fc86770c9c54085fb0b3238ac0598b2105222d22059c33b01660c9c71588b9150216542fd82911fda2b5c8bf8aec81670c9c71588b901660d4c3388f6d0a062a042fb829116de29244b888190f363b4481b40b39c561a7433686210b2a162c90c819d09224a2c1938e2b1172140c54085f70d061b2c40b87af103242441c485fb0b2a0a447f680b300323272059c67109a23dbc8bf898701660bf2268ca49016a25c2248c66d0c42173c33786091f6e0d5c7518b12867719cc5448ae314a62822193c69b0bf62a042d08b7d0b322de4310859516aa00644818b270cda0c9c32d85db212a134433182c708b62cd434e833b24321242163c10105420b1a193ca810d3617ec2d08b7d09022c9c34e866d067648642ca859916f22d542728a9f15021a6c5aa8481164e17e423c8b3508c21aa43cc87c90eea1ebc1c4866d212a085447f89010bf61a0c33886a7043a41f41998327095a28b476484dd16be05dc26a43278d362d54338866d0cd2123c1938b5f028e3e12272c5051345134630480190cb5124654085fb0b3216842ca8389080a1a6c1488b7d13462de433186210cb6182452b904715350cee2cc85a116fa2de431091b0860f06fc27242918a060fc45408389080a17dc2fd869d0ce2006489783951fda206440b90910f361ebc7cc8e5d082a1aa42ca80f516fe0bf490c8a99073a0e7c859829085fb2a04349803b0bf6)) (q (ReplayFast.packedGroup 6 0x7403e859916ee224a00dc8a50036221a00fc043008a2d6a00dc07d00f60d1c5bc88a5110201f403f801b0a9e007c00d83390086011437790928037010c022801b16b6006c19c86910d82188c020803f008601143779297120639847648bdf190e357c46b88af05c61a942048f63081a3b5c40b8ee30f921fec28f8f61096e313200dc33900fa01fc37792970036007e27285c2803701046af80451d9201ec00d801f00fe2d7c27783bd1dba129c0ab911f11812de646988a511092dde110939a95b71b5c309835e91fb2b6c76148d391a640ec47e48d3a076234a5b9c62508f23022341c3890d052da62058e9c96bf180c021804522c51d8e025876296b7180c2b648c7996a3c7c2048f488b4b0b4c2d248ab9a5e31740d48dde8d5734c43558de0914b231c45288aa96ab0ce47624b49984a34a40d28d1a91a305b46ab48cd81b63a648fe48c98d6246e2452d0d5118e006445248c796622d2486a86ed119a0ccc468868516aa23247f088170f9246f490688c696ab427c8b790190cf216941b34b499662006486a4b3191a623f647e8b31000d02de04880e9016e033a598c5a505a622aa35fd1030d7d2cbe1dd84da965b2f8c3cf47e580aa01442f485e1056110e6059903322760b3c30185b9087115462a887e523812c860818b209647064c16d92f896430f6c227848a961b03bc0a54b07a35202cc1804079810e022c868813f016601e257cc27922552b6e1728d6a8aa717e42a94acda75e1fb2564c06700ca1d743e19315065e16ba54fc06300ce2a7c0a44ab786ea0e9254fc7370f260e9254bd0730e4e2a7c05c4a91878e40ba544c3cb205d297e0d293849473094c8194a1d87a611a483284e291d3045c877488984a63f1a435c44f1fa921a60af915290bf04340eb476382be4792390c7630e411d062608740903f123c259480d98162b345fe477b82ea4de205bd1eb016d1976955818c8bcf203406145d9836605840e845c1810e480a2d3c6d306c5165e0c0857e8a97093c8db42a981f20742108c04d04661c0a0f6c6750bbe1bac10881ed05522a2456d865c8553177c2f382a913920ac42a582110ef619f44ef885f139e0d541958a97174a0c945dc454b8bbe179c1a6c05100aa0ac2154c2a9042207b43bd8aa706560d845ea42a9911208440f6877b0bce19f42a385d90a920d3454788e900fe0114021803f113e0d9c195909f052e2f5c7e28bdc8423084444489c8842307b42ef85e70a9208447c982a9156e0af4379881e84231dec33e85df0bce19bc1888211225a22b42cb82ad0a9644822cbc54715e607b4582868d0bee152440582b3057a2bfc2cb861b0a9b18f47f88fe084231dec33e866f06220c340f685df0bce084402a8adb055a152c1aa836284231dec33e866f06220c340f685df0bce0aa4158805115f107b60f6821106360da45de8adb179d08460f6877b17c107b6678877b0a8e152458381ed06b2202c5798a4313be29bc108854d1592297a2a6c5e70a92153456d85c123fa2f745978fd517ad15362ef85e715220ab2108ccf1160e07b41ac8333160507b66788a390ef619f40f685a7154e2a3c4e741ed8a9a33c42a38211161a179c33e83550ef623a40f6886b136621a45b548e98a8e23a45478a1c961b1dec2a38af303da290a583c77b0bce19f42a3854d069a2bcc5218a6f160e08440f68aa6960f177c2f3867d0cde2dec1868ab705512be62a5909906c5170632a85c0903f151c2a485bd103d2b6e2a4854d04860892547ca8f00aa177c2f39061151d2a4683a8b30951f19f454845a78b4e227a52fc5e70bbe152476d465d8cba1dec13386f317ba2c8c596465d8bbe176432e881e8a9701042a6854b0142046c01a4a399472151c547877b0a9a08440f68a5e8b83170427a4a898a9215344ccc247044907b619581ed1761235621e8fd4903f207c605477b8ef646ec4cc481f95f2151c2a485a923322dca3bdc8d50ef6006456d477b951223543bd881f0bbe176432e92ed02fa2d7c56dc5470a922c845a24a898ef6207c2ef85e50cf6176454490810cb52a260c285df0bb22a2246ac77b103e177c2ec8c0b11aa0614544d2ed0a56197a46aca8911a92a465b592f89513207c5f9881f048a093c5e5824b176a2fe45ff85df0bce2a445b88b9f094e29341368b0d15112a4640f8bff18162fe440f8a9116e22e7a548ccf106522a4246ac81f11aa05f48e18bf291ab207c46a8bff18162fe41948b9f1523129c5ad8b5491ab207c60586f10ef723543bd824b240a0bfc9658a9124762d7a46ac54d0a8e1dec125820d19e2207c3798c0a8ef72da457c8b6915b6207c5fc8b7716f21bcc40f8bf30a922d2430d8547168a17bc46988d5065233c43698b07175a1dea5bccadb103e2fe44bf8b77903e2fcc5b88b9f094e12ac5ff852118092dc617d92d096d32b6c5a7c019169d2b6e40f854718162fec5db855115b62da25b5c193032e3ff2444c5e70cfa15342a58887111229bc7fa835496b32d645b2c1af034a2e5a55bc5470a9a2ada5adc5470a9200645a28b4916a62d6c8564b5f98062e8a5add10321ed2d665d48b98969b00645aa4b3197822ec41368b86965f2ee42ba8bd8965b17642ef865d0a8e00645a24b238b2a17642ef865d0a920064590cb490b322d4a58fc61b0c3a2cb2586cb9120ea0aaa2e0c5470a92) (q (ReplayFast.packedGroup 6 0x3ebc9a64a81878e4d9253dc16b02de05c46934a7384ee0a241524a5188821ffc93983a6949710ac8fb4a35820601440c288849467043c32b83e909150fe60ee8fd300aa0f942b18fc104ea0fe4947494182264b4a47dc4ed177123e60f4803491df144482241e583ca0892274c3d309d123b6080808c91d723ac61580f9183d23ae07a80f11a59239602a82470119236630e861b14f511ee23d84770119232e2ed85d700a2015c22f48c5992235a40d78e32917b12f43e848b79bda37f431c8e00869b17742eb834c841b0b5410648b194a222c400c8a4a9163435451942b786660ada25cc4010ccd0b6e35287db0f9225042bb84b90d71064e16d8193069d22461978a348b673f042d98f9290f3373c2048c4290cf30d42048d7c906b093412983108c0318047f745b38b662e6a2eac25b0ba920be212839684fb042413e845da67e117240fc03701e640ba3e8c16509ce422c021441f8bb6178420f933f258d1ec608b818c8edf0ad45394769822e12f40a4474784920c32362c6210c0a17aa334cf7326e9160e2c18f928bff33142e9842b22c1174e06480cb005246022abc037007a326c63d86b7193112ce084848a891b0f842454411a2be14d2139c411006e00f401c883504e622dc95992b711c2232c0c4868f0a0e06ec3a3881e84e7232c28485fd006e00f401c868f0d96206440b881b0f361ebc3a2841504e606ec1f7904b11c1104647c903b11f50bae0e981d5011909ce01e80390a06207a120c8ef048240ec476424185d6219c2ff882f006e0904362881910361d1440b87af0f3609cc45e803917e610440dd88b103120fdc46290b923a50bae405848d11ca0d5c448869105d622c441792b311b223148e48507091e1ec48e942eb90161234472835711221a4413988bd0bfa1b1440c879b05d61042246c5f7215a1f445f14411806e00f49c642eb8a1220ba139c8c507fa21e445885fd091a23ac3128037007600f401c868f15021b2c40c881721221e6c3b487af0ede155c20884150966239423085d30cd209cc17588671122115c9c4913a90f31234475862503da2fe42ff88671f5221e25fcc8c50d1e2fcc24688eb0c4a07b47d38257006e00ec36588190ed209cc433900f10152fce54088c497c700ec01e868d0aad2a06283882e891b20bc54088b10be200dc01e80390a12403440b881b0f5e1d140dd81891eda2314246868f09652a064058a81103209047f04a81848242441f985f1007a07b401d855711ca183489b887884831a3c462400d801a000c07782408037006c5404a8f80362a3a5b5c01b16d5105e00d84168ccf006c33346e580361b925f0c01b266123de00d88f68dfb006c37e4bdf803641a25eec01b1f790e4e00d839297b3006c9744bd780363e0a5eac01b1bd5098e00d8262925b006c49647d580361f52409c01b10252f3e00d8f7a88ff006c23f4895803622525e5c01b25752f2600d907c966f006c59b4bc7803633625e0c01b17912ef600d905c927f006c49f4939803624e25dcc01b1cd52ede00d9156976b006c92f4bb18036408a5d6c01b20e11f9e00d87e69753006c7ae4ba58036402a5d1c01b200d0fe600d83f8973f006c7fe4b9980363d6a5cbc01b1f592e4600d8fb4970f006c7d04035803600d2046c01b01192da65c38b691d4e102474f4b69881a2da25c3cc7318e2101c6374801a18a17b44004b7f80360b6c16c825d22452df600d83e720992a5e0458425266e08141cf407980f2021c045813f21a200c4103839a91833d9c9ba4893809e2302007c235001d1aa60788a968aa308e42a845d981e21762116c03b045917e62fc86a8867717bc19d458b8d0e162a053c0a711252c360248b0c958b1a1456248d782be235a436c10310d92ade1e28ab6892b12547ef40cf81d2033a5bdc0b322892de60599130861b02cc186431381660c4a187c0b3061d1a7e059869e8ca306fc3284b77816648425afc0b31ef11d961e587649627176c58945ed8d1617b25adc3691fc92cc6343931e960f0ddc90e4a918be6400252fc01b07d609448384a23a4d641ec0e84903837a456246bc11302650c56059831491a70a0c7d948c181f22a422d2c4090b4922be0af811309820e9497048a59c6e0dac762489f8a12425a44ed0cf256e0fdc959911d06fe0f6c1ee8fb9087614d430a8448912f11cc86c8459229e48fa449c01b04ca2f1a447c36306ce0d24188c0b30621222e0d1927c8b6f16dc6ee488781324b1a442c01b144509b6260927e801f09b4938800f03e1220635b8caa874b1c7c3c980d100220e9243ec375078a0e3a125c24b05fe4ac4911487b879a00f407c816d0e0521be01b80e90df121b622780de905310141b983968ff745cc062828b267d1d6604280830b891b1e95b93688b4b03c452f44e5879a0f5478544b7807200dc60f42e382fe2c1a03fcd6d035e325203ec36d06d238a203dc3cf0715011605982d70625010e0b2814880833ac48238cb0807f006c029908e803f06a493e401d84da110c9ba871d0eb20cac0f7401b80362294437401b8b4a2cc44528881003e1a2c00d88d3114a007403e8339110a48bc40b87c9237a21ec11091cb2735006e00d88a510f9007e452886c8037006c44b88d300362274342801f0922006c469889d0d8e20a4283888a803f006c44b801b0b2a007c447889f114a) (ReplayFast.packedGroup 6 0x1bb429084ef030a3b6c13d84f718c719fc33b831106c21bac12e8c6284f7061476d8f091d1214bc295852109ba0a3c13d86290c5e24bc55e85690b153b6e68f8f09265a3a24297852b1442148476d8f17104300644104f178bd2176c785ce730a5e14ac29083fd19b2437c3ccce170f313c2629088a90dda0cc474c4e578116395a780c6310c5e28da74cc77911ee3a641b08ef985aa0c4276dc5e10bb615a4759c66d0dd53a663bc88f703fa0d82744c52107c6449474284f69ceb48347364e73810a02042774c6f807a00dc6374e6d87d6171472bc08709dd347e68f85211b35385e00c8abe9b3719dc27c4d1f8a421bac2f084fa992700644844331830a0cc491d485190a24624277492f928e24ba617d33f1b352e1614490a697072dd478d8e4697031fcc68f81a5185d2d9664981af1ad5177e2eb85e30bbe0bd414b4b5996b22e145b28b8103462e0a6a4cd4906de354a692c25111d9316e62d81b51c8d30ae61581b31af1335666a8e2c993f06bc0d88c9e98a7385c6298d249bd702fc0608320928f37ac0d88b7491fb23f44a3490d921e166c488458b921e243448589070b162442729ce351e0206c46b54e319c1e18e47164d298bb6452a5e1c5d71785315e62b8e31036206cc6124c5798ae46fc6944b158b42166c58a4d9b87ee03124c4c6351311336688c8586973f39b466c498d973e366a4c4c9891319392e1ee83be84f709ec8a04e3ba41a18c476d4d3586da3a222c3d39b0ae23be42c34ccd8c2a10da619c1b1036630ca60cc1af03623062631c5d7052d24be6b4892f1e163c6c1b48c528f3338ec7298c631cae333469a8e4b080e06d43cc4e71a6da072a629c1b518a520861b688209b1f24bc6c7831d1e1520864108e9926de37aa731c631055939266d883251ce117362ed85cc9c7f48342e24e2199aa24ba704c3d107963c22664c167199133561b58eba999305b478b4b7586da2082349ccd51ad2392c7108e3f19922dd42368e09007205a41e585750d25337666e8eb29c1705e49b64deb86da37aa5bace491992111471f48fd91fa398a5b1c5f1255a48ba55dcabb16ea2d8a66ac04f009a012466a4dbd84924cec1644c71880e102c64d4c27807200f401b8c268ec71d8c510cc71144136d679383c51e2136a60278e0a99b3336468381631a4d325e11582271a05201e403816102da36a431c8dbc98df325c6374c7181ee31c2510cc7101f603cc62d4a1988b20f743a64a17944228642cd8a169b4739cc6da831b1b4539ce18e83251ce5381618e83251ce92e7e18e83251c0928862d08a20900f05840b68db4825704ac5cf414b81f2012c0b0814b100d378607e80991bc1363e6c786391b353c6e70b86391ca53b2e0e391d88f9f18e43e78f0a8e9b18bc22d845907f60ef2272c0f903a21d343a78707112613926d0c04b1b4139fe2228eca9c87483431890f29ad33c6c696446d9c8611b23b1cd690ec539b60b38e7e9bd70dac6a34d97822a3f426b4cd691c7e365c6968deb1c9535a631c8d689c8703ec7364c97993618e464b4d699ad20f1c7214f1b9a4a18e469a4f179a8e18e46ae4f0b9c1a18e47134ef986fa0ee2775c86f0e324dd26d0c04f009a3682774c0550486023271cc4611c720f541e392671c85380e0b4816b1db9234653d88d08ec734947018e1b04661d8a768c0f501f231926c8c09124d533660b4816702be3642667ccd9199d3b0e1e6838e9d4f1cac38a93aa96c316ac2d1859d16c123b602888ec9d4737b463b85a51d413a7e74f8f4907963ca274fc3d5078e3cda74ec249049e0c2a709ccdf0ffe3a92638ce1301e203e46384e1398a603d47094c17982e3a7407a80ef18213a7662d80e91991305e07880f901d6305a0fcc1f906211d8e7098e1b1b1e0f543b14e8986d63a2274cc36b1b5139fe0b681611a15336e02880fd011911b68e2846d19b51f56124824f062104be25e812e8a9b17c4342854c85af0b5416b8bc70faa0e02346d0ad0d1a471a73bc0b3106a3e742e24d9982ce3662736c0ed199139ae2e285cf011939a621292549ccf0f1c7954e5d80ae0f640464e33822e4b6a715c02902ad37366bd8f4126de3732705c049198137ae1e587629bc345bc0704ddf82ee4db26ccc16b02be3662688c16102de3442432c2b510c92a260278a889bbb025c0c64d6f82f2055a6b4cd350ec6366a6b3c7ed23420952698c4b5156f11043ff9273156d346e2b3839e818f0a0c0634d039a06346c11e822f1ced346e6818e6904663a22681c231047e08ec7364cf79cf208bc7454cd9846608fc7024ccf9c1608c4713487da47a21f23d9c23f0f650eae25f926324860eaa624cf7d0069135e35984d68d7f1a1419c86bf26552d266248b48987b06940d18c34915f11144574c0f987a11046074c99878e10fc4574c91895610340da895e97c711145f14c8999123244658840719393246204840b1e3532267898ca7081a3d0a63dccab08123c5a62ec937088610fc67b4c4d846e08ec72f4c0b84a22e1a602d0531015300e1698679125645bc4ad4bff8b7a0f7c7ea936297fb0ddc7e44bfb9caa06ac69b4717a09e144438b4bf98a6e14cc442c181021a22122a3c5470c1e17aa17ac0b305e92fce2f485e32325006e028801a97c703a4457412f87ae08fc35b812e9737101c1e680f508d21e943d1878520e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29d441e48518a5a02fc06e8523247e1ba214cc3e71685037631a80bf01ba038e86a885081bb037407180bf0a3e2fca071c63501ba0f9c739848a81bb02fc14c891d01c6414c7398a19154600b486a80dc943318bc60440e3817e0a6448e8e7321aa038a48ec0bf20a618d473680bf20a6286448e8299157a1d8a4f9c9f913ee27944f9495d81e603d4755491d8a4614b40c18299017e414c31a81d70afe03fc3ac87cf0f321b540da80bf20a628647258299123a45245f1491d98ba102c4ae4299923a02fc86a8e570c6a214491d82992181247605f86351ce624741f3851f09162fce40a86771edd247605f905321aa18d47368851053222a43e787991442096c55e816703a21d2c81d8bcf06c20d8c16f8269240d0a6631a80bf21aa21448298e6d1ce6395c45481830a5a148c8a3808d0f9e1e6436a83e3036a324478f89892216318c8cb8bf319123a8414c876f1239318e74c8bcf06c501fe03f8e3698a71b9c7b486e898a331440c2830e98a30c3c88083129893147c50c4abd957a096a61ec77906c1241e8528c3d120e348a56dcadb06c130ce37386e90cf2460a5f1ce9f1b9e329c6be8f291e8e2f8c67d4c199e3e102465a481380e2204a5fdcc43035e344a540c43f15012ed6284850713c12e0e2228cf8970337fc6c381a919610bde17b824d24252d9619f90c0957b1f3c0d787988bbf178c2eb82970bbe0782550c0f501f603bc6094a95835e31da4b9c2d9006913967268ca7035e35f213dc4e520ee09ec6da49478c723c4a308c973128e361c0d38d22887710ec308910b086e0fd41cd4a1b83c60882354d33f0185104e12d88b70826068c35449ef9c3a264e1b58e8a931b186c4e047f38fe617ec0d381b3183925ce4a381a3036237fa4a3cbfb1bc904ae0289277013204aa497c1a91929243e30a8298920f06bc62848ff9bae36bc31c8dce91fb369c18d8dbe910708c473d482381962d22410c1a31ad51f3e63b8cb50c72329a3cccd511b1618e46be46d59e863ac431c8f568d7f3ac46a884ab1d410a1e14390468d5740c40c646a99aa218e46c545fb97021aaa2b3ce4d1afa068c6fe4413916e096c0d18d7c866335440d18dec84b73e7c70e40bf8a42416405f411f9d2a383c0d98c6c81c30ff447f40bf8a4202fc0bf9203023d02fe05f80e1066241d412d80e1a2920382198ce730a5e02fc12d8385018600a42fd425b81c205e49b68e57115239cc0708179011a14841f586ed0a5e02fc209856706c6315a070c6a9017e39cc31a8e57059e1bb4297852b0a420e1436a86bf0142038419887990032096a3ccc363111e098471d46bf8a424c349b985710f321aa405f8e73070a18d472b82cf0a5e14843b186bf05011e6629781ca8d531aa436ac6351ce91aa635486d48ec7243c4858909120e4cd448846d5817e39cc31a8e57059e14bc290841314361afe00c82b513511aa629781c68bf735bc0e2458b8c3618744b541e59f260794188428198a60a040d981b11841161e5b28e348adb241c231890484b7288466a8c5704b62e0c6a493031992102c35492dc8acf40740e481c701c205e4715455f983232f2140cc73035e353213bc3691c1d07fe0ff830e84b738c471a420da57e064c62441ff841a0c2a05fc2810ada148429780bf02fe480c8d4923509de0d4c1f188831d96071414740bf8a56148472b88a90ada0a0405f82770c6a1d8c0ff83eb1cda45f42fd86af0c52159c2af812907260fdc12d85468abf157c2b0922d1bd507fe0ff87628acf185413c93b283ff15b41408e57115209dc198920d0dda14bc290863509ba07fc8eb8fe3061618c480c86eb0cda1b5470b8e530b1507fe906852f0a5614844c981ff0cda1b8436a8e170b0d07fe05f86eb0bc23a3c6f586bf0ace07fc09483928ec74adc2b6458b91fa00642f7897d0b162b7a36ac823083a47a2095c67d0cf604aa35fca951bd51a4e5e3830e8b171afc55045879c4234d43e78e1a8adb1484739828123ee4042236d22d08b50a06140817f240605fc290811f823e04fa140c63504ee39cc72b82810a5e148462b80190dd619e4899894e88271bb429084dd0032259c4b9897b12fa1a1436a89770ae24c349b942818c620b345e1427783da18d468f920d1c1639b4198920d1a3e39cc9a9827723ee101414682871cae14bc2958521050249dc9db8e431c96089c23684130cda498470b898c88db48344a3858a882736846818b9f1ad21a4c23680391c721c1c4c687a50c7211a470c843f1c210a062978d1f26a64834739827723ee09fc14682870a563c0498084131c2e34d46c742778c6a39d4290852b0a5e39cc4548e5704ee10ec1f192530c2a2ed427781790ada0a0466683f5073648fc75992608adb10ec30a9399223a494c31a82972416161c71d8227146e340c497856d0b17243469a456d80321d8a13bc6351cea09da147c01913a90a260258da884f71394704907684ef22a468f8e730a5e14ac290863509ba09ec140828904ee214431885eb1c160cc414784f70ada1e641fe8cd91c96437c70b8c170b1600646c18c3313de373421f8f308f333c2c27bc3e31d090a3e3768e9884f71bb42908edb04f613dc1988c6284f739cc68f8f0904f60f742958edb1572437c88c932d1d1214bc5108521051e1e6419888208f332af42b487989db7173487c8eda84f7) (ReplayFast.packedGroup 6 0x2bca12fc6270c0e433c1fb850f09024bcc33d88f1086e097c409912a862f180c21842b78fae0adc5758afd15aa2c045708019266a301215bc7d7056e2b6400c90d514c90ade3eb887321aa414c4058a690be20adc18b8a6a90e721cc2f8920d1016006415b831715bd0ade2f88ad30d0a0ada68ac01914c50de69cf913b005a00cc1bc8b989a273bc477784bd1b811f5e5768b0515fe17c458186852656205c3e4849915c50c5e82d87d726550b6e8de831705b534462cd91e680830ad40204b2386b24442547c19b151e2c8c47885c719f133ee0778f75198d33e620184010fca00d266cc24326e133360cd81cd179d332e77e8dc7097a3c122a6c59b0a9933261098e4084ef09dc9c548219bf2208471a4cbd8c4e0af499346d39ada38dc0d18dfa83ff07fc3698b48996f42d470e46df805203142414675843a49ba16ac35b0dbd07f61b0836305aa07f418845cb8cf619d42e54bb782621e6213bc36d04ed2d0e5a18f028cfb39c40e445cb8cfa2edc2e54cb180923baa63acc75036a3aba657c5db0bc2196a45bc799116e1f3a617c5db0bc230ba651c4bd09763652650c82f1b3234ba64fc231047639ba648c3df24022392636c3691d75309601c80371849313e045808718d916ee6278e2e8b7316ec2dc808c98e70f848924c6f87c23a12636cb971f21197e2ed85e10cbd31a622b914d08b1318e1f288e498c321b40168484826705ac0994c5d818e0a0c01591d484ef09dc70f4c5b86da3a6a3f9c7f32556331a627c36b1d79312644a830e988b12f4351c11321dd1a7634e86a2987f41ec663469d8d3a128c2528d6081bb09d406e4515821214548b94c31821247da615c085233530a663f8c3f063e31a2131c62704c5286e1228a1a855717741554c098c86302216bc0b309260b5a60fc5db0bc21982608cd89196606bc72c41f985aa07e22afc55f19952dd65ba8d3318c206a46f14b7596ea34840d28c3096eb06bc0d18c4e96b72d6c5ba8e24981319342f54bfb8bca2edc3f442c580a2015c22c42c185860d9a15fc2bf05820232161c2c3058a02325f1c50721d644bc4584bdd80563bd25dad1a519612dfe5fd8d9c965f2dfc6af43f587ea10da552c19b06c516362c68b2e87eb0fd4552488d8be222349444acd878e2b32528c3c714a12e3e0438e3e85af0b5c77f4a87a5422a1a468c09711a12e0e1ba83c50751264e1b6899296ff06bc6434a95952a354258ec78d075122de0d488b6962f32740d78d72962b35dc0d78ca0950f47dc062809f0fd1168e2d1838c949f045c9694a49a11a1162511c67d16fd288607581d091a303e451146fd8dfa3d92346c16711a117de2fb868c8ed305bc3b4489d8a1e2272437c04910dd27ce0af9268889b0414226482f82ce3442362c3e1105d15262a486c4892b19dc1714417922e105a1fdc3fb092924b6017892c8ee7446c3b9443984a210e2348c691149d26c630d89b093df02cc5ee4947851a07a249bc08d178e20d2486c24d03d12406892938909b5199e02b84c70ccd19a66588d871a02375433487ec90a301f44f748158996072a406cc11036a32da403cf1f128e3a823f9c0970f611df618e831b1b491ba606690bb09f51b5607a8ea68d533d1c7ac8eb48bf72ed44f58505140d15b636a8799036a1f3a2aacd89036a32ca177c2ef0aa9084e64f821281c72c5407142dd994618e465742bb8efa102c2068ec68573059c09a41e785760ae404641e183c20b740f3829481bb092406e451588521aa2109cc29036635d20ffc5fb0fe607fc62281b51a2907fe0d681ab183d03860708c5b1a59038661581af0362328a06ec1ff042502fe06e817f017e18bc07084ee89072a1c72a8cb1034a37fa13dd22f22063d82071cb1d162d02fe05f827b0c6a038a13dc0dd02fe480c95b8e7301ba05fc975827a889b4b54932427b81ba05fc27783e322ba18d405f90531cda395c72587cf18de113412d8a2126a622dc0d2825b20a6435411392c51b420d144038d0304f5113606e817f017e18d48298e6d22ba2034291921b1b360b8a21ad3630b790ffe5c18f2281bb02fc9ae80bf01ba0ffc22685230869113686a91491c162e3a21ac3ff02f2457421a80bf07fe05e4374443587fe05e48ae80bf0a720ffc06e810502f24b540ab43ff817e18d4071843501ba02fc82983ff089a205433a92771891113606e83ff0a3e10d48ec80bf20a6392c28084dd089a1454241444d81ba214422644838ec627ca226c63507fe147c21a8937017e414c7368413121a15b47a443ff926e037405f9053090629241f389011c96113422783ff276e0312480c0bf01ba24dc241843520a629241f38be3102a18bc33a927712020ffc0624be394920f9c05f80dd126e120c31a848b083641543734a49926e02fc29c43318662387249bc0dd020a060c21a81d68ec731745248936886b037405f876321aa10d40e54b439ada06c471b47638a4602fc0c187630a5a1ba627783e320721ba248ec0ef01f6337a3b1c0dd26d21d8c06e81c510a339cc8fb47638a46037408288a9018a00ac47b4483821214e221ad35d242d03762418179017e03748ae84ef07c610d43744483890618d405f80e28907037428780bf01ba18d48298e6d0906214448e853908e6414c3b1448390a202fc06e850f21aa14e42398483146d247655e851f107b)) (q (ReplayFast.packedGroup 6 0x18e47a9442f95d622aa1d7cd511c3a06c475841ff8bba426a0c3c2e51d15047668781a31b19028e19f834f023a12c40ff80a3021614bc0de844709a6015c0c38f5f23be2bd45fd8c2f27121bc41b084fc830f14a4051c0a303fe0d3c08e86590962061c35c86f10a6a13ac276937d0581061e05181ff023a12c408391df23ed028e0ff834f023a193c32a86590c8a12c425a842f0de2148405180531ed6070c3468c17033613cc5fd83610bd6309444d86c90b0e1af435b865f158622ca051c5210962134c02b834f0de210bc0ff811d0c9e195432c8645096a172c5cf818701461b242c3823f09e64acc5fd85eb2712086c612889b169e1af42ab8a4109ce2b6c25387bb009a23ac81740a380ae0d84160836703962dac1d782bd0145197e11f88828b974b5c0ff442f83fe0474083850f23ed07fe25881910a52197c1a7811d0c9e1914258842f169207fc5ac836706c20af429085cb00a6072441b8a230145172e0e284d314e6028a217c34f023a071c029864f0c8a10bc33785ca885f041c217465f9ed6071a2f2ce49063a0c6c6cf442f885e44520f0c735008504761a786f1023904f6868814301024ec208ec13d069e12c47b88f5f03222bd4201819506c2078435c8447037a14bc29881d303aa0cfc2698671023a13f637e869d043507861b085e50bb6477c24984fd185e4bbc6188b1303c20214041865f1176170c34f8efe8edb38143be8db88dfb354c63c81b51d7d171e0d981b118191176084845c84ef2fec3b686fc827b144409e85c725ae2ff40cd8b8106c20cfc294827697030d848fb8c8f25be099c70f836d1d05171e28885c68feb124c26987f509a9171e25887e90806100461e834f1702014c0a88f6b006a14a45a485c706c12e063f484930a42149426984d51702197a3fac6b30fe930f65fe93690a52072261dcd0b064a35025fed2b309612f2e3f48bfb185d2d9e0b48b6697031acc1ef87f495b7319c6a181af1c0d20be4178ada96cf058c6864b4f91361adc364434f89620d3c57a813d0d050d3e09e85110de50a4e13f82930bd508361a78bfd041919c6336867109a92ac62218cc687273ce46bc84a71e1d0b2e6c28f4d094e3c6210dc32b06662ac20fdc2cb03f606b40d58c2283f7311c0da8d1883ef07dc10d81e8823b015c9c483d906ee39747ea839b072616d40fd811c9603131c85043ff87fe10fc2218cf495b7366465081651a0d29ee35b88b28aaf29ec56d8f3b07a23c32139c55704e5000e01c80370006052460d4aed992216143ac4aeb95d630b40d28d1c95d706bc0d18c4a94f70f4c575468d8d1a29ec576446d9d1e11b2547ca8f1c5d29de53b8d9295f3117c15b846308cd2bb6711816902da34ba575c3cd07aa3c52573c44319e52b6e1e783d71e212b561e9846920ca2a9a44dc89b1c5d2b0e026804919a52a3e5618df6800b31b40024a779a1a06bc61d4a59991637d40d28e2c948b33c4522489b9aca06bc646413d89624aa409e84b12482296209ec6ed187a04f22ddc3d30e1104f63bc84b1186e12c409e889b03863dac19f8a77096a14842928cd5003216ec5478a7b07a6138c7608ce10f6a110c7eb4a379bde354c0d18e1e91371b8c258413d867e29dc25892410d6248340e3813d039628dc7288de1010a226c2908ad385020da40db4aa787a6139a541c529032129de25886b10dd617842948f5e94b3006452c4a7194e22a0c2318a76951f006419c8ade94cb0ccc2d44a4584ba184c5e18d290bd528f677d84bf1b8910be0838af9085d23c66fd892f1ad9233638f937486a3066c1308a8f06a12246345889090e72d1c5c045ef897613046e142ef8bde0bba409cd5b190606d476f47d798ea353a3cec79d1d0d1f4e6358e0d03663a1a138c7d304e206c40d38d1884e309c46ac47d39bb638940d58d268f3b38340d88d46836f06dc6ac8e25035e32020dbc1b7036206cc611476fa3ee30c4739853a8d9331e48f98e1e8d734b5c62b467f8a22066c822467b8ef2097a313c2bd0c4e45d22bbc6c9231e461c52244b1999a097a23bc19b17622f2a233c0191621117e00c8b28827b3dac09e8081146d097e12f903b0d06097c21b86b90cf614441fe8f6f019a4c34270819922163ffc33b846726524a2c2eb8605119612c447b867f0aee322441e847703a606fc175893708be313c0fc467f85922b1c51e876f0d7d12c631980db0a220ff47b7930d09c2295447b867f0cee12c43e946b98d060d74270468380322b8a33dd16506be3fe2233c67b08ce125429b45779ce61e72270c5111ede40ac3388ada896312c49d6443784be40ec12f843715fe0adc5718511261a4014822904922160e74567819501662bcc28281430d062a9a21bc25f16062b8c56b8511003240148858acf072a2bca15bc6f1169d097e12f82b709c210dc53644e1856e2c1224cce37192a06946fd43a1a46a241a18bcabb16cd0ade12f83a1256a138421b82b714d60c5c56e8ae72392440c24c4317856e0c5c40b87c914ca126453144e18a1e416221bd16f21aa19dc6f844318d0a1ae21d0caed15c61a3c2839179102e1f2424c8b02862f3fcc44f8507158d0ade347868515bd085630d859b09c215dc10a83a11199097e15b92b5056e2c14537825f15da2b8c567868f0a0e17f436588170f5e1f2458186a509be3d847f68aa7062e) (ReplayFast.packedGroup 6 0x1bcc90680191a2225da04ec09d0a760a5c04e853b0de61de46494569803225f220bc01912f50d3e003897e813b027429d86f3069e0a142bc825e869f027416cc8750a75027604e853b05b20a141a7825f13de07b412f84930166140437988c90d624904954841715d2054437588d90bae15a458c8e170ade161c2d385df056618f43f786fb251229b22b7ce170312097c37992410a0202ac4b191f7235629b4944881b0e8a34d40dc432f939e2824518832f02620b442f8869085b307b429d86f305b2124c358856f16f20a3a2b7c09d0a761bcc16c88c9241a1b8c7d8808123ee171a16cc53b051e07b404e853b0de6140431480b317c20b6489684f109e62de437081ed0de648341c085cb0b36161c1a586c30aee185c2b78f931b7a38ea367c3810b96166c2bb4629813a14ec3798be1241a0b642e3c33f101a0e042e5859b0b8e35722e5c01914010e0600c8a0485b348340cf84f309e24da44b1928b23ee097404280830e9a390c1df822707022f0495f82d9128d12462e584910b0d170646c928910321f2c314863a892318e49c5441385224e2a17ac4130da60a1c483409d8a02165404e853b0b820bd4482801912f625f434284911215170691a849309aa134c35983df0b8a17043fa42f5813a14ec498899b01660bd4367913b122218bc1fe84b11572116c1ef899914ce3db433b92a6933314044cd80b30b2a0b4c4cc84f124063e745204999a03a15de4cc857713cf00645034999902e1f244e289bd0f3e26fa488c911050a10da488c501133616542b08999240515864f3836314b2158448889eb0aee205c3e489d50f3e275a367c1ed0b7a1b3c357830093cf2254821499ba1a226660448b8e85eb174c89d8c2b0d9e2d3a153cb2508c62cca04ec09d0a760bd44cc86f324820a9a4ccc53b069e02cc4f786f3081e4aa45ff85d72285253e201815105d90bd6142825f052f00644a742858ef21bca04ec09d0a7624c420788c907be0a5c17a920d0dc64aa414242f597b22e3c7d8429783da1ac424982970166105c5bc82f51f620d8c89c86ce852f0d9c1b082970dc5260e00c8b0e92631bcc29d49139fe22efa197c9cf065e28ba488c9e908c627da485cff30d1e1a144bd49058b5225844cd8979165a260a314ca71137e26e459689c48ac316a45078a2914062cb44f344f593da118c4fd409d8b2a0274488890b120a24245968912854f0064498409d8a761bcc064809d0ac218a427993a517ba48342de8759274e266489d8c6921be26dc27a82a68c532d2462491ab2376032c89d92cc8ac3027429d80c90de60d8c89d920d0b79027629d80c906c202740ad833f101a3b0475c8ebd1aa63aec6d883cd094e311204ec53b01920d843798b49013a203451b409d83da4b7c9ac90e30196031461786cf21ea183c04e8b8a81931bcc06482d30ac22f645bd84f1237639da2b0c1ed05a602cc3798be109e213cc4fc8e771f3a1b848dd85bd17ae1b0a064c6f30ac22f6480a833f09e603245fe86c8819303248fb825d0eb230ac31485468ac31bcc1b38c0b052f0974279819f241a16f43ac85470c1e0314370863113f21584863829698171bcc80e8bfa97fb006410d4bfb803226f24fcc1ed09e2459a4f5c9f908c627aa5ebc55d06212f2e00c897e973700645044b8193fe44bc503400380be000a333c52b0ccd0ade37682b686fb124c1be4773883231ba006c0090019199e1f3877286fb0df433343ab87920eaa5b5c1b517352c7658e86f896cf043c1f38bbc96b304440ab4b4f8a1e4baa597c24d06192c5e0118073027d2c4e0b2864895d74564188422199ae3be411043938c460e4a2c0c5810b792b6e33c831095874b144834aa78522270a54ed1a113e5192e8d588508c83190432548fd91fa0c7435c4a73993e33da520c0870b89288e9a38850939b19bc406c32b066627322e3cc85035e389a2afc55f0b8e2032433ca1710cd23c669d86d68727198c923866084170e4c31c82ca805700ac10542139992084c69581b518b123ae1ea83d31ccd2336041808719f9219e65a8e5b034a380231bc8790fda219a27ec4fd1e7913861198a8881470cfc05141f787aa0f3478f41d3962e38f2051c6370146074c33f835f2055074e31b80a32082138446681d503a6028c31b8613096223ac0de85110dae3ffc986867311722a7433885e917ae0f7437281f7077523ae31b80a311dd233631b80a30962401428888bb0a724114618883c91773dac96b91a921a202243fa46b9864a39e2337ce291be606946434637999a028c25886370d7206f4337810b06c23dac0298bcb11e11ae625880a30cde18dc7b58361119a1b4a31bc6b9117619bc31b81d30962028c25a8ec51b8e35b45b387ed0e761efc47588830efa4acc64748eb821612d4291852709a63bf477b8aa718162c6a45dcb470c6f18dc0cd81c68c6f19bc45d83610962028c31b88cda566258c03f48bb86c218dc0e286c7169122ce32a868d0b223b12455cee31abe06d4643466f8cde1ae666683608cdf19bc35c81bd1ed6028c47884b10cde075435c8053037a2f2a441cf03192a06d46b6477d9bf635b40d58f028d7b10949c446b981461a76762831d1b8d1a365978e288cdf028c4284627a0ea4da431390af242d195683f8e288c9f3a4403f46458a3a23343e345cb9ac6322c0d78e2c89fb))) (q (q (ReplayFast.packedGroup 6 0xcbc28782670192149486a89b6819310048298afb0782435449c8bd91762054c24484870c462d041cb86c90cda19dc27f85db080604b4561811d019104b65088333074219ba08ec087044e0f0408e8b71139a04ec18288f8819311845e492bd137e04744e389c5019226ea08ec42f023a2dd2064c12d21a20d4c0648819102e1e6c3d783030ade127c4d4415395f6414c230915f02b2271c0a981bb138a137c6e98f5084cf143c19780050a4a0274829850104ce0edc157901305210d4668985ef14790a462078e9122be480c7d8829113ad099e80990d520a611844e389c50dce19b413389c282a7278c5088153141d047625e84bb023a328a197c0050a4a4d7404e4291982239145bf84c11629099e34285f1131a3fcc40c88170f9618fc31d8291142e166c3078357093a272a0a9c9b11419027604e89a302a612c404e8bd5160908a69a1863a82a728c404ec09d04ce08a44ad835102a508a60028525013a08a413380a3090211e42308501065e2b8c5678ad70bfa1b3440c879b1fee239c2fc8a43070644ec579432f8146066c1974267800a02741338501090211e4230897112ca25fc2fe868f1342425c40c88170f361f242fc88e7131e0e0c00391e70166269224fc5fd1fed099e13389de876f4e9420042678452001404e848108f2149424983b71176099c19f889b1d221a321dbc32f09e6208c4e482610c52169c44c4229800a027424085250a0208a425886c1130e25fc4d089650d4a137c2478fed16de30044c788170c061ebc3e482e10c3202cc4a443a1920e2dc424c4229800a0274240882c81932f8c5c0409d8a1e20bc00285250a0202741db88bb019208a440888170f9220643cd86c108c20e844b2897f12e225244d088e71122129c24f8ba10bd90ede24984610c82256c35985ca8743124c23083b70c810cbe0598493112a13fc77f85db0bd2178485e845d0742134a04ec323105e001428088d9013a028c197409d813a3fcc40c87cb0be2118446289ef163e18ec461859517aa2b8c5678ad7148621845138cc516d9231624989df08c2172c35988c491b3124c2308501076e124c46290fb159e218458148c593da28bc4d88a249137241c27f8109204921864d8880a905f143c4178915179e256a417c4b1105b14044f691871412205c34787c905b2011c51748238206437a320c965133a26844d8899683db07b4320445d83da1172361c1ed0d8520860f68b00852707b4149451583da1452402c1ed181103760f680dc8ff707b462f47ad83da459a37dc1ed17091bae0f6892487f307b41fc427d83da09f220fc1ed083d1b860f687fa8d9f07b49dd427583da09d224ac1ed09290b8e0f682e28d9307b4416468183da201233dc1ed2501191e0f689dc8c5307b44c8461783da24b22ffc1ed10c117ae0f68af68b9707b45bc444b83da112a14fc1ed053d171e0f69332825307b4094430183da0c02152c1ed05490bc60f682f08b8307b494245a783da191a266c1ed0999161e0f692788ae307b493b456583da49ea2b0c1ed233d13c60f69170893707b4914449183da3f32209c1ed1f6d0e060f685ea86f307b434040058a1e00120ddc9fd140a280c0dd8a00850b463c94485a8825f0dd41d4409d8d0a1a3c5a940058a0202741c18005025e4e2429d85690dde032411488190f36006450c895f12f22a444b342298d96242c5a5412f800a169a064c5f10bfa2582002c09d050a4e24207867b050a14ec04e9389081e03242008397010a0f945f08005025e0de41b090e3146e208454786b7070104be1b18822800b2f84200839707ca022c044808516ae1bbc28085790bfe04fc1bc849b06c60b3c7b691bb1bd200142b0863910e90326142853b0dde02749c4850109e613c455c862901924e941cb808501120f948fb90df1f62305c417828904520de41b090e3118a161c364889b184a04bc53b422986c6124443a40c983da0274142853b09e613c49c4840f0dde140455c8629019215c4209822906ce1594149863113ce21d41c085cb0be2166c2e045658a76171c43a4229a712103c0ad833f0ae2406495f82290bc9104e0f69389157218a42078571033e2de4169912d0dc24a2c20986c30c2e159418891ab0ee2037c3674413a0320b2420983228c5307b49c4840f0c5215e49018b79033e020435786e101be44b42df86cf9fd61b3c43a45778eb22af2142c2850d0614ea142c09d271214ec2bb80a30962066c1428fe709a62d5c2008603129d0de61bc93a50d234e7c1ce437986f22d5a248d28b274a0e5c042808b07ca0b3c2484655901a195206ac7cd01a91006016803308022e622bcc14321a200c42bc463d87fa1eb2314d3a5240615e60448396813b02742bc86ef0a75177e4d78b6e8b4f2f2c29d45798aee14ec5e786828aef2e6c29d430389be0c0c096842e85b700645a942d9945e0a5e50484df142906ee3428ff3102e1f24360861b0b360b6c562409d813a06ec4bc80190a7506ee14b809d813a48d40dd82d90a760a1412f88c915fd06ee04e92350a7606ec142857704bd06ee04e853b246a06ec2bbc8c90de506ee29d89e7013a14ec096857703124b5c28083812512205c40d87af0f921d142b78019166206ec4ff80b5227626a22bbc53b00322f844ea456f93d2278c18189e0852f14ec20b85690d0a140448588170f92) (ReplayFast.packedGroup 6 0x3642918ead005637b408b8eb5097a004c75583d302f64344059856524ca00a402187370f261e9c39987830e721d743e88105258e4e8c2f384051d4244ec1348fbf04d6337c75286270b023adc864855105fe397a06cc0130a6603646a8817b1d6200ac6f6811700263aac75a86cd18ee04140c38ea507ba1b94190838b096a2e52190c1051d5610f42218cdf01324da483a921704b219d47ea8f7f06410e2e08b85170f8a1f1c39a87a70e3e05240358063198e11a466f840526d1061e08b83c7087e130428b87c50f8e1cd43d383a50292337c031857b26d103660098eab1d6a0364752843f0982121206cceb1005637b406c84a51d5a060c0d58b95096a1fb4399873f031d0366758815f005637b408b81ab026a1cbc3e080131d563ad4988850b098210142038ea527123a82015c0131d560fcc2198cdf123a0e84758802b030e35440af811301b231dc6478eb51932227475241878742004c9a98532805700ac90d8d50805710f41d08eb100263aac219891d19be0fcc1c58ea1009600e40af811301b231dc0828449191e00ac20e842d080a116c45085e307b20ddc72e8561045612d470a85ef24320f541028eb71cbe19bc0c3443380261944183863d0d9e0c1c229838b1d420f6400983a108664e221f9c38b1d42004c90d8d5107423ac42528ead07c613c40df86cf0ca20c1c319801507e610cc44b44f1a436354475a80131d56337c48e8c991d4a0e2c750921b1aa20e8475884a51d5a0f8c009837709e212d4058937289e3486c6a88eb519be004c7558443090b2bbc3f643a1a43635441c58ea100263aac2918eb51d5a12f41e983a119be247445787ed1d4a1cdc9c487a7080a3efa1d0ceb52436354475580ff037e1b3c328830718ee18cc21e895d0742101468b801487430f4c25e815f0072012c70a8ad5066a3e8c745438b8706486c1c5856b0a461afa1c5d21b1aa2057c0098eab074212141c586cf18ee25745b58eb10a463ad433b8eac8717004c755848507420f3466f891d08d21e943d087850e3242c41c54485887a0c1c66f84431d6903660da918b01b10e8620284090909004e29685271d6a3ab47588165097a0e8475084a3079e38cc6f690ef0026233c202840d090b323c63b43a19d6a14b475684bd0a4e3ac42428d51094a4c446f6869118ee06d41d0448589e20ddc2968ead1d6a149c086817b1cba1aac90d886b090a37b43648e3307ae48642da8eb68d573ad427883770a5a3ab425e81650a4e3ac466f921b1bda456c0d686c518ed1a462128c8e89e33ad42968ead0a4e3ac475283c909e2354490d85270ee613ea278c4bd0d2112ce9b484f120e90f9e70e85370a7213a41f3444f86ee12121f3cded022e38741d78eb107ce31dc2ec80930d550f9e95b8e1d075e37b41f38eb5089e11e4259826d06fe3a92259ce1d01d64da466f444f896610f436c826d0fe63a942278cde8db3045c0b080eb19be2c8475284c10e82004454f46cd92ba06b4049840b23b602e2364ceb1096a3ab42518ea1246a36bc29b853309a6486c35e8ded18ee1a8e0d680930ee91a4625286a28d1b02cc180467d9bda13a64c9869109d2059c3478993030a19f41d786c91bbe36bc46b87270e96074472b868c8d9302cc25a88691b5e13142658c0306f11a469788d508d1f073c29b468d81f203ac755801b19bd19f616f84e9867e264a1d7c1cf075e3ac40d38ded1d363eac4c9421fa2b215c454a402b83023a2c0ba8daf03063ab40bd8d51010e041410f8eab0a4e3ac475a84a5097a17bc3f682e50e66397c393802a843f022404381751b5e060c756817b1aa206040ae810519be24741e9821f1d4a22bc75a421f9d5a354410f84a50ad63ac421591e0843f0f4c48e80391d1636bc02d821f1cbe00ac395872f205e1efc19a84e8805727cc16f8e9b1f360a34015421f8226489c172821e8c3f06040828d510c3e37b408a81ab1d623ad4293852303ae3aac75680a302d60f4c16f867d026e38cc3928daf0e32070466f891d156119f62b593a1085600b434880ca8c3f187c3678cdf020a3ad47488eab0886247404d93a3191e10146a88fa30a4606f4756856b1b5e05ac33bc4bd1439187e0828c8f08923a6c8698fa30146187c8ef825e8cdf094c5c3453d8a7a33a476a84411d9d14f629e8ce3087e339229ec4431cfd0d5e1ab8db6800b001429e464f894a138a1bfc37f09f1190629184d3096118b6319862d1fa918fe2c38fce8c77027429b4629822612ac09a45ef953a1fb22d3c053216d15be37690d4893f4164183449d892612e43f4442f813a14d2211c59b16c5104e39080ce877b483495483bc881f108c20c8380874b03bc22083a48743059408987ed094a4c3a1abc4bf097a3b3a1a7c685220d0cbe04e832f017e1374280834f0b520a165a5804722060a121a7d013065f0cbc2808a09142a28ac51789af25110cbe48a809d1cae48ec28f91490a1e0cbc4ef8be10ede1a3418e8b7e865f05fc9018495272a32bc27f430384723992148c6090825099e5d28b51006906ee1a789a0813b144404e41979f162d7c36c41538c9e1b4a096c25f12550276002809d0a4a435449580050a4a0274096815310ba097a0a9c52521aa2174619935d2026065c74681cb0cfa05dc8c48850825b03240028525013a047686a892a81930014292809d0a02)) (q (ReplayFast.packedGroup 6 0x178480f442d8be61aec94e8bbe883b0ff452a86250d02428a203c42b08990fce164801287cf1b0c3fd43afa27e468c3588586874318fc26591488717069c93f40d1823203440ab437f90fa04d2198c3c720ed0c8617f92c2851b49d4663421fa486293a0c5c1dd20dd036616f85ee819703341bf40bd85be028a05cc11924c9004e0098daf017a057406c8ead02d6354408c81570172032c0c840d9817a004c6d780d91c3a05b40b38e8b1aa2046406880bd01b238740098daf02ce354408c815d02ad03660658ded017a01ac05c8eb1002636bc2968eab1d6a03640ea81c119be110c67d8405080e102c7508c77018a00b49da40d98172032c0c880bd02ba004c0ac8dae819702f40ae80131b5e032c06c8e1c8197032c0098daf024202f405c816d02ce1a3c7458d5101a3132c26285c08197004c6d780b90ef613a470e40bd8172032c70e867d031603440658e1d01720ebc05e81ef19be06240e541ef81d630fc51040bd817202f475680d11d6a06240658e1d075e004c6d7818b0396337c04b8a21088a1d24752873d24da04440c641cb82061ba20c5c0b9031206440098daf017202f4756817900a6055c01788f681a302e429c80cb8172004c6d780cb01a2052e0de819081a302f475680131b5e034491b8dec81a3032c05c8ea8819702f47568eb50a5a3aac0098daf01723ac43bd8ded019635440d581150296070466f891d012e110c32e80d08197004c9628dae817b004c6d780bd1aa24b1406580b9002636bc05e8d51120606420c3c3e911c902f626e80b90a6e02f405c8eb109ba004c6d7805317f23adc1eb8187096a4c746f68121037a43f20c3c0b91d62004c6d7877b1bda06ac7e181150e4a1cf42e481c1030d02f605c8eb1017a3f0c6f680cb002600ac6d740cb8172437205ec4dd017214dc74580cb18ee02e475884a50e5e1efc2d88eb70e561d6c0098daf02ea04140c580bd07d22cdc472822b049a39bc72f804d05ca4c5498581ef0a9e3a84134842523b9062e74580cb18ee004c6d780b91d62129439787bf0f821c9439e80670c9e12d43bd8ded0356045405c8eb10a1610149b481879bba337a065c0b91d62129439787bf0b621c9c3a587c10e561d6c0098daf017a032c03380f101d2193c70e8cdf096a07046308eb509763a92065ceb707d202e475881b5002636bc0e88e1d02ea043459b88e5049a39bc72f850b0a1a0b9498a840d0bed02f626e85330173004c6d780b91d5a148c28f92351c3a3ad47558d51030e032c198818b19be110c05e84c91d4a0f1c1d287c70a2d062e0e1821e8197061c05c8ead0a4638740098daf246a35440b3851f1d5603e475a81d10e921d3c3c687a7019613ac2648ea5087e1c44412934f10523a820c3c4b5019702e475685230a3e3aac0098daf246a354405e8cdf26ce0cc470e80f902ce07443a590730a3e3aac2918e1d002636bc02984010d8e143c9da8ea2817b387475a80131b5e05e405e936d1bd902f60b381a311a102e60098daf00a6137404e85271d6a02f425a84bb1d4a4b140098daf0ef637b475583d31d6a05d426e8d51007205ac08a818718ee04142e3805b19be24742218cc719f61c7420287290e0e032c11580b91cba15ac09a41878072004c6d7877b1bda3ad4755817512ba06a40a581d50382016c66f8443198e4dec38e8ea10e0e08ac72e414b8026468c6d740bd802636bc02984dd013a05d405e80d9837a3ec205ec0131b5e014c26e809d0a4e02f463b8eab1d6a004c6d7817501b2337c07f81c103ad03662218644817b37b40098daf00a6137404e85271d563ad42e38cdf123a110c04b80d10e461ddc28e40b99aa2187c01c816b1d163a6c1468c4d0e0d00ae09081bd227d004e0a3801307ce00ac755851f1d6a3ab425e809d00a2169c0e5884e805702e4015801307ce2c5c04e40b98172337c01580131c3a4d4c0bf8eb51bda110c8e784b509822e5475240b98056004c70e80f907ce014405c90750ae24da407e809d235210ac9a9817f06a63a8475a8ded017a097c0a5826d04561b9475240bd80260f9c05c802b26d210ac750803d00a202748d480b3262e1244088817f01fa38740b084b509d6131c0a493511d4a1cdc115889281730144015801307ce31dc05c80bd196d02e6028802b0026387407c846102c207443a5907301b24e1c05c8ea1080a4e247528eb50a7609b49a98dec81b3004c1f380931bda02f69a9809c8057004c70e80f907ce14040b08bd1179a3544089802b18ee2a540e88fd10e921d2c3a787190e6241cc39387830f4e4b4c46b848f0d5a0b443b386970e161fbc3d580cf19be014404e84dd095a0f34204814b270e02f43a98471002217d42d19008805735440158ead00263ad470e80d9096a1304752836b1d1606145ca40d980263ad423087ed0e761ddc06c8cdf0886145a06cd12926d100ae009846109ba14ea009c0131d5600ac6f6811701b2148c75a8ead097a0f4c87780430e661cdc39f871f030e35442b5818b18ee4e8c21580992712384a0c5c117012606a40c5418781b2148c7568eb5097a00ac6f6811700861cdc38f80131d5605ec58b818718ee257419080ff1562337a190c3d302ca012c25e80430e62497411587370f4e1f4419084091d4239748198ea51d6e10fc2cf83aa864308ac9a784711d4a16ac5c38eb6830f) (q (ReplayFast.packedGroup 6 0x25f44ba930d0d0a230c490939f128a2d8c2cd920d12ed0e5611482d5072a171c1f989b100322cac82980bf14ba26021f9c5691656261405f8a5c872b140c2b48b2b20a626544c2433b867618741ca92cf12fa20647b1433b8b421a1c1f8855312fa44bc7f8833a85ab40ec4d082d5045216c47c583f285ab40ec16a822913421a641f9c98f072a25fa16ac51105aa40ec4d042d5845216c436b861305aa256c48d90d507e50b562d8910b06b20b5447987f10f922cc481d898e85ab1b5c309910b05aa24642d086a708590b564a982d5116108a64b6822912de25342c585b12081162e114896f129a162c2e3891f0c021fc43e48b3112d2182c2d886650b71162e2c58970845325c4114858b8b1624ac357916e845317242e3896d0d0a17cc11445c992da25c42cd920d12d5171e23185c70032259a2e3c463023a25c22e0c1bd0dc516e64a1891f0d2a43944b445b18dda2f2a2d3c4a5036a09522d1c1171179167e293809c800b46a45a380048adf1a243458687155d010605a80408ad7148c1974327864e24ac12f89b6864f0c9c536903b14dd15960e0842e864f298c53786b1150a298400c86b114d61594534868520a6202c1938ff30a022caa193ca6b0aca29a42cd861d0d0a206440b87dd0f92124c1934565a52e29ba1f9c635056a0fca0a0c19f02810bbe30e82ee8ac315842b280a3207628222b2d03b12fd15862a880b3164645943768ae28aa32c44563877913c11536342870120b514de19f8e4f2475144e249819109fe147c60f450d93422674578898e8a1705e41a844fb8a4a14a4290842e89e32454093c90900320472010c021024d095e010825689d3008431d400580420012217c021085d1276010849c84cf008413343b780420eda197c021065d032601080c8813b008404e44018042100225cc021189112160108b6688ff0084442420d8042083213bc02104ed11de010847685d70084175447b804216e2235c02117a9098e010826288a700847f442d780420b5a15fc021057d0b0e01082c28583008416041e78042079a21cc021126d10de010869287ff008447d43ef804211ea1aec0211471029e01080a686a300845be434d804241e21a3c02114bd0c3e010888885db008421c42cd804212e2162c02117c1073601088f6838b008417641a1804211fa0cbc021179105060108bc0818700845de408d804211aa03bc021127d01d60108bb880e70084819407180422eb202bc0210fcd01560108ba880a700845d2405180422e8a01ac0211f8d009e0108034804b0234010c07500a21bb402880270042142c0398071004a215405f910e80a3014c02a8027109e028c02880570042116403a843706b24c9443b402580aa028c03a835d00a2015c0108459004e009421b8359032d014e29b8055014601d40288057004211640138053086e01dc1ac835080ef009c4544075804e0154039807100ea01dc2a88055004e014402b802108b2142c039807100ea01dc2e781a10282213c46e80a3086e0d3473583ff225a0b340618cdc83430154013805100ae008422c8849086e0d3443841418282009c05f85cf0042015c02881a110b6214c28683a30682071479284630a1e211a0e2c02100ae01441f784bd0909068602a802700a2015c01084590ef210da0a0c50b00aa215401384b08187142c278402780ae014c269802701862124010805500ae014442592b30ec6211c29085050681030e01082c4804f245c2d3866b0b4e009c2918af4804f014402981c500aa2c5c2d3805700421164051850b00e60094013807500ee0d1495984930a9a0e5c26d87630cf21acc29086f3061e0c442e2922b0da2430a011c2d31595008601081cd09f6008c274851f0b4d008e010852d0b4d008603980710aca075c2b58565039a015403980710046008403a8513034218ac0a0884508a615841ad83470656030c0db45138ad60734285807100ee0334289848a8ad714440e64565839a0154051825f1d9a149431541cd80e601d40388077039a218c0e6885b0aca11842e788530c3617c442c859b255a4caa2b2c50b10aa07362b281cc82a7054c5a145658a16015403880770336097c2d392b30926147c7b7848a8ac3015c02984d306a2213a2a8c4b110c5142e285807300e2075c28592b500aa015c02880530962134c854852d0a5e1d8c45f454d9092066c451450b8a164ad42a6819b1159153695a853780e601d4038807710c5142e95a807300e201d403b850b10c5143602a85071095142e0288053038913ee29585a689e3219443f44538a56114a274c53708a701c422986d71196199a262ce7d095b0c7c762445380e601dc2294491863e3a021a6c7e5069a17fa242cae71e41114e45c84ee87ff237c2cd88e287df015c02880531b92110c66040559082015441d856f125501564208055256a20ca02ac92b10721a142e788310b362c24413861b00aa0144318903d05661532093c12712e606821a0c3ff12510ba6199832b20a1085695482150ef212c44aa425781662f1c1bc42158ef2095c2f886c10c5e0ba44058341254e490435084b1042a255a1a0c77914c6006484484b112550ba63bc86af20a645bc68a42578ef229b43bc92410962256210ac2150fb61fc406d834105d2095c7bb43418a82186c2cd82150fb21f6c1a087f107de3f72219c4fb09f2) (ReplayFast.packedGroup 6 0xf3c25382cf0f061e2c3db872f09c6493425a815b1755002601f915900362fa40048bc50a8214fc1b68175234644fc00f87cd0eb601145f8823d07aa18e42d64045805200bc0188b9d008a2f4c21b823b03e63f645d9401f807e0db489f8029005e00c48d18175009a2eac8ac8b9d0e56053c5f8804517a610dc7ec8bb324fa007c0d58b8927462fb2022c49726b2011417886b30b11053e395803f06da468c0268bab22b22e7401c8009178a006c5f480fb047a058c5f58fc302732fb42948bf4809b00fc8ac8b9d007200245e2801b17d203ec02c802b21fe48dc0ad8baf17a62fac25a823b07a604e43de87bb0eba1f0c449902f03e60b545f3804d17662fc40c58bba807f00245e2803f0056053a01fcbef1756006c5f4803f17d60f4c0b78be7048e07045c984430b1e33ea123c01b007e10ba0b7c01b17d200fc5f583d300122f1407d8543087e12ec1468565172500fe1b6801b17d215142a18541005607045d58bef17262944024809717ce42141d8871b0222046437b80391739006e01f8beb003605762968bae80370f2c1c08be7009e00245e280f7007e2fac0bc805900720cdc0e887490f1a1c345f7801b02ae4db41c3803117561b140498b88803705e42a18541096a05741d483ad17e201b4222816f17262eec123801a870300fc5f584c9160d0dbe2a1854107922c721b6cbaf00120db45e241e386ee15f492b906f0b0a078c85e838082df15142a08216807f00245e2803f029f0db45d740dd86de2f4a01fc3e100122f1402c85450a8605d459b802b021a08ac5d5803f234644fc8ac84b5005204440918b9d007203745e9835d172e2fc45dd83d7009a053c5c980ed012e203a0a7c54510da1d945f340dd973a08ac2a0853f01ba2fc4126818717660fcc5dd40dd973a00a425a8bab07c2150c2a083d705aa1f7c3f0878d0e4e1d5c1d48fc303e62f9c5f68bb30c2e108468d403f80562eac115817500122f142a2854103822e4c07693070e3a1d843c88217177609146318bd305aa2fc2004c16f07c2043c01f8bd300122ebc0ba8ee906362eea004c16f007e2f4c00492c5173a0cdc06e8beb0a16382c115824917562ecc93e91ef03e503760b7803f17a600249628b9d066e073c06e8bed094a053c5d98bf50cb2103c3e182d524162fc2207d2c5173a01643a8872d14423f0c5c98bab07cb070c0ad414f846e07cc8f78e9681bb137404e400982de00fc5e983e101ba00245f540dd821e05e428580751dd208ac1248bf117760f945d9403f849e00fa004c16f07c2105c5ce84b5039e002409c83d717e201d40a780dc8273137402c864f04a103761948b9d027205bc02c806d07922f9c1bb857d24ae03745d981f30eae1d2c51087730d022e4a06ec3770afa158c92a841901b9002626e816f07c2105c5ce84b50f7a1ed43ae87c30f1a0b545f880750cae002403683c903e62f9c5d983770afa49549a4840e80132e7409c81cf02de150c2a08009075201940788be703e62e241bb8e691765105e25a810f00b205cc2298075004a3ba45e98bf1045609245dd8bb307ca2fac06ac6b707ae035416a43cba46a2e7219bc1af034606c45c48bab1d222fb209cd235173a06bc0d181b117122eac5f68107149500265f58059173a094401c84a50c9e45dc3db87bb00121c9c81783370271094604e8bec82df05bc128842e870f15142a1815702221bd41c3425182de2ebc2a58bd317d205e41f183cb17e2094469280731726041c5c484ef0a8612d42648bef17ce36449398824879705e407c80590a8a150c11f83d507962ecc124802511da041c5c98b89009200dc92e809102c62d6437a43cb847e00ec0b18e0b258a2eac5ce81f323de222a0b7c54b17a6150429f83cb17d60f8c1a3807102de2fc432f824917762ecc1f292c5173a0fce172875487cb00ec2a0853f02ba058c56487948797042c0ba854b17a62fa42a2854107963ba40128bbb045609445f882d5243e1f7a1e5c54307ca0f645f88be705aa1f7c3c6913517dd00fe1f0810f007d0e863ab90730a7e1af49c48b89080a003a19dc3cf059d07ce2a2853f05ca07ca16ac5410a7e1adc11f83d70b5d0b3e2a1853f094e0e3a0b7c24300e1058e2648be7009e01640ae83cb2429058607c80f717d22f14121835082bb150c2a084b509922f9c1e583a880d708bc1198bc5068e2fc2034c5430a7e3b0c02fc52d17d1016602c8baf02c22e9c0b38b9d02da2f4c0b78beb02ba034202cc05900562e9c0af921b17390166031806b0a862eac02c8bd302e205a40b18beb173a2e9c8ac92c517de070425a84c917262f9c222828c80b32eac0348b9d067e057c5d3816b17d60454031805f00b215142a180b3074207045c980970dee1c6c983406980d6150c2a080690f1e0b3c5d392c51ed612d405982f3075213345f342cf82ca2fac2978bf480d301a43ab92d10a8a14fc16f82ff03e62eca14ac7d5059d079e8d989228183079c12c8615121e0a5406082030049047616a811d134604744bf811d13421a1431a82290c3a171c2f984050a1a291c5b788190f36239c1c188c3124e44ec003411d867613ec08e43958be6244c5b7433b86760b544cf833b0452171c20283950a062dbc40c879b15220e0c20b86351e8610cc595915f017e480c52d439592f60cee2e3822905aa0cec30e8405072a))))) (q (q (q (ReplayFast.packedGroup 6 0x150c37b806b0e6610f4220814917ce12d488e40dd80d22e7404b80ada4362eaa034c06917dd01ae2a28543116901a60048ba702260f4c25e90ef094a04e202fc1cf09ba10ba00fc5430a8212fc1d4401b8a8614fc00d801f17d60f3c19d838d071e2e7420284a317da017c5f484091712113404e405f803e2fac29f854300360f3c1c784a3009b167c5f6403da4c6490c035401f807a2fa400f815c808b2f4c0f98bb2803f00f45f48009174e007c5ce81130036150c29f851f17da12ac7498067071d00f62a1853f0036007c5ce8ec309562fb42908bf4803f006c02c85430a7e05fc00f8bf107a20e342028045175e00f45e9803f17d2102407c8b89027e46a417185d3005e00a416f82ff04d203147398bb3045a020c3598225177500f600f8bf1047e01145d7853f0a86006c1e8838d080a05fc01e8009174e012c2a29353027e12545d58111009a2fa4204887b17121bdc9b480971725013628f84f8808b14fc2a1801b003e2fc41e8838d080a11345c4840900bd007e022804d17ce14fc2a1801b003e0e34202817f08122e249018bab26d22e4c6989394809b05fc90782e2803f01b41e683c517d22f9c00f80ad175d007e0bf8075178a007c5c98a3501b9007e0bf83eb00122e9c03485450a8204245c4801f1776104c10b401f8b0a007c23e8758803f421c019906e80371e043c587190e5e006c5d7801f07860f3c1e683d117d62fa45f8804d173a04bc08181091726033c5c4412f80122e9c0bf8069861e239403440af863e2eea026c009174e0cdc46b82df065611445e9401f80362ebc0048ba7003e2fac0978b9d02fe02bc07b80f902c22f145f48bbb090a0132057c12f173a00f43c5801f17d600245d3804b00b201bc0578bc5047608bc11e823517a62eec5f88bb317220bfc96f40af80122e9c02580590f1600f4037822b003e2fac0978b9d02fe1e0c1a88be9015e2e4c47683eb17e2084411c8bbb17660a8466b40af803e2fac0978b9d02fe006c5d787850e261e043c6803d029e2f9c0578107171216949a98baa829f150c2a08162825f00f43c5801f17d61e04398878d00122e9c02580590a8a150c2a081130dea1fb425a814f00de04bc0958b93178a02445c4810702b62f4c24280c317d20f745f3816388820e9a0adc009063a2e9a0a7c01b175e1e2c39787890eba00245d3805900ca03dc07880f9178a2e245f48337090a235c3148bd305be2fb40f9842718ba2eca097c009174e1fb425a804b00b201bc0958bc5020200245d3831d064a2f4c5dd82a11722335c5f88239176504ae11d823d17a64e745f8401f80362ebc3c5872f00122e9c26e801f173a044c253814f0571007e0048ba7003e05f418e8bd280d712fc5c1401f8f02006c5d7801f00d5036e25e8bee80d7480c5d5401f8e6200245d3876917dd006e01e80ad003e01ac5f584a7173a05ec9018b4700362eaa035c0ad0f0a1c4c3c58781007a00245d3804b00b215142a1852d17d2036c073810b01fe04140378bc517262e24035823b046a496c0488bbb17a62ecc13486f50642044c5ce40db8a5a2fa40c180ad0f021e3401e8009174e02bc5f3826b17dd02be3c5878900122e9c02580590a8214fc1ee86e5045601bc07780fb17262f146928ee9018609245f88bbb17a62b245d940ad80122e9c1e783cd07a22fac5f48bf1030604340c3847f00d32eec026c31f17a5007e3c5872f0f061e8c3c0878d007a00245d3804b0a8a150c2a0801f173a044c12a89f30dea0b7c04780a3009a2eac0348b89012202bc0568b93060e10f41d38be710da11a45f44069803e1e2c3978009174e2e7412a8543007a1e04025854502261bd44f982df014601345d580590d9e11245c98f9503022f4c1728bb305062f1411d80ed00dd01365ce8009031206a404b8b8902562e4a00fc7810e6200f40048ba7009601642a2854302f64994088811b0dea2eac04b8b9301fe05245f784c1063a0c9425e8be717a62eec5f582450dc9006e16f87810f121d740048ba7009615142a1853f022e1bd404b809317262e2483a826903ea2ecc18e82ff17a5002600d800901722e72004c01b00562eac0048be5007a15142a18115003e07045c98049012e1bd43c0833b17d601a4255852317d9007e00d800917ca01642a091a3096a007c3c787b717062f9c2648beb079e129c271401f803600ac5d5811500122f9401e85450a8614fc3c1833b17d613245f3804f078a1bdc1c68097012610145c988871711006e0978bab17de006c5ce92c501b612d400f8be68037006c0978bab03862e4c0048be5009a2fac1e78baf00b20b3c3c1874b1442053e19b842e825f00245f2804d17d60f3c5d7812f173a129c167923d249904be0048be5009a2fac1e785430a8214fc96284b501b62f9c097878f0f060e3c251825081b74b145d78f6b01661334179836b17a501365f78179009a4db45d58baf258a2e740d18157022200c400d800917ca01640a78be711b60f7421e81ef1726036c0c983bd14dd053e02c85430a8214fc1e2837f09562fb428f8be9055210fc97e8748809b00245f28541096a13245f78be7078a04bc3bf87c50a2e2f9c21f804597d200fe2958bf4803f00245f283c50a8204bc3bf87c50036070c5c984450a39006e5d79159173a006c5f592371756068c278401ba2b22e740048be500b2) (ReplayFast.packedGroup 6 0x3bdc64a80f5006e06040b58a8909c239f4022803f9bf600d401f40458e2a1c7c64a892f00c21ffc13482c719dd00fe2bf81bf26ea33ba01ac43d08820c1c677400b8f0e1c5407a8d6d07860f741ec8efd1dda24ec0b584090fc60e4403d80bb0a9e002c134930b1f8208cc73e401b87860f741f18ef31dda0dd420487fc801f0c541c1824902160d1c77e801b1ada24ec0078ec5030219bc77985830b0e371c25f80d90679006e1a38efd021609240bd8119023623d403a8dc71bf624cc7798ef7054212fc55b8cee801f0d1c77e817106520f3c0888029006207747e98383049235b421b893b2586083c134828304ea153c64a800f1dee006c206801f8a4e3c0a00dc3910f0a1e2c389872f124604d467780a3217d003e64a8d6d062a10240078dfb0b0604a2007c6d523f500262129368800300d45f580db00122e9c00f8b9d0226003c000801b17ca012c2a2854300861ccc37b803f011e36ac5c4403f806a2fac0048ba7003e2e7400087270b4e013200fc01f006b00fc000401f8002006c5f28beb003e2e2401a8bed261200c4932809c803f036c000801b17ca00245d384250d7a11346188be7175e2eac1e4821f003d00d601a8bb3008a00d45d9801b17ca00245d38bd300b22fc48ff856300660dec17b8b7706f2160c057405981b6016406a405fa3fe00c41fc404585fe4b4201ac01b17ca00041f08035046a08dc5e28bd3021e114a01ac0db000200245d38059006a2fc41eb80d517a601143a78bf50a6217645d74045801e006c5f2800107c200245d3804b00b240bc40f80e708a62f1201ac00100362f940048ba7006a2f4c0228baf021a05ec63180ae808b036c007800100362f940048ba700960164078836f17ce0c7c0f18bba806b036c007801b17ca00041f08009174e012c02c817d08fe0c3c03a8baf01ce2f140d9836f03a22f9c1d0874a801f006c5f2800100722e7401d8bb3006e2e240078beb021210942a0824107c200245d386bd152e31cc8368be7006a135c5f884bf17a61adc470400f82120f840bf8a970049000600d8be50a8200045f583e3001e00e41208b9d02fe0b8c00bc6b309dd003e5f4800f175e03e40008beb00362f940048ba700b2150c02f8b8917de005c5ce8113035e07443a4874b0e9e1e3439887570f4e2a049698be7096a011200bc069002d017e5f4800f175e005c00d8be500be03f45258bed00022fac9a98b9d036200245d3811301f2016415487490e961d3c39887570f4e4b4c25a80ad17ce01161bb911d271210f420287530ba201b45f891ff273a011202fc017001e2ebc5f48009174e2e4c0348b9d022601ac0488b8900be2fb40d8807880bf2fa400d8be500122e9c215938917ce017c2608bee80f300245d38113001e2ebc5c98be900362f940008beb07c6016415487490f1a1cc496984b5016201e45f340b1878e053a03cc0b1223901a6000935317d5005e5f48009174e2eac08b80171726025c0354017801e2ebc0048ba717562fa407c801b17ca016400b808f01262e2407e806900f20e2c15484b50e921d7c0568be7223a2fbc21e851a815b2fa40078baf00b20aa43a4878d01f2006c5f2800117d60f8c0048ba70096150c2a083c706620e9c115812b087a336c5e29217030a0a842f24079803602b45f24069803603745f24017801e2ebc0048ba7022e006c5f2804b0a8a150c00b874300d22e2407e809900f203760d380ada7422fb203cc0090f622e9a034c1a50319003e00d8be500022fac1f18be900122e9c02580590a8a150c0c1800f1756045c0348b89006e03d404986f70dea1c3c0568b9301fe009411580790e062e741e393ab0b1e2f9a056c009174e045c03540798a8615140048ba7001e2eac08b8069171200dc02580930dee2fa407a801b17ca00045f583e300b2020c1158703025e0f545f8406980022fac0c1801b17ca0f8c082834d00d22e740a28fbb00f20b8c1ae928c80d3006c5f2800117d6148c5f683e3069a003c5d580690356006c5f2800117d60f8c5f48009174e01645f787ed00be456c39d8be717261ddc1bb92190a2e10f49b992171faa130c263862d0b6a08742c640698306006c5f283e32785003e00d8be500022fac1f18009174e003c25a852317de13045f392192712447430680b10d9e4e4a007c009174e006c5f2800117d6486c5ce811300722fa402585450a861fb439987370dee148c02f8be724324e24306800f00d22e249c98091060e2e4a034c01b17ca00045f5921b173a00e41f18be900122e9c0258059069a1b3c1158b9301de40ba007c01b17ca00245d38be900022fac90d8b9d00be2f9c9c4840506ee1fb439990730e721d742a2853f00da0f545f8834723fe2f145d981f1001e09a42248b8880bf150c2a08acc8003017c5d78be900d22e740048ba70002045c056400197d2017c5d78069173a05ec1e9801b17ca00245d3804b00b203745c980ff01b6010c08187370e6200043c9921b003e2eac5f380931cba48645c4822b028a46bc03c82ed1789040e0bd801b17ca00245d3804b0a8a150c02187330e6e1bdc3c9803b006e007c5d98103171103765f4805f175e01a45ce817b07a6006c5f28009174e0374035803b006e2ecc5c4810501b6010c39b83a502073eec1ec8be681b7002406d8ba680d703bc00d8be500122e9c02580590a8a)) (q (ReplayFast.packedGroup 6 0x7843d2400f80ca3bf41e9803b1b8e01ac6fd8117005205ec7828ccb0b46010c2d5873724ca3c1c3d3800f0cde4d3c779406388c214ca018c0292436018c776806f1dfa0f3c01d8dc7096a00a40bd8dfb022e3c1426980430e6e1e9c71985a30946023c78186b10a4e49945a38ef700620294082841f089a179c20283531f7e33bc53784b3018248848dd8b1a814b00a40378efd096a00ec6e38dfb022e3c14021816500c63bb41e78e3309463c0c2938ef724ca1cc40bd804b192a49741158345001d023e014817b0d1a4342037c2e30052018c77684b50076371c2638f051de614b41ba8ef7150210fc3bf87c50a2d018e25a80290076371c037921b1bf6045c2968ef71e0a023c2638ef3087e145c3e287c70efe1cd43d3882502920dcc03193b5080a4d3a047c2e300dd01e690d8dfa80df00ec2698377005201bc64a84070d8a14ca037c03b0ce2134c77e84b5005205ec6e3921b271237ec202811700861cdc3d386a31e06149c77b830107a603d423486b311a901ae90d8028809b08f411c82331d36399473e8283064100a6274817f0076371c71b8f0500be00a425a813f26a60b8c01881111bf6131c969838b24fe3bcc39b8f0309321e4c28f924b1dee3bb421f871080533c142748e3700be05fc01d8dc71c6e04fc9a982e3006200a40888dfb00d63bcc13684c1009a12649698f030fd61cdc9258ef70f2609ac776406b87ba005c551404f8076371c9ce8fa5098900ee05c804f00c200ec71b817900f24b140ab8d6d02223f4407c80f71dee3a6c24288a4809f01bc77e8309007638dc02f806f1dfa01e40bc806100d63bcc027808f1dee0f1c9628e0b02ae02946b68dfb006207443a9803903de1d243a7840520ee33bc3c687a7276a08ac2378eed06ea10241d38c950b3a336c1f58f06811f00ec71b805f00de3bf428f80a500de3bf403c8061007638dc0e887490e7a4b14705808e80f3018401d8e0b00f101be01d84dd09d1017e078805f1929018625a806b007638dc0308ef70a7603e42648ef3009e0f1c0568d6d0072059c0588e1500de10143cb80ae816300ec030853b09d605e41158025007638dc0568d6d02ce018429d84c91de63bdc25a80b100fe041c62d40b1878e01ac01d8e3705521d4c3a484050f1a02be38893831dda0dcc9da40ad80c200ec29d84cb05c5018601d84e9007638dc030851f1e0600ec0bc80af096a029405640af9c6e01340a940a582f200ec71b816d02ce3b140688d6c80c303dc07880eb014a3a6c64a8cef08e60182056c06b007638dc78281d11fae1d22035c03b1c6e3c1421e92351ada059c03580af02a6029405c84c90a3e02c477980ad088a0744677874903861cf404740b9807613a2058c0af00d610f478284c90a3e3bcc2228cef1046072a035c43d00763c1403584e902aa02c40188ef726e610fc77940b1a46a00ec0a984f100d700ec21e8f0500d6070c6778443088a3bdc77983db077213a428f930c80d700ec71b92351ada059c21e8dfb0da6045405780a503a23f443a4873d00d6023e6b68dfb022a00ec3698f0309563bb40c6808f012636ac64a40af807610f47828ef70a7610fc05740ada46a35b421e803b1c6e3c1426480b11de633bc21f81c31dee37ec3698d97014b03dc07880eb1d3632546779369242e106c214829e807702e40638d6d007602940de8dfb125e041454340a5807635b40ba81d7020a24bc056403b8176031c25a8efd01aa3bdc1e98d6d005637ec08a9177127614cc01d8c9508564e2406e84f0807702ec06384b51dfa035477b83d31e0a35b40158dfb022a45dc49d816b007203d406d9385080a4e24779804f087e037406c87a508de029431a8ec50076016453d8e6524163c1a06ecf0501aa3bdc779843f018e02ec0e0820d08b2253206dc02b1bf6024c6b6811523b5036605d8efd01aa3bdc1e980c7096a35b40b587b909ce00ac6fd872925ce02945aa40d5815a149c75480c7a3461dec05d8f0503824b1477e8dfb19de025c06a8527018d03566fd8d6d022a3c0c3be826f1f85031e6fd8d6d022a3bf40b58cef1dee0f4c0778443198e33ec38e8723080a1ca43d4846f018e028c09a822912764e2422c40c785be454412f813281773c142968ef701761dec6fd80c7038247e467740c7a29202ee291814b227e148c090819081633c1421e8445015f236c779400f9d8a08c411d823f046e016473e8e9b1e0e39940078eec815b00ac6fd40a5a36e020c7d14091813a3c0a02ccec5046e0164732407b846e3b1203cd2350da501ae28f809c80d335b42938f0311064c6a030d19d04d2026407e80c704f20a2c732844b242e28cc15e82a11e0e12345908e7d1dda3bcc0ed80a523e2496202fc0f901ee03ac77b8e9b19de4da483a8615083609e4225829f242d01667628231047608fc73e8e9b00be3c1a01dcd6d007607ac76290ab061608dc93e882b227901360d392031bf501161298f0707aa00fe2968ef680173bdc64a80f50302042c0058f070cde0d741a38ef31dda3bf4204801b99a23c12005c7871dee325407a8057049e002c732801b1dfa46448db8dc68017325477b8057049e00fc026800a807f1e1c38a871f1dee325407a805707860604779804507c63bb42048375071a153c1258d6d275600fa022cef3049e01146b6804d85fe444a022cefd0e3e) (q (ReplayFast.packedGroup 6 0x30ec18e831b1a11002696f81d680030004004805f1c6d0026000800b19de03bc77b8067001e3bf401d8dc7001235b4089815f1996010c39d87bf0c9e007a005c00100ce039c0078efd0076371c0048d6d0226002c36780991bf6332c02187330e4e3f0c78193a1127623a2005c001192a019c07a8ef7001e3bf4004803b1b8e35b40898ccb00d10006007803b199600040078efd0076371c0048d6d0226006c877802d045600a4000801b00221e940078efd0076371c0048d6d022624ec2528f0300861cdc04e81810a4e3c1477b803119de03fc0058e5d0c8100c60078efd001235b401d8dc7115e3efc2c78ef2801746d42b88f07001608f4009402d8002006c0078efd0076371c0048d6d0226057c01c804b0df21cc4021402980761a7200dc00f1dfa00241e983cf07ae0f2477b8eed1e0e3bcc0a9847f1d8a00ec6e3831f03c639f2008c001001e3bf4004803b1b8e00441e983cf07ae0f2477b8eed1e0e3bcc0a981e308fe1312008c03b1b8e00246b6800f1dfa1ee40af8039221a139c327822b066a3c0c7629147013900060078efd0076371c0048d6d0226057c01c8bf70002006c01484a90942004477983c9005a1ca43dc910d0266139c16888010bda0cd411c909c805b003c77e80091ada006c01484a51e061e9404e800f1dfa00246b6801b00521294781802d0a4e3bda016c031005a37ea018c00f1dfa004477983c90012006c014893b0076371c6b6811302be00e40258f05009a10fc2d18cef08de010c1d587370b3640bc78391b500b100b6230800f1dfa004477983c9006a11a4237811d08b218f43284011801e3bf40048d6d003600a42528f03127600ec6e39389080a10842158ef7192a0f4c01680311bf6004438987a5012a11a4677843d060d00460078efd0076371c0048d6d02be00e43dc910d0022139a018c113275641ac021402d8012003c0148efd1ada129404840298076371c0048d671ad9006e007803b199500461158335228e3b12007c03b1b8e00246b6811302be2fdc000800f1c6e017c008801b1fa207443a4874b0e621c9c3f688d7096a123c34b82d1065a24f4762876b273a0b9c11c8f06803700a400d8ef28053003c0048f0502a63bdc03f801100da38dc02f803b1b8e35b4089815f087e130464c814919de1cdc9b487a70af5006e004800f0da601fc00883dd0036234c08380c300f6399200dc011002608bc11e82351cfa3c1c0c58e648023003c71b805f0076371c0048d6d02be00e4025801119de00a40a98ef700363c1438384430e3a034a014c00f1c6e017c01d8dc7001235b4089815f0072012c0e890770e92006c3988ef70fda147c25a8f051e0613047498ef3160e3bb2008c00f1c6e017c01d8dc7001235b4089815f0022006c77b851f02a63c1478181d11d261d2477687310fda12d4260844f1de5006e0078e3700be00ec6e380091ada057c1e383d5079a3bcc7838eed06ee006c0e887490e621fb425a804e8037003c004807f24962d0a008c00f1c6e017c01d8dc7001235b40af8039009641dc37c807f00361cc483a80a30fda44b425a825e801f14b477b800f002213c478287250e7a00a40c78dfa80531c9438c81bf210a33ba008c03b1b8e00246b6800f0e4a1cc43f684b5096200a2007c03b1b8e00246b6811302be00b4007802d03aa148c7818f050a5a3bdc0c180091ada12ac77683e3004a0044283877d1106028c0df8c8f08921b6c74e8cef0182080c236844314fd00460c1802d03aa00246b685231e0612ac77683e3004a08ac782852d1dee00ec6e3815f0072012c46b8011037e33bc07784431006326464a8ef3191e112490c8405040a385402290aa8023060c0ea80091ada148c78184ab1dda0f8c012822b1e0a14b477b803b1b8e044c0af8dfb0022032c779402d805213c2008c3c70e8210fc2608011153e3e32014c523030600247ca8882803700242b8807e801f04d405e8136801300a403c803b1b8e045c014800f1dee0024296803b1b8e00c477e400980123bf4014800f007d0026014800f1dee007c399873f003633bc0048eed079e128c01d8dc71c663c12004c03b1b8e045c0078ef700123254049802d1e0606b40c6402d801e3bdc2938028803700ec6e381170052003c77b810d02f6025c00d805d01d203b464a8e9b00ea00f477683e1084a36ac01291a5119a00b46628398807b003c77b802902f601d478387330076371c0318e7d007a3bcc1ed8057095900f62ba803c80c700a40078ef7021a05ec01d8dc700963ba412183db1de60dd401e86f70ae6076411182a3053a126c370401b8e6e1c7c983400f8052003c0358dfb01ce03fc677801b009b3bf401d8dc7022e3c14665844326be010a00dc029001e041464a80ff19de01ac6fd8f0508860c642918f02801f00a4007852300d6003c24a84f8801f00ec6e3806b1bf6045c0258efd02ca0f4c007801b192a497439880308037003c01480631dfa00ec6e3816500d637ec08b84071dda006c6778b0d0e6e00c66658042803701ac018803b0ae241d48d38ccb04be2542007c0631dfa00a40bd822b00ca003c64a84071dda01bc202804d1e0e2e1c00d8ef2809b08fc0268ec480df1134014400f845600a40bd800f080a1024776857900b201cc17f83031e0d003e0328efd07a600ec6e3806b1bf6045c00784711996) (ReplayFast.packedGroup 6 0x47c17d8280810346ac1c2407989f6416427d86ef00aa1de404082d3061a0244278930d069648348968c37005a0f040f48079085e24d466c87d31cc62a9a048cc3720b2208c29a80bf0645023e05091ab20b2037a046c2d315d5021e13086310ee20ab2040c6ef0ef201ec27d80810bc617a482b4081a25a3f2c17c8305059213c4553879c80f744b437782610c622a4c1008207241a18c471d82251b79015616984fb00aa0d5203cc6ef0a5602fc29e89f480eb1a9c1a7407380321542033c3db2411014e0248954804702fc274400f9f96008c2f4800f00e6217c019c09d1ebd003e000807305a6190c329864d001e05f40bb83130066014c402932519ae4554033405382ee021c12e826504c2286c86191550d3500ce00782d302fa0c4c0bb847500e63d940ce92bf00a5003e32686530c8601cc16980b316f60c340b9813b001e1204019917f00a6077c4028067a17a134a029c64d0ca6190c043805305222d7486140338c9a194c32c8643010e019c2699389218616cc0199155055d01ce1698c5102fe065c169817f00e63f2c2958a8b04a62cba039c351049e1d1a038c363000101ae0cb83ef03422674024c11d12c9010e1619326806f172c1db8256801b0f9c2f58cf903ba40fa004c009014615fc6ec814d03ae023400690d1006a00dc288810d0146376421d910b008230ac2a8856d00d62aa419c88aa806f00d400680a303ae04346ec814d0afe307c33181ff0a9243942e14035a1a2003405181d71bb2053404680090afe043407f8013006a22ac6af80011dae33b464385231c060d9c7728edd04d2110c1e981e719621024539823d046a3b2477390e71cc100d61b48012801b434402180a303ae04346ec814d011a00240068035101a31f201ac0a3036a20346aa400d80e2010c051852f03ae03fc0738dd9029a0234004857f00e6110c00681b5081600d46ab88c11f7d00d601a83691a9500d601b8443009205c41e98fbf1c2a1e8c11d8231046e41cc69f8d39124609a4961400d80e2028c2bf80091bb2053404681d701ce03fc0218073088601242978035184230b4611823b02e2003460e8cc700f243c2006cc2d02e2308411d84430092028c00684b500ea01e642b8339108501d61e98e150a0a16ea006c3d3088601248c28c1b097a00344268648806b028c2bf80091bb2053404681d701fe010c03880730a5214bc04781fb18fe0f4c842871d0f7200d425a84bd230a30e2039c073182a0da46094073836a32ec1b48cb880e3028c2948dd9029a0234004857f21a202444094043814614a40eb8dd9029a0234004857f00863b7c0e78bdb0a5214bc7a583d302e232b4757823b01fe33fc4378719019d010e051857f001237640a6808d03ae03fc08680730a5e14a403c8447008600ac25a8071101a35647698c810fda1cdc38f8d9119cd01c66dc8dad1882330c6e58dd100e208ec03a4043814646140478d591da6339c6408ed91b72110c9ba8113097a3dcc021407980f2033422f407981960d02039c0a303ae043407f8dd9029a0234004857f00f20204039807a81230da43eb407b814614bc29486ef1bb20534223807b011f028c406407b8146204c6ac8ed319ce320476c844302d60f4c9068e430b8a3b844e289c30b5632c2039c0a300f214a4040930d088e1bb40eb810d01fe37640a6808d001215fc03d86fd06c20d9c1a4920d1c8600b411385d5073601cc15d8059130501ee03d8ac08103028c03c85291bb20534046800921a2028c40681fa80f7141c10d4079814615fc0eb810d1bb205340048079014615fc0eb810d1bb205348298393064501e682983930b8a028c86a885d02b2089c47f880d0d7101d61e98443196101ce30a83f480e305c40b48d7e80df175c155400981460022036cdd709223b9a035c5a9176e4142033c25d171a019c52286f3000101a64c4898b0b51019e5e19017226501960808ee880c732242a8405f8bf613c202ed3b5072e0f8429940598a12141c2a84057839213c2027c0fb01e6329a026c32f0a7101163779174808310140208613008a01346478105018a027c478404d8a72010430986dd008a09fc2028c3108ba17844784045808a010430986d70dba0d6c202803f0146442c82293a517ba0e740268505009e05346ec930500ae01c452d40578c2617347ff404f808a20f2026c03f0146011441e9003043622aa022c405007e2d1c96b90d10286020436f4041880a00fc02081cf008a01040e7883d0082073c241803f25ad0116945813d0c2101060208405008a02d4026804f15ca1842027c03f027a3192026c03f168e02d42828405234a442c01f80a31bb20e7c0a68c89186a32742968b371956155462183cf188901160208505007e028c4d44041808202ac72a8045007e21ca022ce55008202d401f80a3088e26a451f89a6808310145da8e54807f02cc36b86050db60d6401e804d13b100f602680b30dae48ac01e9197136500f6026803d007e02cc36b86050db6438491582b5008a0104009928b0b7e15fc9018a74809b1b6c1ac803f04be02cc55a86d6807b00f487086db06b22b3a022c0130b7e0a1c2bf8482807f00f436d835912b500f605991970dad00ee1b28000806b05ac3274031828e0d5a016c051028100a60e18aaa803f147c2cf401b8dda2be2008c17114f5003e13e85148017)))) (q (q (ReplayFast.packedGroup 6 0x12400292b30006323c01684b50a464d4c2968f71060e3d0c6808f55088619a2004c049000a4acc0018c8f005a1404986805d00a614b403192b3005a14047b880491656014c01a8059000614b42768005060e3d7c28280091ee20df401e87631615014e9868f71092647d426982af0a65012600292b30006323c01686350926002c27d852f0a623d7c7b891f50ce2134c9c48f7f26ee2ffc90d80890116012431a805300ae01a45b482dd04162afc7a084091e3101a651d86f3250e002202bc55101c60b2a029c0530aa2038c02b81b51b02128c6b840579952128c64d40538a0a2afc6388d7b036a3292001c005005a4acc25a8003001613ec7af8f71261a02a401293530a5600d402b80730a0a2ca4231805315c5015e27d800b00ae119c2318ad7033627ea02bcdcb1e7e391c6bc85191281014e0cd80e125160314896810725be017c1ad8e20806b4acc0244025892647d426982af085d000e0028635256613a427584ed26a6000c00f8c311ee22cac2458083107a01aa001c0052566000c4b1809b0c960312001c005256600d40cd8057000604744a54003805a00d401280050336066429c84f30a2213a49a984ed09d64acc051805b1822139403f8c170c6a12d41b18069095e019c16b81f70006118c22180e31a09000e27285170f8a1f1c39a87a70006014c2344069a276082429b8adb1201019e25782d70b79014e2728abd198a4bb42578b9f11661ecc60c402580ae001401a819b0a7213cc274935309da13ac31a92b310ba014c03380d7053e009455e801304a601f2033c85d14dd015e0028035033614e42888635042a09dc5374035806a001429c84f30a2213a49a9802d256612d402b806700d218f449540698142124c15283b3098e115405382570d020d845b240678142124c893863500fe019c15283b3098e11541a582570d0200ec55e82590eb24412033c6350c7a31a47c4857680af10f460b8459271213c42728c1103a6145c1e687c50f8e1cd43d3863708d100d600284e9256621742789353005f13d427240058c6a4acc2498f6d0322100427f84fb003e176c2f08403000a027427584ed09ee00bc278803505ea46a417180b306fa1acc9b188670ae21bac896876313a500d62788635006a241c37580c5010630ac9cf83430ca900d68d482e301661acc21a402f800a00b40e34005892613fc20185db0c6a064400f84fb0a221b8c7b6802d2566148c96391f50ce2134c3fa8fd526ee2ffc044808b000a0d1413980490fea022c0448345010a124c27f85db0c6a19c48fa84d317fe4ddc8d6819108064b1c2808401014600bc0139265116e079497a8294805f022c04483450786124c8fa84b5005e04441128035056611ac0368b1f01c62aec446846315ad00d647f87cf0026340c025895d162613f2002d2c7003e13ec278857f116e0014932802f142e000411282fb00d900b631a92b3092600b48ac805509f6007c01c84ff080613c402b913f02ea4b1c2bf8123116e00d405988351dfe37642e24035805a18d402a851109e2015c0ba803480af4acc016863500aa1404288849309f600e47b686e309e2007c8ac80c905ea13742ca8057164e2c9435385f1069d015e27885f30ace0a9c2318075166900b631a92b300ae3d7c7b88af50bc2450c029805703223d7c2f09143038600ac57a8f7102a24acc24980a3059a4734267842f186248d40168ad680af13ec00f8057033613cc01581c3006621748468a490ec62b5a02bd2b309263db43718049080205443f48403004e176c91a8635003e13ec95980a3093a071435991cd099e2a642de809d07da4b1c17588b7049e07e202ad2b31ee20644015923708223ec201cc02b246e13a2018c22711f9002e005828f0032002c56f920d0dde1bb410a8019001600c49208ae115ba2b44405854d15b100c6193800b8ef2002a016cd830abe1114109400b858a00c41748bfb001600e427d930d005a067403b8c37225a00c437786310562015c10c93710a6a02fc532403989f61bbc048400b801600ac162400b8ef20b1490d84fb00620ca4298920d0dde14bc162930d1bb2015489686b500d2019c0a68e43044e1db42e28c970776112416f807912560a24194800b1b4600e40b481b5154223ac6148c0f205e129439589f280f30ccc53e406985a600c41948651243601ec188405597fa00c6162877900aa01a405983af225a14bc29884fb0dda05340189147264a01ec90d888e80631944906930d1bb2053403383bb228e134c29e803114f101a63bc805500d244fc8d1802b02461ac462a835480d3015419f87790a5e14c427d82c5093e48349868dd900ce0eec26980310a7a27c2033d20d25521d3202bc6311fd5015602a805725ae015c90680670102015437784fb0dda01e413086311fd645bc80c80870cda16441b3934b036e09a40348c85016e33aa03cc77917f5015e033808109f601e4138805680f3015437688370ce619e43234067858a019c27d877920b20392033d241203a0f94377920d2482020402a86ed003201e4217846100ce00c459c8b3b167e2cf4556861b084500c60188db71b7612ec6d94079a48202fc3bc8078810f021c7c090d70b89021e1f583e9085d020602a833e80f31bbc43a40558dde13ec89680550ef201e4040808f010d020689686ef09f62a9c16484f10102) (ReplayFast.packedGroup 6 0x43544de40118006005c008801b003a0064509401d8006006c00590cd0032271a00dc005141d006600590530032422486689c11376166c1ca92b31371006686a89be8023000c00580110032141c09340198016414c35284df0026005c00c89e5056a17c413d89c1135a0d3c4e5863123c6285a00cc00b20a6137c25a801b143e12d400589f500320e8c19785231e5a37641df401b801618bc5f983fd003e0cbc291845b066603fc7d18edc803312d47a780bf1c96229c50f4017802a002c86a89c5001643543118045252e26f486a89b90bbe26fa00ac0030016004686a89c6800740ec28880030022005402089ed0006401200ac0030a2200fc0dd4011800619fc288803f0029000e00586f100222bfc2d8801100060a3c008c019001616c4008835901462822008c4fb0c56002c00c82b7002213ec3828017168a2acc2b785a10d2a4cbc526861304ba1c5c14d845f003607ac177401780160b6a008c4050ac1000e001825e801f002c379400d80121a142f8800d0d96205c3e48047000a0a5a006c4f10a0e2822004ca2f001643544e240078006008a002c00325660014003800f003e3dc40c88af518620654004915f001a014c4aa813f0a5a20f2006c009001e001400f8af5000e06447af8003092606f401484e9102a0b34051895480130014007801f1ebe17840e68af5000e2cac0c8800900522f7c26c8a6e8013121c2448f5f0bc217a42ed930d1ee2124c02984ed032e003400486790b6e0abc26d400f800a007c0c880070072014c002852d09d64acc7b8800f0532192c245400f8322001c01c805326a6001429684ed09d64c347af80a900423dc42498489032e0034028800f05861f541af8000801f176c81485b708f6288a006c5e10bd200248148187121900261ff8ee90492163433c81e8800f0014292852b0a623dc498680250012015432c80332566064487f9159024202a42f085e90bb630c43fd8007001e02340068ad31255001e87f915909e220340db4005800a001c004c00b09f62bd4341400790ba001c29c8511085e001494c80090022005c00480052532001c29c842f0a2229bc008c4eb0926066c23b8513038e0b0426585ca8013001c29c85110a0210bc26e8005000633342d4828515f9001e00292990006001c0cd8009205614447af8533007e178427580a306be010c4aa4009800a001c0cd80110012000c57f800114de32f41b14017997a01c2003c0110006124c0c884ff000e148c26983df195e0c8a008c0052532000c2498151037a1704162840109fe23bc91a8403004e004460f92ed03fa12e400ac0a312b500461628afe800b00140088015085e48dc2908190802b00ac5414011800a000c249803909fe176c2f0801102ea15fc33083228023124c002803909fe100c477842f09963f3c01b8123106e0d8403040099192148c59540078322148c3fa4005800a004451789df14122e6c1628007029a486c05982d3228e3bfc5178a090012001a008c00b10b900260f288fc800b0014217923b04a613b497680030012148442e86631455002661b8b9b0a71001621784ed09d6000c95980050a4213c4428885d096a277c16284f326a6258c5cf807f116613941a58349101a0dac76883230faa02cc69b8d9d096e07b415f82211042012c0898e9f199e1922002cc370a7210bc00286f325663d7c0c880a909da13ac9a9800909e2004402c8b4c802320345ad81b705864b02004c191085e4d4c7af80a9261a008429c8005256602cc1888eff1f26017c3b64005856e000e00484ed09d618d400185db1ebe007c27d8511000a4acc008801726a617742ed85d7224e294c00a84570eb216f405083fb098e151c2ac84390cf600ec0cd8020802f18d400185db1ebe007c004852325660014008801d26a613b427585d709f6409c28885dd006a01fc016802f0a8e15742ac855b002e418c44740178926005c16b87ad06c900be34f85bd222e019c77f80170b26028c1da8020805b0664017401da516026c062860f1855004600280030bb63d7c2eb84fb2566004494582930001004600185db00123d7c27684eb003e13ec0168011003a001400185db00124d4c7af85230bae13ec813801f0a224acc01a807f0df62a94017401d94a6040403280c311f9004600280030bb600249a98f5f0a46175c27d9027003e00b425a825b157a1e6447f86a9006a250421e8aee8013000c2eb85db1ebe13ec00f85110bba001401692b3092612d48fa84d509a646b404e9389191e486c004801d007a23fc0258010807b19440df82a10b2e23f200ed21b191e134c9c486710c6a12d422d805b0022007402e803c803b151c41f8de68023155c6138013100e1e6447f804f09fa059425385510e1208f44634009a436323c9c485d7204e17742ed863507be171487a8aed1f02160441a824d0026151c0f4803b033606740cf8267060e13c40378009149a29c452b40099e3a015c00481311369002661a8d3d1abe351400e8cbe8007001401686352566124c25a8003191e012400491f50ce2135426980530a22007c279921b27124ddc2c0803d2436231c55f801100ae194431c829f0025017690d84b5060e004631a805b118e0c5c55f8b61184e073c5b7881d0dfe015c63d84650c7200441b840579afa3c4c2538f3c807b15440718f531b16129c78f40098012)) (q (ReplayFast.packedGroup 4 0x7400a80011416177c4ff40038002000c00883f1000a00542fe801d0032140c5b78fed05fa0e2440c85950b321e6c50685f9082a1884230865b0c1226ac05a84f08033000c00880050002005400e89fd0d0a13c444f881914121f745a0905309a2004c4054003800a007400a86850002101423c8a55083a2dcc27880030ae21824301804d2712227c0e78c89102e206c29187c90e8a006400d89fd135202d46598c9d195606e425e818910f23db4092929080373fb41c48a9b1355006650588b113fe1e7c51680b5110100060008015802a0062000c01d0036181c3fc84810a1e0fdc9598a8d083a0044000801f0b22098c4e4401f942a1a9424091750cc618842ca8a250fee1f7440482d90861006e4f68b410026006a00eca2f1682004c4ed4011937600444fd4017800a12c2004c95b000f002c86a800b10ba007c95a800b10ba001c00b801d00120cba003c00b10ba001c00fc6e7002604b2003c00700134a7c00440078016001a00ec00b18a5004e00590d50026007419f91ab225a4e0200ec6af00263e3c3bc800b186600e447e40138ef2002c35786b1002621448d1814d0061004e00580130ef20cfc8969013154d006e4e8800504be252a001c00300bd003e001800e8033000c5184017800628a2008c00b21a9002600480110016) (q (ReplayFast.packedGroup 2 0x1440b87c9066646f4602400380060054006800180020c8a002c635001d000e00580130dcd0006000800b1735000600080071411000600180050002005400e8011142a2d0400989d680232dbc40b87c90f5e140c30186c10d4a137c24786190cda02cc00882e11682273a008cc070ad63002001c003000a) (ReplayFast.packedGroup 1 0x50002005c00140058002005c16280088007066c00440018006276c00189df002a00042f886852656)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33080 : (runProg 6 (evenMask 217) (s33080,get4 s33080 0) p33080).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 63] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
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
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h31 h32 h64 h78 h91 h96 h106 h109 h111 h112 h124
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u95 := (R u31 Z1553 31)
  have u29 := (R u32 (R u31 (R u27 Z1554 27) 31) 32)
  have u23 := (R u32 (R u31 (R u27 Z1558 27) 31) 32)
  have u15 := (R u32 (R u31 (R u27 Z1559 27) 31) 32)
  have u63 := (R u32 (R u31 (R u27 Z1560 27) 31) 32)
  have u45 := (R u109 Z2295 109)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s33080 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z899,(R (R Z5016 u15 15) u106 106),Z899,Z899⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z6685 u64 64),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2763 53),(R Z7397 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z168 68),(R (R Z4242 u23 23) u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1113,(R (R Z5271 u23 23) u106 106),Z1113,Z1113⟩,⟨(R u112 Z2070 112),Z6835,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7632 u64 64),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4732 u63 63),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1329,(R (R Z5584 u29 29) u124 124),Z1329,Z1329⟩,⟨Z2348,(R Z7033 u64 64),Z2348,Z2348⟩,⟨Z3341,(R Z7764 u30 30),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z589 68),(R Z4871 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1706,Z5958,Z1706,Z1706⟩,⟨Z2647,Z7165,Z2647,Z2647⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3955,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z964 u91 91),(R (R Z5048 u15 15) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1961,Z6736,Z1961,Z1961⟩,⟨(R u117 Z2833 117),Z7438,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4376 u29 29),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1161,(R (R Z5330 u29 29) u106 106),Z1161,Z1161⟩,⟨Z2140,(R Z6868 u64 64),Z2140,Z2140⟩,⟨Z2999,(R Z7666 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4758 u78 78) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u27 Z1351 27),(R Z5701 u63 63),(R u27 Z1351 27),(R u27 Z1351 27)⟩,⟨(R u112 Z2492 112),(R Z7065 u111 111),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3388,Z7818,Z3388,Z3388⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4902 u63 63) u78 78) u124 124),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1765,(R Z6165 u64 64),Z1765,Z1765⟩,⟨Z2677,Z7220,Z2677,Z2677⟩,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4048 u63 63) u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),(R Z5113 u29 29),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1984,Z6760,Z1984,Z1984⟩,⟨Z2892,Z7470,Z2892,Z2892⟩⟩,⟨⟨Z270,(R Z4554 u106 106),Z270,Z270⟩,⟨Z1218,(R Z5415 u124 124),Z1218,Z1218⟩,⟨Z2207,Z6910,Z2207,Z2207⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7694 u30 30) u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4787 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5774 u106 106),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7096,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3445,Z7838,Z3445,Z3445⟩⟩,⟨⟨Z736,(R (R Z4932 u15 15) u23 23),Z736,Z736⟩,⟨Z1817,Z6450,Z1817,Z1817⟩,⟨Z2715,(R Z7250 u30 30),Z2715,Z2715⟩,Z3749⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4119 u15 15) u63 63),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u117 Z1064 117),(R (R Z5224 u23 23) u29 29),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2030,(R Z6790 u111 111),Z2030,Z2030⟩,⟨Z2909,(R Z7521 u64 64),Z2909,Z2909⟩⟩,⟨⟨Z330,(R Z4609 u124 124),Z330,Z330⟩,⟨Z1291,(R (R Z5549 u29 29) u106 106),Z1291,Z1291⟩,⟨Z2258,(R Z6982 u30 30),Z2258,Z2258⟩,⟨Z3242,Z7728,Z3242,Z3242⟩⟩,⟨⟨(R u4 Z551 4),(R Z4845 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5854 u124 124),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2601,(R Z7129 u30 30),Z2601,Z2601⟩,Z3501⟩,⟨⟨(R u65 Z845 65),(R (R Z4992 u15 15) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1857 68),(R Z6530 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2744 117),Z7303,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3862,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z908,(R (R (R Z5020 u15 15) u63 63) u106 106),Z908,Z908⟩,⟨Z1937,(R Z6699 u64 64),Z1937,Z1937⟩,⟨(R u117 Z2783 117),Z7417,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4252 u23 23) u63 63),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1117,(R (R (R Z5276 u23 23) u63 63) u106 106),Z1117,Z1117⟩,⟨(R u112 Z2076 112),(R Z6840 u30 30),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2949 57),Z7641,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4741 u15 15) u78 78) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1334,Z5659,Z1334,Z1334⟩,⟨Z2368,Z7040,Z2368,Z2368⟩,⟨Z3355,Z7797,Z3355,Z3355⟩⟩,⟨⟨Z599,(R Z4889 u78 78),Z599,Z599⟩,⟨Z1729,(R Z5989 u30 30),Z1729,Z1729⟩,⟨Z2659,(R (R Z7171 u64 64) u111 111),Z2659,Z2659⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3986 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u91 91),(R Z5052 u15 15),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1966,Z6741,Z1966,Z1966⟩,⟨(R u117 Z2843 117),(R Z7443 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4408 u29 29),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1177 u95 95),Z5359,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2152,Z6876,Z2152,Z2152⟩,⟨(R u57 Z3013 57),Z7676,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4768 u23 23) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1394,(R (R Z5716 u63 63) u106 106),Z1394,Z1394⟩,⟨(R u112 Z2496 112),(R Z7072 u30 30),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3415,(R Z7822 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z657,(R (R Z4911 u15 15) u106 106),Z657,Z657⟩,⟨Z1789,Z6234,Z1789,Z1789⟩,⟨Z2683,Z7227,Z2683,Z2683⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4080 u15 15),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5147 u63 63),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2004,(R Z6769 u30 30),Z2004,Z2004⟩,⟨Z2896,(R Z7476 u111 111),Z2896,Z2896⟩⟩,⟨⟨(R Z279 u78 78),(R Z4574 u106 106),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1230 u96 96),(R Z5528 u29 29),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2224,Z6940,Z2224,Z2224⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7711 u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4798 u63 63) u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1479,(R (R Z5782 u63 63) u106 106),Z1479,Z1479⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7108 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3469,(R Z7842 u64 64),Z3469,Z3469⟩⟩,⟨⟨(R (R Z755 u95 95) u111 111),(R (R (R Z4936 u15 15) u23 23) u63 63),(R (R Z755 u95 95) u111 111),(R (R Z755 u95 95) u111 111)⟩,⟨(R u4 Z1827 4),(R Z6455 u30 30),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2721 53),Z7272,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4186 u63 63),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1076,(R (R Z5231 u23 23) u29 29),Z1076,Z1076⟩,⟨(R Z2052 u48 48),Z6813,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2928 57),Z7567,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4690 u63 63),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1311 u30 30),(R (R Z5556 u29 29) u124 124),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2268 u48 48),(R Z6989 u111 111),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R (R (R Z3261 u95 95) u111 111) u125 125),(R Z7743 u30 30),(R (R (R Z3261 u95 95) u111 111) u125 125),(R (R (R Z3261 u95 95) u111 111) u125 125)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4853 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 (R u31 Z1611 31) 32),(R Z5859 u63 63),(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,⟨Z2607,(R (R Z7134 u30 30) u111 111),Z2607,Z2607⟩,Z3531⟩,⟨⟨Z859,(R (R Z4999 u15 15) u124 124),Z859,Z859⟩,⟨(R u68 Z1863 68),(R Z6545 u30 30),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2751 117),(R Z7333 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3873,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z915,(R (R Z5026 u15 15) u124 124),Z915,Z915⟩,⟨Z1946,Z6716,Z1946,Z1946⟩,⟨(R u117 Z2787 117),Z7427,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4293,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1121,(R Z5303 u23 23),Z1121,Z1121⟩,⟨(R u57 Z2093 57),(R (R Z6845 u30 30) u111 111),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2953 57),(R Z7646 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z387,(R (R (R Z4748 u15 15) u78 78) u124 124),Z387,Z387⟩,⟨Z1338,(R (R Z5671 u63 63) u106 106),Z1338,Z1338⟩,⟨(R u112 (R u109 Z2377 109) 112),Z7048,(R u112 (R u109 Z2377 109) 112),(R u112 (R u109 Z2377 109) 112)⟩,⟨Z3373,Z7806,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z623 u15 15) u29 29) u45 45),(R Z4894 u78 78),(R (R (R Z623 u15 15) u29 29) u45 45),(R (R (R Z623 u15 15) u29 29) u45 45)⟩,⟨Z1738,Z6022,Z1738,Z1738⟩,⟨Z2663,Z7191,Z2663,Z2663⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4032 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R (R Z5056 u15 15) u63 63),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1971,(R Z6745 u111 111),Z1971,Z1971⟩,⟨(R u117 Z2847 117),(R Z7449 u30 30),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z242,Z4493,Z242,Z242⟩,⟨(R Z1181 u95 95),(R (R Z5379 u106 106) u124 124),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2160,(R Z6880 u64 64),Z2160,Z2160⟩,⟨(R u121 Z3037 121),(R Z7684 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z459,(R (R (R Z4774 u23 23) u78 78) u106 106),Z459,Z459⟩,⟨(R u32 (R u27 Z1399 27) 32),(R Z5749 u63 63),(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨(R u112 Z2500 112),Z7078,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3422,Z7828,Z3422,Z3422⟩⟩,⟨⟨Z665,(R Z4919 u15 15),Z665,Z665⟩,⟨Z1799,Z6358,Z1799,Z1799⟩,⟨Z2692,(R Z7238 u30 30),Z2692,Z2692⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4103 u15 15),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5182 u63 63),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2013,(R Z6778 u64 64),Z2013,Z2013⟩,⟨Z2901,(R Z7483 u111 111),Z2901,Z2901⟩⟩,⟨⟨(R Z303 u15 15),(R Z4582 u106 106),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5532 u29 29) u106 106),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2236 u111 111),(R Z6958 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3199,(R Z7717 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z532,(R (R Z4817 u29 29) u78 78),Z532,Z532⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z5786 u106 106) u124 124),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2576,(R Z7117 u64 64),Z2576,Z2576⟩,⟨Z3473,(R (R Z7847 u64 64) u111 111),Z3473,Z3473⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R (R Z4967 u15 15) u29 29),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R u4 Z1834 4),(R Z6491 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2729 53),Z7283,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4212 u23 23),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1100 u30 30),(R (R Z5248 u23 23) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2056 u48 48),Z6823,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2933 121),(R Z7578 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4710 u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1316,(R Z5575 u29 29),Z1316,Z1316⟩,⟨(R u109 Z2328 109),(R Z7015 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u112 Z3304 112),(R (R Z7751 u30 30) u111 111),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4858 u63 63) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5864,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2611,Z7150,Z2611,Z2611⟩,Z3568⟩,⟨⟨Z887,(R Z5003 u15 15),Z887,Z887⟩,⟨(R u53 Z1874 53),(R Z6561 u30 30),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2755 53),Z7349,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z944,(R (R Z5044 u15 15) u124 124),Z944,Z944⟩,⟨Z1951,Z6727,Z1951,Z1951⟩,⟨Z2806,(R Z7431 u111 111),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z202 65),(R Z4303 u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1126,(R (R Z5309 u23 23) u63 63),Z1126,Z1126⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6858,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2977 121),(R Z7650 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4752 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u27 Z1344 27),Z5696,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨(R (R (R (R Z2424 u15 15) u45 45) u48 48) u63 63),Z7057,(R (R (R (R Z2424 u15 15) u45 45) u48 48) u63 63),(R (R (R (R Z2424 u15 15) u45 45) u48 48) u63 63)⟩,⟨Z3382,Z7813,Z3382,Z3382⟩⟩,⟨⟨(R u109 Z640 109),(R (R Z4898 u78 78) u124 124),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1761,Z6110,Z1761,Z1761⟩,⟨Z2668,Z7197,Z2668,Z2668⟩,Z3674⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4040 u78 78) u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z5072 u23 23) u63 63),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1975,Z6753,Z1975,Z1975⟩,⟨Z2878,Z7462,Z2878,Z2878⟩⟩,⟨⟨Z250,(R Z4510 u63 63),Z250,Z250⟩,⟨Z1209,(R Z5389 u63 63),Z1209,Z1209⟩,⟨Z2191,Z6889,Z2191,Z2191⟩,⟨(R Z3073 u64 64),(R Z7689 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z466,(R (R Z4780 u23 23) u78 78),Z466,Z466⟩,⟨(R u32 Z1407 32),(R Z5756 u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u112 (R Z2504 u111 111) 112),Z7083,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3428,Z7833,Z3428,Z3428⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4925 u15 15) u23 23),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1813,Z6406,Z1813,Z1813⟩,⟨Z2704,Z7244,Z2704,Z2704⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4112 u15 15) u124 124),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1053 117),(R (R Z5198 u23 23) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2025 u111 111),Z6786,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2905,(R (R Z7487 u64 64) u111 111),Z2905,Z2905⟩⟩,⟨⟨Z316,Z4601,Z316,Z316⟩,⟨(R u121 Z1279 121),(R (R Z5542 u29 29) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2240 u111 111),(R Z6972 u30 30),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3206 u125 125),Z7723,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4824 u29 29) u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1533,(R Z5810 u63 63),Z1533,Z1533⟩,⟨Z2597,Z7124,Z2597,Z2597⟩,⟨Z3491,(R (R Z7852 u64 64) u111 111),Z3491,Z3491⟩⟩,⟨⟨Z811,(R (R Z4975 u15 15) u29 29),Z811,Z811⟩,⟨(R u68 Z1848 68),Z6506,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),Z7295,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4233 u23 23),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1105,(R Z5259 u23 23),Z1105,Z1105⟩,⟨(R u112 Z2064 112),(R Z6829 u30 30),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2938 121),(R Z7587 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4721 u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1325,(R (R Z5580 u29 29) u63 63),Z1325,Z1325⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z7023,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨Z3323,(R Z7759 u30 30),Z3323,Z3323⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4864 u78 78) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1692 65),(R Z5868 u63 63),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,Z7159,Z2635,Z2635⟩,Z3616⟩,⟨⟨Z892,(R Z5010 u15 15),Z892,Z892⟩,⟨(R u117 Z1907 117),Z6622,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),(R Z7360 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z901,(R (R Z5017 u15 15) u106 106),Z901,Z901⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z6686 u64 64),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2780 117),Z7411,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z4244 u23 23) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1114,(R (R Z5273 u23 23) u106 106),Z1114,Z1114⟩,⟨(R u112 Z2071 112),(R Z6836 u111 111),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2946,(R Z7633 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4734 u15 15) u23 23) u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1330,(R (R (R Z5585 u29 29) u63 63) u124 124),Z1330,Z1330⟩,⟨Z2365,(R (R Z7035 u64 64) u111 111),Z2365,Z2365⟩,⟨Z3351,(R (R Z7765 u30 30) u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z590 68),(R Z4872 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1712,Z5966,Z1712,Z1712⟩,⟨Z2648,(R Z7167 u111 111),Z2648,Z2648⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3963 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z966,(R Z5049 u15 15),Z966,Z966⟩,⟨Z1962,Z6737,Z1962,Z1962⟩,⟨(R u117 Z2834 117),Z7439,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4380 u29 29),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1162,(R (R Z5337 u29 29) u124 124),Z1162,Z1162⟩,⟨Z2147,Z6870,Z2147,Z2147⟩,⟨(R u57 Z3001 57),Z7671,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4763 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u31 (R u27 Z1353 27) 31),(R Z5704 u63 63),(R u31 (R u27 Z1353 27) 31),(R u31 (R u27 Z1353 27) 31)⟩,⟨(R u112 Z2493 112),(R Z7067 u64 64),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3390,Z7819,Z3390,Z3390⟩⟩,⟨⟨Z653,(R (R Z4903 u63 63) u78 78),Z653,Z653⟩,⟨Z1782,(R Z6166 u64 64),Z1782,Z1782⟩,⟨Z2679,Z7221,Z2679,Z2679⟩,Z3690⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4057 u15 15),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5114 u29 29) u63 63),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1986,(R Z6763 u64 64),Z1986,Z1986⟩,⟨Z2893,Z7472,Z2893,Z2893⟩⟩,⟨⟨(R Z275 u78 78),(R Z4567 u106 106),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1221,(R (R Z5416 u63 63) u124 124),Z1221,Z1221⟩,⟨Z2217,Z6913,Z2217,Z2217⟩,⟨Z3158,(R Z7695 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4788 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5776 u106 106) u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7097 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3446,(R Z7839 u64 64),Z3446,Z3446⟩⟩,⟨⟨Z742,(R (R Z4933 u15 15) u23 23),Z742,Z742⟩,⟨Z1818,Z6451,Z1818,Z1818⟩,⟨(R Z2716 u124 124),(R Z7252 u30 30),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3750⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4120 u15 15) u63 63),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z5225 u23 23) u29 29) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2033,Z6791,Z2033,Z2033⟩,⟨Z2910,(R Z7529 u30 30),Z2910,Z2910⟩⟩,⟨⟨Z332,(R Z4612 u124 124),Z332,Z332⟩,⟨Z1296,(R (R (R Z5550 u29 29) u63 63) u106 106),Z1296,Z1296⟩,⟨(R Z2264 u48 48),Z6985,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z7729 u64 64),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4846 u78 78) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5855,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2602,(R Z7131 u30 30),Z2602,Z2602⟩,Z3505⟩,⟨⟨(R u65 Z849 65),(R Z4993 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1859 68),(R Z6531 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2745 117),(R Z7304 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3864,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z911,(R Z5023 u15 15),Z911,Z911⟩,⟨Z1939,(R Z6710 u64 64),Z1939,Z1939⟩,⟨(R u117 Z2784 117),Z7421,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4274 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1118,(R Z5281 u23 23),Z1118,Z1118⟩,⟨Z2079,(R Z6842 u30 30),Z2079,Z2079⟩,⟨(R u57 Z2950 57),(R Z7642 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4742 u15 15) u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1335,Z5661,Z1335,Z1335⟩,⟨(R (R Z2370 u45 45) u48 48),Z7042,(R (R Z2370 u45 45) u48 48),(R (R Z2370 u45 45) u48 48)⟩,⟨Z3357,Z7801,Z3357,Z3357⟩⟩,⟨⟨(R (R Z620 u15 15) u29 29),(R Z4890 u78 78),(R (R Z620 u15 15) u29 29),(R (R Z620 u15 15) u29 29)⟩,⟨Z1734,Z5998,Z1734,Z1734⟩,⟨Z2660,(R Z7172 u64 64),Z2660,Z2660⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3987 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,(R (R Z5053 u15 15) u63 63),Z970,Z970⟩,⟨Z1968,Z6742,Z1968,Z1968⟩,⟨(R u117 Z2844 117),(R Z7445 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z228,(R (R Z4418 u29 29) u63 63),Z228,Z228⟩,⟨Z1178,(R Z5362 u63 63),Z1178,Z1178⟩,⟨Z2154,(R Z6877 u64 64),Z2154,Z2154⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7677 u64 64),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z436,(R (R (R Z4770 u23 23) u29 29) u78 78),Z436,Z436⟩,⟨(R u32 (R u27 Z1395 27) 32),(R Z5724 u63 63),(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R u112 Z2497 112),Z7075,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3417,Z7825,Z3417,Z3417⟩⟩,⟨⟨Z659,(R Z4912 u15 15),Z659,Z659⟩,⟨Z1790,(R Z6253 u30 30),Z1790,Z1790⟩,⟨Z2684,(R Z7228 u30 30),Z2684,Z2684⟩,Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4084 u15 15) u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5151 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2007,Z6774,Z2007,Z2007⟩,⟨Z2898,Z7477,Z2898,Z2898⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4577 u106 106) u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1232 u96 96),(R (R Z5529 u29 29) u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2225,Z6942,Z2225,Z2225⟩,⟨(R Z3183 u30 30),Z7712,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z520,(R (R Z4814 u29 29) u78 78),Z520,Z520⟩,⟨Z1481,(R (R Z5783 u106 106) u124 124),Z1481,Z1481⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7113,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3470,(R Z7843 u111 111),Z3470,Z3470⟩⟩,⟨⟨(R (R Z756 u95 95) u111 111),(R Z4947 u15 15),(R (R Z756 u95 95) u111 111),(R (R Z756 u95 95) u111 111)⟩,⟨(R u4 Z1828 4),Z6486,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2724 53),Z7279,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3757⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4188 u63 63),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1082,(R (R (R Z5232 u23 23) u29 29) u124 124),Z1082,Z1082⟩,⟨Z2053,Z6818,Z2053,Z2053⟩,⟨(R u57 Z2929 57),(R Z7568 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4693,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1313 u30 30),(R Z5557 u29 29),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u112 Z2273 112),Z6990,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R (R Z3263 u95 95) u111 111) u125 125),(R Z7744 u30 30),(R (R (R Z3263 u95 95) u111 111) u125 125),(R (R (R Z3263 u95 95) u111 111) u125 125)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4854 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 (R u31 Z1612 31) 32),(R Z5860 u124 124),(R u32 (R u31 Z1612 31) 32),(R u32 (R u31 Z1612 31) 32)⟩,⟨Z2608,(R Z7135 u30 30),Z2608,Z2608⟩,Z3563⟩,⟨⟨Z864,(R Z5000 u15 15),Z864,Z864⟩,⟨(R u68 Z1864 68),(R Z6549 u30 30),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R u117 Z2752 117) u125 125),Z7339,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z916,(R Z5027 u15 15),Z916,Z916⟩,⟨Z1948,Z6719,Z1948,Z1948⟩,⟨(R u117 Z2788 117),Z7428,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4294,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1122,(R Z5305 u23 23),Z1122,Z1122⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6846 u30 30),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2954 57),(R Z7647 u30 30),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4749 u15 15) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1339,(R Z5679 u63 63),Z1339,Z1339⟩,⟨(R u109 Z2382 109),(R Z7052 u64 64),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3375,(R Z7807 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z637,(R (R Z4895 u78 78) u124 124),Z637,Z637⟩,⟨Z1744,(R Z6061 u30 30),Z1744,Z1744⟩,⟨Z2665,(R Z7192 u30 30),Z2665,Z2665⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4036 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R Z5067 u23 23),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1972,Z6746,Z1972,Z1972⟩,⟨(R u117 Z2848 117),(R (R Z7450 u30 30) u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z243,Z4494,Z243,Z243⟩,⟨Z1182,(R (R Z5381 u63 63) u106 106),Z1182,Z1182⟩,⟨Z2161,(R (R Z6882 u64 64) u111 111),Z2161,Z2161⟩,⟨(R u121 Z3039 121),(R Z7685 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z461,(R (R Z4775 u23 23) u78 78),Z461,Z461⟩,⟨(R u32 (R u27 Z1401 27) 32),(R (R Z5751 u63 63) u124 124),(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩,⟨(R u112 (R Z2501 u111 111) 112),(R Z7079 u111 111),(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,⟨Z3424,(R Z7829 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z667,(R (R Z4920 u15 15) u63 63),Z667,Z667⟩,⟨Z1802,(R Z6361 u30 30),Z1802,Z1802⟩,⟨Z2693,Z7241,Z2693,Z2693⟩,Z3715⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4104 u15 15),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5186 u63 63),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2016,Z6781,Z2016,Z2016⟩,⟨Z2902,Z7484,Z2902,Z2902⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R (R Z4586 u63 63) u106 106),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R u121 Z1268 121),(R (R Z5539 u29 29) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2237 u111 111),(R Z6961 u30 30),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3200,Z7719,Z3200,Z3200⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4820 u29 29) u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1498 u125 125),(R (R (R Z5787 u63 63) u106 106) u124 124),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2581,(R Z7118 u30 30),Z2581,Z2581⟩,⟨Z3475,(R Z7848 u64 64),Z3475,Z3475⟩⟩,⟨⟨(R u112 Z791 112),(R (R Z4968 u15 15) u29 29),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u4 Z1836 4),(R Z6493 u30 30),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),(R Z7286 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4214 u23 23) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1101 u30 30),(R Z5254 u23 23),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u112 Z2058 112),Z6825,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2934 121),Z7582,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4712 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1317,(R (R Z5576 u29 29) u63 63),Z1317,Z1317⟩,⟨(R u109 Z2330 109),Z7017,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R (R Z3312 u96 96) u124 124),(R (R Z7753 u30 30) u64 64),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4859 u78 78) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1659,(R Z5865 u63 63),Z1659,Z1659⟩,⟨Z2613,(R Z7151 u64 64),Z2613,Z2613⟩,Z3570⟩,⟨⟨Z888,(R Z5007 u15 15),Z888,Z888⟩,⟨(R u117 Z1900 117),(R Z6562 u30 30),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2756 53),(R Z7352 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z947,(R Z5045 u15 15),Z947,Z947⟩,⟨Z1954,Z6731,Z1954,Z1954⟩,⟨(R u53 Z2807 53),Z7432,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4304 u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1127,(R (R Z5310 u23 23) u124 124),Z1127,Z1127⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6861,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2979 121),(R (R Z7651 u30 30) u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4754 u29 29) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u31 (R u27 Z1346 27) 31),(R Z5697 u63 63),(R u31 (R u27 Z1346 27) 31),(R u31 (R u27 Z1346 27) 31)⟩,⟨(R (R (R (R Z2425 u15 15) u45 45) u48 48) u63 63),(R Z7058 u30 30),(R (R (R (R Z2425 u15 15) u45 45) u48 48) u63 63),(R (R (R (R Z2425 u15 15) u45 45) u48 48) u63 63)⟩,⟨Z3384,(R Z7814 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u109 Z641 109),(R Z4899 u78 78),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1762 u106 106),Z6125,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2671,Z7200,Z2671,Z2671⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4044 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R Z5087 u63 63),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1976,(R Z6754 u30 30),Z1976,Z1976⟩,⟨(R Z2880 u64 64),Z7466,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z251,(R Z4512 u63 63),Z251,Z251⟩,⟨Z1211,(R Z5407 u63 63),Z1211,Z1211⟩,⟨Z2194,Z6890,Z2194,Z2194⟩,⟨(R Z3074 u64 64),(R Z7691 u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z469,(R (R (R Z4781 u23 23) u78 78) u124 124),Z469,Z469⟩,⟨(R u32 Z1413 32),(R Z5757 u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z7085 u30 30),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3430,Z7835,Z3430,Z3430⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4926 u15 15) u23 23),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1814,(R Z6409 u30 30),Z1814,Z1814⟩,⟨Z2705,(R Z7245 u111 111),Z2705,Z2705⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4116 u15 15),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1056 117),(R Z5204 u23 23),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2027 u111 111),Z6787,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2906,(R Z7488 u64 64),Z2906,Z2906⟩⟩,⟨⟨Z327,Z4603,Z327,Z327⟩,⟨(R u121 Z1280 121),(R (R Z5546 u29 29) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2241 u111 111),Z6976,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3207 u125 125),(R Z7724 u111 111),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4825 u29 29) u63 63) u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1535,(R Z5813 u63 63),Z1535,Z1535⟩,⟨Z2598,(R Z7125 u111 111),Z2598,Z2598⟩,Z3493⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4976 u15 15) u29 29) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1851 68),Z6517,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2740 117),Z7296,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4234 u23 23),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1107,(R Z5263 u23 23),Z1107,Z1107⟩,⟨(R u112 Z2065 112),Z6831,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z2942 121),(R Z7595 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4725 u63 63) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1326,(R (R Z5581 u29 29) u124 124),Z1326,Z1326⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z7026 u64 64),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3331,(R (R Z7760 u30 30) u111 111),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1694 65),(R Z5869 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2639,Z7161,Z2639,Z2639⟩,Z3617⟩,⟨⟨Z894,(R (R Z5011 u15 15) u63 63),Z894,Z894⟩,⟨(R u117 Z1909 117),(R Z6626 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2760 53),(R (R Z7361 u30 30) u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3860,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z903,(R (R (R Z5018 u15 15) u106 106) u124 124),Z903,Z903⟩,⟨Z1924,Z6694,Z1924,Z1924⟩,⟨(R u117 Z2781 117),Z7412,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4246 u23 23),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1115,(R (R (R Z5274 u23 23) u106 106) u124 124),Z1115,Z1115⟩,⟨Z2072,Z6837,Z2072,Z2072⟩,⟨(R u57 Z2947 57),Z7638,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4739 u15 15) u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1331,(R (R Z5586 u29 29) u63 63),Z1331,Z1331⟩,⟨Z2366,(R Z7036 u64 64),Z2366,Z2366⟩,⟨Z3352,(R (R (R Z7767 u30 30) u64 64) u111 111),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z592 68),(R Z4874 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1723,Z5970,Z1723,Z1723⟩,⟨Z2649,Z7168,Z2649,Z2649⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3975 u15 15) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u91 91),(R (R Z5050 u15 15) u63 63),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1963,(R Z6738 u30 30),Z1963,Z1963⟩,⟨(R u117 Z2835 117),Z7440,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4382 u29 29) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1165,(R Z5338 u29 29),Z1165,Z1165⟩,⟨Z2149,Z6872,Z2149,Z2149⟩,⟨(R u57 Z3002 57),(R Z7672 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4764 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u31 (R u27 Z1358 27) 31),(R (R Z5706 u63 63) u124 124),(R u31 (R u27 Z1358 27) 31),(R u31 (R u27 Z1358 27) 31)⟩,⟨(R u112 Z2494 112),Z7070,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3412,(R Z7820 u111 111),Z3412,Z3412⟩⟩,⟨⟨Z654,(R (R Z4904 u15 15) u23 23),Z654,Z654⟩,⟨Z1787,Z6190,Z1787,Z1787⟩,⟨Z2680,Z7223,Z2680,Z2680⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4060 u15 15),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5135 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1995,Z6764,Z1995,Z1995⟩,⟨Z2894,(R Z7473 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R Z276 u78 78),(R Z4569 u106 106),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1224,(R Z5417 u63 63),Z1224,Z1224⟩,⟨Z2219,(R Z6916 u64 64),Z2219,Z2219⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7696 u30 30) u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4789 u78 78) u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5778 u63 63) u106 106),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7106 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3456,(R Z7840 u111 111),Z3456,Z3456⟩⟩,⟨⟨(R Z753 u111 111),(R (R (R Z4934 u15 15) u23 23) u124 124),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u4 Z1822 4),(R Z6453 u30 30),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2717 u124 124),(R (R Z7254 u30 30) u111 111),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3753⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4124 u23 23),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),(R (R Z5226 u23 23) u29 29),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2046,(R Z6792 u64 64),Z2046,Z2046⟩,⟨Z2911,(R (R Z7530 u30 30) u64 64),Z2911,Z2911⟩⟩,⟨⟨Z333,Z4673,Z333,Z333⟩,⟨Z1302,(R Z5554 u29 29),Z1302,Z1302⟩,⟨Z2266,Z6986,Z2266,Z2266⟩,⟨(R (R Z3259 u95 95) u125 125),(R (R Z7731 u64 64) u111 111),(R (R Z3259 u95 95) u125 125),(R (R Z3259 u95 95) u125 125)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4848 u63 63) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1551 u78 78),(R Z5856 u63 63),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2605,(R Z7132 u30 30),Z2605,Z2605⟩,Z3506⟩,⟨⟨(R u65 Z851 65),(R Z4997 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1860 68),(R Z6537 u30 30),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2747 117),(R Z7306 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z913,(R Z5024 u15 15),Z913,Z913⟩,⟨Z1942,Z6713,Z1942,Z1942⟩,⟨(R u117 Z2785 117),Z7423,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4275 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1119,(R (R Z5284 u23 23) u63 63),Z1119,Z1119⟩,⟨Z2083,(R Z6843 u30 30),Z2083,Z2083⟩,⟨(R u57 Z2951 57),(R Z7644 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4745 u15 15) u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1336,(R Z5668 u106 106),Z1336,Z1336⟩,⟨(R (R Z2371 u45 45) u48 48),(R Z7043 u30 30),(R (R Z2371 u45 45) u48 48),(R (R Z2371 u45 45) u48 48)⟩,⟨Z3359,Z7803,Z3359,Z3359⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),(R (R Z4891 u78 78) u124 124),(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨Z1735,Z6010,Z1735,Z1735⟩,⟨Z2661,Z7181,Z2661,Z2661⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4011 u78 78) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R (R Z5054 u15 15) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1969,Z6743,Z1969,Z1969⟩,⟨(R u117 Z2845 117),(R Z7447 u30 30),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z230,(R (R Z4420 u29 29) u63 63),Z230,Z230⟩,⟨(R Z1179 u95 95),(R Z5373 u106 106),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2157,(R Z6878 u111 111),Z2157,Z2157⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7681 u64 64),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z440,(R (R Z4772 u23 23) u78 78),Z440,Z440⟩,⟨(R u27 Z1396 27),(R Z5746 u63 63),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u112 Z2498 112),Z7076,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3418,(R Z7826 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z661,(R Z4916 u15 15),Z661,Z661⟩,⟨Z1791,Z6286,Z1791,Z1791⟩,⟨Z2689,Z7234,Z2689,Z2689⟩,Z3708⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4085 u15 15),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5156 u63 63) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2009,Z6775,Z2009,Z2009⟩,⟨Z2899,(R Z7478 u64 64),Z2899,Z2899⟩⟩,⟨⟨Z281,(R (R Z4578 u106 106) u124 124),Z281,Z281⟩,⟨(R Z1233 u96 96),(R Z5530 u29 29),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2230,Z6944,Z2230,Z2230⟩,⟨(R (R Z3184 u30 30) u64 64),Z7713,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z523,(R (R Z4815 u29 29) u78 78),Z523,Z523⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z5784 u106 106),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7114,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3471,Z7844,Z3471,Z3471⟩⟩,⟨⟨(R (R Z757 u95 95) u111 111),(R (R Z4949 u15 15) u124 124),(R (R Z757 u95 95) u111 111),(R (R Z757 u95 95) u111 111)⟩,⟨(R u4 Z1831 4),(R Z6489 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2726 53),Z7281,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4190 u23 23),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1088,(R (R Z5233 u23 23) u29 29),Z1088,Z1088⟩,⟨(R Z2054 u48 48),(R Z6819 u30 30),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2930 121),Z7576,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4701,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1314 u30 30),(R (R Z5558 u29 29) u63 63),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u112 Z2275 112),(R Z6991 u64 64),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 Z3293 112),(R (R Z7747 u30 30) u64 64),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4856 u78 78) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 (R u31 Z1614 31) 32),(R (R Z5861 u63 63) u124 124),(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,⟨Z2609,(R (R Z7136 u30 30) u64 64),Z2609,Z2609⟩,Z3564⟩,⟨⟨Z882,(R (R Z5001 u15 15) u63 63),Z882,Z882⟩,⟨Z1865,(R Z6553 u30 30),Z1865,Z1865⟩,⟨Z2753,(R Z7342 u64 64),Z2753,Z2753⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R (R Z5028 u15 15) u63 63),Z917,Z917⟩,⟨Z1949,Z6720,Z1949,Z1949⟩,⟨(R u117 Z2789 117),Z7429,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z182 1),Z4295,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1124,(R (R Z5306 u23 23) u63 63),Z1124,Z1124⟩,⟨(R u121 Z2123 121),(R (R Z6847 u30 30) u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2955 57),(R Z7648 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4750 u15 15) u63 63) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1340,Z5693,Z1340,Z1340⟩,⟨(R u112 Z2388 112),Z7053,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3376,Z7810,Z3376,Z3376⟩⟩,⟨⟨(R u109 Z638 109),(R Z4896 u78 78),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1750,(R Z6098 u64 64),Z1750,Z1750⟩,⟨Z2666,Z7195,Z2666,Z2666⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4037 u78 78) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z982 4),(R Z5068 u23 23),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1973,(R Z6747 u64 64),Z1973,Z1973⟩,⟨Z2859,(R Z7451 u30 30),Z2859,Z2859⟩⟩,⟨⟨Z248,Z4496,Z248,Z248⟩,⟨(R u32 Z1197 32),Z5386,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2189,(R Z6883 u64 64),Z2189,Z2189⟩,⟨(R (R Z3050 u91 91) u124 124),(R (R Z7686 u64 64) u111 111),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z462,(R (R Z4778 u23 23) u78 78),Z462,Z462⟩,⟨(R u27 Z1403 27),(R Z5752 u63 63),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u112 (R Z2502 u111 111) 112),Z7080,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3425,(R (R Z7831 u64 64) u111 111),Z3425,Z3425⟩⟩,⟨⟨Z670,(R (R Z4921 u15 15) u23 23),Z670,Z670⟩,⟨Z1805,Z6394,Z1805,Z1805⟩,⟨Z2696,Z7242,Z2696,Z2696⟩,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4108 u15 15),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1018,(R (R Z5191 u63 63) u124 124),Z1018,Z1018⟩,⟨Z2022,Z6782,Z2022,Z2022⟩,⟨Z2903,(R Z7485 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),(R (R Z4588 u63 63) u106 106),(R (R Z307 u15 15) u23 23),(R (R Z307 u15 15) u23 23)⟩,⟨(R u121 Z1270 121),(R Z5540 u29 29),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2238 u111 111),Z6964,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3203,(R Z7720 u111 111),Z3203,Z3203⟩⟩,⟨⟨Z541,(R (R Z4822 u29 29) u78 78),Z541,Z541⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z5788 u63 63) u106 106),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2582,Z7122,Z2582,Z2582⟩,⟨Z3488,(R (R Z7850 u64 64) u111 111),Z3488,Z3488⟩⟩,⟨⟨(R u112 Z793 112),(R (R (R Z4969 u15 15) u29 29) u106 106),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u4 Z1837 4),(R Z6494 u30 30),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),(R Z7289 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4216 u23 23) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1103,(R Z5256 u23 23),Z1103,Z1103⟩,⟨Z2059,(R Z6826 u111 111),Z2059,Z2059⟩,⟨(R u121 Z2936 121),Z7584,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4718 u63 63),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1319,(R (R Z5578 u29 29) u124 124),Z1319,Z1319⟩,⟨(R u109 Z2339 109),Z7018,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3317,(R (R Z7756 u30 30) u111 111),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4862 u78 78) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u1 Z1663 1),(R Z5866 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z7154,Z2623,Z2623⟩,Z3575⟩,⟨⟨Z889,(R Z5008 u15 15),Z889,Z889⟩,⟨(R u117 Z1903 117),(R (R Z6565 u30 30) u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2757 53),(R Z7356 u30 30),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z950,(R (R Z5046 u15 15) u63 63),Z950,Z950⟩,⟨Z1957,Z6732,Z1957,Z1957⟩,⟨(R u53 Z2809 53),(R Z7433 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4306,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1156,(R (R (R Z5311 u23 23) u63 63) u124 124),Z1156,Z1156⟩,⟨Z2137,(R Z6862 u64 64),Z2137,Z2137⟩,⟨(R u121 Z2981 121),Z7661,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4756 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u31 (R u27 Z1347 27) 31),(R Z5699 u124 124),(R u31 (R u27 Z1347 27) 31),(R u31 (R u27 Z1347 27) 31)⟩,⟨(R (R (R Z2426 u15 15) u48 48) u63 63),Z7063,(R (R (R Z2426 u15 15) u48 48) u63 63),(R (R (R Z2426 u15 15) u48 48) u63 63)⟩,⟨Z3385,(R (R Z7816 u64 64) u111 111),Z3385,Z3385⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4900 u63 63) u78 78),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1763 u106 106),(R Z6129 u30 30),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2673,(R Z7201 u64 64),Z2673,Z2673⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4046 u63 63) u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R Z5103 u29 29),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1977,Z6757,Z1977,Z1977⟩,⟨(R Z2881 u64 64),(R Z7467 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z254,Z4533,Z254,Z254⟩,⟨Z1212,(R Z5411 u63 63),Z1212,Z1212⟩,⟨Z2196,Z6897,Z2196,Z2196⟩,⟨(R Z3075 u64 64),(R Z7692 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4782 u23 23) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5758 u106 106) u124 124),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 Z2506 112),(R Z7094 u64 64),(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3441,(R Z7836 u64 64),Z3441,Z3441⟩⟩,⟨⟨Z732,(R (R (R Z4927 u15 15) u23 23) u106 106),Z732,Z732⟩,⟨Z1815,(R Z6446 u64 64),Z1815,Z1815⟩,⟨(R Z2713 u124 124),Z7246,(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3730⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R Z4117 u15 15) u63 63),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u117 Z1058 117),(R (R Z5205 u23 23) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2028 u111 111),Z6788,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2907,(R Z7502 u30 30),Z2907,Z2907⟩⟩,⟨⟨Z328,Z4604,Z328,Z328⟩,⟨(R Z1282 u91 91),(R (R Z5547 u29 29) u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2242,Z6980,Z2242,Z2242⟩,⟨(R Z3208 u125 125),(R Z7726 u64 64),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z546,(R Z4838 u78 78),Z546,Z546⟩,⟨Z1544,(R (R Z5815 u63 63) u124 124),Z1544,Z1544⟩,⟨Z2599,Z7126,Z2599,Z2599⟩,Z3495⟩,⟨⟨(R u65 Z840 65),(R (R Z4977 u15 15) u29 29),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1853 68),Z6526,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),(R Z7297 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4238 u23 23),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1108,(R (R Z5265 u23 23) u124 124),Z1108,Z1108⟩,⟨Z2066,Z6833,Z2066,Z2066⟩,⟨(R u121 Z2943 121),(R (R Z7596 u30 30) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4726 u63 63) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1327,(R Z5582 u29 29),Z1327,Z1327⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7030 u64 64),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3333,(R (R Z7762 u30 30) u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4866 u78 78) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1698 65),(R Z5871 u63 63),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,(R Z7162 u64 64),Z2645,Z2645⟩,Z3619⟩,⟨⟨Z895,(R (R Z5012 u15 15) u106 106),Z895,Z895⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z6670 u64 64),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2761 53),(R Z7387 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3861,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z905,(R (R Z5019 u15 15) u106 106),Z905,Z905⟩,⟨Z1935,(R Z6697 u64 64),Z1935,Z1935⟩,⟨(R u117 Z2782 117),(R Z7413 u30 30),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4250 u23 23) u63 63),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1116,(R (R Z5275 u23 23) u106 106),Z1116,Z1116⟩,⟨(R u112 Z2073 112),(R Z6838 u64 64),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2948 57),Z7639,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4740 u15 15) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1333,Z5658,Z1333,Z1333⟩,⟨Z2367,Z7038,Z2367,Z2367⟩,⟨Z3353,(R (R Z7768 u30 30) u64 64),Z3353,Z3353⟩⟩,⟨⟨Z595,(R (R Z4875 u63 63) u78 78),Z595,Z595⟩,⟨Z1724,Z5986,Z1724,Z1724⟩,⟨Z2658,(R Z7169 u64 64),Z2658,Z2658⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3980 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u91 91),(R (R Z5051 u15 15) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1965,Z6740,Z1965,Z1965⟩,⟨(R u117 Z2836 117),Z7442,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4384 u29 29) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1176 u95 95),(R (R Z5339 u29 29) u63 63),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2151,(R Z6873 u64 64),Z2151,Z2151⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7674,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4767 u63 63) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u27 Z1365 27),(R Z5707 u63 63),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u112 Z2495 112),Z7071,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3413,Z7821,Z3413,Z3413⟩⟩,⟨⟨Z656,(R Z4905 u15 15),Z656,Z656⟩,⟨Z1788,(R Z6193 u30 30),Z1788,Z1788⟩,⟨Z2681,(R Z7226 u64 64),Z2681,Z2681⟩,Z3692⟩⟩,⟨⟨⟨Z88,(R Z4076 u15 15),Z88,Z88⟩,⟨(R u68 Z1006 68),(R Z5137 u63 63),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2000,Z6768,Z2000,Z2000⟩,⟨Z2895,Z7475,Z2895,Z2895⟩⟩,⟨⟨Z277,(R Z4570 u106 106),Z277,Z277⟩,⟨(R Z1229 u96 96),(R (R Z5522 u29 29) u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2223,Z6934,Z2223,Z2223⟩,⟨(R (R Z3181 u30 30) u64 64),Z7706,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z493,(R Z4793 u78 78),Z493,Z493⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5780 u106 106) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7107,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3458,(R (R Z7841 u64 64) u111 111),Z3458,Z3458⟩⟩,⟨⟨(R (R Z754 u95 95) u111 111),(R (R Z4935 u15 15) u23 23),(R (R Z754 u95 95) u111 111),(R (R Z754 u95 95) u111 111)⟩,⟨(R u4 Z1825 4),(R Z6454 u30 30),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2718 u124 124),(R (R Z7256 u30 30) u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3754⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4169,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),(R (R Z5230 u23 23) u29 29),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2051 u48 48),(R Z6808 u30 30),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u57 Z2921 57),(R Z7556 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z334,(R Z4683 u124 124),Z334,Z334⟩,⟨(R Z1310 u30 30),(R Z5555 u29 29),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2267 u48 48),Z6988,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R (R (R Z3260 u95 95) u111 111) u125 125),(R Z7732 u64 64),(R (R (R Z3260 u95 95) u111 111) u125 125),(R (R (R Z3260 u95 95) u111 111) u125 125)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4849 u78 78) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5858,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2606,(R Z7133 u30 30),Z2606,Z2606⟩,Z3530⟩,⟨⟨(R u65 Z854 65),(R Z4998 u15 15),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1862 68),(R Z6541 u30 30),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2748 117),Z7332,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z914,(R Z5025 u15 15),Z914,Z914⟩,⟨Z1945,Z6714,Z1945,Z1945⟩,⟨(R u117 Z2786 117),(R Z7424 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z175,Z4290,Z175,Z175⟩,⟨Z1120,(R (R Z5302 u23 23) u63 63),Z1120,Z1120⟩,⟨(R u57 Z2086 57),(R Z6844 u30 30),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2952 57),(R Z7645 u30 30),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4746 u15 15) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1337,(R Z5670 u106 106),Z1337,Z1337⟩,⟨(R u112 (R u109 Z2376 109) 112),Z7046,(R u112 (R u109 Z2376 109) 112),(R u112 (R u109 Z2376 109) 112)⟩,⟨Z3372,Z7804,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z622 u15 15) u29 29) u45 45),(R (R Z4893 u63 63) u78 78),(R (R (R Z622 u15 15) u29 29) u45 45),(R (R (R Z622 u15 15) u29 29) u45 45)⟩,⟨Z1736,Z6014,Z1736,Z1736⟩,⟨Z2662,Z7190,Z2662,Z2662⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4029 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R (R (R Z5055 u15 15) u63 63) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1970,Z6744,Z1970,Z1970⟩,⟨(R u117 Z2846 117),(R Z7448 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z237,Z4490,Z237,Z237⟩,⟨(R Z1180 u95 95),(R Z5376 u106 106),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2159,Z6879,Z2159,Z2159⟩,⟨(R u121 Z3036 121),(R Z7682 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z453,(R (R Z4773 u23 23) u78 78),Z453,Z453⟩,⟨(R u27 Z1398 27),Z5748,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u112 Z2499 112),Z7077,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3420,(R Z7827 u111 111),Z3420,Z3420⟩⟩,⟨⟨Z663,(R (R Z4918 u15 15) u124 124),Z663,Z663⟩,⟨Z1796,(R Z6309 u30 30),Z1796,Z1796⟩,⟨Z2690,(R Z7237 u64 64),Z2690,Z2690⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4088 u15 15),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5164 u63 63),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2010,(R Z6776 u111 111),Z2010,Z2010⟩,⟨Z2900,(R Z7482 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R (R Z4579 u106 106) u124 124),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R Z1234 u96 96),(R (R Z5531 u29 29) u63 63),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2235,(R Z6945 u64 64),Z2235,Z2235⟩,⟨Z3197,(R Z7715 u111 111),Z3197,Z3197⟩⟩,⟨⟨Z526,(R (R (R Z4816 u29 29) u78 78) u106 106),Z526,Z526⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z5785 u63 63) u106 106),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2560,(R Z7115 u111 111),Z2560,Z2560⟩,⟨Z3472,(R Z7845 u64 64),Z3472,Z3472⟩⟩,⟨⟨Z758,(R (R Z4951 u15 15) u63 63),Z758,Z758⟩,⟨(R u4 Z1833 4),(R Z6490 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2728 53),(R Z7282 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4198 u23 23) u29 29),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1095,(R (R (R Z5234 u23 23) u29 29) u63 63),Z1095,Z1095⟩,⟨(R Z2055 u48 48),Z6821,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2932 121),(R Z7577 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4705 u63 63),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1315,(R (R Z5574 u29 29) u124 124),Z1315,Z1315⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z7000 u30 30) u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u112 Z3298 112),(R Z7749 u30 30),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4857 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1623 32),(R Z5862 u63 63),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2610,Z7148,Z2610,Z2610⟩,Z3566⟩,⟨⟨Z885,(R (R Z5002 u15 15) u106 106),Z885,Z885⟩,⟨Z1871,(R (R Z6557 u30 30) u111 111),Z1871,Z1871⟩,⟨(R u53 Z2754 53),(R Z7343 u30 30),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u23 23),(R Z5042 u15 15),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1950,Z6725,Z1950,Z1950⟩,⟨Z2805,Z7430,Z2805,Z2805⟩⟩,⟨⟨(R u1 Z186 1),(R Z4302 u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1125,(R Z5308 u23 23),Z1125,Z1125⟩,⟨(R u121 Z2125 121),Z6857,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2956 57),(R (R Z7649 u30 30) u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4751 u23 23) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u27 Z1343 27),(R Z5695 u124 124),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R (R (R Z2423 u15 15) u45 45) u48 48),Z7056,(R (R (R Z2423 u15 15) u45 45) u48 48),(R (R (R Z2423 u15 15) u45 45) u48 48)⟩,⟨Z3380,(R Z7811 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z639,(R (R Z4897 u63 63) u78 78),Z639,Z639⟩,⟨(R Z1760 u106 106),Z6106,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2667,Z7196,Z2667,Z2667⟩,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4038 u78 78) u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R Z5071 u23 23),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1974,Z6752,Z1974,Z1974⟩,⟨Z2866,(R (R Z7452 u30 30) u64 64),Z2866,Z2866⟩⟩,⟨⟨Z249,(R Z4501 u124 124),Z249,Z249⟩,⟨(R u32 Z1202 32),(R Z5387 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2190,Z6886,Z2190,Z2190⟩,⟨Z3072,(R Z7687 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z464,(R (R Z4779 u23 23) u78 78),Z464,Z464⟩,⟨(R u32 Z1405 32),(R Z5755 u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z7081 u64 64),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3427,(R Z7832 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R Z4923 u15 15) u23 23) u29 29),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1808,(R Z6398 u64 64),Z1808,Z1808⟩,⟨Z2699,Z7243,Z2699,Z2699⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4109 u15 15) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,(R Z5192 u63 63),Z1023,Z1023⟩,⟨(R Z2024 u111 111),(R Z6783 u30 30),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2904,(R Z7486 u111 111),Z2904,Z2904⟩⟩,⟨⟨Z315,Z4598,Z315,Z315⟩,⟨(R u121 Z1271 121),(R (R Z5541 u29 29) u63 63),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2239,(R Z6970 u64 64),Z2239,Z2239⟩,⟨(R Z3205 u125 125),(R Z7722 u64 64),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4823 u29 29) u78 78) u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1531,(R Z5806 u63 63),Z1531,Z1531⟩,⟨Z2585,Z7123,Z2585,Z2585⟩,⟨Z3489,(R Z7851 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4970 u15 15) u29 29),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u4 Z1838 4),Z6502,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),(R Z7292 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4220 u23 23),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1104,(R (R Z5258 u23 23) u106 106),Z1104,Z1104⟩,⟨(R u112 Z2061 112),(R Z6828 u64 64),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2937 121),Z7586,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4720 u63 63),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1322,(R Z5579 u29 29),Z1322,Z1322⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R Z7021 u64 64),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3319,(R (R Z7758 u30 30) u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4863 u78 78) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1689 65),(R (R Z5867 u63 63) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,(R Z7157 u64 64),Z2634,Z2634⟩,Z3613⟩,⟨⟨Z891,(R (R Z5009 u15 15) u124 124),Z891,Z891⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z6567 u30 30) u64 64),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2758 53),(R Z7357 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z956,(R Z5047 u15 15),Z956,Z956⟩,⟨Z1959,Z6733,Z1959,Z1959⟩,⟨(R u53 Z2818 53),(R Z7434 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4310 u63 63),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1158,(R (R Z5312 u23 23) u63 63),Z1158,Z1158⟩,⟨Z2138,Z6865,Z2138,Z2138⟩,⟨(R (R Z2998 u106 106) u124 124),Z7663,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4757 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u27 Z1349 27),Z5700,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R u112 Z2491 112),Z7064,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3386,(R Z7817 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u109 Z645 109),(R (R Z4901 u78 78) u124 124),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1764 u106 106),Z6162,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2675,(R Z7217 u30 30),Z2675,Z2675⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4047 u63 63) u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z5112 u29 29) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1982,Z6759,Z1982,Z1982⟩,⟨(R Z2883 u64 64),Z7468,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z264,(R Z4552 u63 63),Z264,Z264⟩,⟨Z1215,(R Z5414 u63 63),Z1215,Z1215⟩,⟨Z2198,(R Z6900 u64 64),Z2198,Z2198⟩,⟨(R Z3078 u64 64),(R Z7693 u30 30),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z4783 u23 23) u63 63) u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5759 u106 106),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7095,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3443,(R Z7837 u111 111),Z3443,Z3443⟩⟩,⟨⟨Z733,(R (R Z4928 u15 15) u23 23),Z733,Z733⟩,⟨Z1816,Z6449,Z1816,Z1816⟩,⟨(R Z2714 u124 124),(R Z7247 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4118 u15 15) u63 63),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 Z1062 117),(R (R Z5207 u23 23) u63 63),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2029 u111 111),Z6789,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2908,(R Z7511 u64 64),Z2908,Z2908⟩⟩,⟨⟨Z329,Z4608,Z329,Z329⟩,⟨Z1288,(R (R (R Z5548 u29 29) u106 106) u124 124),Z1288,Z1288⟩,⟨Z2245,(R Z6981 u64 64),Z2245,Z2245⟩,⟨(R Z3209 u125 125),(R Z7727 u111 111),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4839 u78 78) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5816 u63 63),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2600,(R Z7127 u64 64),Z2600,Z2600⟩,Z3498⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4978 u15 15) u29 29) u63 63),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1854 68),(R Z6529 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2742 117),Z7302,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3793⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4240 u23 23),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1110,(R Z5266 u23 23),Z1110,Z1110⟩,⟨(R u112 Z2067 112),Z6834,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2944 121),(R Z7620 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4730 u63 63),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1328,(R (R Z5583 u29 29) u63 63),Z1328,Z1328⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R Z7031 u111 111),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨Z3339,(R (R Z7763 u30 30) u111 111),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4867 u63 63) u78 78) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1700 65),(R (R Z5872 u63 63) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,Z7163,Z2646,Z2646⟩,Z3620⟩,⟨⟨Z897,(R (R Z5015 u15 15) u106 106),Z897,Z897⟩,⟨(R u117 Z1913 117),Z6682,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2762 53),(R Z7394 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33080 ok33080)
