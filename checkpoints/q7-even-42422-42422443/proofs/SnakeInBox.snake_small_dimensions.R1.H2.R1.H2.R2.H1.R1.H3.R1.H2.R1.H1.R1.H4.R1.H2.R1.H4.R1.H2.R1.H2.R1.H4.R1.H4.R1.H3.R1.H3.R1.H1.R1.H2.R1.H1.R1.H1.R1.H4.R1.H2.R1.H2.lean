import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s24280 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 95665833492485) (lf 90117) (lf 90117)) (node (lf 11745452171) (lf 136347764326428) (lf 11745452171) (lf 11745452171)) (node (lf 48934106587207) (lf 124809334849548) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 104463537258516) (lf 8121147479) (lf 8121147479))) (node (node (lf 1646737) (lf 126452763508794) (lf 1646737) (lf 1646737)) (node (lf 93696104730989123407855638) (lf 131948912263220) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287299617) (lf 16845586458) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260681) (lf 999913476820959258) (lf 3260681) (lf 3260681))) (node (node (lf 14161207443) (lf 123154228805728) (lf 14161207443) (lf 14161207443)) (node (lf 963880284776317062) (lf 112158508154938) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108807751488355205353373736) (lf 124809469624400) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3260743) (lf 999913479639531588) (lf 3260743) (lf 3260743))) (node (node (lf 4228128791) (lf 8321941532) (lf 4228128791) (lf 4228128791)) (node (lf 100949364581849158054887438) (lf 8322236494) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735119) (lf 7010456380421731205134) (lf 8523735119) (lf 8523735119)) (lf 3408249))) (node (node (node (lf 1204359) (lf 125351036878853) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122169870) (lf 95662746583086) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609976533143) (lf 9530269710) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543863466164312) (lf 7010483406417541988374) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 13624369291) (lf 1035940073407561804) (lf 13624369291) (lf 13624369291)) (node (lf 94905178124557991190806554) (lf 117653516009526) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1013431976714764496) (lf 1022413883442593828) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293463) (lf 101165807632416) (lf 3293463) (lf 3293463))) (node (node (lf 963853893275631750) (lf 1117019160351539302) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13490512069) (lf 1144031961552699450) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579047833768) (lf 999877191997177868) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3473751) (lf 1818844) (lf 3473751) (lf 3473751))) (node (node (lf 15100813465) (lf 1008918473160097820) (lf 15100813465) (lf 15100813465)) (node (lf 62128917192721) (lf 8855473100950141190230) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057856721) (lf 8560036925811680657422) (lf 132507057856721) (lf 132507057856721)) (lf 3473791))) (node (node (node (lf 1613957) (lf 112155286749189) (lf 1613957) (lf 1613957)) (node (lf 1450033) (lf 963865983809404974) (lf 1450033) (lf 1450033)) (node (lf 103972048137830297584074776) (lf 124809469132820) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1024123) (lf 108861718052886) (lf 1024123) (lf 1024123))) (node (node (lf 95667109314694) (lf 136347495546885) (lf 95667109314694) (lf 95667109314694)) (node (lf 1564833) (lf 139646433083446) (lf 1564833) (lf 1564833)) (node (lf 107598678058756990325784612) (lf 1022431475763118118) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3457327) (lf 96768029491236) (lf 3457327) (lf 3457327))) (node (node (lf 10805780631) (lf 95661404307484) (lf 10805780631) (lf 10805780631)) (node (lf 13758980235) (lf 1117024657037197370) (lf 13758980235) (lf 13758980235)) (node (lf 1941675) (lf 6493974566855176880140) (lf 1941675) (lf 1941675)) (lf 3440993)) (node (node (lf 56628540203047) (lf 117653784674332) (lf 56628540203047) (lf 56628540203047)) (node (lf 1080987069898621072) (lf 8486529217773582450784) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 811091) (lf 118756785979406) (lf 811091) (lf 811091)) (lf 117653515763719))) (node (node (node (lf 204817) (lf 8321941509) (lf 204817) (lf 204817)) (node (lf 3959857203) (lf 125351036895284) (lf 3959857203) (lf 3959857203)) (node (lf 9150593986187843141784) (lf 1022405086678351898) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 140204310388959) (lf 999890387076431898) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10805715085) (lf 1144031962157006934) (lf 10805715085) (lf 10805715085)) (node (lf 97926681079912863791333380) (lf 1117018059967332406) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288199) (lf 1022435875017654328) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359035) (lf 14899609648) (lf 3359035) (lf 3359035))) (node (node (lf 10403070090) (lf 125351036878876) (lf 10403070090) (lf 10403070090)) (node (lf 114912724033677) (lf 1026932871938129996) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693645) (lf 990900779068473356) (lf 7315693645) (lf 7315693645)) (lf 3359083)) (node (node (lf 7046832169) (lf 1080987063388209180) (lf 7046832169) (lf 7046832169)) (node (lf 16443482329) (lf 1117024657305698416) (lf 16443482329) (lf 16443482329)) (node (lf 1859763) (lf 6789122476433113088020) (lf 1859763) (lf 1859763)) (lf 95666437570606)))) (node (node (node (node (lf 155655) (lf 3624304645) (lf 155655) (lf 155655)) (node (lf 1450125) (lf 1080959575597154350) (lf 1450125) (lf 1450125)) (node (lf 12618104419557713788998) (lf 15234859020) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523800631) (lf 14765162516) (lf 8523800631) (lf 8523800631))) (node (node (lf 7379454317793767374980) (lf 8321974277) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 66524279136281) (lf 123153624596532) (lf 66524279136281) (lf 66524279136281)) (node (lf 1585320401054597152) (lf 1022418281220735008) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195149) (lf 122060555894810) (lf 3195149) (lf 3195149))) (node (node (lf 1220629) (lf 1080989262411497477) (lf 1220629) (lf 1220629)) (node (lf 1035945575395639430) (lf 123151745400890) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803303) (lf 124809335472216) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457357) (lf 118760409858116) (lf 3457357) (lf 3457357))) (node (node (lf 4228079631) (lf 117653516009500) (lf 4228079631) (lf 4228079631)) (node (lf 1712209) (lf 1117024657037197390) (lf 1712209) (lf 1712209)) (node (lf 17114734831) (lf 6493974567954688507918) (lf 17114734831) (lf 17114734831)) (lf 3219847))) (node (node (node (lf 1335443) (lf 126452763508788) (lf 1335443) (lf 1335443)) (node (lf 97318524477583) (lf 1026916379263451182) (lf 97318524477583) (lf 97318524477583)) (node (lf 8191327264458147414166) (lf 1022399588717477908) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775456441) (lf 999887088273063958) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 81000833945388945089052676) (lf 112158508154885) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 69823216705591) (lf 136347495383094) (lf 69823216705591) (lf 69823216705591)) (node (lf 827491) (lf 1022425978070679588) (lf 827491) (lf 827491)) (node (lf 3522845) (lf 104464342564896) (lf 3522845) (lf 3522845))) (node (node (lf 1253401) (lf 1144040758250029158) (lf 1253401) (lf 1253401)) (node (lf 14027399365) (lf 131948912263226) (lf 14027399365) (lf 14027399365)) (node (lf 893003) (lf 7010429357724455305228) (lf 893003) (lf 893003)) (lf 3227993)) (node (node (lf 11208532131) (lf 1117004865827602460) (lf 11208532131) (lf 11208532131)) (node (lf 101553901350691461164236816) (lf 1117015860944044122) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1085498367919587504) (lf 96766553096206) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 9060335621))) (node (node (node (lf 581639) (lf 117653515976709) (lf 581639) (lf 581639)) (node (lf 1450159) (lf 1080959575597465646) (lf 1450159) (lf 1450159)) (node (lf 16711885015) (lf 1022401787874983958) (lf 16711885015) (lf 16711885015)) (node (lf 2089211) (lf 14899396630) (lf 2089211) (lf 2089211))) (node (node (lf 3288473615) (lf 139646433083397) (lf 3288473615) (lf 3288473615)) (node (lf 1515697) (lf 1117010363385823286) (lf 1515697) (lf 1515697)) (node (lf 128108474179749) (lf 16845684774) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309873) (lf 127554355527716) (lf 3309873) (lf 3309873))) (node (node (lf 12416393365) (lf 95663551791132) (lf 12416393365) (lf 12416393365)) (node (lf 12249124497688531386436) (lf 139646433460282) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958059) (lf 87970325725196) (lf 1958059) (lf 1958059)) (lf 3375461)) (node (node (lf 1035920284480454790) (lf 1080981565829988380) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5839151171) (lf 1144037459111149664) (lf 5839151171) (lf 5839151171)) (node (lf 2023669) (lf 5903633724897170210836) (lf 2023669) (lf 2023669)) (lf 123151744991239))) (node (node (node (lf 79791760605869320014184452) (lf 139646432886791) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 31339638464533) (lf 112155286782004) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696388194831515674) (lf 1022421579353014298) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1148555360443678910) (lf 96767358402586) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14027071633) (lf 131950321729626) (lf 14027071633) (lf 14027071633)) (node (lf 125907840344261) (lf 1144040757645852726) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394310) (lf 1022435875420307518) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506491) (lf 118759604551736) (lf 3506491) (lf 3506491))) (node (node (lf 10403070090) (lf 8321925148) (lf 10403070090) (lf 10403070090)) (node (lf 130306960629957) (lf 112158508269644) (lf 130306960629957) (lf 130306960629957)) (node (lf 1974509) (lf 14899314700) (lf 1974509) (lf 1974509)) (lf 3375473)) (node (node (lf 12416524455) (lf 1035953265466703900) (lf 12416524455) (lf 12416524455)) (node (lf 16443449493) (lf 1022398488668962828) (lf 16443449493) (lf 16443449493)) (node (lf 8389599349) (lf 8560009907512451268628) (lf 8389599349) (lf 8389599349)) (lf 963865983540641797)))) (node (node (node (node (lf 548875) (lf 112155286732805) (lf 548875) (lf 548875)) (node (lf 1062946280492531852) (lf 918829986595913774) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 122610110881991) (lf 1022405085873045518) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114800375) (lf 6493947550754970746902) (lf 17114800375) (lf 17114800375))) (node (node (lf 9597722763) (lf 139646432919559) (lf 9597722763) (lf 9597722763)) (node (lf 11511308765289616048152) (lf 1144039658134208564) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123710025212065) (lf 1022435873407041568) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211535) (lf 6125057710773940551712) (lf 3211535) (lf 3211535))) (node (node (lf 10182836929063844724740) (lf 1117018059967332359) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 5973286983) (lf 8322138170) (lf 5973286983) (lf 5973286983)) (node (lf 132506789388489) (lf 16846094424) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440975) (lf 8560262142076933308496) (lf 3440975) (lf 3440975))) (node (node (lf 1288063580033433614) (lf 126450682773532) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 53331750412361) (lf 139646433460302) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718383) (lf 999887087736193038) (lf 17114718383) (lf 17114718383)) (lf 3441021))) (node (node (node (lf 1089541) (lf 136348368306228) (lf 1089541) (lf 1089541)) (node (lf 105015105904783) (lf 1144009971319914542) (lf 105015105904783) (lf 105015105904783)) (node (lf 9076798001593970114710) (lf 1130493676355878932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641107641) (lf 96767089967126) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 918813498284261508) (lf 6040436741) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228309039) (lf 1026932871938015286) (lf 4228309039) (lf 4228309039)) (node (lf 1892579) (lf 1044959919126413348) (lf 1892579) (lf 1892579)) (node (lf 3211553) (lf 7969930276531855818784) (lf 3211553) (lf 3211553))) (node (node (lf 5972893719) (lf 1144046255673950320) (lf 5972893719) (lf 5972893719)) (node (lf 15638077641) (lf 1080987063388209210) (lf 15638077641) (lf 15638077641)) (node (lf 811083) (lf 81373255860236) (lf 811083) (lf 811083)) (lf 3391835)) (node (node (lf 55528894308389) (lf 6040436764) (lf 55528894308389) (lf 55528894308389)) (node (lf 123709085556881) (lf 126452159529050) (lf 123709085556881) (lf 123709085556881)) (node (lf 1085497268139327664) (lf 999903580410855438) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 139647037456389))) (node (node (node (lf 1630343) (lf 123154362794038) (lf 1630343) (lf 1630343)) (node (lf 16174686383) (lf 8855446057362144362542) (lf 16174686383) (lf 16174686383)) (node (lf 136903762043033) (lf 1022418280549646358) (lf 136903762043033) (lf 136903762043033)) (node (lf 208915598884972) (lf 7674566195271317061658) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 5435957261) (lf 1080981565829988357) (lf 5435957261) (lf 5435957261)) (node (lf 104465954111648) (lf 131948912263222) (lf 104465954111648) (lf 104465954111648)) (node (lf 9003056068993060733092) (lf 1022435874480783408) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473717) (lf 127554489745446) (lf 3473717) (lf 3473717))) (node (node (lf 14564139161) (lf 1144009971319816220) (lf 14564139161) (lf 14564139161)) (node (lf 12249124496039062568972) (lf 112158508171340) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056363) (lf 7674638245168773726220) (lf 2056363) (lf 2056363)) (lf 3506533)) (node (node (lf 2751782949) (lf 123151745499164) (lf 2751782949) (lf 2751782949)) (node (lf 1728659) (lf 1117018060235931748) (lf 1728659) (lf 1728659)) (node (lf 2007219) (lf 82473304375316) (lf 2007219) (lf 2007219)) (lf 136347495137287))) (node (node (node (lf 1384583) (lf 8926117946) (lf 1384583) (lf 1384583)) (node (lf 93091568007182266614972436) (lf 136347495383092) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 140202833862871) (lf 1130517866014703642) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260675) (lf 7305766421785276301338) (lf 3260675) (lf 3260675))) (node (node (lf 1543675923) (lf 8926494810) (lf 1543675923) (lf 1543675923)) (node (lf 47834058006599) (lf 139646433460278) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 1022431477910601798) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 114361960628286) (lf 3195205) (lf 3195205))) (node (node (lf 18143888187405) (lf 5234933788) (lf 18143888187405) (lf 18143888187405)) (node (lf 8117504253868195217548) (lf 9150621000632472748108) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 81373390077966) (lf 1957999) (lf 1957999)) (lf 3482023)) (node (node (lf 12416589993) (lf 1144039658134208540) (lf 12416589993) (lf 12416589993)) (node (lf 16443285653) (lf 1022407284762116108) (lf 16443285653) (lf 16443285653)) (node (lf 8389566517) (lf 7231871355800711905300) (lf 8389566517) (lf 8389566517)) (lf 95666437832750)))) (node (node (node (node (lf 1204357) (lf 6040223749) (lf 1204357) (lf 1204357)) (node (lf 34637904994343) (lf 1116988373153005614) (lf 34637904994343) (lf 34637904994343)) (node (lf 135804250415255) (lf 1022435872199081998) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783959) (lf 990876590483390486) (lf 17114783959) (lf 17114783959))) (node (node (lf 10403045515) (lf 963882476215304199) (lf 10403045515) (lf 10403045515)) (node (lf 11585104751532957909034) (lf 136347764326452) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123709890961617) (lf 1044959918857977888) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277077) (lf 7674638256163890004000) (lf 3277077) (lf 3277077))) (node (node (lf 1237015) (lf 1144039658604183652) (lf 1237015) (lf 1237015)) (node (lf 7047028805) (lf 1026938369496236090) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052579048063176) (lf 127558584352872) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3244369) (lf 14899871824) (lf 3244369) (lf 3244369))) (node (node (lf 6509830173) (lf 139646432919580) (lf 6509830173) (lf 6509830173)) (node (lf 62128917192781) (lf 117656066408534) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992432) (lf 8560027918612425900046) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3359103))) (node (node (node (lf 565253) (lf 139646432870405) (lf 565253) (lf 565253)) (node (lf 8781505959783715651750) (lf 918829989817319470) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769417) (lf 1022421578950361108) (lf 66526963769417) (lf 66526963769417)) (node (lf 1121531563521802424) (lf 7969849206241004863510) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 81605370723237347941498886) (lf 126452763508814) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 17114325167) (lf 123151745400886) (lf 17114325167) (lf 17114325167)) (node (lf 57731139018789) (lf 1022421580158320678) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309861) (lf 14765260832) (lf 3309861) (lf 3309861))) (node (node (lf 3825475609) (lf 1144050653720461432) (lf 3825475609) (lf 3825475609)) (node (lf 6107537483) (lf 1080989262411497530) (lf 6107537483) (lf 6107537483)) (node (lf 1958125) (lf 7010456379322219577356) (lf 1958125) (lf 1958125)) (lf 3539291)) (node (node (lf 15369314469) (lf 131948912164892) (lf 15369314469) (lf 15369314469)) (node (lf 1080987069898653896) (lf 1144046255204073562) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 958515) (lf 107761669537806) (lf 958515) (lf 958515)) (lf 112159112134684))) (node (node (node (lf 139269) (lf 131948911968261) (lf 139269) (lf 139269)) (node (lf 1974449) (lf 1080959576402952238) (lf 1974449) (lf 1974449)) (node (lf 16711885001) (lf 124809469149206) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544902529086) (lf 8560009910810986151962) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 9731956877) (lf 117656066375685) (lf 9731956877) (lf 9731956877)) (node (lf 14161600707) (lf 1026943867054456886) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 16845766704) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473719) (lf 108863462883376) (lf 3473719) (lf 3473719))) (node (node (lf 50031738724379) (lf 5234917404) (lf 50031738724379) (lf 50031738724379)) (node (lf 114912724082829) (lf 8855401037858544992332) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194661) (lf 7674701295563557027852) (lf 7584194661) (lf 7584194661)) (lf 3424615)) (node (node (lf 3288670245) (lf 8322236444) (lf 3288670245) (lf 3288670245)) (node (lf 14564352197) (lf 9372026979807314968678) (lf 14564352197) (lf 14564352197)) (node (lf 2023603) (lf 999883789603913748) (lf 2023603) (lf 2023603)) (lf 139646903238684))) (node (node (node (lf 1384581) (lf 123151745236997) (lf 1384581) (lf 1384581)) (node (lf 34638441930775) (lf 136347495546932) (lf 34638441930775) (lf 34638441930775)) (node (lf 17047486687) (lf 124809469181978) (lf 17047486687) (lf 17047486687)) (node (lf 3383707) (lf 999903581216161818) (lf 3383707) (lf 3383707))) (node (node (lf 12013707411) (lf 1026943867054456837) (lf 12013707411) (lf 12013707411)) (node (lf 98530627489893313900199942) (lf 1008918473160097850) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500754985) (lf 15235334214) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342661) (lf 127556100358206) (lf 3342661) (lf 3342661))) (node (node (lf 2214813719) (lf 125351036895260) (lf 2214813719) (lf 2214813719)) (node (lf 8707854109071898083468) (lf 1144026463994871884) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584210991) (lf 990874390923231246) (lf 7584210991) (lf 7584210991)) (lf 3473779)) (node (node (lf 3959808043) (lf 1144040757645852700) (lf 3959808043) (lf 3959808043)) (node (lf 1098997070428668052) (lf 1022421578413490188) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2007269) (lf 999900282278576148) (lf 2007269) (lf 2007269)) (lf 1035923580733145134))))) (node (node (node (node (node (lf 155653) (lf 95666438111278) (lf 155653) (lf 155653)) (node (lf 1400997) (lf 1144050653250650140) (lf 1400997) (lf 1400997)) (node (lf 48934106488855) (lf 124809469067276) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 7305793440084505690132) (lf 8121147447) (lf 8121147447))) (node (node (lf 1384601) (lf 131948912001029) (lf 1384601) (lf 1384601)) (node (lf 93696104730988573316399126) (lf 136347495645236) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 193520556769360) (lf 1022407286104293408) (lf 193520556769360) (lf 193520556769360)) (node (lf 3293449) (lf 114359544709146) (lf 3293449) (lf 3293449))) (node (node (lf 12013756563) (lf 123153624596487) (lf 12013756563) (lf 12013756563)) (node (lf 1035937878814244998) (lf 1144026463994478650) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789404901) (lf 1044959922079203408) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342663) (lf 8560226106682844512324) (lf 3342663) (lf 3342663))) (node (node (lf 4228128783) (lf 139646432886812) (lf 4228128783) (lf 4228128783)) (node (lf 12322920481182758551566) (lf 139646433181774) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523735087) (lf 990876589946519566) (lf 8523735087) (lf 8523735087)) (lf 3424633))) (node (node (node (lf 1335431) (lf 125353251864628) (lf 1335431) (lf 1335431)) (node (lf 91277957943849737030778894) (lf 963865983540740142) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804653068439) (lf 15234875406) (lf 135804653068439) (lf 135804653068439)) (node (lf 13872496543863466164280) (lf 7674566193072293806102) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7453250302387237781643) (lf 1080976069681348684) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564735) (lf 6040272950) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764448) (lf 1022418281489170468) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3375389) (lf 7674701306558673305632) (lf 3375389) (lf 3375389))) (node (node (lf 963853893275631750) (lf 1117019159478976519) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 14027399367) (lf 123151745499194) (lf 14027399367) (lf 14027399367)) (node (lf 9150666052578913616040) (lf 78074720927756) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3490135) (lf 15571058792) (lf 3490135) (lf 3490135))) (node (node (lf 15100813457) (lf 1026932871938015260) (lf 15100813457) (lf 15100813457)) (node (lf 101553310987325458780586000) (lf 9150666042126304673878) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507057660081) (lf 91268994875406) (lf 132507057660081) (lf 132507057660081)) (lf 3506559))) (node (node (node (lf 122887) (lf 112159112134710) (lf 122887) (lf 122887)) (node (lf 1369121227842846736) (lf 963865986091106350) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12691900407449987383320) (lf 1044959918052671508) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1040507) (lf 114359276273686) (lf 1040507) (lf 1040507))) (node (node (lf 1187857) (lf 136348368306254) (lf 1187857) (lf 1187857)) (node (lf 12819308721) (lf 117653784674358) (lf 12819308721) (lf 12819308721)) (node (lf 107598678076771388835266596) (lf 1022435873809694758) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211569) (lf 114360215797796) (lf 3211569) (lf 3211569))) (node (node (lf 12416393367) (lf 918829986595848220) (lf 12416393367) (lf 12416393367)) (node (lf 112163810721930) (lf 131949717749818) (lf 112163810721930) (lf 112163810721930)) (node (lf 1958115) (lf 7010483400919983849484) (lf 1958115) (lf 1958115)) (lf 3473761)) (node (node (lf 88859811084653856798556166) (lf 1008923970718318620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8855446076609772716176) (lf 9371981940512506298464) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 811059) (lf 14765113358) (lf 811059) (lf 811059)) (lf 117656804573212))) (node (node (node (lf 598033) (lf 8926494774) (lf 598033) (lf 598033)) (node (lf 3959873587) (lf 131948911968308) (lf 3959873587) (lf 3959873587)) (node (lf 1558312547387064394) (lf 1022407285701640218) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 140204310257855) (lf 91269800181786) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11879456909) (lf 125351037190149) (lf 11879456909) (lf 11879456909)) (node (lf 11953940559313576148996) (lf 125352647884854) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108608413863) (lf 1044959920468590648) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391803) (lf 127555160834096) (lf 3391803) (lf 3391803))) (node (node (lf 1269906) (lf 126450682724380) (lf 1269906) (lf 1269906)) (node (lf 130306960662733) (lf 1035940071327088716) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389501005) (lf 114358605185036) (lf 8389501005) (lf 8389501005)) (lf 3391851)) (node (node (lf 7046897705) (lf 1117015860944044060) (lf 7046897705) (lf 7046897705)) (node (lf 14832836757) (lf 1144046255204171888) (lf 14832836757) (lf 14832836757)) (node (lf 1728691) (lf 7010483405318030360596) (lf 1728691) (lf 1728691)) (lf 918829990421299246)))) (node (node (node (node (lf 548871) (lf 8925921332) (lf 548871) (lf 548871)) (node (lf 1351821) (lf 1116988373152989230) (lf 1351821) (lf 1351821)) (node (lf 12618104419557713788950) (lf 1022398488803180558) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986798679) (lf 14899380244) (lf 7986798679) (lf 7986798679))) (node (node (lf 1138699) (lf 8926494778) (lf 1138699) (lf 1138699)) (node (lf 11511025036863824265240) (lf 1035953265466703924) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1585320401054597152) (lf 1022424878290599968) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244301) (lf 14765211674) (lf 3244301) (lf 3244301))) (node (node (lf 29139004497941) (lf 1080989263820882020) (lf 29139004497941) (lf 29139004497941)) (node (lf 1646665) (lf 126450682937402) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 124809469689944) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490125) (lf 14899773508) (lf 3490125) (lf 3490125))) (node (node (lf 4228046863) (lf 6040272924) (lf 4228046863) (lf 4228046863)) (node (lf 53331750412365) (lf 131949717749838) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194287) (lf 7010483402019495477262) (lf 16175194287) (lf 16175194287)) (lf 3375485))) (node (node (node (lf 1597587) (lf 131948911951877) (lf 1597587) (lf 1597587)) (node (lf 105015240155279) (lf 1080959575597203502) (lf 105015240155279) (lf 105015240155279)) (node (lf 9076798002144061571222) (lf 1022401787740766228) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775325369) (lf 87970996813846) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 9887797105876965343236) (lf 112159112527948) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4228341807) (lf 8321974326) (lf 4228341807) (lf 4228341807)) (node (lf 843875) (lf 1022431475628900388) (lf 843875) (lf 843875)) (node (lf 3408159) (lf 7674728328156437577760) (lf 3408159) (lf 3408159))) (node (node (lf 1677910037) (lf 131949717749765) (lf 1677910037) (lf 1677910037)) (node (lf 14564270277) (lf 136347495645242) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 7231790286609372577804) (lf 892971) (lf 892971)) (lf 3277145)) (node (node (lf 12013838499) (lf 112158508154908) (lf 12013838499) (lf 12013838499)) (node (lf 123709085556937) (lf 123153624596570) (lf 123709085556937) (lf 123709085556937)) (node (lf 8892402629997261095088) (lf 8560117990604973473806) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 117656804573189))) (node (node (node (lf 1171591) (lf 117656670355510) (lf 1171591) (lf 1171591)) (node (lf 16174686383) (lf 1116988373153300526) (lf 16174686383) (lf 16174686383)) (node (lf 14564384921) (lf 1022405086409916438) (lf 14564384921) (lf 14564384921)) (node (lf 1711436586065756268) (lf 127553416003606) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5435957263) (lf 139646903238734) (lf 5435957263) (lf 5435957263)) (node (lf 1515681) (lf 1144031961552699446) (lf 1515681) (lf 1515681)) (node (lf 9003074085041039229124) (lf 1022418282294476848) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375413) (lf 96768163708966) (lf 3375413) (lf 3375413))) (node (node (lf 14563877013) (lf 1080959575597105180) (lf 14563877013) (lf 14563877013)) (node (lf 12248998395249496195084) (lf 963882476215320652) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1859787) (lf 990882087370522636) (lf 1859787) (lf 1859787)) (lf 3391845)) (node (node (lf 1035923583082487942) (lf 1117010363385823260) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6107586627) (lf 1035953266943115364) (lf 6107586627) (lf 6107586627)) (node (lf 2056437) (lf 6789077440436839301140) (lf 2056437) (lf 2056437)) (lf 126452897726492))) (node (node (node (lf 1106053) (lf 139647037456438) (lf 1106053) (lf 1106053)) (node (lf 64325255864341) (lf 125351036928052) (lf 64325255864341) (lf 64325255864341)) (node (lf 12765696388194831515674) (lf 1130507970409906202) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1148555360443547838) (lf 7010591495007622332442) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14027202705) (lf 136347495645189) (lf 14027202705) (lf 14027202705)) (node (lf 15369609413) (lf 131949717749814) (lf 15369609413) (lf 15369609413)) (node (lf 9076870068535266394278) (lf 15235268670) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522875) (lf 14765457464) (lf 3522875) (lf 3522875))) (node (node (lf 18143888236565) (lf 139646432870428) (lf 18143888236565) (lf 18143888236565)) (node (lf 121509793800333) (lf 1144026463994593356) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 127552744914956) (lf 15906676941) (lf 15906676941)) (lf 3408241)) (node (node (lf 15637749927) (lf 1080989262411497500) (lf 15637749927) (lf 15637749927)) (node (lf 16443482309) (lf 1022399588180606988) (lf 16443482309) (lf 16443482309)) (node (lf 8121131109) (lf 87970862596116) (lf 8121131109) (lf 8121131109)) (lf 963865986695086126)))) (node (node (node (node (lf 548883) (lf 5234917381) (lf 548883) (lf 548883)) (node (lf 1433647) (lf 95663551856686) (lf 1433647) (lf 1433647)) (node (lf 135804653084887) (lf 1022425976594284558) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130791) (lf 7010456384819777716246) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403029131) (lf 112155421147141) (lf 10403029131) (lf 10403029131)) (node (lf 16711622825) (lf 1080990361923141684) (lf 16711622825) (lf 16711622825)) (node (lf 123710025179345) (lf 124809335013408) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293455) (lf 6493992592248802672672) (lf 3293455) (lf 3293455))) (node (node (lf 10182836931263069331460) (lf 125352647884805) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 7047028807) (lf 139646433083450) (lf 7047028807) (lf 7047028807)) (node (lf 136904835899593) (lf 15235530972) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457359) (lf 118761215164496) (lf 3457359) (lf 3457359))) (node (node (lf 1318945) (lf 131948912001052) (lf 1318945) (lf 1318945)) (node (lf 62128917192783) (lf 1026938369496268886) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 87970459942926) (lf 1974385) (lf 1974385)) (lf 3473789))) (node (node (node (lf 106501) (lf 136347495333895) (lf 106501) (lf 106501)) (node (lf 105015105872015) (lf 7896125293534955274286) (lf 105015105872015) (lf 105015105872015)) (node (lf 1777753) (lf 1022408384810631188) (lf 1777753) (lf 1777753)) (node (lf 136904835801273) (lf 7969822184643240591382) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1171471) (lf 123154228576334) (lf 1171471) (lf 1171471)) (node (lf 69823216672815) (lf 112158508154934) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859779) (lf 15235055652) (lf 1859779) (lf 1859779)) (node (lf 3244321) (lf 8560226086891635212320) (lf 3244321) (lf 3244321))) (node (node (lf 2214797333) (lf 136347764326405) (lf 2214797333) (lf 2214797333)) (node (lf 15638143177) (lf 1117015860944044090) (lf 15638143177) (lf 15638143177)) (node (lf 811051) (lf 7010438364923710062604) (lf 811051) (lf 811051)) (lf 3440987)) (node (node (lf 10773132748219717271556) (lf 123151745400860) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 132505178579089) (lf 1144040757645852762) (lf 132505178579089) (lf 132505178579089)) (node (lf 974965) (lf 8560145012202737745934) (lf 974965) (lf 974965)) (lf 95666437472284))) (node (node (node (lf 204807) (lf 125351036895237) (lf 204807) (lf 204807)) (node (lf 1450153) (lf 9371954891426951331886) (lf 1450153) (lf 1450153)) (node (lf 15101272265) (lf 1022431474689376278) (lf 15101272265) (lf 15101272265)) (node (lf 1711436586065756268) (lf 7969714100451206758426) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3288604689) (lf 1080981567239487574) (lf 3288604689) (lf 3288604689)) (node (lf 4765294659) (lf 136347495645238) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 124809469362224) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522869) (lf 101166881374256) (lf 3522869) (lf 3522869))) (node (node (lf 1269787) (lf 3624304668) (lf 1269787) (lf 1269787)) (node (lf 12249124497688531337228) (lf 1144026463994495052) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1663147) (lf 96766418878476) (lf 1663147) (lf 1663147)) (lf 3539301)) (node (node (lf 3288670247) (lf 126450683035676) (lf 3288670247) (lf 3288670247)) (node (lf 14430134467) (lf 9372063007504822370404) (lf 14430134467) (lf 14430134467)) (node (lf 2056439) (lf 6493947549655459119124) (lf 2056439) (lf 2056439)) (lf 8321728517))) (node (node (node (lf 1646727) (lf 117653516009477) (lf 1646727) (lf 1646727)) (node (lf 11363716796102272647188) (lf 139646432919604) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 139653010940118) (lf 1022435873004388378) (lf 139653010940118) (lf 139653010940118)) (node (lf 3416479) (lf 7674701303260138422298) (lf 3416479) (lf 3416479))) (node (node (lf 1812111379) (lf 8322236423) (lf 1812111379) (lf 1812111379)) (node (lf 56630151028807) (lf 112155421147194) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454243941) (lf 1022435875957178438) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227973) (lf 118760007204926) (lf 3227973) (lf 3227973))) (node (node (lf 1279039888305635348) (lf 117653515976732) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8707800064226900869260) (lf 9372026965513663807564) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211047) (lf 5682272792713718054926) (lf 7584211047) (lf 7584211047)) (lf 3506545)) (node (node (lf 15637815465) (lf 1080990361923141660) (lf 15637815465) (lf 15637815465)) (node (lf 1098999269854691524) (lf 1022408384273760268) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7852564533) (lf 7010555462912068419604) (lf 7852564533) (lf 7852564533)) (lf 1008901982968873006)))) (node (node (node (node (lf 1335429) (lf 8926216244) (lf 1335429) (lf 1335429)) (node (lf 26941189316623) (lf 95665833558062) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609976631495) (lf 124809334865934) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577781975) (lf 999883789738131478) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476787339) (lf 112159112249420) (lf 11476787339) (lf 11476787339)) (node (lf 11585104751532957909018) (lf 1144050653250650164) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709890961569) (lf 15235022880) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293461) (lf 96767761055776) (lf 3293461) (lf 3293461))) (node (node (lf 5838921751) (lf 1144039658738401380) (lf 5838921751) (lf 5838921751)) (node (lf 5973352521) (lf 1080981565829988410) (lf 5973352521) (lf 5973352521)) (node (lf 9150666052579048063144) (lf 1859806) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3342673) (lf 127557308317776) (lf 3342673) (lf 3342673))) (node (node (lf 6509830169) (lf 112155421147164) (lf 6509830169) (lf 6509830169)) (node (lf 53331750395921) (lf 1144031961552732246) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312605488510795824) (lf 90169483231246) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3383707))) (node (node (node (lf 1155205) (lf 139646903238708) (lf 1155205) (lf 1155205)) (node (lf 8781442908838841073806) (lf 9371864819434403758126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 66526963769369) (lf 1022425976996937748) (lf 66526963769369) (lf 66526963769369)) (node (lf 9187586568371679461560) (lf 990896381692985366) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 783705509597364358) (lf 131948912164869) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 17047216302) (lf 125351037091894) (lf 17047216302) (lf 17047216302)) (node (lf 107598678076773038304280644) (lf 1022424878693253158) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227943) (lf 14899478560) (lf 3227943) (lf 3227943))) (node (node (lf 5972959257) (lf 139646433460229) (lf 5972959257) (lf 5972959257)) (node (lf 6107553867) (lf 1144039658134208570) (lf 6107553867) (lf 6107553867)) (node (lf 1941731) (lf 990876589812301836) (lf 1941731) (lf 1941731)) (lf 3318163)) (node (node (lf 1026913085091496068) (lf 136347495546908) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1008921229187940496) (lf 136347764326490) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974947) (lf 8560181040999756775438) (lf 974947) (lf 974947)) (lf 112159246352412))) (node (node (node (lf 204805) (lf 131950321729590) (lf 204805) (lf 204805)) (node (lf 16174686377) (lf 9372026949020989390894) (lf 16174686377) (lf 16174686377)) (node (lf 16711884953) (lf 1044959918186889238) (lf 16711884953) (lf 16711884953)) (node (lf 1720444884832141374) (lf 87971265249306) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10805715087) (lf 117656670666838) (lf 10805715087) (lf 10805715087)) (node (lf 8338874188302428700867) (lf 1144037459110920246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 1022421581366280248) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211577) (lf 114361021104176) (lf 3211577) (lf 3211577))) (node (node (lf 3959644179) (lf 117653515960348) (lf 3959644179) (lf 3959644179)) (node (lf 121509793849485) (lf 9150548943038434689100) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389533805) (lf 7969849200743446724620) (lf 8389533805) (lf 8389533805)) (lf 3457383)) (node (node (lf 3825541157) (lf 139646433181724) (lf 3825541157) (lf 3825541157)) (node (lf 14832787653) (lf 1117019159747559526) (lf 14832787653) (lf 14832787653)) (node (lf 2056419) (lf 8559982885914686996500) (lf 2056419) (lf 2056419)) (lf 95666437521454))) (node (node (node (lf 1646725) (lf 123154228576314) (lf 1646725) (lf 1646725)) (node (lf 31339772698647) (lf 1080981565829988404) (lf 31339772698647) (lf 31339772698647)) (node (lf 139653010940118) (lf 138003608715290) (lf 139653010940118) (lf 139653010940118)) (node (lf 3178761) (lf 8560145018799807512602) (lf 3178761) (lf 3178761))) (node (node (lf 14161191059) (lf 1026943869269082208) (lf 14161191059) (lf 14161191059)) (node (lf 98531217785703672605851654) (lf 1026932871938015290) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642341) (lf 16845946950) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162439) (lf 999907982081310788) (lf 3162439) (lf 3162439))) (node (node (lf 2214813711) (lf 126450682740764) (lf 2214813711) (lf 2214813711)) (node (lf 44535523106831) (lf 1008923970718318670) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735143) (lf 999881590177972238) (lf 8523735143) (lf 8523735143)) (lf 3506547)) (node (node (lf 1433771) (lf 1117024657037197340) (lf 1433771) (lf 1433771)) (node (lf 1098999269451923604) (lf 1022425976460066828) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2023543) (lf 7674701299961603538964) (lf 2023543) (lf 2023543)) (lf 1080959577006932014))))) (node (node (node (node (node (lf 548869) (lf 1144009971790233646) (lf 548869) (lf 548869)) (node (lf 1400973) (lf 139646433460252) (lf 1400973) (lf 1400973)) (node (lf 47834326425623) (lf 138003608600588) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800679) (lf 8560172037099036901396) (lf 8523800679) (lf 8523800679))) (node (node (lf 1646745) (lf 131950321729594) (lf 1646745) (lf 1646745)) (node (lf 1515577) (lf 8322236468) (lf 1515577) (lf 1515577)) (node (lf 193520556769312) (lf 1022408385615937568) (lf 193520556769312) (lf 193520556769312)) (node (lf 3326217) (lf 999917874867535898) (lf 3326217) (lf 3326217))) (node (node (lf 14161240211) (lf 1144037459580928096) (lf 14161240211) (lf 14161240211)) (node (lf 8486466154191170060422) (lf 117653516173370) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835916005) (lf 15235416144) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375437) (lf 114362363281476) (lf 3375437) (lf 3375437))) (node (node (lf 1812127759) (lf 112155286781980) (lf 1812127759) (lf 1812127759)) (node (lf 12322920481182758518798) (lf 1035951066443415630) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7449731119) (lf 999883789201260558) (lf 7449731119) (lf 7449731119)) (lf 3449251))) (node (node (node (lf 1204363) (lf 125351036878855) (lf 1204363) (lf 1204363)) (node (lf 97318524510375) (lf 95663551889454) (lf 97318524510375) (lf 97318524510375)) (node (lf 135804116066455) (lf 9530466318) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466033208) (lf 7969714098252183502870) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1155085) (lf 1117004865827602437) (lf 1155085) (lf 1155085)) (node (lf 34638576148527) (lf 123151745237046) (lf 34638576148527) (lf 34638576148527)) (node (lf 1013431976446263456) (lf 1022421580024102948) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3440925) (lf 7969849211738563002400) (lf 3440925) (lf 3440925))) (node (node (lf 117657945956486) (lf 126452159528965) (lf 117657945956486) (lf 117657945956486)) (node (lf 14564270279) (lf 125351037190202) (lf 14564270279) (lf 14564270279)) (node (lf 909421) (lf 6051198665889813790732) (lf 909421) (lf 909421)) (node (lf 3178841) (lf 15571075176) (lf 3178841) (lf 3178841))) (node (node (lf 123156108083344) (lf 1035940071326973980) (lf 123156108083344) (lf 123156108083344)) (node (lf 101553901283135817486237712) (lf 1080981566635507798) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132506789224625) (lf 7674638246268285353998) (lf 132506789224625) (lf 132506789224625)) (lf 3539327))) (node (node (node (lf 188423) (lf 5234933765) (lf 188423) (lf 188423)) (node (lf 11216124826914795094032) (lf 1008901980485795886) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15101272279) (lf 15234924564) (lf 15101272279) (lf 15101272279)) (node (lf 1007707) (lf 118757322850326) (lf 1007707) (lf 1007707))) (node (node (lf 1140973581) (lf 8322138117) (lf 1140973581) (lf 1140973581)) (node (lf 12819308705) (lf 1026938369496236086) (lf 12819308705) (lf 12819308705)) (node (lf 130307766132933) (lf 1044959919260631078) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244337) (lf 14765293604) (lf 3244337) (lf 3244337))) (node (node (lf 14563877015) (lf 95662746484764) (lf 14563877015) (lf 14563877015)) (node (lf 1679437) (lf 1144046255204073530) (lf 1679437) (lf 1679437)) (node (lf 2056431) (lf 7674566187574735667212) (lf 2056431) (lf 2056431)) (lf 3490145)) (node (node (lf 783718705347707014) (lf 1026938369496236060) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1728595) (lf 1080987064193646688) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 14899331086) (lf 679987) (lf 679987)) (lf 6040027141))) (node (node (node (lf 335897) (lf 139646432886789) (lf 335897) (lf 335897)) (node (lf 12013813906) (lf 136347495350324) (lf 12013813906) (lf 12013813906)) (node (lf 1558312547387064346) (lf 1022408385213284378) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 140203773386943) (lf 7010555466210603302938) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14026940557) (lf 125353251864666) (lf 14026940557) (lf 14026940557)) (node (lf 13758931139) (lf 1144039658134208566) (lf 13758931139) (lf 13758931139)) (node (lf 131407143297191) (lf 15235219512) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440955) (lf 990900782021263416) (lf 3440955) (lf 3440955))) (node (node (lf 1269898) (lf 131948911951900) (lf 1269898) (lf 1269898)) (node (lf 121510062301325) (lf 1080976068271882316) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175177957) (lf 1044956069225103372) (lf 16175177957) (lf 16175177957)) (lf 3457387)) (node (node (lf 11342766245) (lf 123153624596508) (lf 11342766245) (lf 11342766245)) (node (lf 16443449541) (lf 1144050653250683000) (lf 16443449541) (lf 16443449541)) (node (lf 9224480056518695862450) (lf 7969714097152671875092) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 95662746484741)))) (node (node (node (node (lf 155659) (lf 3892740101) (lf 155659) (lf 155659)) (node (lf 1941669) (lf 1144009971319865390) (lf 1941669) (lf 1941669)) (node (lf 12618104419557713690646) (lf 1022399588314824718) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 7986798647) (lf 127553281785876) (lf 7986798647) (lf 7986798647))) (node (node (lf 1006739467) (lf 139646432919557) (lf 1006739467) (lf 1006739467)) (node (lf 94300641405253634983526424) (lf 1080989262411497524) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 123710025212121) (lf 1022425977802244128) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260685) (lf 14899429402) (lf 3260685) (lf 3260685))) (node (node (lf 83417800140907063963435012) (lf 1117018059967332357) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4899528773) (lf 131948912164922) (lf 4899528773) (lf 4899528773)) (node (lf 136904835915945) (lf 1044959922616074328) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359055) (lf 127556503011396) (lf 3359055) (lf 3359055))) (node (node (lf 1288063580436119566) (lf 123151745237020) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 62127843434573) (lf 1144046255204073550) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718439) (lf 7674566188674247294990) (lf 17114718439) (lf 17114718439)) (lf 3391869))) (node (node (node (lf 1597603) (lf 131950321729588) (lf 1597603) (lf 1597603)) (node (lf 131403519221903) (lf 1116988373153038382) (lf 131403519221903) (lf 131403519221903)) (node (lf 9076770979996205891734) (lf 1022405086275698708) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641238745) (lf 6125057705276382412822) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 13758472331) (lf 1144026463994478597) (lf 13758472331) (lf 13758472331)) (node (lf 69823216705583) (lf 963882476215304246) (lf 69823216705583) (lf 69823216705583)) (node (lf 811075) (lf 1022435873675477028) (lf 811075) (lf 811075)) (node (lf 3490079) (lf 7969876233336327274528) (lf 3490079) (lf 3490079))) (node (node (lf 2214797335) (lf 131950321827952) (lf 2214797335) (lf 2214797335)) (node (lf 15638012101) (lf 8322236474) (lf 15638012101) (lf 15638012101)) (node (lf 909387) (lf 990873291277369356) (lf 909387) (lf 909387)) (lf 3342681)) (node (node (lf 12013854883) (lf 1144026463994478620) (lf 12013854883) (lf 12013854883)) (node (lf 132505178579145) (lf 1080989262411497562) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367919390896) (lf 101164599672846) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 9060712453))) (node (node (node (lf 1237127) (lf 6040240133) (lf 1237127) (lf 1237127)) (node (lf 11879702697) (lf 95665833852974) (lf 11879702697) (lf 11879702697)) (node (lf 136904298930391) (lf 1022407285433204758) (lf 136904298930391) (lf 136904298930391)) (node (lf 1711436586065756268) (lf 6493974574551758274586) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214731789) (lf 1026938369496236037) (lf 2214731789) (lf 2214731789)) (node (lf 1450145) (lf 123151745499190) (lf 1450145) (lf 1450145)) (node (lf 9003074085041039229092) (lf 1022421580829409328) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391797) (lf 999900283486535718) (lf 3391797) (lf 3391797))) (node (node (lf 12416458905) (lf 1116988373152940060) (lf 12416458905) (lf 12416458905)) (node (lf 100344827885064449117683724) (lf 112156226469964) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1859755) (lf 990883186882166796) (lf 1859755) (lf 1859755)) (lf 3424613)) (node (node (lf 1035923583015338118) (lf 117656066375708) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1761491) (lf 9371981942711529554020) (lf 1761491) (lf 1761491)) (node (lf 2007267) (lf 7010438369321756573716) (lf 2007267) (lf 2007267)) (lf 131950321729564))) (node (node (node (lf 1187975) (lf 112155286781957) (lf 1187975) (lf 1187975)) (node (lf 11363716797751741530148) (lf 126450682773556) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 15101305037) (lf 1022425977399590938) (lf 15101305037) (lf 15101305037)) (node (lf 1148555359906676926) (lf 999900282681229338) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 7674638256168252850316) (lf 136348368306266) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8412634141899923931268) (lf 1144046255204073526) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076843046387410583718) (lf 1022425980218163268) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3350935) (lf 14899675192) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236557) (lf 3892756508) (lf 18143888236557) (lf 18143888236557)) (node (lf 130306960629901) (lf 8486529206778466173004) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941733) (lf 999880490666328078) (lf 1941733) (lf 1941733)) (lf 3441009)) (node (node (lf 12416524453) (lf 1117018059967332380) (lf 12416524453) (lf 12416524453)) (node (lf 14832672917) (lf 1022401787203895308) (lf 14832672917) (lf 14832672917)) (node (lf 8121131061) (lf 7231862348601457147924) (lf 8121131061) (lf 8121131061)) (lf 963865986829303854)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8926117940) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189349415) (lf 1008901980485500974) (lf 26941189349415) (lf 26941189349415)) (node (lf 122610110881943) (lf 936826794463068174) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130775) (lf 7674539171474529533974) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476770955) (lf 112159112151116) (lf 11476770955) (lf 11476770955)) (node (lf 16711622809) (lf 1117019159478976564) (lf 16711622809) (lf 16711622809)) (node (lf 123710025179297) (lf 124809469231136) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195157) (lf 6494001599448057430048) (lf 3195157) (lf 3195157))) (node (node (lf 10268876947) (lf 125353252061284) (lf 10268876947) (lf 10268876947)) (node (lf 5436416069) (lf 117653784674362) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803273) (lf 1859804) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490127) (lf 122060556337232) (lf 3490127) (lf 3490127))) (node (node (lf 2214830105) (lf 136347495383068) (lf 2214830105) (lf 2214830105)) (node (lf 53331750412305) (lf 1080981565830021206) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129454063665) (lf 6125057700878335901710) (lf 62129454063665) (lf 62129454063665)) (lf 3506557))) (node (node (node (lf 172037) (lf 8321925125) (lf 172037) (lf 172037)) (node (lf 131403384938639) (lf 918829987535618094) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526963769431) (lf 1022413882368851988) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521933528) (lf 101165136543766) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5301739535) (lf 125351037091845) (lf 5301739535) (lf 5301739535)) (node (lf 8523341879) (lf 1144026463994478646) (lf 8523341879) (lf 8523341879)) (node (lf 1859747) (lf 1022413883576811558) (lf 1859747) (lf 1859747)) (node (lf 3277089) (lf 114359947362336) (lf 3277089) (lf 3277089))) (node (node (lf 3825410069) (lf 136348368339064) (lf 3825410069) (lf 3825410069)) (node (lf 1663051) (lf 123153624596538) (lf 1663051) (lf 1663051)) (node (lf 614443) (lf 999881590043754508) (lf 614443) (lf 614443)) (lf 3473755)) (node (node (lf 10773348921001831055364) (lf 125351037091868) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 132506252353737) (lf 1117024657037197402) (lf 132506252353737) (lf 132506252353737)) (node (lf 958563) (lf 104463134605326) (lf 958563) (lf 958563)) (lf 95666571690012))) (node (node (node (lf 335879) (lf 125353251864630) (lf 335879) (lf 335879)) (node (lf 16174686377) (lf 9371972905825460846638) (lf 16174686377) (lf 16174686377)) (node (lf 16711950553) (lf 1022435872735952918) (lf 16711950553) (lf 16711950553)) (node (lf 2089087) (lf 990879889286758426) (lf 2089087) (lf 2089087))) (node (node (lf 5436088337) (lf 1117010363385823237) (lf 5436088337) (lf 5436088337)) (node (lf 13356277955) (lf 8322236470) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 1044959919931719728) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 104465416306736) (lf 3408183) (lf 3408183))) (node (node (lf 3959660571) (lf 3892740124) (lf 3959660571) (lf 3959660571)) (node (lf 114912724082885) (lf 963882476483821644) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023323630321834) (lf 7010591487311040937996) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3359079)) (node (node (lf 3825541159) (lf 131948912263196) (lf 3825541159) (lf 3825541159)) (node (lf 14430134419) (lf 9150666050922397696102) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 7010456383720266088468) (lf 2023651) (lf 2023651)) (lf 8926494748))) (node (node (node (lf 1187973) (lf 117653516009479) (lf 1187973) (lf 1187973)) (node (lf 31339772796967) (lf 963882476215304244) (lf 31339772796967) (lf 31339772796967)) (node (lf 15034212566) (lf 124809334964250) (lf 15034212566) (lf 15034212566)) (node (lf 3482023) (lf 7969849208440028119066) (lf 3482023) (lf 3482023))) (node (node (lf 10134659219) (lf 139646433181701) (lf 10134659219) (lf 10134659219)) (node (lf 56630687899719) (lf 963882476215304250) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755045) (lf 124809469542470) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260741) (lf 14765506622) (lf 3260741) (lf 3260741))) (node (node (lf 1279039888305635340) (lf 6040240156) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8707854109071898132620) (lf 1117004866096398412) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523751535) (lf 5903633721598635327502) (lf 8523751535) (lf 8523751535)) (lf 3391859)) (node (node (lf 15637881001) (lf 1117019159478976540) (lf 15637881001) (lf 15637881001)) (node (lf 990910679371776148) (lf 1022413881831981068) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16712114405) (lf 96766955749396) (lf 16712114405) (lf 16712114405)) (lf 1026916379263352837)))) (node (node (node (node (lf 1597573) (lf 123151745187845) (lf 1597573) (lf 1597573)) (node (lf 34637904994319) (lf 1144009971319881774) (lf 34637904994319) (lf 34637904994319)) (node (lf 118211661586583) (lf 124809469083662) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 84672461881366) (lf 2039929) (lf 2039929))) (node (node (lf 13624270987) (lf 1026932871938015237) (lf 13624270987) (lf 13624270987)) (node (lf 11585104751532957843482) (lf 139646433460276) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123709890896033) (lf 16845635616) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326229) (lf 7010591498306157215776) (lf 3326229) (lf 3326229))) (node (node (lf 84023517546404981246148614) (lf 1080990363332509798) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7047094345) (lf 1117010363385823290) (lf 7047094345) (lf 7047094345)) (node (lf 8855486620552901755048) (lf 2056414) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408215) (lf 14765719640) (lf 3408215) (lf 3408215))) (node (node (lf 6509830161) (lf 963882476215304220) (lf 6509830161) (lf 6509830161)) (node (lf 62127843418129) (lf 1008923972597448790) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192074449) (lf 7305658328797149446158) (lf 132507192074449) (lf 132507192074449)) (lf 3408255))) (node (node (node (lf 1220741) (lf 3892756485) (lf 1220741) (lf 1220741)) (node (lf 8781505959783715651726) (lf 1008901980485697582) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12691792317210438467608) (lf 1022431474555158548) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1121531562716496056) (lf 999903580947726358) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 79174434898054) (lf 131950321729614) (lf 79174434898054) (lf 79174434898054)) (node (lf 1564857) (lf 131948912164918) (lf 1564857) (lf 1564857)) (node (lf 107598678076773038304280612) (lf 1022425978204897318) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309863) (lf 127554087092256) (lf 3309863) (lf 3309863))) (node (node (lf 5973155865) (lf 139646903238780) (lf 5973155865) (lf 5973155865)) (node (lf 6107521035) (lf 1080990361923141690) (lf 6107521035) (lf 6107521035)) (node (lf 2056429) (lf 8559982881516640485388) (lf 2056429) (lf 2056429)) (lf 3375457)) (node (node (lf 1368103) (lf 8322138140) (lf 1368103) (lf 1368103)) (node (lf 1080978823225868432) (lf 1144050653250650202) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 974931) (lf 108861181181966) (lf 974931) (lf 974931)) (lf 9060335644))) (node (node (node (lf 335877) (lf 136347495350277) (lf 335877) (lf 335877)) (node (lf 16174686353) (lf 1144009971320455214) (lf 16174686353) (lf 16174686353)) (node (lf 136904298930377) (lf 15234940950) (lf 136904298930377) (lf 136904298930377)) (node (lf 1720444884832075838) (lf 7010501423015074758682) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 11879456911) (lf 1144031961552699397) (lf 11879456911) (lf 11879456911)) (node (lf 1613893) (lf 1035953265466703926) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 1022425979412856888) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277113) (lf 118759067680816) (lf 3277113) (lf 3277113))) (node (node (lf 3959644171) (lf 6040223772) (lf 3959644171) (lf 3959644171)) (node (lf 121510062301381) (lf 963882478765523020) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194637) (lf 999903580276637708) (lf 7584194637) (lf 7584194637)) (lf 3506535)) (node (node (lf 7046766629) (lf 1026943867054456860) (lf 7046766629) (lf 7046766629)) (node (lf 14832787605) (lf 9372063008604333998182) (lf 14832787605) (lf 14832787605)) (node (lf 2056403) (lf 84672327663636) (lf 2056403) (lf 2056403)) (lf 95666437537838))) (node (node (node (lf 1253521) (lf 125351036928005) (lf 1253521) (lf 1253521)) (node (lf 34638307581975) (lf 1117010363385823284) (lf 34638307581975) (lf 34638307581975)) (node (lf 17047478486) (lf 1044959918455324698) (lf 17047478486) (lf 17047478486)) (node (lf 3211529) (lf 104463939911706) (lf 3211529) (lf 3211529))) (node (node (lf 10403111059) (lf 1080987064797626464) (lf 10403111059) (lf 10403111059)) (node (lf 98531217821732469624815622) (lf 1080976068271767610) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642281) (lf 1022435876628267088) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211591) (lf 108864805060676) (lf 3211591) (lf 3211591))) (node (node (lf 4228128795) (lf 131948911968284) (lf 4228128795) (lf 4228128795)) (node (lf 43435743043599) (lf 131948912263246) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449927759) (lf 82472901722126) (lf 7449927759) (lf 7449927759)) (lf 3252619)) (node (node (lf 1400995) (lf 131949717749788) (lf 1400995) (lf 1400995)) (node (lf 1098999269854576788) (lf 1022431474018287628) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8523817079) (lf 7969849205141493235732) (lf 8523817079) (lf 8523817079)) (lf 1116988373152940037))))) (node (node (node (node (node (lf 90119) (lf 1144009971924451374) (lf 90119) (lf 90119)) (node (lf 1450149) (lf 95661404356654) (lf 1450149) (lf 1450149)) (node (lf 65426780905495) (lf 1044959917515800588) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800663) (lf 114359142055956) (lf 8523800663) (lf 8523800663))) (node (node (lf 1646761) (lf 136348368306234) (lf 1646761) (lf 1646761)) (node (lf 66524279136309) (lf 1117015860944044084) (lf 66524279136309) (lf 66524279136309)) (node (lf 193520556703776) (lf 1022413883174158368) (lf 193520556703776) (lf 193520556703776)) (node (lf 3178765) (lf 118757591285786) (lf 3178765) (lf 3178765))) (node (node (lf 7748434236364146507923) (lf 1035953267547095140) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1035945575462789254) (lf 6040436794) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 128108608659657) (lf 16846028880) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391821) (lf 8560262135479863541828) (lf 3391821) (lf 3391821))) (node (node (lf 4228079639) (lf 5234966556) (lf 4228079639) (lf 4228079639)) (node (lf 12322920480632667160590) (lf 1080987063388209230) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175194343) (lf 84671925010446) (lf 16175194343) (lf 16175194343)) (lf 3187075))) (node (node (node (lf 1335435) (lf 126450682724357) (lf 1335435) (lf 1335435)) (node (lf 97318524510351) (lf 1008901980485533742) (lf 97318524510351) (lf 97318524510351)) (node (lf 9076798002144061571270) (lf 16845488142) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775456473) (lf 990879889018322966) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 9887580933094851559428) (lf 1117004866700378188) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4228341815) (lf 125351036928054) (lf 4228341815) (lf 4228341815)) (node (lf 1013430876934635680) (lf 1022424878559035428) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3490077) (lf 999903581618815008) (lf 3490077) (lf 3490077))) (node (node (lf 117657878806662) (lf 126452763689062) (lf 117657878806662) (lf 117657878806662)) (node (lf 15638012103) (lf 126450683035706) (lf 15638012103) (lf 15638012103)) (node (lf 893027) (lf 6493920523659648335884) (lf 893027) (lf 893027)) (lf 3211609)) (node (node (lf 2617548835) (lf 1080976068271767580) (lf 2617548835) (lf 2617548835)) (node (lf 101553901350691461298454544) (lf 1080987063388209242) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1085498367919587536) (lf 8560081961807954444302) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 9060139013))) (node (node (node (lf 319495) (lf 9060335670) (lf 319495) (lf 319495)) (node (lf 1369155862660448272) (lf 1026916379263713326) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 14564384969) (lf 16845537300) (lf 14564384969) (lf 14564384969)) (node (lf 1007675) (lf 14765178902) (lf 1007675) (lf 1007675))) (node (node (lf 2214731791) (lf 8926494798) (lf 2214731791) (lf 2214731791)) (node (lf 12819243169) (lf 1035945568885194806) (lf 12819243169) (lf 12819243169)) (node (lf 134705812644005) (lf 15235072038) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260721) (lf 14899511332) (lf 3260721) (lf 3260721))) (node (node (lf 10805780629) (lf 963865983540641820) (lf 10805780629) (lf 10805780629)) (node (lf 44535388872717) (lf 136347764326458) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958091) (lf 8560009903114404757516) (lf 1958091) (lf 1958091)) (lf 3514795)) (node (node (lf 8486285992611741450374) (lf 1035945568885194780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107619411) (lf 1117015861212676192) (lf 6107619411) (lf 6107619411)) (node (lf 111830139851395718072385586) (lf 127552879132686) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 6040027143))) (node (node (node (lf 598057) (lf 139646903238710) (lf 598057) (lf 598057)) (node (lf 31339638579221) (lf 139646432886836) (lf 31339638579221) (lf 31339638579221)) (node (lf 1558312547386998810) (lf 1022418280818081818) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 1148555360443678942) (lf 999895884634652698) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 11879587985) (lf 131948912263173) (lf 11879587985) (lf 11879587985)) (node (lf 13758963909) (lf 1117019159478976566) (lf 13758963909) (lf 13758963909)) (node (lf 135805189808295) (lf 16845832248) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473723) (lf 114361557975096) (lf 3473723) (lf 3473723))) (node (node (lf 10403070090) (lf 136347495333916) (lf 10403070090) (lf 10403070090)) (node (lf 130306155323533) (lf 1117004865827717196) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177933) (lf 14765096972) (lf 16175177933) (lf 16175177933)) (lf 3285391)) (node (node (lf 11879653543) (lf 1144037459110920220) (lf 11879653543) (lf 11879653543)) (node (lf 14564237461) (lf 1022395190134030348) (lf 14564237461) (lf 14564237461)) (node (lf 2007157) (lf 999887088138846228) (lf 2007157) (lf 2007157)) (lf 95666437734446)))) (node (node (node (node (lf 286731) (lf 8925954100) (lf 286731) (lf 286731)) (node (lf 1941645) (lf 95661404373038) (lf 1941645) (lf 1941645)) (node (lf 12618104419007622332438) (lf 1022401787338113038) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7986667575) (lf 5903651740395191353366) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812045835) (lf 139646903238714) (lf 1812045835) (lf 1812045835)) (node (lf 11511308765289750265880) (lf 1117018059967332404) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123710025212113) (lf 1022431475360464928) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162383) (lf 127553684439066) (lf 3162383) (lf 3162383))) (node (node (lf 10182728842672787832836) (lf 1117018060839911524) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 5436416071) (lf 136347495546938) (lf 5436416071) (lf 5436416071)) (node (lf 136905372803301) (lf 15235481688) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408207) (lf 14899789894) (lf 3408207) (lf 3408207))) (node (node (lf 1288063580436086798) (lf 125351036928028) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 44535523155985) (lf 136347764326478) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040911023) (lf 990879888481452046) (lf 16040911023) (lf 16040911023)) (lf 3416479))) (node (node (node (lf 7158066364012550996100) (lf 136347495333893) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015105904807) (lf 95665833590830) (lf 105015105904807) (lf 105015105904807)) (node (lf 9076798002144061472918) (lf 1022407285298987028) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641238713) (lf 7010555464011580047382) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13758505101) (lf 1144026464464650316) (lf 13758505101) (lf 13758505101)) (node (lf 8523341883) (lf 112156226453558) (lf 8523341883) (lf 8523341883)) (node (lf 1876195) (lf 124809469263908) (lf 1876195) (lf 1876195)) (node (lf 3522847) (lf 990900780410650656) (lf 3522847) (lf 3522847))) (node (node (lf 3825410071) (lf 1144046255204073477) (lf 3825410071) (lf 3825410071)) (node (lf 14564335817) (lf 139646433181754) (lf 14564335817) (lf 14564335817)) (node (lf 909355) (lf 8559955859918876213260) (lf 909355) (lf 909355)) (lf 3359067)) (node (node (lf 1351717) (lf 117653516173340) (lf 1351717) (lf 1351717)) (node (lf 132506252353741) (lf 1117019159478976602) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367650955440) (lf 990896381156114446) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 8926494727))) (node (node (node (lf 1368199) (lf 8926216246) (lf 1368199) (lf 1368199)) (node (lf 11879702673) (lf 1144009971320176686) (lf 11879702673) (lf 11879702673)) (node (lf 136903762043081) (lf 1022408384944848918) (lf 136903762043081) (lf 136903762043081)) (node (lf 208915598884980) (lf 7010483408616565243930) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 3288473613) (lf 1035945571099918422) (lf 3288473613) (lf 3288473613)) (node (lf 12416589985) (lf 125351037190198) (lf 12416589985) (lf 12416589985)) (node (lf 8707908163813707907236) (lf 1022431476434206768) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424565) (lf 101166210285606) (lf 3424565) (lf 3424565))) (node (node (lf 14563942553) (lf 95665833492508) (lf 14563942553) (lf 14563942553)) (node (lf 12249124497688531386380) (lf 1117004865827618892) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056395) (lf 7010555458514021908492) (lf 2056395) (lf 2056395)) (lf 3457381)) (node (node (lf 1384489) (lf 1144031961552699420) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 9372026978707803340900) (lf 1728707) (lf 1728707)) (node (lf 2007251) (lf 7969669061156398088212) (lf 2007251) (lf 2007251)) (lf 136348368306204))) (node (node (node (lf 1253511) (lf 112159112134714) (lf 1253511) (lf 1253511)) (node (lf 11363716797751741530132) (lf 131948912001076) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15034196172) (lf 1022431474957811738) (lf 15034196172) (lf 15034196172)) (node (lf 9408965512754617893054) (lf 7231979445490303877146) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1204243) (lf 8322236421) (lf 1204243) (lf 1204243)) (node (lf 1630279) (lf 1144050653250650166) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 15235317828) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3547567) (lf 127555697705016) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 112155286749212) (lf 15944730714125) (lf 15944730714125)) (node (lf 8707854109071898132676) (lf 8855473095452583051340) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941709) (lf 8559955861018387841038) (lf 1941709) (lf 1941709)) (lf 3457393)) (node (node (lf 15637749925) (lf 125352647884828) (lf 15637749925) (lf 15637749925)) (node (lf 16443482261) (lf 1022405085738827788) (lf 16443482261) (lf 16443482261)) (node (lf 8389566565) (lf 990882087907393556) (lf 8389566565) (lf 8389566565)) (lf 95663551791109)))) (node (node (node (node (lf 1138821) (lf 117653515960325) (lf 1138821) (lf 1138821)) (node (lf 26941189349391) (lf 1026916379263418414) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311441649815) (lf 1022431474152505358) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783975) (lf 7969687076654419230742) (lf 17114783975) (lf 17114783975))) (node (node (lf 13624254603) (lf 963882476215304197) (lf 13624254603) (lf 13624254603)) (node (lf 136351858360472) (lf 1117024657037197364) (lf 136351858360472) (lf 136351858360472)) (node (lf 123710025113761) (lf 138003608764448) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227925) (lf 91270202834976) (lf 3227925) (lf 3227925))) (node (node (lf 83572884127876) (lf 1144039658134208517) (lf 83572884127876) (lf 83572884127876)) (node (lf 5973286981) (lf 1008923970718318650) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803241) (lf 2056412) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211601) (lf 14765654096) (lf 3211601) (lf 3211601))) (node (node (lf 2214830097) (lf 8321974300) (lf 2214830097) (lf 2214830097)) (node (lf 62127843434513) (lf 1117010363385856086) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488510992464) (lf 7674584203072756809742) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3539325))) (node (node (node (lf 303109) (lf 8926494772) (lf 303109) (lf 303109)) (node (lf 7010555477762724118670) (lf 8412634127599762243630) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53332287348761) (lf 1022418280415428628) (lf 53332287348761) (lf 53332287348761)) (node (lf 1121531563521933496) (lf 7674701301061115166742) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5301985295) (lf 125353251864654) (lf 5301985295) (lf 5301985295)) (node (lf 8523341871) (lf 6040436790) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 1022418281623388198) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 118757993938976) (lf 3227941) (lf 3227941))) (node (node (lf 5972893717) (lf 136347764326407) (lf 5972893717) (lf 5972893717)) (node (lf 5302231115) (lf 1144037459110920250) (lf 5302231115) (lf 5302231115)) (node (lf 109412288176133264657432618) (lf 6493947545257412608012) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3490139)) (node (node (lf 15369281699) (lf 126450682937372) (lf 15369281699) (lf 15369281699)) (node (lf 132506252353681) (lf 131949717749850) (lf 132506252353681) (lf 132506252353681)) (node (lf 958547) (lf 999906878945787918) (lf 958547) (lf 958547)) (lf 3489890309))) (node (node (node (lf 598023) (lf 126452897726518) (lf 598023) (lf 598023)) (node (lf 1450129) (lf 9371981913024715604014) (lf 1450129) (lf 1450129)) (node (lf 15101272217) (lf 124809334931478) (lf 15101272217) (lf 15101272217)) (node (lf 1720444884832141422) (lf 999887088541499418) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 5436219409) (lf 1117010364258517078) (lf 5436219409) (lf 5436219409)) (node (lf 13624729795) (lf 139646433181750) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 15235153968) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424567) (lf 990900781484392496) (lf 3424567) (lf 3424567))) (node (node (lf 6107144219) (lf 112155286732828) (lf 6107144219) (lf 6107144219)) (node (lf 121510062301387) (lf 8486466156383682871372) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941613) (lf 999900281741705228) (lf 1941613) (lf 1941613)) (lf 3408231)) (node (node (lf 7046766631) (lf 136347495645212) (lf 7046766631) (lf 7046766631)) (node (lf 14832836819) (lf 1080990362728530022) (lf 14832836819) (lf 14832836819)) (node (lf 2023635) (lf 990876590349172756) (lf 2023635) (lf 2023635)) (lf 8321728519))) (node (node (node (lf 1253509) (lf 8926216250) (lf 1253509) (lf 1253509)) (node (lf 34638441930791) (lf 131948912164916) (lf 34638441930791) (lf 34638441930791)) (node (lf 139653010940118) (lf 138003474497562) (lf 139653010940118) (lf 139653010940118)) (node (lf 3514795) (lf 990896381961420826) (lf 3514795) (lf 3514795))) (node (node (lf 10403094675) (lf 139646903238746) (lf 10403094675) (lf 10403094675)) (node (lf 56630687948871) (lf 112156226453562) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642343) (lf 1044959921408114758) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293509) (lf 14899724350) (lf 3293509) (lf 3293509))) (node (node (lf 1279038238836817932) (lf 123151745204252) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8707854107422429315212) (lf 9372062994310682837068) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211023) (lf 7010438366023221690382) (lf 7584211023) (lf 7584211023)) (lf 3424627)) (node (node (lf 1400875) (lf 126452159528988) (lf 1400875) (lf 1400875)) (node (lf 1098999269854691476) (lf 1022418279878557708) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2040053) (lf 7010591491709087449108) (lf 2040053) (lf 2040053)) (lf 1026916381478387758)))) (node (node (node (node (lf 1138823) (lf 123154228576308) (lf 1138823) (lf 1138823)) (node (lf 34637770711055) (lf 918829986595946542) (lf 34637770711055) (lf 34637770711055)) (node (lf 135804653068487) (lf 1044959917650018318) (lf 135804653068487) (lf 135804653068487)) (node (lf 66527500640313) (lf 6789122477532624715798) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11476885643) (lf 1026932874152804428) (lf 11476885643) (lf 11476885643)) (node (lf 11585104749883086422042) (lf 112155286782006) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709622460577) (lf 1022408385884373028) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277079) (lf 7969822190140798730272) (lf 3277079) (lf 3277079))) (node (node (lf 83573018345606) (lf 1117019159478976517) (lf 83573018345606) (lf 83573018345606)) (node (lf 7047159881) (lf 117656066375738) (lf 7047159881) (lf 7047159881)) (node (lf 9150634525732254580904) (lf 15571116136) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3424599) (lf 14899937368) (lf 3424599) (lf 3424599))) (node (node (lf 10625756950164750401552) (lf 112156226453532) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 62128917192777) (lf 8486529212276024311894) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507191877809) (lf 7674593210272011567118) (lf 132507191877809) (lf 132507191877809)) (lf 3441023))) (node (node (node (lf 1351813) (lf 8925954102) (lf 1351813) (lf 1351813)) (node (lf 8781505959783715618958) (lf 95665833754670) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12691900403601495359512) (lf 1022435872601735188) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1121530463204868280) (lf 104463671476246) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 95667176464518) (lf 131950455947342) (lf 95667176464518) (lf 95667176464518)) (node (lf 1564849) (lf 8322138166) (lf 1564849) (lf 1564849)) (node (lf 107598382910851810972958756) (lf 936839988602601510) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3408175) (lf 7674593222366639472676) (lf 3408175) (lf 3408175))) (node (node (lf 10268893333) (lf 95661135872028) (lf 10268893333) (lf 10268893333)) (node (lf 13758980291) (lf 126452159529018) (lf 13758980291) (lf 13758980291)) (node (lf 1941707) (lf 84671790792716) (lf 1941707) (lf 1941707)) (lf 3408225)) (node (node (lf 30239724199971) (lf 139646433083420) (lf 30239724199971) (lf 30239724199971)) (node (lf 1080987069898653840) (lf 139646433460314) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 974899) (lf 114358739402766) (lf 974899) (lf 974899)) (lf 117653515763717))) (node (node (node (lf 598021) (lf 136348368306230) (lf 598021) (lf 598021)) (node (lf 3691421747) (lf 3892756532) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930329) (lf 16845553686) (lf 136904298930329) (lf 136904298930329)) (node (lf 14093884496544902529086) (lf 7010510430214329516058) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14026940559) (lf 1144031962022789206) (lf 14026940559) (lf 14026940559)) (node (lf 11953832472922519257092) (lf 1080989262411497526) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407277777063) (lf 1022431476971077688) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309881) (lf 14765391920) (lf 3309881) (lf 3309881))) (node (node (lf 6107389979) (lf 123151745187868) (lf 6107389979) (lf 6107389979)) (node (lf 130306155323589) (lf 9371909871923351961676) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501029) (lf 990899679556829196) (lf 8389501029) (lf 8389501029)) (lf 3260777)) (node (node (lf 3825606697) (lf 1035951066443415580) (lf 3825606697) (lf 3825606697)) (node (lf 14832836805) (lf 1144040757646032998) (lf 14832836805) (lf 14832836805)) (node (lf 1859795) (lf 6493974571253223391252) (lf 1859795) (lf 1859795)) (lf 95666571755566))) (node (node (node (lf 1384593) (lf 125353251864634) (lf 1384593) (lf 1384593)) (node (lf 93696104730989123407855654) (lf 123151745499188) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843297) (lf 15234973722) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 107762474844186) (lf 3227913) (lf 3227913))) (node (node (lf 12013723795) (lf 123153624596485) (lf 12013723795) (lf 12013723795)) (node (lf 98531217821735768226848774) (lf 1117004865827602490) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108807751456828358694338600) (lf 124809335406672) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227975) (lf 7969930296323065118788) (lf 3227975) (lf 3227975))) (node (node (lf 2214780943) (lf 136347495350300) (lf 2214780943) (lf 2214780943)) (node (lf 12322920481182758551622) (lf 136347495645262) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449927727) (lf 5903651735997144842254) (lf 7449927727) (lf 7449927727)) (lf 3375481)) (node (node (lf 11745452195) (lf 1144046255204073500) (lf 11745452195) (lf 11745452195)) (node (lf 1761367) (lf 1022435872064864268) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 999903580813508628) (lf 8121147495) (lf 8121147495)) (lf 1116988374025961518))))))
set_option maxRecDepth 524288 in
private def p24280 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x200c43186090cbf096432f4551895e154232fc03b007e20dc108864303ee222c156865f04c21e7479b82988eb31d643c287108aa317d428784ca8a8b1f7c01d803f205e15442a285a50421409622484268e9f1dc43a745458a8a4092815c45507f140663be867f00d10e9e1d3901900d11f7e2a287df204b09642d64d118e9a1e143c84cfb828602223f6d0330fda18e2664c45f01111fb60a690308eeb1e3c3ba85c68fbf40bc81590250ba6172c3ef86390b4a3d546888cd90bba174c2a88545009a012c027805118be309c664823b19f610b410d84030fd9411639386958f121a52812c3b707664092821c317088540962378d1699cf1acc0cf47df8fbe0edc224864920491f7e31985a50a2e116c044854500961544027823b009a339c66c8c5f184e332413d821b0fbd41060a2811ea07f117c81ec3b7011140ee140879f20731e1436b47878be61dde3c287770b8d1b363c786cc8e531df4394468f8f0e1a3a81bc6050af610b4177865f1f5a136281acfff0dcd1a263c48688a067053c818c0e7011140be2a2902d84b216a2815c5d30a8a172c28a85a720530cbc31a502781d20222812c4731a39408e7ff86d0a0433cdc36a501f88861a0603486810e55406680c867ea03b0c6c09d848108860ea480dc72920331df438c5017859216a235bc77d0d6d246e48c891b0111405606f8088a0270544044416584a20b420b1c165004a058a12ec25d04b60222235c24b0b1608f21fec29d0dd611aa1fac3f50b9e0ff2808c199090d403e16c82d507e54036322826302be3d0423286eb8dd61bbc39c4fef8c92185c2c686689e97191c1548f5c8e5f121c7a5872e9d87183c7f7471f8f0a1c7a3b1cf0509723b0a29bc577071a14dc3b1837e8e2b1d1c38a4ec79e1612e4763500b82a207c4804c0eb01113d5e32381591ead401e37786eaa00b092411c5003849208f2800c6d91fff1dc43ad4f918c8e0aa47c847998c8e098c15382988cb31e6437086430cb216fc14c4ffd9e9e1e2a7fdc64702be119a39fc78f0e7d3fe63c5870d8f361c327cac4ab1f293fde5328ff58c860ad47ae4ff38c0a15ec32b4ff181ba02f27f7c11b05053fb617b84d89f571d147d54feb813205827f4c32d01113f9e1e384629fcb1a040344fe383de14827f0c0b71b891d8e3b1878f0e1d1b7e39d86de9fbf0f1c2054fcf888a3f3a7eec5750ca53f6e33c86569fb315d432b4fd78b1616b23b2c7650a6d3f562c486669fa718643334fd185ee3c3a339c6730f193e4e1c6859a8cf319143cc879d0cf219cc3c587311f2614a43284f9d8c8a0ce42b18f9c8ca719143a286531f553f3e1e6842a8ca71cbc32b86790b66194a7e6c79b0e5d3eae322846708ca14b47d5465d8c8619727e5c081010a06927e4c5810cb93f1e7a5870c9ebb182432d47458c821e643ce86790ce61e2c3988f5c8cef19dc3a24fc581fa049a7e1c5751ea510be1e783d1005d10a621785d708513f062c186430c120acc32c464b8c86192c33a8fbf8c8618142bd86589f7b12ac26e4fbb83d607942664fb9896212d40e347618cf21d8429b4fb78a6e1e2c3cd87608e6f19dc39b4fb58ac63ece3218fb10c963d163c586790e5e1e647a24fb18676160432185b30b6e195c1df84629f5f1e3c398433f86820cfc01743bf877e1cc27d6cf970f3d3eae2de86569f5312cc25a802e9f4f181c32b47098ee21c227d2c5ef0c9916662cc8fa38f1a1e3c3b54fa19e4e1da27cfc3390c863e763ce86730e621e6433c878b0c9616dc2314f9b8aea3e6632186588dc71e2c33c87990cad19d67c3879886fb12ac37186e70ce619d435f87570eca088c26e837d0a6d3e5e3c287589f2b0bdc26e4f938c8a118c2db864e9f23098c14c4f8f8a5614d42cd821707053e3605b811b03213e2e0fc82630541195e32186569f131cbc7c3c79b0f151b063b886c08243030405f802500fa04827c2c04f038a163c7b5428f851e01a436e86818ece1a027c1c2d506053e0601f81e5035206ea07dc0fb01f217927bfc5d90bc6109a7bec4970b593ace18f831b1d653dee01e814901113de602882d706013dce0278f729d2707840ee8e929eef013c0f48088801f03dc08b4001801e00040ed81b29eeb03dc0a481169ee7072401683049ee30c8c1e04f6f80a20c9c0444f6d9d7a165475a4f6b83ca013c0d481c88df71e1c37d4f698c9218447ad4f67875602227b2c2a103221b8c3c786aa9ec719047af846705361cbc2dc8f618cf2194e3c586529ebf190437086e90cf219dc3c587371ebb119423385b70a52194a7adc591057219a27acc2ab016e06327abc29f0b8a11a27aac293052a02227a9c6430c120ad432f4f518eee1e143724f4f8f361b827a6cf3f09053d2e3cd873c877f19cc3ce43b9877202041df4f498c861b8c37486730cee1e7439b86570a5a119a7a3c4af09953d1632185810676195c2de84629e870cac31a4f4182be0a8279fcf270e793cf625782eb09a53cee321865b0cba16cc292864c9e6b190c0aa8f350cf21e2c32785b30b72196c14d8f398f3a3cde3c786e29e6b190c3708799053616fc32d4f3384c20a62798c6430e5e1cc433c86730f161e7432585250cad3cbe0af81f908ca17141504f2d8bd2158c3264f2b84c60a7a794c64502be0a72793c79b0f31146e19b82f706fd146628c80870a35) (q (ReplayFast.packedGroup 6 0x43a3aac6471e550bee02482fa85fb012417e42f980920be217fc04905fd196e321865a89b712ac26d47078f1e1c1a3a5c78f0e951d1e3cd8754802b1d9c00a46f58ece1bd2346c7670d191c063b3875e8d8f1d9c36346ff8ece1c02379c77d0de51aee3be86ba8d2f1df434b46ef8efa1bfa369c6ef0da51abe37786ae8d531bbc35447238e8e1c8a385c7470e151ab63a386ac8d4f1d1c353474d8ee21d9239dc7710edd1cb63c287828d9f1e1436746f98f0a1d32376c6ed0df11c6e376872c8e071bb438d46f18dda1c0a364c73b0d911af639d86bc8d731cec35c46858f121bc22e3c77b0b8d1a0e3bc85c680d31a14034467d8d0601a233dc67d00d119c633d8068802b19c400a5073855e057c14d85c50c860a7429a85bf0a5e3e643ce87318f1e1cc42344fc98c863f2214cc64705310a8632382a08537191c14d429f8c8e0a7a328c6410ca13cb63208f2c88cf191423344638c8a118a232c64508c911a63228468897b12a425e44c18952130225fc4a9097d130e25484c285af014416b505d80964172820c04d2081417e324905e9c0719247014ff180963fc282dc56720b511ae0fd846a9fab19247ea4fd38c923f4a7c2c1e51f093eee2578fba9f0701447c14fc5809a3f12838c5811f4d3dd601e8f74801f00f40074f5b8c923d6a0e2c04f0389071e02781c68393013c0e441cd809e0732182c05106090c26028830886070144181430180a20c02183c051060d19ae324866a8cd31924334466d8c9219b2333c6490ccd19be324866e8397013c0e540b1807602c216dc4b305b5045e01e81168183012c06044ef896213ba091c04d0245049e0268126824b013409240bf809602fa05dc04b017502f602580bc823f013408f44cd895e1332268c4af09a113b625884ec89d712c427544e9896213a20ddc03f03750bb602082ec899f12bc26744d3895e134a832c04b20c91d6e01f875a8aa315942a8504d8ad241327dcc04f1f7141be0af8f5f1e5141b60b18e68874f035c1d3467f8c2217dc31b424780d219fc3be86c5048d412e8258222874f0c3c1d3506b8176026c74bc09d0aa9398e7318e9702f6368a834c5e5020e419e2a6854b01463ea21a1c02b004a0d0a832c0df20b90b5e16b8302a0c717342ea8634a0bb027405e50558096013c11d50538bea143c31a502b80a210a27d2c4b50a9a06ec1084f61866e0e2c1c14f438bee116c31c44cb8bea3d0c2654e558c2a17dc713c4490c71363e1e683f88c7f17dc815463d8c7a172431f4cc9894e11746644d3b82d605c469d4881828a050c31c478d8bee0f6c2f2475b80e2008c0dd473f9caa389c0c28d8e8dc3007c01081608cb317dc22c863480d74134035464d8c821b82325c2ad054a219a161c4ab058513763208fa4858715fc306888080d7151416180410aa2137482f806b0fb6208c407883b0abe17bc0fc864a80d7151426e806b0585192e156905480d7417c32080410aa201ac3fb887f1232096482482ad0b06415c2788f33120e1b9c25586050ee21d6c26d81c110a901ae2f8905f007601ac00d803f00f2157c32681c50fbe192c3f088050ff2096410882a90af607dc32c464b8c960a94159888e8c9701ac03c801b038a1f7c01d803f0c95193632687dc8917122c36bc73f0f19193682f864d107e0ab4433464d8abe17c482f803b007e19342c18259042207dc32c883e89bb0b0c32080410aa201ac00d807905461b5c0e287df09ba1f6c411880f1052157c0fc826305320704306857f06fa205226ec2c30dae01ac03c801b038a1f7c15186410082154426e87f710fe241c799825909560704306857f0dce41243b884f10eb6136a26ec25f0be20a8c320803b007e157c26e87e104b208440fb8f608c97193412c821103ee160c2af85f10cb2192a440c1c109b5192e325888089bb01ac03c801b038a1f7c03a80170176157c2f882a30c82414c00c807700d6047c2af85f10546190401f8881038218342bf84dca0ab160c32cc6410cb137c609a828e9b2b00f4020905c8daf202c1518641008215442f8883f10aa1f74799855f0dc11936020855120aa246226ecd950c9a097c25487930f221dc43c2875b0dae137426d827f05de13c425c82691be141862f78e918abe38b6320864c8fbf12c43ef4d959c5a3654160817f1d21417e3088e02a0bb11541fa505b807601041d783789c9b05bc6304ddf9c9a377c0b78d408c9f19043274f3383f23cca3efc5090c261f7a82ccdeb1a9335240b78e5aa0af14242c385a89f0f0f1c23246598c9a3e1c32c47138ee21c4a82ac55f0be21904447880520a707e41308f6185321b867b086e0a0a309942f2504f8c8e07e4152829885870b0c826c03b007e092c0fd82108587200c41b82c30a12249c2bf84f10082154448a84a9007600fc12c821103ee222c323826110c618340e082a509b640d414c504b8d821b9a7a8cf510b8d0b0e161803f19660b0c0208551122a33bc25c8d1e9c0b07446624e038b1219a26f8c03d008237c470184d71c09412601d803f0b52411e2a4821085870b0c431465f84b20842161c2c30b9201ac00d8079205e200c0e287df124e18342bf90470cbe24f2823c58920591f7e2c384ea858715143ef893d0c22162431b85a9058619a23efc7df118d40c630a844d0c691f7e3ef902f8b1609442d447df8b02) (ReplayFast.packedGroup 6 0x2edc5be83a50f3a19cc5c6856308da2d925c6ca81167b17c47164a098322298c5048be317160e9419d879d1f5e119c537c15713f928260c88a63225e28245c68b0d14933d7c8394a09a25e0cec23387390e6e401c3d183a522462d12293c3cd08590e962c08f52832305d4531847103222edc5d28b8b0236183c1e3833b08c61ccc81c871f081e0bbc17b8bd70c2e3fbc2c684ef054606f45a182630505064653183a5172a2df408d8b2904c60a9c4ea816302aa0a6c37486ad032202dc52482b91cf90e9653183a5225e11b489387330e721c7c357900714123fbc29385c5078e2c6c153829a941344bc15182b914a22c3458d8f8d1455149e50486410a4e17a45d18b89226a2f52504c60f0c062e8a293cba121b22c3458d913516790e967b483a50b6e0f1c4e4846d02ae2d64893856321190e9632091390e721cdc8038795225e0e9489b8fef054644ec504825f0be2149c2e34a0994de4044504513b8b7e183c14d8b1aa273118c232833b02ae26e289bcba10c821ccc39b871f0f2a44dc12f85f10eee149e2938e2ca26f2e8453b8a7b152644d608d82f7081d2e86306860f174105d60ba8478a00318340e082c3200209fa899c4ab0c1a1dda898c2a7168944be0af8157132544b60ab9120a257055c894c7450cb5113e03d844ea24f119c2328339078e2d62110c0b70b0a088286cc15f04c64362892c17902fa38e2808c64102b2404288ec2631d853d8605b85851ec143663c284650a664362857c11b0c1e3f7a4a5c33b016e16141c1417594c605d45d38bb713aa0664320894b1652058c15381551cf9252e15c8b29149205543b286e90d5a3d645be417588de0d145318163129642bc88e815702ea2f145988f5f22470a9c5284175a23a055c73e82a7168605d45a04a5184c60a6a4a5ca6305820ae44a5815714a2066472d4a518c8a2942890cf5f0535447e0a28124a23b264c88dc2a702be39f2528cbc514a24044598494b8c8a252c4c9815f0eca1ba44dc873706763fea88cc0e106e540467af87648e2f395423a43a59392252c4c9833d878e07e43c241758332055c2f4864f0f161e547e686a70cee119c0ba9011090a0cec19e831b01a20e9438b86890155072e0f481caa1bb01fc04181a4a15f3fbc32486110bee19a42a184751caa0f3422482950526437431a90af064e147288bc14d034a01fc14b511581020bb2889c5f905d944461e683f6a21f01f41e1510d82aa0a6a106c20d0aa9442e0a0811ea20716047e4838b22063d82884c56d09a5441e130829ea20b0abc79a51038306121a880c7370f46196a87fc09b018113b630984eca01b141480650fd8c2e163433350fb878e181c2f490f99e62118c294852d21ef1b8c71650f589e218d2876c02704c93eee27882ef09d113b628284e909da14e42c78fbb21da0712879c4330c4143c633a8e2ca1df163c27450ed83521332875c2d50601421684a838b210a1e527fece2d1ffa0a6a874c0b71b59439e2c6861709de13a40f58522a1cb0f341f950e382f238fa870c2b91fdd437e0f581c4a1bb179421680ff219d42fe85f879ca1af0b7c37680689edf17ac25d477f8e8e1dfa265c5130995113e30a844f010e021404085f7079a19647b7832d21ad0ba62b582e91e8d436e3ba879ca1b31cdc2e350d787f210b486ac0f5023d434e3398780a1a311b425050cf8286047a866cfed00560c0a865c1a31ea943260fa851ca18f17ac27a86229ecb07d42904a6395d62b4455e833b14c61e2c7e68f6494c7298c862c5f10c9d430e22a8634a18311542fb86348ebb0cec1e387570eba3ebc38a872308d20e1c0c2840e83ff08f411f81ff039142fe7d78462a17b1c7c39950bb8d9219f285cc149022d42de8468466a16b098414d50b381320302806c56b201942c63398e2ca15f12bc17583f9215b03ec08b50ab8cfa1b2412250a988da129a853c1fb0aa9429623682eb079a11142fc83f29fe302647f850a3813202f2850c591213f1844333509d88aa18f2127c24f049a022284dc5911fa53f461838fd0a1330ae484bc5910cd93d967b28466a12b158c716501d8ad64072849c6191eb5146e1c5851aa12317a4847c563210642367c48e2ca117037c05f508981d20692843c17b090d421633b8482a1070f1c840c33908c541fe74681791c9141f61c58f16a0f7364c0c08d7ca0f3077c147507783e6147212bc33b08c5094e12b8252a0eb3ff43b8506b860640fe015811ea06f03f408f501d8bf240361758f469fdb10a421383d5023d3f9e2fa851c9f4b10d43104f9f83f20a827c7c17f1d753e2e388871f08113e1e06e80be9ecb055c4be425384a602227aec2d506093d5e321903686fb16141be43a780920e9a1fec64707f914de19b85369e8316147c74f338c8e3d92797c2ab1e5d3cae025906a8f3712bc7d2478f876a40fa3c4c3391ead1e16153900c899712bc265478381aa40723bec60b1fd91dee2ad8f9e8ef3191c7a0451b8afa146a3b8c6471e651dbe3218f868ecf19147f34121809a04823b2c2a51f151d7e3218f5c853b191c14e44bb895212ea086c0350219136625584d8836b00dc0da41b3806e06ca170c03905c10b7e01c82de85c700e417140ab806602aa053c033014d02a601980a8823b011408e4111806a044205cc0430171070e02381c2822700d4089410f806a))) (q (ReplayFast.packedGroup 6 0x27ce25784b122c627cc8fac4f709f627a286ac4f3152d13fe007806f09fd04fe09f90d48d0312bc25a8680a3e712bc25889df09ea27728f8c0250161318e6338c6304d230aa645c4b9191547be0698246a3db02c40128116a3d717542ef84b109660c0c21651e99a3e343c30f8ce493e712bc25889f309ea27aa8f3c29f23cb14d423451e3895e12d40f781baa3c30f1c23240eb80ea01fc07280eb0f35477e25884b308220c12053c689014d47766878d050902326a8ebc35d06520bb28bcc27b189513fe01e84fea2c712bc258915f93da27ec27989f4a17712bc258807300e21472814c1c904713de6072917898b342ec1214c2781ca0eea419c5d50b9a0cc4814468183da06ea318ccf51a16100c62c43a786f60e9a27fc0f701263ea2273c4af09620214041851c884b1ce4803829a883b0cec23341ad8aea17f47cc4053808a014c6be40578d0210f202ac5390a8208f2029cc27184601240238dbd1b4606b427184e7083a014c31a8637082e18c2029cc23184e011c6d180491b7a06b4273841d231e014c8af8dc080a7109425b80471b4646246d68c23184e01246de81ad09ce10748c784e31b8e135402b80550c3e13fc380872b1ef2014c0914425808e368c8c48dad1846309c0248dbd035a139c20e918f09c6371c7c08d9b084a370430f883323ba3dce1348825822e35c2212c0471b46308c61380491b7a06b4273841d231e457a20ec0491b7a011c6d181ad09c6371c2738c27184617442fb85f923123e046d68d9b104a37041f283e91b7210946b842258ada3d1a0d6c0471b4601246de8c27184608940e48029035a458c20e8f730245458e0248dbd008e368c11281c90052457c6e08f6b1b3617dc2fc91891b5a20946e383270a3d20962fc85f7104a187c6dc883307e209a46b8515f828a458a112c0471b463dac6cd80491b7a021c04182251b82105c182802b024508960238da303d236b40f58dc7010610cc30f863d106609a486a8d7080a7014c02b8141028a364c6e0822508853de60248dbd00a6015c1ff8417087e3702412c61f0972244237ac43d05c61bd4395442584d212e4412441d883a10942f24f73810a020c7b94f7183d20722272c0f5027e048a112c0471b4601246de8c27184611fc2408dbf1b8a0c8c8af84211ef20c1c015802d09c61394091808300fa07147b883bb0ace16a411291d6a3bb04fc0a18d7104d236b2204c3c70811476e0a38116a1bf13bc86f84e8a3b3134c0f78f46a33b17ac8ce511981d244628ebc5a30b3e15528eac3c708d146ee8dd8e2ca3a712940d081a3239e14548e8c5af059e18f28e7cf550112145c31e51cd823e10a28e5c6091f3147261fc836b07ed471e1e38f888b6309742d7c5b10a7216ba3bec4ab0ef93e267168f8904ad471630084351c5a470e8698620a10f0e4c19d85770ab638b43c9878b0f2a1c4c7e686770706421c23351c18c3219aa8dfc11b1c5146f60a18124a3771d1c3c551b98f261cec2cb51b787723c62673d01919cd390617b8e40a36b0b7425d4f3d8bf23cf28d9cf990a5e0a627e9c5891fa546c623890fc8d071d3434151af8e161d428d6d0b90c710f3e2eb83cf0c6a46ae19682eca3530bdc83887a10e260dfa8d3c2dd0691102e2dc85b30b6e179c81c871f0502102c14284330c7146962ba855d0732165a8d1c2eb0aa1468626483f8a33f1d2c3b55153a2a61e7a8cec4fb0975466e2f485f1141546662ad8650a32f156c7164fa19f42195a8cac55b1679464e17583fa8c5b145c0358088820303fc080862d0c4e17920d9c269036518c60a186310c564646091918f820203fc2f2411181e204421bcc5390a8e0dca1b8c3790a7e0dc21b6c36d06b615528c6c6df0d35462e26b81c2a313050c0f48296a30f0334019804501e219ec34a9182a30b16842ce8554a30705c4087518181e605ac087517f8aca147a8bec4990b5945ee2c6866ea2f30d941e15177864e0c1a8bac5c90bae0fda853c5390a8e0dd2376c56f214d1a76376869ca2e7053c23051718b2a3c928b7c08700fe0f02170c4f305c145b62ad859886cf0c4c80c435986b20d9c2aa43e587b20f942f24103820617928b5c0f1021d45a60d581ba898f131c0dd516783ca07128b2c00d014d458e20b8122a2c318cc14b515f88420c028aec0930161456e35c869aa2b3023405c51578122036405e51559f323ce414c45998b3238b27f4c0411fd130c601a80371861454e39686228813180421a8408a2a3344425d45bf8b7e0a628a7c0c9018e3a626c4c0d5019636228a6c31b1a053d761908f5c9e7f197479f8486a2970504092514981b602fa8a3c09302c145162c18f989b1706146c5514383ba3f928a0c5e90c9d1a363468698a27f0ce41a8513d9fca1cac21f513b8ac6194289cc0fd024544de2de852d08c544d612f82809e5307e47944ba18bfa2e82897c3330a45449e15b865aa2430adc2c1865ca1b317fc3bb50c3855607e43bc50118a5619427c6c52b1c592f5e0fd823c97ab057c14f4bb98c22430a5d1c33b0b0a0e1a5bec3bf08cd05d60ba8b7d165227540b181551d192e8671686750cb52e560af912089db17d42764b8d8a62118a5bec175225e29be0b18e8c94131844335476f974a0f1c3b787370f463d4c297878516851dbe537876e83231e7c7a94175832205d45318a091772) (q (ReplayFast.packedGroup 6 0x3eee19b85971f760dfa97cc565205d171e2be85c6a5ef463c0935291a5221c8297acf370ce63e3414c4237a05e08dc0f581fea5c7159497152f383f21d828f2d1e505412e363c8878b0eee3f345c650bd8236055c7ef90bd08c94bc60e0839ca5df057c97684691ea314d42988f510ef14bb6153826302be4a92975c4f709b14ba62fe8fd89f4f15d47d352e78962146468f52e584c209ca7ebc2511fad4556156858303f24552120c73504821c4c2d6838912954b8e28185a88ec3161419b8760a56f0cec95b52e188ea19aa96fc56904214b767938f4f23654b6e2c08656a5b30ab48a24bc189f62f0296bc2ab20e94b5606d80bc9e530aac79452d38c32179275bceb71c8a05e474352d1877e095a967c6e50f3e46ca940d26d0ee110a62c5928087a710ac21483d3060505a60aa8e5a813f027c0b452cd8b1a13a2965c73b0e854b26020803f09a54b1e30c8426a58b01b401750d989564362961c64f25831b4c3cb52bf863e041295ec15f02aa276a95dc56b06e54ae630984e8a56f16143a645538aa6084226dd2630fed0e762b984f70bfe136a1a7c39d019a166c296834ea56b13dc2ff8622a56701f48f85051805600b482852b1871a492a957c469255b14d414e52ab8aee467a8f3cfcd1e9e479a954c55909f6165a8cfc38d0b2d46768ce919f0b2d4a9e0f4823689d7163430b84eaa54b191c39987390eee401c29982a0a5470bdc3ae877ca54305540af89d887fb057c19c83fc82d3040c0b44351866e0d427c9c5771f254a7e27d8bdaa53b1b54140529b812a02c294cc5390a8e0dba94bc4f1035e133294ac7470ed1410627b8bcc88633dfc8208430a52747642908f469f7b15f417b875d1f79171e30784ab05ee472c2e3827d0e46103a948cfff1f7942fe7d383c7217d4a3e12c928d8ad216b2945c6c10db14a26131815f078e3d44528528788e2426a25ec4f1035e157c2f784bc9ecf0ec47b3512982be44a2942c1571f554a0e3088668a50307ec2b48554a4ff057c32e865b0a5e14b42de83fca4fb38b433a8ff4a4f717cc27d9222a4f3009c0148160a16f0ce485b52778a72172433452758b8a11a2908c55909e648449385273a1e23e6281ec3b5207941d683a8b3ca4e313cc161526f84c24432911c2870c06188a8e5c4ab2445131e0fa84c6801304cc004462d8a2a18b27abc4ab1ead46062ad91ca87b30c348c042f980920be21e7c3d9079d14de2ae85369e5f191c7975259863e496287bc5fd21ed461e0969186a35316048d4479b8a761e6a379c31f0de5495609a9254a0430134810410d826a04328c1c1332305462e0eb918a8367076c0d950c78bfe431a92dc1ef24b5489e0a79226a2c307d48b0523b83d648ea075c53b01d546762ac919c8efb15f43be5159818a45628a7c0cb229d362606b8d88a01b17d480647658c8e1d92029c04300a545ee30b917a85af0c8c16b45458a7a15127c2c1a91f093e0e1908f82a39743c48e55045826e4112936d0070f2e193a288c6111fa90ba628882e8a4d7056423352698e6e119a933c467077e3e62932c5250a564552809c1f12025498e2fc84d0a4c301140989018a4bf17d42664235840208d474b525d88da11e2851c0df2145496e26481baa4b3078c92bc13d20311bce09e861f0885002e01c86f32032002c16f525584d2044a929c0e506ca4572363d0e70a31028636386b4813f028404f8554a41b039490651678352459a928c0df0775493e2b38554a04f158c19c8348a0430504813428384c60a0c8108298a49b18647014227844e0374795524b866e0d2211fc323060508de11f8549046d49263c9874f0985491e0a09036a48b036c8515243872645ae05b8dbea1ef17a487b4441825645aa082cfe50e561102081c105020548fe046923ea483146479ec56b1e7948fe06280a886b30d64058523d81b64892918c04919cd48361b080b0a343039490646f581be02f2047c08f2461131e8b081bb098e4682033c06700ca1bd28b0c15122c148ee27181c8a4730c9c1825237844a06ea91ac36b016148ce2c88fef1ee208e2918c0d1068e02a2917c08f015148b60fa808888f702fc15c847a8dbf1b7c350522b8a1e15942d452298d62067a06cc09101b202c2913c32f093e11821b3c04906cd489600c8021011106ae0d58264a31b463408952238eea1d5c7de5221822e17dc07d518180920b4c86b40978266460204ac095012e1552004c035033e1ac43598695203200240874699806a1a6290fc3cd0861487601d80e10111486e16f86fd8d0a1bf2116c5e91c59089e113822d0aa9043607982690219486624881a4a42f19f490ac6df05154116087904508791bfe1e684490bee0fe217cc6ff1fca001417c50eb864243aa909c40318b5484625e874b8e961d5a907c0991f51482e639848118dd305e0638c16951f16546474a8d8bbe173416e83f8951712bc2588a8b151e13dc5464e05a41638146585203827604cc61f46999fca1a6408750d581b2480a54ad0d5152948361b280b0a41707740eb8c9ea413033406a8bfca3e747cc4f15207803e01b405852059a0612046865203812202ea66ad20319aa074c662520383c2075c65a51df864a477a900cc9523ff34042408d0aa3fb30fc2408c3ca3f7323c0b58c6ea3f3169486451f79876100c614516393e6347a60fc21b183d) (ReplayFast.packedGroup 6 0x39340b8816d185532ae0f99372994f32ac5f88347194d4e6e2a1853b059216b280bc5430a76405a9ccc02521714e5e8e482eca72b150c29d85aca58b12d42598075258908b61168622981f3124607817f18c139367268c2ca727150c29d85a8997717542e6863886c30d841764305896212cc20b8304993f327c25c8cbaa72311b41764c8b9916320a9c7c54d0a7608449c6c24b04aa3ee29c5c26104d94e266598ce504d23112979c1eb1f71410625784b1010201fc28e4bdd896212cc9794bd389622f4c27d84f317b92f4e25784b120822f4a9c3c59519ad2a3e64c8a8f190d00360069182a70b13d497353838c720ccc83b520f81fa483a9c0c3330a39307e60f8cc4a6ff0cbc1e0537d86624dca335c4710cd540561979014952f2a5c3ce537b8ab63eca78eceb91e3a120478b5379889218d29bbc51b0eb21df29bac5630bd213dc8dc9094a6df145428b8088a1033ebc33990810b6e42528d4c33723514ce62c09338a517142495c4fe7a18a4b0413948bf917e22f40174f339fce18f25f0c13f085510c62ec8430976b0b0c4c84b89849208425a0c4031c9127ee05885690129088e761928b044514b61318f3283af2ed45f081d70e6e1e5429641d7968227ec0eb8b889f573f347d552ada55a3d8a9aec157083949b615c936e8a5b14b4327511d854e447254bcfaf083914be0bd8db08a5b17c454b42a1878e14b48f282a10f3a14bc7cc510786460c120b2c2b902c93ede13085f126012ea63038f9893c7278c5d44f9582360a0a7c6c60b1f292f1e30692fa93c7278c5e34b3382b2441a543c4a90abe3edc83049e396662a1c2f8826113c605649368b33053e14d47c652698c9a0a7a7c6d2691f190d4e0fc935c86970d4c294834aa6e712c4257851e9f1b1e545998ba9178e2a1c13085f11f1a1ba45999373053d13762b084dca6e705644f1536f83f64dba74ecd5502da3a727cac57d1f294dc62b18b3ca6df1644802536d812600ba880d10108cd4d6e1578f98a4eb36b471a817f1d4147be3238f5897ab057c5ea85c508c9430e1e3815f08d13d660af833b26b61b9c39a86c1a4ea430a1c8c2ab02be0cec35583910dce1cd49b64391833602dc2c282ab03f2191c25486c10e264d6c1108223129615640e9839123dd1aae0af833b1eb21aac7d78f3726db11a42e28f9e9f4b18047d2519f8aee467a9b5c67321294bce1938302a2a3191c97950d38abe4544830422da1a608b29b4c4f105de4b3255bcab7036a2c1a8cfc4fb233d4d9e78c849f1d754d9659681b515a94d8e8938a1aa6c306d44c0535f8c0e272a9aec2ab0539286650c82a9145916fe32e865b0a5e16fa9adc1f9256d4d66389894aa2431e848905291a522103a9abc5750cb94d56279877c9e67046c79952a38c164a8a9a9c6091f214d460fc8f329e5f3f347a78f2ea69f0ae4701534d8b2219a29a5c55b23760e729a4c12f242d454e2fe915325d12f4627b84f317a14d1e22a93458bee18e2805c5f50b1218442654b27864a0c124c8c991164d2cfe16e83f2961742ac0ef81e10c4516f62b185bd0b66423484044cb8aca143c91590530996169c805863694db112423a49919322055c58587370f2a2cfc8628a6c9617119c19d8b0aa687046c72353418bf20bac1b891d91ecd48b6198922ca66f058c99b530d82c64c3299fc339217d4cf6287933b84b216ba99cc5fd0cad4cde0ab8e8ca66b0f34224842a870f1c4c1c35333824a047c30a918ea663009403e8116a65f10d4842532d878e095a992c56726494cae2788a84a0e70abc83952e7895e4b9a932c60724c92ee62fb8bb8a653159c2d445038a064072993c4f5179d40d6827903525e14bee13192fb209d4b3630b92cca64b0ebc2d645338e661ce43bb90070a660a7a98ec08526394c8e1d793218b124a3a1a7c0d3069d1d9e7d78766a63f0e2c925531d80fa0ef2886c263054e443298bc5770726165a977c4fb13e14b468c7811ea59f0a9c977504f84c6413a7e9c4711fa54aa60fc82989f2715747c9527f8aee0e4c954526b85aa0bb28f2cf371f5e4792112c5f90449499e2ba85969347158c2af89a2a36b13c48da50f38bf2407417584f121e60fca911c15905353d2e1898ce69e93151c1bb4a858bda488a13fc26302b23d2413f46b986560fea34dd2d124c909fe150852f0a6a499a137c2dd07f5075e19d926a836b1ae415481b5150a3d2a0dac2a904c6180c967872d20721b3c8aa82870bda488c137826d050209fc0eb81b50d36110498e926e836b069c0da5073a0e63ce493f4a858f3a3cdc5428a508f4b07ec2c5824b047114b680387a50dd21cdc1e38f990a5a11a2863c3af262d2a16542815912d11af67c183f88d73180c2f48f90838713dc3be41b58d7a1ae40e190c703694a969528468a63b401c3d28f4aa61f15a481752658b023e627c8c263055249947168f91261d4c6e0fd823aa63301fc03e8296a62f159c7eb5315875e16ba989c58b251d4c4612882baa26b0a1c89a530fa4ca49ca7c8c78b0a5e3d3c7c8530d82ae3a2a985c1f926014c260aa8ffca60f161c30d850309d14c1693292730a5e4c02874c28721d14bbe131864525dd4c0e2b485a8a603193414c52e38b0e4b8a341c4a90d05467627d919c870b02dc1c250038b22400a97fc14d03494bf60ac8464a5f70704372903904fd)))) (q (q (ReplayFast.packedGroup 6 0x2a3e27985a713710e9e0f5823a814733bc0b180a3074e324c1b08c8f0196010c1ef83ed19222a746168eb3026e326401a820b0412321c7498a8f048d0e9e5f78e4d07da324a051c16319de0e9c68a83ed014533ae2a1866898f347a40eb8c419a3e4e1c68240a399de02cc68a8caf18f2152c2a680a3008217542ef85e10bb61734620849119d6041c83492c500de0692675cd1519d6452a620cc4102de300a675ccaf07be17542ef84af0966109c2488fcb05da4974669c5d50a86334a657c4b11f0531e66778d15095e12cc65782ed08da33bc2a183df0baa177c63c842724ba334e160866898f311d463c4caf8102021490c8c789957150c29d85a685cf12bc2598085010601f40a782e705d90e9e67784b11f060e9c6778d1509220dac2374c6988063172631c0e1008217542a184af0a7612c41968a9d0fda051c0d28f7d21924d1c28c42e78bbe173417383f7028e489408b43a799de0d8467a8d0118c6310401a8d1307be0dac54e8d0b1a3204dc105820908de32bc669847f03b216541d34c6387da344a606c63917a7150c257853b0962146465585ac86c312bc259832906c12f36680837b19e92f0e2f790d295df050489c4093895e12cc049836b222a48d2114c04d01fa08a2574c0e91597053c0d24ac18a9614ec1ef8495029e0dd455ac0e103491fb607385d50b9a07cc65587ed00de06941679346953b177c25784b30b9a0cb49cb4a9199de0fb468a4305864a0c1252bd0c9268d28762ea85df12a30134028842c90d70b2c65d4869865e1182316c36508dd13fe25884b3220d08a625a84b300764db20f3c1e704523ee2075c5430a764e3407592f30b5103ae075853b205e3f5c0f5937c81d717542e68ca901d5114627a84f303ad09de27f817902f63032075d02d0c6d003e0758ce508a2003c13b84b1096a405c00782a301d6254468f85430a9a12bc258902d0472094452b851884fb09f46284451953a003c15184b1096a11440e68a5b14391146075800f054617542a1854d0a76173411c902d0c6e16a4548400f801e2f0c57780eb0baa173431c863709622ba42578ae50a8614ec578855f0bde21a42d6862d156a46ec228462d8baa173407586370a2e18e4433886b0a8614ec2d6878f15b613c42588ae91caa2b2c9bb8ac088a313c443583b3158218b43be8451159521a6257800f17862bbc2ea85cd01d618dc31c83330c3a12c4432886915da14740e78bcd17a6318c9a38ada98c7335c6728c9b1a0a034c09c839f051d2f4e2588ae90ae612bc572855f09e20e248dc9060979b0b046754aef8962003c57484af15ca2bbc27a92e719d60b040078aef1786150c29d8593272616b49be81cf179a12bc57285eb09622ba427a886510d203ac66b8ce51936343c069813915e2157c83087930e9e12ec18b8246979b12c40078ae90bfe12bc57285eb09ea10cc31087810ce641845784bc3801e2a760758a9d04b2295a54ec259152312c457484af15ca4e14577400f801e0afc6754a578baa12bc25885cd270618da52ac4b1096a079c0e44a0d97863222007c00f141a12bc5398a9112d6098c2af85ef261128360078a9c89ff312c0c28c10801f003c27f864d9332055c597400f8a9a150c326905501d612c425a8a0d027e295411d81c9205a020c007895118f9295652a8c6904662f3252ac03d096a12cc04c80f7005d283650691e30c9a254452a4a0d81d6318a27fc54d0c9a03ac29d8a0d14aa478c8168b8909fe4af463144ff81d604fc27f92bd1799295607585d50b9a4e4c31b92e6941b19344a8c0eb0baa14ec2e684f1205e18dc5e9464d94ae12bc52a8a5d0bde157c5068a3112a2193412f8a572446293a816c4b1096a31960f581c8979b3194624827b18cd2f0e8bc8c8494af2f0c25884b50426073452b8cc697872f0c13184b1095e4aa437390071ffe1e5c1618bcd20c22f7a80bc1cd198d2f0e2ea85cd01d613c431b902d17a5295e4c881c1146103ae0758d1f19522f0c15e82c901d6405c52b8a5b998e4e8c6754a57895e12c452b8a5b09e629525e1c5430a9a0b245e1502d8a76150c81651d788aa418a7f4d00519e12f667f48c8c97a72f4c25784b103ae4c9c5ec514da29a0c7c18e8cfca29b453468650bb895e12cc8eb50059a06135c6604fe9990a135c64c4807900e347a676c55f0bde49248304ca9896212d47b84bdd88060412529cced097232a2403ccc709ae33e2273cd1f19de12e465940eb859212c40fa939d0c6612bc40390c9066203ac16584a700f642ec82084e71fd21e6c4708929a17211b48f848e18bbe18fa403c80714a64e6a403d39d0a2a18cc25884b503ea07245ee900523f212c4026886b1252201c8f581c111c2330c6278403197947e69ce84af096614540758543264a0bb429d85ad076e07d42ef8f7b0c7d40162a184b1096a07d40e4854d17870af411c40eb857a150c075854d096212d40fa81c92009294e25784b1066247e2075d39d0c6612c425a81f5039212bc15e829514a64e7c19890c9178603ac9d28cea81d7201407553a5895e12c419890c90b4a4e8e10c8cd6978712c425a81f50392331a529c4b11786294c56d81c119720a9459b53a183ea175425784b10b9a43243f69394a73f4e7431982cb23b903ae40380eb239d4e7625884af0a3207d49be8543251d318e0b18c629c9b) (q (ReplayFast.packedGroup 6 0x1c6c21f83ff08e91fb60078cef09623d74210918718a51e0e48f845112191aee5f8868117ed1a5e18d83a3203610f2349c4af09624dcc28e861d0b261e0a050c19f0142090a348c13b025a3152347c049008e32f2343c13b0cdf04e46704667839e3ee4702465f81aa305a27cc035006e30ba25dcd0d242633da13eccb704fa336a1d3c4af09622dbc5b884fb16d903ae2588a8b01d6114427d8a9281730dac06c400f801e02e464d436183ea3dea05cc361184602e468d43619a2a0b9e2488d1a848b12bc259832d272107969c38d1e839b038456540eb89622a5454540b981b6175405f8f5b08f1028e1909390811b455c61140658b4e458a007ccef0146023405c8cef0a9612bc29d84b3001e01940a383ed01d60bb41ba80e1034a03ac03283ed07ce12c47c18bcd095e07940e685d5095e12c452b91d683cb14ec2a584af09660bb41ba854318c6169a075c4b11f060cb407581e503d332ac4f941e58baa1962032c4b11f062f342ef85cd00ca0fdc2488cd308f101962588f8300ca2f320e6c51913e603ae681837b19ed019625784b306562b04176400f99de003c85d8329095e12cc176836101d2177c2e683f7093e0f042a1854d0a760b3499491e30421003e677836109623e0c0598041028e003c02680f501d6419a007ccef07ce12bc259832905da0d141b084b11f0617542ef842d001e1a2c91f81cd1805003e67783e709623e0c2ef85d5085a12bc259832905da0d841c480410a8607943188065075e25148eb8667001e16044e289cd1392272c2af919c80cb03a41e08cf51806019468541e587ce12c47c185df0baa10b40e6c49708e9019606280330e52051c07480430a9a14ec188806524c23acc62886811eee313462781a7039a32e410841cd989e1aec62d918b0436087c1224065828e03a40e78089009e019412c8cd480cb01940e78311095e12c428f861d18d210fa05cc4b11f0617542ef84af096632341bd8c8f192a0ca485d836105da2fbc1a28033018a48fc34586970e5202e41f38c91062204fc625842d0806498409889c7039e10fc27c861d26e6326205cc5df0b9a30b41fb84410926312c20a8474811b028c677808d017232bc64640b999de12bc25884b301720ca485d80e905da32bc72683af128a26dc4da91d708a233da05cc4af136a33bc68c8caf19ee150c257853b096226dc54789b4811b028c67784bb153a023468284af09660ca41768345017248fc34586870d2e1a3c8ac81cd03ca07a412282e7058e335a173cccd1872336c1039255194907a62ea854305460adc334800e83cb02e425784b306520bb41a2923f0d0e1a3c8ac80e9217617542a181e505460adc007866f092e39320f2c1cd03ca07a4122c2cf058a33320f4cccb058e336a0f2c3e7039a02e425784b306520bb41a2923f0d16031401982ef0082079481083a683cb010c0e78eb319a20b1c67441cd817212bc259832905da0d1491f86870d1e4564109868b0d2e1a240628033008602cc25884b50436073460f81c703d207940e78ce319623acc92a8d0d07ce310a0e6c0e921760bbc2ef85cd0626078433d81cd02120fdc24f8e4c839b0d8402084b1096a0b9c122804d20ce03d40e68c32848b09141f383a7865247ac07490bb1c9a125c32f42e7825203a485d9037048a0f9c72684971a25091625884b5186630a40e381e9025e30da075caef01d217542ef83e7084e125c0d2408d865a023406280c9048a0d8465c8bf4811b12bc259832d05da0d14046868b247e03ac122c4af09660cb417680b317fa0dac17387bd243a07cc0f583a7199e086c66040b986c23022046c4b3095e0cb417680b3196a1fb405c808d074e03ae85d80e9128a393205cc0b30fda32d425784b3065a0bb41a2804301721a4c34886c90d1202a41d3836117ea3a4c2c9824501d6074c5f94e938d2e12bc19684b10a3a43240e781ef17ee2fc401b92551d662fa41f38bfe9c9b0b9c0d249458baa12bc25885cd075e127c28c90c90c710e9e25784b3065a0bb42a1854d17fa0dac3de82e7128a0e9c90e47ed865a01043f64cb5865a010410992f3196a330410d87ed199d32d610992f3065a0d8465c8cb500662fcc10d8bf4997312bc2588e4c996b3a4c074821325e6010c65a821d19720b1465b81df1d66330c24f8aca9d2703a434b84af09660cb417680430436087c74983af0b4a33347be82c519953df60ea8eb315963342759c31124ad3a4e257832d0baa12c42e6851d0a32432483b81ef1996328492a8c3507ce18e254ec4af096212cc647832921760d841768bef068a00cc04680c501521a2c343868f0172084c54e92f3190a086c6438e4d8b4a41da54ec6970dde010c64c8313153a32441f38c2d0882312c7268c89026a078c80c4e4d9952326418982ef17b20bfc1ff91bc953b0c4c02185df0b9a10cc92c83f719121a0464181dd24c204fc62544bb81460e2425d82ef095e26d454e8d1989e22f0c4de4a9d896226dc25789b50a8614ec64c8bd909e626e452a85aa89770bbc0518cef097634542ea85430bbe0f7c1f6836b153a266c4de8d190922109c3339063136226bc00790fb137534661c489b319560e644dc44bb814612ea689c5d50bbe109c577865f8c6226ba25dc4af136a26f42f7855f096226dc2a6853b1c5a1e4c3a784bb098613cc0d7865f1371) (ReplayFast.packedGroup 6 0x302217cc06101862b2c122c08d19350186604808d00c2018c24f84991925018e0688d0480c3302406885d50bbe018421681131a090186604808d048a0be403180611896127462b406399221274684406188fe033c062808d00c2018c00282fb1822321c64680b903ce0b4c2018bd905fa1bec392843c85f7127468a42f9981203440468c8f19fe12446804245896212cc1844229864647aa051c1470349023606680c7011a48245f380a317d6428c0bc8bec8147033404680a3241202e460380c717ce079c5f9811317f6135c122804b241e08a2122c005095e12c401f890709722fc2114c08d019a028c15f8bed02fa2fe2046c0c7011907a600282dd14a6135c64f41dd8c12098c1504113896212cc11f40b9866232e2051c0d319ad00260f081e303ba0024665400599de00141ef8d148127034c0cf4091819a025c34682fa80d30c3c7f2400f86263f92006c1130d2a48a2002c00f19de12bc2598d152176001419682ed07da0d141b5800d03e602440348693187e05c45ff409199de345485d8005095e003c0c991dd048a13c4048400d99de00141968d15217612bc258800d272a4322048c9dd17862792006ccef1a2a42ec002832d001901a65fe8171187900362ea85cd181900263408ca0800b0014004868119523812002ccef1a2a0fb40028c3f001e480c00480b9045233bc68a90bb19fa03548a682ff18e600340498bfe801b00140078cef1a2a42ec8a69203187e33f406a8009017208a401a867b0d2a461c8c18c5501de433a002ccef1a2a42ec0078091001e0014240800919de345485d914d017208a409d84af0966028c01a867b00d21a2434a86f10e360034176808109f20bfc21f920b0c3a07a48ae8bfc83d333c48c191870026314c17e91891fd100366778d152176003c240834506d62ff40b8800d0151028e007800519de345485d83ed23f900160048cef1a2a42ec8a680b90452028c007813b050a12bc2598005068a0bb41f68367074e0be402b83ff03d246f48fb41e9845204ec14282f9203e015c04282ff07fe31fc0f4817117f6100c89c8bea83d318740f443a79a2a33bc85d914d001202e425984af000a0d141f6836705da02140408229001e04ec04980d9016200941d3803505fe015c63683ff0806048c62443a7985605ec605436799de42ec007865f01b24822002ccef1a2a42ec00780911a2a33bc85d914d0012028c05c80050452003c09d828506ce0e9c17c8c090cf601a4344870305f60ea41f68c3a875342ec1f68c3d18560ea41bd859518163fc461a43a799de42ec1f6836b187a30ec1bd80d918150d9e68a8cef2176453400480a3017208a4007813b006a01a480c87030d660d9c604836b00ae407c27c861d0752164c27b83a686cf003c0b8819e85f705b491742f9806e00cc35d422999521a3a002c00f027633bc85d84af04520be427c83a30e321ca42218cf90dde0d9c00282fb09ea23e4236889c89f30ffc007813b19de42ec67880490806314c0a1913918de0bfc1f68c3c85ff05ac34c42f999de42ec00780918186197c9048091246908a609d843d0e4a1bec11480d501a6197c6788ccf05fe079c8024229887a1cac34b82f919e102e66578cee814733bc2588f83001e04ec6778d15217648140518c071a0603548a68cf7009200cc33d869500120fb402b8c4307fe12ec8c1814301de048a051ccf70092003c6778d152176340c06a9205027645341f68c43006a08a2004ccef1a2a42ec8a6800f095e12cc34380a3001202e46868d03180e481406a83ed06d6310c1768035064233dc024822980ae19ec25d86950452025c63e40b999de34540518009001e1a1c85d914d095e12cc1f680b919c2337c5fb8c37090203541b5803505da0c8466e804900ae19ec201869518a2025c1148c66817333bc68a90bb07da13e405180090baa173431d800f0d0e453405c8d1519de0fb485d800f0b4e33f461f8bff01aa024c379867b24161a5404b45a79a2a33bc1f690bb001e064c30f85a7090247f45fe836b012603648fd920b0cbe1a6607986988b4f345467783ed2176003c37989e301aa197c23680d917f913e62ea85cd0c76150c257853b096200d427c8c3f040e187c2d58782817333bc68a80a3001217542e6863b2176150c257853b0962010c05c861f1222248c2d3845081732ffc05c8c188de734540078cef0cf601a434a871b0de630fc5ff8097012631ca051c0a303c2078c0ee8ccb040e328a051c1cf096212d467181d503923312004c7ed001e03346778d152176453405187d107da002462147d1801e33bc0b883ed1885028e68a800f19de028c3e8817107da30da3e8ccef1a2a42ec05187ed001e033401985d50b9a18ec343914d128a48c466e40a38fda003c2ea85cd0c761a1c6778d15217645343e880a307da30fa051c00f019a00cc67784af0966187c4f180a307da407c0248c3a8fa31fb400780cd006617542e6863b0d0e33bc68a90bb229a05c44a2891f0c3e1f44673491f923e33ca4a2c4af09660c84176846d23e51fb6007868719de345485d914d096247fc9028a9123fa1fb467081e3123e33cc7ae8421230e315248fc1e3001e05c4066803300920d9c33d868b0d2a45948c147ed801e33bc68a90bb240a2a448fe91ff08fe03340198687229a120466f861f03c61fb4678804900d2))) (q (q (ReplayFast.packedGroup 6 0xab435d465380021b0a31dc0010fee0ab443f406b80d614942af868d00021a1c3fb865d0f3a3cdc31d887e80d701ac40a8fb3103501ae2f8806b21e2194a035c5fd00d51b162c3928a815700f401f8041114620b479e890b0abe1b1405585fd0c0e075c37f88d28d8b00043fd82b310b502ae2f880010ff6160c939406b8ad201ac05546c38fce3ecc3f846bb90e23ecc43b40ab8156229a35bc5e90be220c2346c6871045197e2b4806a8ca700048a28f990b021f9a31dc2ad0ee1187e12f865e8b7f19d48cb44d38aea0ad48c043218bea0c821b7cf4f1e4e0abc2df4321807e01042b584d280030c8430f8001008200f437f836f007e21544258f3d0aa2210c42d8575267e213a316c1bd0fbd187e02080010bee0c8401f861f2212245230fc36f0c120c8430f887f104617c47c8461f800217ae2fb8041007e44221ecc6130787142431a432186420f0c830886287870f0c3ce906107b1179e0b6816b1a610f664788041000200f437f88db1f5e0f1c23281570fa90f0e7fa836e86430004020803d0dfe1e2c793836f0642212c8268fa710b50c863c58f4f1e4e0dbc30483210552098c8d9432186de18243c58f27209a221415a8f9a83b3245427d892c8003413401f80410c5a00040ec836f10ee06d442741d986de0c840ec907310fd0c861b79073110907661b781d9000213ec2f592e922a63e741bd400183b200041b7803d008223b449a87cf0642235c1e6844507f2179c84a878b1f9a4a12190c607078e4cfc87c85750bde075c343890e83b3000401e803b007e010403c807b03b2229c79e846d0c76243a0ecc00106de0f0c190889f0bf21a1c455861f03b2226a190c03d007600c400e803f008201e403d8f3d08da0fd41b8905b06420e24249852312160c046b493671e4a382c7858f0f0266033427e83d88787000401e803b007e010403c807b096e0f0c236863b87ea0dc482d84930a463b1c79243c386de226c455855f03b33ecc44a40018002076431d836f108606d4437426d850e097c13641d983b218ec1e184fb0d1a13ec1b78f2d0f163c9c99c86528d334ce433a8f2c8787076425b800100ea01e403d904d0a460f0c349c03b008235ac78683471e351a36826892c8ca7413445e463b83b200044f1904d114e12dc03a803f008201e403d81d70a460f0c1cc87631e35076601f804103b218b447d41d9807e01040ec862d8bf244220ecc1d90002413444f807500f201ec291868d121507661b7803f008213c4931890f10aa06d443f400186de00fc79e800109e202ac0ec891509f618ec49641d986de000405584f1007e3cf4316863b007e3cf40ec462d86de13c400c80170036007431684fb0abe3ecc45f863b8ace40ba316c36f116e3ecc2ad862c8b4f13dc48341d991d213ec47240ab926a00fc79e80ab121d000682680008157230c2af8fb311d9000603c807b007e3cf4291836f007a00ec6b58e0d0002243c0eb85590aea24d447687cf02de194a000c03f00f201ec79e8523007a383401d8d6b06de0004496890b0bd2157c71688e90f9a1e2c0b78faa800300fc764803d1c1a00ec6b5800106f6169a000c36f0aea17f41a282130bd2156c116919722da1e4406781d904861cb436286c30c461adc34480010155169e03b8079052e3bba116c5e904d208b21b7c5a70c76413434988af0d3224e401f8f3d123217ac03c807b0a4624c449c893d0d2e00f401f8e0d1d92465c3c8872d06de20ea34cc5a70c761a6449c46938d26169c41d46998c06219a349c5a7209a24c431d8939127a17a434b90950f221cb4349469780ee01d401f804100f201ec27884fb24c6246a349c5a70c7624e454288668d1b0f0c1cc8f1a8d0f00fc02085f90aca134a32fc4a90f0d18ee2d38041007a1bfc46f863b1b2a11b447b88af127a158c84187370f2a2cf441d463b808200f437f85a708ee241403b80750fb206940cc85a7008200f437f88df003201dc09191bf10cd18b6826890a8c3f155c2af855b2592242a2d3c0750572005c0fd80bd200513fe7fd853517a913e62b190b689770614714443f82be0ce47b1443d9c9e362c710442582be109423243a98236102a1d3c5e923890dee4318837050e24d21b7c2690c450c8601e8041088a0fd20d9c32124d504360d9915b02190d9e9b08a0085f7265c1b382fb133217dc4ca85fd0cb60ad44b643678f3a19cc2fc9061131d0bee17d899312aa17e42fb898f132a265c83087910e5a49ec4b642fb8b1225b44aa85f90bee263c4ca899720c21e442b482590e5a4cac2d442f9930e3ecc4c54245950a25b2031cf0106f63bea030c24500c60bec03042c78042045a030c24501862b2c03080cb800a0b742ef85cd07e50186031862d00c1018e0308063000a0b742a5853b06de036467f80cb1835018e03182450186001416e85df0b9a0fe413ec14f011b126c0d24063848a018429d854b000a0b7406191db004a02c41b7814708da0692030cc0900c20be403180cf011a321c06180a303d32a34002406380c60be411484ff011a001416e84af096202e40f48a55059e312c6488c9917b232342018b9f0d02322a0f4c06305f2023413e8a550baa02e42e6863b045213fc10391e9095e12c45708ae7159207a425d427d94aa283413e8c5d04f6331a13eca55058e09f2114c5d50bbe08a4216406380c6) (ReplayFast.packedGroup 6 0x5c03a8001017636cc00d8079000201ac00c8fef038e005c03a80bb0b0600f401f8da11b3235bc10c82691b4e0b246d5401980c6005c03a8001017607dc03b803f00f201ec01882970032085c46388ab126a0dec05b8f3d03b2148c6d54217803201e403b8031052e085c00b8075000202ec2c1832110e243a44434321803a156c00c82170c96160a00cc07900ee00c414b8583042e097c00c811f0546007400b8075000202ec40187ff23361f842ad82871ffa36b40c28e348063160c10b825f00ee006408f82a3003a005c03a8001017607dc03d837d078200c440187e70fe61f842f8855b0726390c7fe81851b7d00c600e80630b0600c4455868710dd00c61be8583042e097c151801d00620c841c087af118e240444588f1072224521c0c5830be2156c1c0887110f6421c43b43818be24c2a1bec583042e097c15180631b2a11b444d88ab10de44b43dc4217803a160c00088630fba1a1c41f401d83ee085c00e885a842f07dc10b8381121601ac27884eb09f6075c03188a3007701d401d804100f6282494185390a8e0de41bb848f0781007600081f70ff601ac10b84f109d624740e0860d125a0e04485855f0c82006c00b8019003a22fc2c182a3110a07e41be8770842f07dc49683811216157c00d80170032007445f80010ff601ac2c1807700f2085c1c281c7123a136c0eb851f11a611c442d829703820a1c766451f8b0617c48dd877c89b707dc0358217070a247403c838100f6147400e83030036005c00c88bf00021fec03a80bb0a3e234c17b80b71b75085e0fb83811216006c00b8019003a22fc00087fb0b0a01d403d83c1042d0e0603181f7114600fc79e4217808200ec03181f7114624b432080010ff615bc442837303f20cd4543406380c607dc45e8217073222cc0358385070207dc0358385097300fc020807900f617ac2b68521099d0e0603188b903ee22f403a807b068a0ef403c851d116e13cc349421780c6231c2b185830be207dc00087e700ea01ec1a283bd00d6005c05d801b00f2085c438826103f24c04151821d04323fbc346421780c6231c2c182170ed619cc9b8421780c600043f381f7117a15e446385630b35018e00081f700c61fec1c685771006158c19b807500f60d141de806b0b06006c01f807907024dc43c987130e760dfc2cb82ef09e2085c96681c70ff2135c75f438180823c1210bc001007e010427884b909b5018e035858303ee085c49685f107020e2c47e8697054602dc031847111a6423c474406380ea01ec0fb8345077a01ac00b8001017600ec00e804122f60c0c03183471a411a5e10b81f7125a158c2c1907511090e060fb807500f60d141de8017000202ec8b5421780ea01ec0fb8345077a005c00080bb007e0e3410b8381016e365a1c0c03d1c0e160c1348ee700760b2c3ea8d6302e23ad210bc55d0b0619042f88e2d071a15742c2833700ea01ec0fb8345077a01ac00b80010176006c03c87930f161c4c39d859b0b2e13c410b8381182a0bbc3b092cd042a1a360e38d9e842f0e342ae8001003601e410b821b0ec2071465f406b80d6160c0fb893111961a343c8872d0f163f34035893d0be200f402088f7265a237c37f886712720a1c30186970c451a3603581f7126224f48ca85828d0f156c96b465f8ab6192e15290748b07160c40f81f7105a00043ed8075002e01ec05d83c1248620522c1c0010fb601ac41d8075002e006c03c80bb102a0e140e38829016e202c0e08da28a3f01ec00e8385060601dc00c8471089a47321c2c0010036007403d858283ef197c0fb868d070a147c34389148a3f097c00086870fee21fc47282a517290e16343885483ef1a340fb83850a3e1adc431451f83ee0e14346806b0c950e1600087dc83ef1a342f984b700d6000401d803f00f201ec12f8385100a200c3f0855f0ad2096482482110a3e07dc7f782a326010e16346806b070a24e435b8934870b01ac1c2864b927a223c2af864b20e90e1630182870002006c2c486b71116413c15292fb0dce249c389861721be4a3c1778389118e16141c246b78abe16242f984b7007600fc03c807b0ad24a3c12c83892092084428f81f71fde0a8c7168fb70f2621c49ac88768d1b000441b87db1016197c35b880f209e401c34687971d21194e0b8816b1a6d13ae000801b00f2071427545a789f6169a031c0631b6d13ee27d84f51239160e2c6861721fa11c418090de80d701ac2c1803d0082222c41b86530dc624d430386ff11b51b8e13091548ca717f42c1806b22aa098441b458380d60004401406b8dc6160c3c58f2700d6194c7ec46e38b061e2c793806b1f4e3f0442585830f163c9c035803d00821bfc974885e8d87465c2d98fd88d77156c3ce86730ca118ee1cc8f168b07466403540ab827a015a035c0ab0c76075c2f485fd00021fec2c1806b0dc6425231dc00101561fec2c1806b007a010437f88d3267e23a2055c6bb0c76160c055806b0ac649cc2fe86070c12212c42f803d00821bfa35dc5ef0be21a3231dc0ab0c7601aa329c001007a01042fe86070ffe1bfc3f5463b80021f6c2f885690ac600ec01f82590fc2084413081f7260102ae2b4806b0ac6000401d803f01560ab43ed8b3d04b21e2c1088fcd1e9e07dc3d987890fe102ae00087e1056620fa035c0ab00d61a1c31d855f0ca6)) (q (ReplayFast.packedGroup 6 0x1844324825c80b71f6401c800500b619243088bb909e201742fa85130a1e017c12ec44d08e20f4c440933280bf22ec3ec88d10cd6239a02ec8b512123f4c466866b11c5016e48b87b1037224ba02cc7d908a2130402e88b50c0a11fc02c805b00be00e43d4840d1126097445d855b1fb21e8439d82e909e2499c1d187190e52110c22a82eb1e110ba6302840d203a224a12ec5f50a1e4c54174825d08be1f32206c7a9081a06e445d440d9fb21dec4584351806e00d4142840d1031017626084510fb20174471835110a6190441085f104be131c46683c72266171c3cf9264898f15ec3028037006a395401e828509e209c481184d886a300e400282ef05ee233422686150bee39541e6803d052a10b408f9333027e00a42638c3080bb1f642bd8605098200cc01c84f305ee41c43d087091ffe1364278805d203a21042b1835080bb1f6426084f305ee15ec30290710f423ffc26c84f10f3e1c7c367871308a2017401f8037006a115480e863d050a2044206c5f10fcd017623f805f00ba1404380872b0236016c02f844308190ace15986f289e713cc30685f311a118363d581b88be713cc40b85f30f3a19cc8ca45f38c0a4b6a279c44d0c2a414c2fa8639050a18d427884f30ab615ec7f987a10b7e1cec2f88597071a429440844f3806e00d442c882b0be2097c13886cb1e4e0e92260c451121a130446a8933214a22942b184f30e121e4c89d44c188a224343ec88c10982229480e88eb09e219aa260c93309821c243c99371105d13062b187ce88a311442b084c112661ee43a8870b09e7130c47544c188a21f6427984c0898700cc01c913e8983130430688608983218426085f31069130622a8561007200dc26187530da613043a487471e4e18f427882c310023da4322893a898300dc01a82850fce20d2228c7d908a213cc454886109823da449d90c71256156425f87490c0a3c9c322c57b1f320aa444444c1900213044958559097e1d243a3927110c113061d7880111de1914377893b0c0a449c3d0874f006e00e441a82590be616bc27884c08ddf11c446288d90c161fac7de4645900223bc32284ab0dde24ec28888c5125622242ac8f588ddf20043d680370dde236422688350be62184908892b075e1d82377c8010fda21840e086ef11891fb615988608fd7070443047e784be09c2392c29505261c943c184a689e700dc01c8cec88a322943ec89330abe1ee437c87910e921d1c41784f30ffa217416184f108a21f8e1d7933a8fc300dc01a92e489e7431c8ca81d6897f00dc01c84f3097d0d2e1cc834a8fbb00dc01c85f309851f663ec89248fb716e42db8033006a05640bb91e70d451f664c88037006a209c3eac5f104c23f9a3e8cf2d1ff23d823e7c03300720d420dcc259003a143c0dc85af0e2a1dd43e6c2950c791ee601b80390f6717bc26147af8c160bdc2be833b078e3e2c1bf4001800240523cdc00127411e3e000936e8f1300049a047878002402a265c001099516c600085b08f0700047b34775800240f23b1c00120251d8600091d28eb300048e7424f8002093a392c00121951c86000879a84a70004129471b8002332238ac0010f1d0976000825c867f000419f442f800210ba381c0011f5100be000802e8113000404446f383821bba156ca1905660ab4554426f8bbe09bc00246f18c924b4a377cf8d1f5a4992373c4a90be6097c3ba46e38bbe175c2ee85cf25ed1ade000832f2011178e83d818b030638aa296c2a70a590d3e2ae834e80d3012403441a7834e459a0fbc14f03ed0a8630382a08863178c21846ab85561aaa34bc559233d15963078564807f0e3401f46938be24e2a346c14103491a2e2c0935a8cd715f495145eb8bd24d2a152c2a5178d169e30c866a80230ae40084381879a0e022c1c647251115961e390bc8a3f19145c644fb855e44a2275c5f125010f3e32292b683e7173c1e740198aba4ac2008c1fb2005002e000833303e640ca003c34700161a2c05480070022006226dc0f71fd501a606a8068853319cc79b8261167a14ac14c44d180020bac1e8842f067e02b41bb44cf878e103c5d187130e4112e60aa835288d3391c6e1817f1d710eee72381851b850e3e0bd8d78870b05e47234063879a1124031438180a201342248615085902d619b838f016a0e0a1becdc51f1e39221bdc6751f4d069e7b58509261d04360d3810c8643105488f42e38286047c0928423231d08b638a8772843f00047aa4219a0ca02fc05e83c10776026c2c5924e842f000491641f79f9611820ecc2d3061a0b8a0e3c3cd0c2a409203dc2f7081101e6040807f0a4101de300857705ee13dc03ac4d90eb20dfa035c5fd0c0a2eba031c5f707ed01062bb873b0e260e347dd403f866e15dc1bf403d8c2a17dc9bc403b806e450a018c6e9200e1cdc3cb84690a52194200ec5650a1e497a00dc001009a33ea00cc039068e0c5486b4017932246ec161400180c601ac2c18001007a00fc00e80191fde01dc00d8031002e200c3f187f90ab600ec3ff85ff1c1a08b4764401b807e01042689277099d005e03b801b00f2000403580191fde071c03a801680ef01ac00c8fef03ee01e403d84b90a3901d677c821f1da100c603580191fde007403181f70b4e00c401d892109e6243a01dc01900d607dc01d4031914213cc44f40178032) (ReplayFast.packedGroup 6 0x1f844f140d581aa1f9a3fac135026604ac70f47f399b2335c2f240dd809603723f8c1d51d291eb63d587ad030606046b9428d84f60a323f7c7ef019a03546a847ef9a82034474c47ed9cb6364c0c28e2a8fd736fc0bf8e428fd304e40968dca8fcf031c6df47e5a29e36246d247e189ee2f02006c1330019160e30785828b330ccc230432d8ab617a42cc42d5865a0b540d9850506050a460ef82908fbb3a0c75a81791c8504de0998136852304d48c682908477080474b823a860303246c640f181e2047216cd0eb06020b641fd47db9c9605fc6e34137826e04ac71247d9825a04ec6e7400f8092003a053c08b014d1f3e2b685f51e8d1f3619284170f73051423047b78806233a3d9cab716fd14f62a7853d08de0f7c88c47b18a76152c1b946df9d9e074c769469d8d3a07621b3c367132d0a2e36f828a8f5f10d4857462585120a0409886248f5b384c727817f1b011eae3d5818902fa061c6ba47ab887a05ec0bc8d7689771ea425d81791af51ea672b84bb1b211e5e0ed81df1d81001e18a80068f1f06d44ff46c58d8a26423bdc2e5005d088e0e082f704451d8e1c9857706760dfc7fc91968ec325c44bb897d12e625d44bd83930f5d1c5615389828db30aac153893e8a6f183c1e392ce899717d4265425b8a6e0ed41db8715043e096c16841dd82be07720a6c4a3094205340748216870f0f3422383f8844702dc2c28ec304461b6429a83868003012c000436180a20c9c1b042ed85da0d1404844bb82f612ea3afd26f1e722ea23accdd51c9e05c469c4701804e1c0208cc1190e7e05e40bf8d828ea705ac705475189023a0a3a4c16f02da378a221c31b0885037606e80888e8f37ac6ee81791ba1059e08181668e5f1cbc4c6815716451cbe0aa815f13a11c667508ee909023b9a385c2dd235600148284701804a099237ccf3926ad1bce02781eb01111bbe705816b1d751b4e1f191ac8da343d49334167a1da059a365c399071626e235cc9e113420e344d946a3855e1a8a354c61526691a967348e830b2a3a3a351cadb054e2cda32eca31056a283a322c5811f3249947df8609158d183654f825f14d117ce231833908ca055c4c24231846241942aa45c785ba0f141f945b1875e42a22bdc5f126a515867e28e3e8ab3068c0d085590f1e117424f85b08ab3068c0d087590f1e0ed48e84537876e0ed410f863d0b4a0b42289c263223a057c2894525838215fc15881f904c6412c3bc41c5818202fc013807f0389144e8f286d48a03121c36b865089e717941f982dd000910063008f970e5a436426c84010c41135e19c8399099b055c0cc872f08cd132610f8e54898f021488744c38d720fda260c449088a278a1acc09506b112fe01980cf1fc9117e25582f70a6d01662bb839300b1017e02f865b0cba1cdc89b44518ec64a9a206c6090c2a112472a83cd007a0a14278828102323d5a1a8c6130a0a17d431b434b86464942139c6130a1619620bbc5c50535017e3d1879500be3f2432d865d0b6614947168abe80bf1e8c3af405989064b2c2cb4037806600dc01c80351bde34941b58dec803b016401b8035003a017c0bb880d0be20d4459e87910d9e0d2c13943518fb200cc2af855b10fa1144441417780be05dc3db85f125860d420bbc05f006e00d40bb8159081a20642f88fe688a34cf42a8850f06ba1302206c26104c620220bbc033006a05dc35286a30d521b3c7a7879706a240443aa880880bf00cc01b80350fa6222441a826100be05dc35286cf04e61f6c477405f82b223ba00ec45100be11bc00e43518be21f8202fc8ff103a117c43c401d8fb2114400e84c3097e017c20683511255130e3ec8033006e1304261820b1d89130e01980370072352c2648d5e898315b42fa8f470986133200ec7d90066130425f8551003a143c261cf6b041635346b28f8309ae3582260c561081a1d4437c870b0f221f3c83088c4897f12fc43e440d881a15843ee8834897f244c410845f8be24dc496087e088a300dc01a88a910221f54436434b84be20f202fc05f235e00cc01c834a881b00dc01c83a38abe1eca1a8cd1120c10d360db84d107e50ba62fb845504e3184431c425d81ca0ef20c8c3290779017e2ac84be80bb00cc01c83370aba0e341a6405b8efa3eb483840598fb211442608059122617d402d893b1ed2184440084550c6a18e441a84f1050a2184158805e80b7130422a87d900b21304228891300b623642bd86050322017431e419180b6236427888610af63d4c3d08fff0efa231202ec285106a218412f82b5023640ec7a9405b8af617d42268615206218e441a84f1050a218415a819104be181481c828102320f347ab40598982114402c805b0fb201745dc89170bea097481888dc84bb219412e8455203a18f445682710da21c4c46482f7007d017602d805d122e3da43fa882110a6197c43e405d80ba2324278855b0fb2219412e82e90efa237472a90a504e223d445686d10e12130a174c7570d9a09c472a88dd0cd623d2138c037006a0a1441c85f104e1097612f883880bb144c2fa84f10fb200e4002805d04ba11547b487e50c2218e4142884505620ba212ec6111ed217d427884550c720a141d1825d0efa19ac3ab884d0d9a0d4212ec849056209721d1c7e90cd61fba174c84500be204a12ec849102e017e12f900080bb))))) (q (q (q (ReplayFast.packedGroup 6 0x14e43d447db9e42058c20a838488d3345c404424d88d21054225824d2112179a126c24d0fb60dde2c983768fb711a422590370fb511a612684690896422240cce4b1b8e06147474469849a164c1bb8468902f45bc89740dd81ba204620a85e69017202c245400781a2001a29ec49b0a79077615481dc803b187400e48038ab64c5a3fcc60b1f790446095811081e304ac07847f5828e2ad23ecc1330fb11fb60fd8b8880eb15f403a47eb8ae64dd23edcdc31d7205ec745429b855e0a6a3d5c8031de11be60b68c0085371be414d47a99e2e059c35c4761865e1b1e07483c086ef037c9bf42db8ade0b6c1bb466d9c8e3bd40c38e8a8ba717542e988168bcf3c648b88ee08a7317e48c942398a72150411c459592ea06d44c544c5806a37c225dcfa10b350bb683f8eba82333ae46b3816d1d15025e08c83e3012d0b9619992930a31046688f8118812f025c790417f8382472a08cc11922ae1314166817e83ef26f44e6866b13ed05fe2c982e5012e43f40fb82ed02fd07de04b909905ca046486a80e122ba07dc24d83ba82ff05fc0fb42e5812e046450482c50c2203840a79347034908ae0798e1c8233447c08c82e5012e08ac1be42e5859a04620bfd22702fd046604b90fd213204642c984bb05ca01e405f84c582c62072172c4bb012e4264172908b06f90b9606e90b305c912ee04b90fd0232164c91381f7093609343ff82c10cda14e4823422b8456425c7c343fd898a1462118c2311e550fee82c85e7105237721f2c55b0aba26aa1ebc49907710c4e18c83131df905fe24d824c82cf3a2c704816f1acd048e25d817f0f51046604b8611213e046432485f70246150c1eb864902cd0f5e04b8a090c92184484f85f70232115422d85430a8e152429c90fd214210cc16082bf057a154c8c8908b04223e142c9882b0fda1d82091c54307ca0f5a08cc16302321154237411988b6025c50485f702320fec1e8812308aa164c1dc82c1103e3c5208cc097213e150c88f86110c920f948508a090582206408c409782c6025a172c8130fb61fe42ca82e4818f031c0668d2287af17941eb87aa86e307e41fe432b82e2354a111c2b104450b963f58eb4812f025c23a84950926123417283e706e2455c272881c85db0ccc29081ef24810b9623a849505ca455c88f881c83ff3fbc0ff42e5812e11d4249848d092a0dc4875832b0b26115417282eb10221b1c3fa83251ad63af470682ed1d1d1fb63f692751cc605fc13d817b1af9205e2b782050aa9194e3298dde902b204c352881702d6205213bc277181d20ae3a3882b1a91154e2b7855307be0dca415c74702d620a60b88d3e904735ac7068ebd01223a3a410ce4b1c62165472148038b2a3be20fec1fd04211eae29c8f4886031eac18046cb93560fa61c689bc87770eec745422b84563e1a06ec8130d4a05e43ee87f70b2a392a04bc47508a6125404b84e507d2052c15f80dd0879131e3658e5b1c56061c75443e9812e164c40184c70c92208c24a848d049a0ccc4108bd307d220a2404c3e9101120a63318808904f354c6b585951ac5208e2c98803098e025c0a5859907c60932365c6cb1cfa060470e46cb82fa438a261c6cb1be9025e04b848d08dd025e23a845308ae025c88f80dd012e0b3415f843c812f164c40184c7012e17242eb86630986208c24a9172898f0cbc24984c708c120867f78f6505a11b2e70685951c0d0b660bd8db4812f200c410847f092a124c2298f5b104e0af488f86cb012e07168ab881c812f447c2c987f50f5a207405f81c505b21a944098179033e1ac434a80971ba1209e2c988239fde0b447b2824c9043200c0fb8820849b3c5c76f85951e45037606e824d1f0d20763f6881d02fd208688f8384903f1ae43fa9157023105fe6c3817f1c3920760bd81791af90e161c28eb8902b37d42ca8e0c884b0f1c21247f78fee39a21c2c3851d15200e22a84748e7f3ad4703816b1d050e3e40a8e9a8233200c08c838f0e7d1fd63fa8eb89037382475c816b1d15206638080c0902f1a94409816b1c0d14362868088902b37d40b58e6890273db474d47e99d46388c0c38e508fc31bcc11980ec8137026c05e477b8fd21dec6ed46538fc2194c0b68d26902343ac17590e68ef705c469e402f867e1dec017480f8bd2471a381c5e10bbe1c0a401c1191c311fd669d8dd702da34b23f0c6531ba5122e40187e10ab6122c32847e982d605b469743258b260c92365c7e90fe91ae62c986b90d960e4c4cd480d9bd2351c0b78e58864b47d48af420d864a0c1a101c2030419202e0cc87e09013052c85645538ade0dd204dc027013640a216dc53f0aa500be017842f05b5201691b85f90375200e5e8929f17950bfe09982fe9003012402380431b391ffe1998fe28ff700d401c80331a551f9691b91690ff51eb63f287ac8feb1fd46e4812f1bc11fbe3f7817d02f238ba3f7ce65030238423f2c0d30fdd1eb63f780d7019e3512137c5cd04dd10f63d6843c8a47148c1814703820e1c0a291c4b320a10b6603f80790a46185c2c684ef0bf20b623d5c0d30fc907fe2c881fe887b10f43d58d7f0316383a180c3010fc91ff60bc81811cf1028606980a08fd304cc3f4430181ae0c023fdc4b50bc91fe674d8da902fe38c23fbce9b02f238c22f1c5e31b6a3aa40bf8e3e8fcf385c0c08e748fc3) (q (ReplayFast.packedGroup 6 0x19240b182d10cca03ac102c46f103503ae102820f0416058c40d836506da16b407542db8fea04fc23c8163040a0b6c15e90b9005248cc86a843c8fb3186467586f0864f493423a42db88f21fd416882b921aa058c3fa81fd827e20720e3c46f07de0f742b780fb03f906ee0dd82da812b009485c809480371aa401e81c7064e006a3e6c6ff05aa071a3bfcd571cda05bc6fc40eba5ce4e240754387879a0c8c19484270b920e1a3bdc2eb0bf20fe235ec3c1022d17462e883cd0d7a3dfa36bc77b1019148e6238c8102d6327220fc13f07f5106e20f841b0a45172e1e6877e86b30b4c186921b05f90c760728358812b07a41fc85cb012904de3ec81370dae04c46e44319863a1f3478883191dfd1f863f08eb1062e3aaa3f0c31b062a3ab218ec31b063913a609d84e88fb7021408b41fd83fa179218ec315063a3c1a3e6c317063e3c0a286c1e1257d142e285850c8f630f3435e92c68eff04fc1f1842a8a470c9c2914767828e48823abd32d15ed1b1627b91971f46200a1d3cfa5074e1e0429487668ceb13c417792cd132118ee2f4932e8c4311bc31d458f85de0bdc362430987260e0a106c20d0611147e1e3851e8a6b1bac8f04309a01e0c2226cc1d1203d0dd61d7856706e90d362fb845508da3cf4175834c89a3163c95c424d895609321cec77f25690e5e79e90f3036e1002196d3390cea4502179c7570ce641820e9c5f50c6902ae2ad85e909ee17fc8cb832d0f261e447ff873b0e5a0e7426c8597256a18840e982f3072e02aa112c4f1044910062b784d082ef14ac846415982b205dc9574275a56a09d420044ad9c5a1e2c7e6815908ce119429a85c524d10f2625683c90eed1eae94a8596877f0efc7df47a98be213e23c7c6130b1e01062ae80408ec306bc79e42a184c20a82299c6470a651d661288f8d0efa06f42788239205d16ae2ea85aa8ea7162c125922a8b7f17a42df92e88ea317bc85847498bd2470c8a046f999261be463a46fb8eb21d246a1816b1a511bbe3778e8c8de71a94409816d104d151e3d58ed48917122c2a38ea68daf1f6409b8de48d4707540ef8eca818b031c0628d928ce309649814659800a0b743d845ab8b9a17842ef84f28783021403e83c08b4716ac3f4426584ca36bc71d81851ced09961328d83030e35e229fc53f1ca63a940c38e248b3f1d4472d409181223aea113d0650b46167c113448b8a8e122a321cdb11cf2061471e452f8c8605f429746439cf2060c6c245478a8e1ff470d461b8c5e18a42f245e79cb6364c0c48ea88b5716ac0be81791c6d16ae73981811c29151e0be81791c7914fe89287e68143077c050453d8bd249f2277c6a3166e0ad455244e9826204f470f412d827204b471944c388ee3c82245ce57030e38a2234c5f70cb2112e2eb83f288330ad4157896c856f1b644a082b70831111e223913114c5111e15a8a62886304bc71244198562260a209c2af056e2502195c99706562802208c5e917410eb61d983ad01110f8629f85470b590f7e73c8dff02de35721bbc1d713261e3c4be43579d1a35a40b78e0a805f02b401743419f024c1c7b5432ba6c22812192c977036a263210cc0df04310c4e2c4928c84cb06240c58e1883fb09940d581fc846f162c11b430586660cbc2d542e597764d945df42e1800a0c641868cf684ef008400f804b009a058413b42538332121436b90c4849b190c30290db1fe507967d88f450c9d04ce05b8524821b2fdc5f68be917e204345f9400982663aea000c447000200240258f870896093a0e6c32b20b104ce70581711ad102460be8ef68013111c00082bf059a00242f140798ab63f72004c001028a01341294001849a00042ea807918820cbc1f185931ef2079400284af0962173421980911a3e302400483190266122c1898c9a826731748c38c448123164c620832f1ef20f7c1ff8415060a0ee41a2876119ae347c64d8c4519f204cc17040798b26093400083df0b9a14ec258844905c900060b1824d079a112400080910b260b0456590dd00f244bc30d846f07c22b2c29e85e501b63cf40d580ff01b903b67398d5902de37ea06ec0dd01da061c0c48d7c81db361c0c58e1c81bb36d471f81851cf900060b1824d08960f8400081cd038900060489161000211bc1264001849a0f7c1f084490122164c00085190ad60b92000c24d07be00041bc82d1064a112c04883330892164c30d835703d61bcc3f084e3225e03b4060921f1e7a0d0406e43578c3613bc20882ec80030c942c9844901220934237881708963cf41ab800122c20b4406e8122864b106412683e108921f3420a83cd1a3a0c921b1c9bf1376261c0da897080030f841ef881706c64764000432b8ea63a32101c32b1be9037623c86650c92080a048c09108964224048859301ba0ee2192d18f0862179206ec163049a0f8422580dd039b105420c8d1d25a103762c98091065e093422483891ef20f8c1a2901d06ee10cc091841108f2439c411880b06490246126846f102202440e6816301b9024612688270bce10442098345089240741ef83e302c60de426186a509d202440b78813064a2b2c06d881886270b2c31b42e18626078406980490ff619c433d86fb0d0a3c2c16982e105f9093668a81630b26112412687db159601e430d84690b26093422487db21ba44bc57483cd039a) (ReplayFast.packedGroup 6 0x1b40468005143a002c11b8051009e01342588d0f18ba201c3db8cf8800f09dc002cd1b00ea0b3403a8007001600dc041803905920f8c103800b000a0b7425791e909ce27b201cc163010601d41038007001600dc032824b0cce011c104938f04aa044c170808f000a00e40f486b7025205140a880610e060434053867a808f001c0058037008e020e25884af00ea002c12c851880eb001c03a80b9001600dc2a1853b012a16b48f1937d0a9a14ec1088365010502e60058037095e12c428c809480eb01d4003800b006e025600585430a7616a48b14075801607a4199937303de178400384b1095e14640dd91df0bbe058c08380070a9a14ec25a80bb0421001e003848f1a350196005817122c5001e04a82e7000d011e2a1853b00c9001e0b1804700ea0b2452a820706f2072c0028d051812074400340758a9a14ec03a86810421011e02381e880eb002c2a184af0a7612c42d6851918f1011e0058543095e14ec25882090b5a146462081d723d24c64494400b808e002c02780cb0a86153416690550582296c3da400b808e04b4005849f01d201d4051826e80eb0394096800b065e011c0a780e9011217542e682cd0c6e07bc05c400b8baa173400580e50c6d002e09680470c66002c03a8d1501730f8c05c412d90d6011a072c2cb008d038e03782c680eb17542a184af0a7612c42e685ad042e18da023cd15008e0f8c2ea85cd00ea038c18985d50b9a01d431b91e3008e038c24c832f0a9a14ec096821081c701d42ea85cd0c6e038c072800505ba152c29d820906e611ba072c455008d038e02380750172150c257853b0962081c0f785ad270102e6065861d0baa177c2f085cd0fe631146729389052101d625884b3008e1124593863300ea032c00282dd095e32a440384e713d102562468d1a808f011c65d408f86da079c34740479a2a07a4023808f0d0217542a6853b0b9a18d405c8210811f4e648d0404783d23dd48ee800505ba152c29d809506e60c540f48681008e032c257813f12be26844ee87c900c204c465381b1011d02560f4804723ba345406585cd0baa18d40718361000a0b742a185df0a7604fc04a842d138603943184075800a0b742ea85df0bb612bc2e681ed0fc9011e65d8047052a0e2406585d5095e12c42e68635106613c40fa90c9075e1dd43e58a1d0f861ef43dd860b05ee0cdc03a40478b9a17540238638811f001401c867b19ce1a246478c61011e2fba0e8ccb303a2331a023c327062a11fc340861d000a00e425884b5027e01840988f71008e0c146488c8309b23212182c0cb0c3a001401c819f19ce1acc3949043195a074466140e38a8614ec071830482631a44098437986f219bc648436d8092010c6094315800a0c5418b8cfc863319ec34281d8862702e431b40cb8196346a10bc1ef2701032e065831314d9032e2ea85cd0c720fc418c85d50b9a18e406585df042e07a4189800505ba150c29d813f012a468490090630bbe175421584b1096648e41b6421799761a042a6853b042e0b2410842178bb616ac0f485d50b9a18d400282dd0a86177c29d809501cb052407285d50a860af49cd8669208210c2072c36501ca481c10b4431a4ba02c21f8c3f1010201b4074879b20c50fc618985d50b9a4bfc31c436d8c62455c1b68b7a86f304f409d8c8886db2f3460e43138626346a098cc910262312a023c047008a313a193c00505ba2382189c5d50b9a0c4c68a848f091a18d431c81e92736410449443138626058c37c848d063317542e686350c7207d41648720862717542ef85e10bb61734248849509e50c162d690408603077c3f841bb8a8614ec0dd423780e601c49b94171993631140b882091811015602a823681d7162407542db89ca0fea14bc563082109e619c910084cb3bc42408ef2848f17a4362422f84f2391a114c22f057506ee20a81ba838b04fc0e242058d461b7a0c1c5e7030605f46c341cb9812326c0b68c7e838f3a7473541bb860a1ee20b5c59f1d0d050e7548e0102d639f205fc0c1266202fa096c365184d03ae2d7917f0b59039e274812d08623a7a041c07f010647b205dc02f08dd00de01b82cd0176058c1fd8209006d02ee01b80bb01ce028a05dc0370176092409f81631f0e10f205dc2bf006f02ec075803702c6445c1fd40bb81d64c64075813f217200a415e84791fde0b2c01281631ee249b405d843c81f3162423c40eb806e058c075846f02ce03e401b80eb08de058c09f814301b60b04132414382c6046207cc03701d611bc0b18167006e03ac237816301460462075c479006e03ac86e8fcb05823fbc193852101f21b1c853814281f30c9c7e590dd203a1b1c07c81438cd2186423a40f98ade1524330837904224b841f583db22d21f62075c03701d6058c1fd40eb88f200dc075807f00fa1c8408b802907a203e423a86f107de0fc42fc81ba81d711e4324803702c6028c168866301d604640e3872122de1962075c64902c60c4c23a8119027e0f8c11481c6806f0b6c0b180eb0596081407582cb04160b6c0b1881b08f20af419382cb05b60dac1b2835b006e3cf40e5859108f20b6c7f7851921aa050a0e5c5d30cd1050e7f781cb0602058c40a866125c210f40a1841508420a5c18c8801039e0e3c2f38195048d03ae07580e105821a348ab820f82c60372075c2db08f2))) (q (q (ReplayFast.packedGroup 6 0xd9c182806704aa269a11bc4fb1329082602b80d9094a09dc2a28209046e26ac4de831513f908de2a28237133e27544d88315871a341a11bc315134e0f9411b420982c626b44cc89bf257a08244ff4315811a05d2033c08d00cd032e06583150a52156c85f89c8862b3ecc11b89b8862717f4304897e80f3031403c89d500ce269a03cc07904f1041e89d8106818b27f44ec80c514010c1613c89d485cf11c425242e180fa02f2156c701055909de1ed83eb04ed0ab6060881c84ef11f4086c0050c2a395401e82e305aa10b206cc4a500ae0fb41ed83eb000a058c06c852307f6043421185e5231e047c03e87010161088e4d789710a6e261a03ac57f05ee088c08d81c10b8a01d2035cb9917022ec456a8a4d165a098c111405780d64c8402b406b894a01ac02b8277055a0caa163c5fd132e4a8454b868a855b04dc148d28f262615c42c38413052217f42088f990ac61e744c2829912ad0a464d489d7137626544a689f50ac612ac8f740b5816a267a146c9b1135e42444cd42778bee151423e86150dfe07a472a41e78c8a3efc4db41c3938e274c84189a48227158c29e40b98bfa17a4798928480d702e402b81130ad24a3c12c8fd70ae2161c2d784f100d6070c2fe81e704ee29345d891270f423ffc1618ad484ef055c20e87370f460e949b141e797022d4451f815706722df489341c397762e3c5ed82ad038501ae03585fd065a43dc7ed8563169901ae156806b16ce2d3c5b881c382ae0efc20e406b83ce070c0358baf1496449c3d08fff05862b4a0f3cb7f02ae1ea453c41c382ae13e42db85b30d35044e2b4928f04b23f5c2c385af09e2070c0f38277177e29745ef81130e6a3ffc1618af084ef17a4716856316d628ec0ab8f5f1e522c0a0f3c7930f163ffc7e68113149e2ecc1618ad683872ef45f28b7702ae1ea454d40b980ae15140f38615268e17dc0f486fe816b26b487d899c810711c484889c880cf27fc7da89b880af05d405c805703862764500806713560ce42528471137a1b2c4e68077265a27dc39a86170e263d6c4a5894e80cf27645008a0525d21e842ba89ab06721e747d78463079617142db879f0e5a40e439d87130e1242fc4c082b501061f4c3eb89ab07ca11fc4de86cb0d2e006401f80b525563ad478980671e9509d6238827483870f9413b89d7133e17a48cb87930e263ffc39d827913b6129423889b11382070c01f92ab26d2274a13cc9d70bd2134c4ba427784aa129423882770bd2465c3c58fcd04ea266c996899c84eb17a48cb878b1f9a1e4c38983392122119c13a89ae84ef26a44dd89cb071a420c39a8713007e252c17b894d21c227d212ac2550bd2465c3c9878b0e263f3479392e9135a0ce423389bf04eb15dc1c68eb502f60e0a12ac9a9011a280a0b8c39d02e106b62f491970f221cb4320857309ee09d42f541718bfe05c20c1c15723c2107423383391695044e0ab841d08ce0ce45a940c5a5d21e747d7841d08ce0ce45a84057817211fc25280c5022623bc5b48bbb11e615740c183ff08e22efc5c092e9071a1e8475a8f131e0a1cec0ca8197062e015c27e92aa8307044c5dd8b6917320b945c0838d066e01dc5d886171fde3d6c1518ad5149a2cb408d8263016e05549a84113894a11fc0c1847107fe055c12a81631d06044c13b841d071a1cdc5bc87a3035909de5c88b510bfa09e212ac15717ca2dd449b8933171e10742ae838d0e6a3ad4789873b032a065c7c9850d24cd060e252818308f908ae272810c818b129405c855b04560314238816304aa09dc089c2a3098e04fc089427788223cd4595425582c6095459792bd1d0509565b5838d17050316062818382c6060c12a811283070ae408684e5017e2072062c18302c62dac59792bd1d0639fc1a380c51a7d0956272825484b70ae42c8824901662f5a115c22b02ae01e2115c4a504b611c4115425b8ab6096c0b1873f23321e2c7e6826f0b6e0f1c2568af5071a2c12137d2fd0be5096e25284e508fa058c263881d057202fa12ac5e309b6131a115c157045508460ab91e0817302e410b8210846f3ecc046899a8457156c8cc878b1f9a119c23283390b6e12b458142178bee192430881e905d1084605c85f7094a11f430a8e5503d2058c64e8c8102f204fc62f4209871a31c20f4c005029242b20f3c47d094907464ec81cb93564cfc4e64137940a26b44ed896b13324af43d440b9800a17dc05c84a50c7e175c2ee934705c6187423f8163026e1f7475b84430e4e1a543a3810f088208aa0ddc7350e764aaa05cc4a50c7e175c2ee85f7268e18d405c83d101b23fac15e85e2830746643c58f271fb23e9c3048aad011a2b0a06cc3fb01b220720b8c57325d505160f08c58828702ec0e641399c3634d40b68e28826317f49af412d825a14bc72b81891b2104b62978ea682270fec0a180d9014d04361fd80c581b20312083d199134d039638a8998819715d42c089b88177036405d8122818b207405dc1252566049a05cc0050c5e0b8a00dc01b1ca9029e1518182814b15bc1a640a18ab2096a038c08700e101962368064812b0cbc1c3408f814a031201cc12f007102367ce85bd1fb1020e301862480e301c422840758c164a42032c56b0f1101861538582808f04e4050403983aa0a32005c2af0ebd001e19289e2800b3454002806f000e) (ReplayFast.packedGroup 6 0xc84770427f827e37d20f8c57909ee1eac97841d18552182413f41a7889a18540d390310b9e254431e81d10b5e0ed41db821e83a3074422681a70c7a07c430a90310b9e254414a80050eea0b1a0e8c44d034e18f4167844d034e16bc24b81d0834f11341c08fd305b615142ac8057076e16942d0859d01420aec19382312636069c3f642e58bee185422681e91b1d0b6e3f182db05ca185431383af08fa4342172c32308aa0f3417241d183a21562191c46d075e115425082db08f90b9617285450bee4d1c0f491c8860b013440e42e5875e11b41ba83e105ca184415f8e0285cb0ebc236845509420b941c0847c85cb11542ac85b085b718442c48e03057e4c92159c981140a27344de82b313ed015e02b84a6858f18f416784a6855b11c40fb428d9b4609ec6be427988de3c5a12ec44d08e2128a12ac037026108fe238844503ed08de8f2871c845700dc746422984c607e43c285b702be3cbc7cf878b0dd238b439b85291ff50886110833b0e621afa111c15f06761b02104c44d012d07de00284a283eb03ec36941e791020c92006c491091a00320e8c04d2055072e156812683870e0c389912081572d7457a81cb16be29d40e88b5901562d6c7b48687146502ae0e88b59169615dc2ad8af514ea072c5af81c308fe226444b80ab25ae2d5c8708a3283a329d40f38b5b03a2072c5af8af50c92185c5568b57050e0a945198079857201e20e8ca7503962d7c57a826103a2380a0f3c1cb16be162457a8261250607461518b55225a26720e5caf520e62d520e1c99d16aa11bc0ab816308ea3a220dac2af01830dbc14c878b0f3a3cea00dd0ff003603020cfc1b512a5054e8f789d0828707e430581c11f2904e639b86770e46478424281791fbd04c64a089490db224fc1318b95129d044e09889cf0c02280a083cde71ada05ec6ec40cd86be0d5414840cb82c63a34062d2bd0c9902ee2468004815300142468163223e0bb204ec1f920dd025622a80048117158c2af8b6080f34c4c173906508d501ae7f68323047e40fc1e940678c0644d200dc09d052100160028057001a006c24783af0a2216247e990fd2132422c033867109e201e40fb806a80f317a403c8fe1044626c203cc9471286423c4a4401b82c6001402b848f2132422c87e846d0035019e4a689bb016e27d44bf8995129a14944eb401ba63a048c09f801b024a17243d8401b827e049408f80952199003602b848f000a192484c908b001a0edc7e98589075e0c140b182db02450036236848f213243f498e908b02c6003430c8fed1f9e0c8c835400d824a048a002c005001a276400d8005001a0b9200dc0570036123c23682088037015c00680051732123c56a811b02c611b40334005800a015c04583af076e0034054848f003601e2054c057091e058c377800b827e0bb2002c00500ae022c00683af001601e64cf89db13ae044c4ba400b875e123c03c87b30b020cb45cb8a8300162caa002c0570116123c0024099a352274a002c3af000a41941a1812706f900161da83b70a8a087c050863d0b4a16842ce800504620aec114931a811711b4054808b001a015c2478209013102d619b8709234d02a602b848f01164c7405482ed027e025412e83fa8153428c81b837c811711b4054808b001a27044ea837b020d02a6045800d13b502664ea827913b502467938fc31f4e25ca045c057091e022c9298fc506fa02640b080f70011022e11582ec80f32e6c56b811b02c6019e05d814309ca04e200dc03d1caa07d400d400d84aa019c502805708da00341db83b5137a01e426482c7140101e64de858103a10036236825500ce281402b848f08fe01e41048a010bfa27f44d580c502a6024475d92e905da0a8c0bc87a10f3e04fc4c087090e7640e4705834f226a003203cc9fd0aea072a033c25500ae123c23f8067068a0ec41b28ebb1e3e35a409d80cd033e1ac434480a9247e022c05e8dc480cf095402b848f016a0a3403383b7076a13241b1831308320cec2c08f990f3a3ebc233815f00f22652033c20900cd02d614680cb016a070c098823683870ed41db85f701420f6410f82a305764c4431e81e70b1648ac278879d13463ebc3a881c3136a19ac4e2428d82c626640af8e8c816b02d47da828c800b00148c2431d800a0c721b0c0050ecd0d3600290ac868f001430d4227800a089a197c00510110c9e002929a846300141184325800a464211dc00504750b8e00282e28433001410c4315800a1bc2182c00513f50bf60029332813f001404f42e7800a10a211ac00504690b4e00292208207001408142ad800a463a14bc0050dd90406002810081f7001407d4291800a155213bc0050bc909d62ad926684ab015c247933684131aa401e813f0f99015e2368056826f055c52440d985a60bf2041c5750015015e09b82e700ae04dc06c829705ba129404189ab13b227344cb92a1137a478439a870900324c844fe408382c60b74990820904aa075c4d3808313a9095613b82750aee0a441c682551d6a05ec7414297800a04dc174864900ae0fac25282e30c221e340b18f6905590a464cf880f135109d64e0899d04ea272a13bc9b1137609d44cd4255866e00641c687050e1a0e0a104c55b0ac6269a09bc0d9041204da03cc2971309019e03c830500ce057c4c24137826e0954148836684ab)) (q (ReplayFast.packedGroup 6 0x2aac588811b132e09bc399871f081e0bdc8708990820f02a484880f981522cac5a38b0f265a1cdc3ca913a8153424c58f80a9250e2c742f48345212a1e2c7e68b1503062622054c0a921262c72054c5e921263d6c58b85fb1e5a1e443ca872d0cee02a40cc8988815321d44398213090a121c21d843907320e6c5858b1b04a203ca042c991068a02a40158f5b0b92423c1068aa304ca2c1a015c4e5223e049c09286e307ee0fd40158085222502a61e684450c3211c45f08106814303e451380a9144604c40508435141e159451240f9826228940b18157261a003474640a9945e03e451380a91456156c05085e9144a38b43c9878b0e763c9c9748a31144217a43b182470cea200a07cc0a101f217f40548a2b144a3f643ce8faf04d103e6518844508e20f3496382ef014202a451585e9236226445078171050e281a054ca2501f2289c7e98a310152028207cc0f91462186423f80a10c3a09547ea40f981422894054c0b90261028651680f9144228bc0dd8a3108aa0aec0508a2b141e1aec1d240a1834e073c05080a881f328b451781bb146203e4515827f0d764d5a07cca2d03760aec516827f145e06ec5188ef7141e3fd43ce867301f24184514427f83761972134d285026106ee5108a2504d2289c0dd8fd314462ee427885090cd626420ddc269144e1924515820905d206ec1e6847105ca4b1c87e8f82837709a45138bb909e2289451181bb143e11b433581d5132106ee5128a23145609a45138a2f0ab62ee427881bb210509a623f86110c9209a428882738bee11d41e6826b889200f472a83d905c6106c216426994560e4c2bb8611009e17dc31a8a2f140e13c42ad91b92329099e09f8fce8463037c11840a98152129a132c11b1c81093e24d809483ab1154309827303924d1a07cc0f908ee18540ea423f868a0e641a4846f167d08ce2f483a6845b0afc2d640bb8bee39540f480628007000c05d421f800608fa0fbc00303ed08160018396801b000c006420380060ab2054c003015100160018004812b000c04a41ed8006142a052c003014900be001802e83c7000c1d641d58006132a0a6c0030299028600180a0839f000c2ac41b9800606e20e4c0030e49070e001840080cb000c032416180061e1a088c0030f05043e001921c8113000c127406f80061c6a036c003067d0136001842e8097000c04440218006087a00fce451c56120472140038dc201bc0368003034a043a001c11100061244010801f009601340b083ba8007007c0108161000506ce24a849b1e4106ae2ba84ba83533c7c5a08f0e830b3d3432b41818bfa4c12097c21b01e504762af8f6e8007012c02680031c92061474641118dc2043e0258304807f200c116803e820f45d488883f5084e17e40d940fd8c061d22078cf6105561c3c79b8f9e81c715dc19b838d070503562c080b70385031e54c8a83018e2a6c53880d51416424c15c8a6514fa057c153811b0ac239f206aca71055629945388263225a259a063c6791fed02ee24880ba816339e41608e56811f099475440699d520b6473e4051824604fc083404f8892025a01cc53123a9008e85c81ed00522012009c5c90895003e34e810e8007003c6c980031b5a01346be82bd030236d2007c003059636b2001c00f000635c40268d7d0072013c14680f1025e368c0ea828a800701a401c804f009a0a346d181d51afa04bc0288dbd00da007c02980b100460d1404786a10dee047400180130cfa0b7c07e8db91b26483406a408f801e013c026828d1b4607546be812f242901a6007804f009a0a346d181d51afa01446de80531a4600cc01180692692033c039c2cd01e501a6019800f009e01341468da303aa35f40978053011e485a011c30d062236e41f38dc0801f06a46cd820b004606a46cd8039009e01341468da303aa35f409780511b7a014c691803301c635c4078869f040e03cc06784bf001e0c346e3925b1b7100e60378021104a01bc1ff8069009a35f40288dbd080637046e2849310d21874027828d10a20e243d38039080a101c097828518423094029826904d6099c6cd87770eb61d041a882070416122442b80f3018e0bd483c406980a236f46df830f007201346be8dc5009e368c0ea806f00da038c6b882691b36082c69191871b8648646c94039809a35f40288dbd1b8a100c6e083ff009e368c0378073022201a436e80390c3a11842468dc280d301446de8dbf061e013c026828d0f4e35f46e284031b82368c0ea812f00a601a47f28d93092a21441ca88468223013c0268d7d00a236f46e284031b820ffc6d1806f092621a430e80390db61a540888d7107c6370a0d4c06f00423dca09ec31b027a19f207ec14701c206942368dc281e703cc74d80fd1c62058c734818705823b520bec0250fb503d607a90ce81fb03f434682c11daa491c73480db031236a207ec0fd01e63a6a07ecee109223b7a079c19301e6058c3fb40f39dc2064c07e80f3027e0e3c8a3820281e703cc836417b835609da079c2c7059e108476c842307fe03f40bd817d1b523b5486781a904fe3b74188804901e6067417f40f39dba0c44079904483533b4c0e7820503c61e5c0d481c904663b8c26f90de859f049c07ec0fd1cd205ec6d4819301ea0e3c6fa80ef004a0b1c76e80bd00fa037c76d8481063604941ff9044858f) (ReplayFast.packedGroup 6 0x17dc1e684c11caa00f41ec829509e2277c17e8f56800b01840028019065601047da859513ad010612a8061000a00641958a030bd215dc2ae91970f261c2439d924b0d2e165c16e822513e100fe22281f6803309541a285930032023400c83450b2600fc22a84a30942068c074403f800a00fc00c84550bee0d1423e83cd21ca04340b180c518ed00fe00c84550bee09541a28593007e023403190e50c2a11542fb90311caa0b5407a8526807f006422a85f700c209542ae803f139a41c48d487a113ee1cec30986d0807f01847da801904aa00fc3098099138100fe7da89c108aa17dc83887a10e7643d413a4019800a018419b857704aa010401f84330892006402489c320e246a406a87a113be1e3c0984049830a16cc84240198c820cdc2bb855d13ce273c0548019210a120c02c89f905de16d43a184f10c2643bc3a687130e76064201fc041000a018412a804913ce0064177805d139e1854293855d068a25ac09f919500d602d43c94019866e15dc1bf803f0e1e13c438386730032137416e87cf13e1017617782f713f201743c984dd09da27c202ec6130bee15dc2ae873b21ea165a024c04100c20cdc2bb825500ee41c48d487a10e261cec1bf827505de13c402489df01aa184c87781308093157430381ab20e21e8439d827503c20cdc2bb8713070603241bf82f100921c2402e879d0ce6061426e8019086e0c6203bc04100ee1f043df8091138501de02085f7079a01847da83370aba1f1c3e289d1047e034c3848f270f261b0a020c00500c2095450289e50fa61f5c30e83370aee157410680d5234a166c09884f103c226043048fc3056a06143d08f3f063e1c4c0ce819b06fe44f417791a909a227da002c041009e17dc30880050c6901ae23783f4800b001402080610aba13c4955876d0ed23e5c7b4813113020b0c4fb850513de265c2549150800b01040278255068a164c03591b705d22ee40a68005058a2822035c041009e018412a855d00ee11c45dc84f125561db43b58f971f5e1c1c035407784aa0d142c983b904f101ae30885f70c6a13c49a28649066e0d14001806b13821df414a89d3069a1414083406ba04e171c231404180ee2804035806104aa164c06c813101c6272c020870f1f5e0212020c591066e15dc1bf82f713ea185c02040e3868a11c41dc89e308de41f206cc0d9139611c44f189d71ec2420438740d98c820cdc2bb855d01b227d422f82f706fe1c443868f970ed23e3410a859a81b3185c2c6804180821cd4042d08313ad01de035806104aa0d142c980770772082403583450b2601dc1dc8471091e07c44e68131130200ac042816302364a8470e407780d6018412a80e30262036419b834521c227dc03b89cd08e2279423f827881b3018419b857704aa15742f482170c763cb484282470f2610e438487130e76492c1bf927f01b21bf40ec421784aa018410485910bd2018412a84750fd6465c30c89df00821e4a104c3370aee15742388f2d0f261e2c389873b1f9a0dfc2cb82ef09e213dc96689c72106274a071c1f10bd2018405b80e326d61c3a0f8c061016e038c3878faf1e6e2764111899680d70d142c9806b077207c2035c06104aa01ac04b9099026202dc0fb91491b8901ae84c813121fa1864222821f0342452405b806b1b7d023604680031e3107c612a8f1883233d0409840e9877a06441988468811b0ee41eb81f280c326f404689bb04aa0d142c98061077226cc79687950cee121c2418193086611bc78e406181d202344dd85e900c211c44d7908f136103a6074806180c226fa074c08d137609542ae909921fa04c44db81f112e1023604689bf12b217c42698970811b0d142c9826901d2023410490fd0bee085c3d840e9811a09541a28593012e099413784a1094603a41de8331177109be04a849d1e3109960468255068a164c8db408d868a164c4d8808d137e09944d7847104d30ee431089b284cb423c2f8895884ab0d141c486b9071a09544df826508e2025c02b849107121ae404b8057135e25c48a5934284cb0e344c3838d04aa26fc84c813112e20fa432f895884ab0e341f4806180c21e2c7938fc312e101869b889588073092c12a86010bd209944bb826313a21cbc1e380610a6600e2132c6010b1219c427884350e91095612582550be2031a12ac64f12fe098c307851f13ad092e4c4824b139e273412a89c904ca272c4b985890ce213c44ad8a85050e1e0433986cd1e5a418434980ab0ec22712132c9890496273c4e682551392417c151897304c62e544e0425584ca095409842658496273c4c482b912e627040b1911a84ab273412a89cb0bd226244e08f2f0f16465a12ac9cd0ab6092c4c482550262256c325897284ab3da44e7424b931227344ad857b12e504ee155833b02be47bc2e085b50b76170c95240918122034e2df83990aba15d439e87690906121c2cd8597063e04ec06981e1227908363b487731e4e1c3433b910283e7127400241cb849607ec96f41bb806e29ba0c1c1cb223e04fc8ba41279ed202840c181271555060e5a181718a221844324847104e5049e58880b716862c7c307811b165a163c267410787ee07cc1fa40f99ed20212054c38b0a363f1c24140858152041c07c8b2d160e18ec59185e913160ae484c8fef001a0212083c0a9078e03e43008345020e)))) (q (q (ReplayFast.packedGroup 6 0x5c57080a909e208cc56740b995b22b8c0728adf01722b9407f801715c103fe2f480e515be02e457280ff1562423c56740ff81ca4c8c56f40f582721e52072c0e515b22b3c55d833b072613344bc40e595c6039457280f50572285c553855b25ae298207acacf01ca2b942d38fef158a2b7455d866b09e213dc5dc8ae081cb2a9c8398ace81732b3c57180b915623ed455d40b9959e0b6c57080b912f1029e20c80e480d3029c03440ed827e206a074cbb905d211c40a640e3840208ec11a823c81b30afc92640d7892a3c8206ac1cf00ae0edc1da802081a7115402b40d1826a42aa067ca851305031e0af914101773d7c046c78b1f9a13fa042c0bb12aa02144b5895d12b225a47da8fb312ae157c4b091a3011902ee4ac895d010a25ac4b2937b12d102360cf80c6810b25a4046808512ca256c05d86110c2e031c4a981ad12c502ee042896512d2156c4ac8f5b0262257409d8954816b0f1c289408592ba2564046895b0b120cec00b8953018e02d44b186171fde3d6c1518131010a255205ac66b0ff213c427a81c112c24be4098408da12625a4098895512a60234114895c813b26ac00289fc811718440e940858276155c0fc815f078e430c1208220802f021404e801702c22c945518593024e3da4050867f05e602d200bc593010a049c0b0801701162a9c0b885ef211e2a82045c593010a049c00b809d1ed2028404584dd0f263ffc33f80b589e214245da4017817602142c9812702c22bec2af85ef153e3da4050858904b215a4981905709e2005a04ec2bd20bd022e0b08a6b02e217c48478b18810b0214045809d02e22e6204ec08b010a02ec0af809d1e521ba439b846702e20ce4055409d9ed205c4521408b8176417c1518f690116057c04e8f5f06a62944508408b810a02ec82f82a302c23da4045817115862e4c52082630bde4c2a04ec563087d02167b4816120be0a8c05d809d016a171413180cf010a0dc450d40cf816a098c2dc8f6902c2417c15180bb013a158c716908f0f16284c7a784b912e902d605d86111faa417c15181611ed215142128085011602d45098a470236183c2f792f50daa0a04142934704e502d621281f925524c0437285ef07522b3a042cf69149a2b5408d861120be0a8c0fc904f016a021437281bd08161f7c29b8bb0813b02745598a39067a2da204ec0cf1422027455740cf819e28dc51a85ef0a6d033e08d81f9016a41bc042862d16c502fe12c858909e24c0a05dc2590b12159c2d683b32652145401086110a2e3d0c0f140b58562050a03fc5ed04d901c603f80708153162433840a388b2116c025409f976e2d0c3558b8a81334bbc50140939dea08bc7754091854e0ac4050408d82621b64158896c810b183c1414079823e04941ea80ff06290146238805080d7455c08c82c100d501de0ab8155165101ae0b3813f0cd9018e30a8e2680c31274844405980da4aea028c6191f9d00ee311872d0e2100b635a8092804701440318023005a00ec30a8360807700b423a8060805b00ec016915700b2190a016c0770076384c6ea812b006a01140118fcb00c6187469c8e7705960b347358e6503be033c03580db159639d431e80791ce200b472f827b051e0c6c18b8e731cde0d741a5402da476138c016830280f304ac01a804506222f72035c0dd0077018c01180510109008e03b8063000e008c09f806b0df5008e0038e4f032a065c30e8051087a384c8ab8d390df600cc73b8023038e01e401d830b04320f8c2d1831b0a7d01e60ef81db0fde081c72e403b808a0a3c08d810507c614fa011ce13008a18741f7814907c60f741f6808d0a7e0d1c73780231cf60c5c8218e5d00761caa03bc079000e01dc37d813f1d5205e40b68d32811b17641a6407980ee018c0288079010b05042fb82fc80f33f2c30e8051000e037406d80a3034a4bfc5658129043203b403c8045011a34a46aa8d5b006a0c6c1668d4f03be035c04284c4811b0114019816f01a237f46fb82cd063637cc83c81df010b046c08240799b9a05bc699407780d6455c86e8fcb021e050406e406ba2ae04b402cc05908e9018e0038037000e0184031806b025a43747e58141021e0f7a035c061000e455c37d90dd1f96050491e910a80c7190c8ab83de80c304fc24580a301b6190a02ec5f705c6395202cc01b08f101463978c6a8037001c00d80372382006c4f180590c32001c01b81631faa0b0487e8061000e006c01b80590426017408480bf00a10176003801b0e5e00dc02c821300ba43541fd4061970e2e1455c90351611017605b8d848037006c30c85110c9209ca00dc0070036055c5d58061174d006e02c82130c32192402e85f7079a013c72a803d089e0a4c14a80bb03d20bf42378d8f0ef60da428e858d1fde006c04f82c5103901862ad8059159a29fc3258b2280bb2e9c02c8007170e107439c900709722cc202cc05d1ed2016484d805d800e291451e8157083a1ce48038a15221a289a02cc037000d0066566878b1e9e4432003c95f13ca001c4f091950f163d3c4c689770e5e448a003c007003204c2003c00713ce012632480788033279400c89df000e279c7f782bf25c627742af84a9131a054c4d94019931a25dc4d9813313a1001e4c680070c3a0abc4f280191386181c32d879d0532257a020c509007900664f186150a8a) (q (ReplayFast.packedGroup 6 0x12f4987403b85f600ec003805f00fe0254040805b13321924308816303ce0e1202dc07f00be00ec003807900b618ac02b80d505260a544c98111000a261202dc0810496017c03c86131322261c01d800700b613c484e40798076001c02f8089130a00144c9807908aa0352044c03b000e017c03f806f812a11549a3806f039102064cb803b000e017c03f8095130e069c12e899313164dec4cc407f80fe017c4cb803b000e093c4c382fb039e264c4c5937b1332009c162827080ff00ec003807f13320b04013407f80be00ec00381cf1326001402881a30342261c17d82cb0102264403f849500f218f430a84f100b6092a03fc05f0076001c03f845d07561282040c61303da18da03fc98700be264403c86151fa2092a03cc05f00764d1c003405f932e265402f899300f202040424079932e017c4c989950bd200ec00391970f163c9c0028051130e0bec222933908da2664888861908e2099a02fc9970076001c4c3805f1332262c7da807f00a1017e2c98997132a17a401d80071fa602241258985211e262a01dc05f1332265c01d8995012201e42f880848123265c2ad855f132605844c74079930e017c4cc803b132a184432482fb132e262c8438f89238e264c1e2824b04d6144201dc98700be26644cb803b130a1f4407c403b8076180c4b6403b930e265c2f4898b210e264c2b3805f1332162403c824b0c3225548498e0312da0364098814d050e4ca41c484f10076252a02fc997012226542fe898700be1a644c24091930e265c04d89850ac6024c04885810cae1e843ce87090ce64c7c26e82dd0aa2263a04dc05f0127024417d85fb0c0e1814125899108920f0a048c9971326156c17c405f932e261c2c086570f3a19cc4c5906126f6263c4c991a3132a017c042879d0ce61e7c39680910125017e32a898b014e017a049c98f203a13c41224091a0c2265a03fc2db132a17f44c392db0f421e7c396874f08da265c16d89950bd20ebc947825900fe4a642d7898f05ba13c408e408993264c8c003404b815e012a043c593013902064c385ed0496156c8e3898a80e303cc02ac2bf004f01c405f90971fde1924128808100aa037424b80b90dea059411c80271ee101c605f9097010e12542298457019e0224048807103fd024605f9097010e12542298457019e4d342e486490006169c0c180910a82041c93c84c6812302fc84b8087092a114c22b8089019e19242c8928301c64c6405e4087812202fc9a685d7212e000c2e483f30b22192404383290dea037c1de82010199021e05f909700064d340438a630b92169c324818300ae4b541668027040248cc0494087817e4d342e490970006169c7f786490306175c2c89283012e0fcc04880ed098e125c06d92d520ba080414883fd059a151c35281871041020605f85911fde0204043809b03fd037605f859125063fbc2d680eb0b5e07ac11c40cf81120b4205fc5a7012204848599149098d02ae0af81248123169c0b1809081430b04101409180d2452c06e408b8b1615a40fd9313063a072a03fc46d040901ee0678a0280a300f45818af300a22c0203ac5f900fd01460f28af6807b00f4055805115fe18040458af900f62a7c57b8af300ea264430b90fd269e000c05080b7021e261203ac2f70afa01d43ae80a105721d6203dcafd00a22bfc58085e9007a02ac8cb878b1f9a01ea045cb0100a22bfc01e80ab15ee022c07a8afc8117014457f803d01562c0457b80bf046501ee3ab8af280a3005c03d403d80a22bfc01e817115f901460458afd1fa60142045c08b0b4e11c4160810503ed022e58085e915ee2be48438af280f700f457e4079878e095c399871f0466102403d867480a32bdc2378078807b00f457c8af71ed202845808a690be2050c579403d96022bdc02883c7007a02aa03cd30d130900f601e804f011600f43088649078a17dc13b804f0a0a01e457c847101d207d42e8407989e229a40488793218900f602785f70c2219242db83c500f200f4278870b21ca0fe407d91db012a2be48cb879301231cec4018af280f302ac1e38af680a319042fb8a9f028e2c0c7b48bb905d2028404884f114d218341428295200201e44c880510a0a02ac57d860f02361b9c94e4147953e19040a380ab007a29a430685f115e6182496d824d0f3e264430f850515f5051e57b8fa70f3a3ebc2f940d781ae02040a38153034611820a9c3e302a6345c197415388aa0f8c30884c281af09f406b8aca82a30b042d3406f810e02040378331218105362c4822c82932d0c1318aea821f055c08781631b0503b68519245094d01ae0b180ed001a01ac1dd40ed801a03b4745806b1b8606241608ef481eb17a4300843501ea465a0a1d1970f261cec389855b07263e247a085c1079d038e2c880e2827303ec0bd4135937e27e417b89ce8267178c85984c6825b16b48be81f280274d1431e91b5002502e6113908b01721bd2095c0771d1901fe39686cf150a4a5c03f4127a2ee0c1c1da85ae824b1d9437591d4823f057c150410fa16601aa086c157211a4782083c2b9059248ca018c64f0ca216dc2dc852b00620a7a07cc0f901410416222809681ff098c15380fe80cf0a6436a806681ff0f1c7a890c3078e4bb2072c1510c66166205cc58b01c502a657180a915ca25e48828aa681532b8c05c80e515be) (ReplayFast.packedGroup 6 0x2eb45b280098ad63cf480e82eb004e00b40db802f08da00241e8804d00da02b41b983310d8e0082004c027005a00bc2368f3d203a07bc175856b0bf20fe400480a3015e003c88c80218026058c23a81cc801f3cf480e81ef05d600b42fc83f90012028c0578627201a00bc236802701ca06dc2a7806d0202040c0098f6b08ea01dc531877f00423982004d01d05d600b42fc83f90666009c017846d1e7a06dc25b87ff22e61664094804b0c2e1384024847300da0d6c7058f0f1e160024077800e809700b4017846d203a0bac2fc83f9004e0ccc8b98f3d036e0124236854f00da0d6c0818013006e0732024c02d005e11b480e80270b320f0479e820b0aa500be79e81b7038614e2016c109004e40742788f3d005e141c0d78049002a1f54016402f9e7a06dc80e81ef05d617e4017846d03860fcc0a5804b00c900be79e8057036e009c17585f9005e015408b83c104160162017d01d1e7a07bc29084d505d60d1430b84e109ca11cc0178f0f1e1604541ac84610351015e013901d201a45dc0848f3d09e206bc2fc8015014a012401780550c22015c5768abd03ca2b4202bc0150be2097c7f3405581ee03ec324801308e601dc63d402f9e7a06dc175802f0d7a0162024ca7b15022a4c3358a76804f009c80e8f3d0bf20bac85280490866075c278801501fa298a024c3cd07f201243248619027101261bb8163006e04aa013d0a5079a0bac79e85f90c2a112437f90e50b9604e43248478802b27f40138be315d62e2c00a82a7168500565db801526ba1ce43578bc50332055c0c680b3016e004452c4027804e2bac15a81751de9009e5a189fd002a2f140cc8bb715d607445f182b9013e296200acb8b002a2f8c57583a50f3a3ebc5db935d13f9005600a8aeb00ae2f8c0138bc51686012402a81d680af1dbc5db405594c6098c5d28bb7054e0f1c3d7815f046d009e5c58ba514c62edc013833b057229640558b4280932e940248b4314c60a9c0a48bb702be14d415c8f9f14b1014e926801280930124308802725c10126308934d00a6012416581328093009c015905f1fde012416840539412192402e404988920b2c7e590dd1e66018a005c00b008f476c01292d48073325c63d816d180900ce5a48b3704a629ca015c249057e0b347c3816300d100060d9814f0582069406d820f0056105420b82c1029e06cc84481a501b60b2c07080c3000201cc0298d691dda3bdc78c8f0f1b8a04fc01981df061e08740688e0a805700ac009402d93222c34594866b163500ae0d9847502c606cc0a781a501c2035c1ab402184f6386a00ac02708e2111416081f68027092c01c8015009228140098a030bd20ffc089803b04b200b44df80210262276c1e3833b130626fc2c281f9140a191c131802b0b0e4b8c99289f113461a0a015c9bf0b0a27e409a817e8043012400a8259005a15a41ff858b218e04b44c1802b004100e6024801513fe004c5018a05010a46543c88039013215b403a8982807300540248a05010a46543c8872d00f6004e009802d802a01241ff84770195004e024801507fe004c4c1914b0043046c00a8049018a058c70e401388fe00540248a0507fe00ec04a801304b200b40dc803905b6260c09a81271d5e3b5c4d183b5076e02143258021008e3b92009c0150092281404a89ff0ab626fc00289ad08aa034c05281d507620eac4f889f9004217bc9aa874b00250126024803b130207744ec40498c0e005401d808504c217c40539304807309642d78041039e189c02b402d8c26010200ac03b002a00b401c8f69009100e60168015007600e40038027057201260988049130100e600a802d130225fc07a8974805b00ec01c8015005a04c4024c687010900e6016811b00760a9c1318f690072019c0424039884a275a016c11b00760a9c1ff8015012e00b47b482b91402009c00384351c723f149508e74805b00ec09881f9054e098c0164015807600544fe898104c60a9c024813103f200b64ec92a10a6a1de200ac3ff0076191c00a81311ed200e4307802d03ae27542f480fe80730054098804914c500b615c80271ed200e401d401580fe020400380550b124c9401d801512ea25bc2b1813b12e10056003805500b600ec0fc808902be05740ad87c50f8e275c2f480710f32046c30782630556191c37286e920720f24356911d050206fc10d8289002a00b40c7408983f21d5429686e5207204bc88e408180fe001c01d82ab03f2298c4ea815f016a14b410d807080ff01fc01d847f07fe26e402d803880ff02dc23f821307fe058c23a8dc5024245241764079804e1134050405b8c2201062a2803b04b2016c020858b00f2092c2b4931305ce022c82b82d706824c6c11887a480f3021400b8a0513020aa408f89d88083005c12c803b026201042b490570565010600b8a0513020aa4304826325b21e7c0209039081a27da02dc0170076016c09882b700bf13ac042405b80b6092c02f858b04b2151498785150a124c4c173808b05ae0d0410c931a80b7005c03c807f13e2157c4c1854500760204098855f010a2cf4688805a8103192c042407f802e260c12c803b0bea1d4c28792e3026218dc4fc8285054901e600b803b00f201fc3ce8f370ce64184054875302620adc3b8808480ff181c157865a80f315ec042405f88aa03549a3405b8116))) (q (q (ReplayFast.packedGroup 5 0x1bd2000c01b003200541658193004e39b46c28043059a00040588e671d0a062c10e81df0192386c121813f02821b246ec8061006a04f47404027803600541608ef70312371200dd157002a0014023835680333c8400ac00500d600141658717006d004e035847880231844027934480132cd4003c007000a2c8c53f80192189001e00880070036058c00281570012156c8cc878b1f9a08442328b170b6e12b2008c0050332001c0b1815700120044308804f1cb60b2c9a24011800a055c0dd4009802e08aa003c00502ae001c09b92850e8a1cdc7fa8795218a297a003c163000a055c003800901764662004c55b02ae223459b889114e6465426b81990be21e4c3ca805100661404086874f0d4e10cc1cf83a1164205cc1e6810902161dec59d822b0c3a1bfc89e82dd03620e8a003c00502c6055c115800714e600140ab87a900a2009c59d90610f163f349ae8b12800f001c00a82a714cd001e00281570be23d7c599817709fd001601d808504c200140208007001217c400881b5018e280a008c9d70022276a004c03f000f001401d808504c2004c30c802d000e00bc09880090fa64a843eb89d9137a260407880b7072226ac29289ef006227da004c0050026186401d802f02620024151805e80230abc0c04005800a00ec009804913b241cc502815100210126042803b00264654343878b02623f347a781b509fe424c4ed403f93b200ec8398a04800b0044009803f010a00ec03c8615000a012415780c100de021a024c06f135900fe0088013007e11c4024403f802200fc00940498076021413080a7065617c42ad91951ffa1e2c95e831325b90046003803b010a012400892a1137a2764025870f1e6e42d4153898080970cec1c9857712960c2412d81308023001432491950d0e1e4c3c581310e263f347a780110b2213fc05989b1133e15dc14b83350611012602492bd140a276c7af808d2329012613081b525420a6a020c0130c2a0102004c053001101060208008802f005c004403da6260022018c503001100be9a78008805b3f4c0044027a3460022010c5af001100560af8014801f18bc00740159ebe0a7429592ac801f18a40f44009801e00c4004802f004e00b400a4009801e00c40048021168a1e2c7e68f4f088e056200ac651002900be007815f005e0052018c00f002a264c0af802f817600c2013c0150abe158c013803c805b1e2c7e6935d161900260168a63001e00547fa879d1f3a19cc4d39061001227aa016ca630c120ad4007912b0029008600a906122760082013c009167100865b98009179d003e007878b1e9e2754594910d15a1003e00a90612276) (ReplayFast.packedGroup 3 0x440e8001000a000c32480130071000e00080050006002c0e640038002001408c8001000a000c20f80188007000c0158005006e00040cc8009000e2a2400a801b002e0fec00780111caa2f240418b9c802f005c01e84ef0576008a00dc6f3004100560028199000e240c47f8197032a00ac000908b04320054109830b0662194c0a286d68033000c0028001003205a40044019800200141fd80030056001401b800107c600540b587ad003e01140c3808f057a039c38c863d0032006c01481150bee0b4c1f682710c261f8415d801d18ca084c1808c5901e5006e17081168033009408b807d1caa11ea00ac21902fa)) (q (ReplayFast.packedGroup 1 0x148ab8123027e1bba003c00322ae0014003800d000207f440d4007800600040e28005006e000c000881b08de0dac37f84748007001400083fb027e) (ReplayFast.packedGroup 0 0x58c00080070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24280 : (runProg 6 (evenMask 217) (s24280,get4 s24280 0) p24280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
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
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h47 h64 h78 h79 h86 h91 h94 h96 h103 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u86 Z1528 86) 94) 96)
  have u90 := (R u96 (R u94 (R u86 Z1537 86) 94) 96)
  have u126 := (R u96 (R u94 (R u86 Z1541 86) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24280 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4245 u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1065 117),(R (R Z4901 u78 78) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2191,(R Z6014 u46 46),Z2191,Z2191⟩,⟨(R u57 Z3002 57),(R (R Z7144 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4402 u93 93),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1364,(R (R Z5393 u90 90) u109 109),Z1364,Z1364⟩,⟨Z2472,(R (R Z6292 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3355,(R Z7385 u47 47),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z428 65),(R Z4666 u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1813 u103 103),(R (R Z5530 u93 93) u126 126),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2692,(R Z6662 u47 47),Z2692,Z2692⟩,⟨Z3647,(R Z7805 u47 47),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z711 15),(R (R (R Z4811 u78 78) u91 91) u126 126),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z2000,(R (R (R Z5730 u103 103) u109 109) u126 126),Z2000,Z2000⟩,⟨(R u53 Z2820 53),Z6923,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4289 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1153,(R (R Z5224 u93 93) u103 103),Z1153,Z1153⟩,⟨Z2233,(R (R Z6097 u64 64) u128 128),Z2233,Z2233⟩,⟨(R Z3073 u64 64),Z7193,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z219 65),Z4494,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1473,(R (R Z5422 u91 91) u93 93),Z1473,Z1473⟩,⟨(R Z2501 u128 128),Z6354,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3428,(R (R Z7443 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R Z541 u79 79),Z4698,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u68 Z1848 68),(R Z5558 u93 93),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2717,(R Z6728 u47 47),Z2717,Z2717⟩,⟨Z3721,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3721,Z3721⟩⟩,⟨⟨(R u96 Z803 96),(R Z4842 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z2050,Z5807,Z2050,Z2050⟩,⟨Z2897,Z6969,Z2897,Z2897⟩,Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4321 u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1182,(R Z5277 u109 109),Z1182,Z1182⟩,⟨Z2267,(R Z6158 u47 47),Z2267,Z2267⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7277 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4541 u103 103),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z5463 u91 91) u103 103),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2584,Z6426,Z2584,Z2584⟩,⟨Z3540,(R (R Z7511 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4770 u78 78) u93 93),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u117 Z1907 117),(R Z5581 u93 93),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2741 117),Z6781,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3760⟩,⟨⟨Z935,(R (R Z4868 u78 78) u109 109),Z935,Z935⟩,⟨(R Z2081 u103 103),Z5838,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z2926 57),(R (R Z7030 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4015 u78 78)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4361 u91 91) u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u57 Z1242 57),(R (R Z5321 u90 90) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2293,Z6234,Z2293,Z2293⟩,⟨Z3254,(R Z7329 u47 47),Z3254,Z3254⟩⟩,⟨⟨(R u68 Z371 68),Z4620,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1735,(R Z5496 u91 91),Z1735,Z1735⟩,⟨Z2647,Z6514,Z2647,Z2647⟩,⟨Z3589,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4793 u78 78) u90 90),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1963,(R Z5681 u109 109),Z1963,Z1963⟩,⟨(R u53 Z2759 53),(R Z6865 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3801⟩,⟨⟨(R u4 Z989 4),(R Z4885 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z2174 106),(R Z5869 u126 126),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2943 121),Z7071,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4198 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4253 u90 90) u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u94 (R u86 Z1116 86) 94),(R Z5204 u90 90),(R u94 (R u86 Z1116 86) 94),(R u94 (R u86 Z1116 86) 94)⟩,⟨(R Z2210 u47 47),(R (R Z6026 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3012 57),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4413 u93 93) u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1404,(R (R Z5401 u90 90) u126 126),Z1404,Z1404⟩,⟨(R (R Z2479 u47 47) u64 64),Z6306,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3373,(R (R Z7392 u46 46) u47 47),Z3373,Z3373⟩⟩,⟨⟨Z440,Z4677,Z440,Z440⟩,⟨(R Z1817 u103 103),(R (R Z5535 u93 93) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2697,(R Z6674 u46 46),Z2697,Z2697⟩,⟨Z3675,(R (R Z7811 u64 64) u128 128),Z3675,Z3675⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4817 u78 78) u93 93),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z2030,(R Z5747 u103 103),Z2030,Z2030⟩,⟨(R u117 Z2834 117),Z6934,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4294 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1161,(R Z5229 u93 93),Z1161,Z1161⟩,⟨Z2237,Z6102,Z2237,Z2237⟩,⟨Z3087,(R Z7199 u47 47),Z3087,Z3087⟩⟩,⟨⟨Z250,(R Z4505 u126 126),Z250,Z250⟩,⟨Z1566,(R (R Z5428 u91 91) u93 93),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6374,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3458,(R (R Z7460 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨Z546,Z4708,Z546,Z546⟩,⟨(R u68 Z1857 68),(R (R Z5562 u93 93) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2724 53),Z6739,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3727⟩,⟨⟨(R u65 Z840 65),(R Z4846 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2056,(R Z5820 u109 109),Z2056,Z2056⟩,⟨(R Z2907 u128 128),(R (R Z6981 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩,(R Z3930 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4333 u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z5288 u109 109),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u106 Z2271 106),Z6170,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4549 u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z5478 u91 91),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2602,(R (R Z6448 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3550,(R (R Z7566 u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4776 u78 78) u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1945 u46 46),(R (R Z5586 u93 93) u126 126),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2745 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3775⟩,⟨⟨(R Z967 u91 91),(R Z4872 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u57 Z2097 57),(R Z5852 u126 126),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2930 121),Z7038,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4023 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4367 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1302,(R (R Z5328 u90 90) u93 93),Z1302,Z1302⟩,⟨(R Z2320 u46 46),Z6258,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3259 u128 128),(R (R Z7342 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4634 u109 109),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1750,(R Z5502 u91 91),Z1750,Z1750⟩,⟨Z2660,Z6582,Z2660,Z2660⟩,⟨Z3595,(R (R Z7726 u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z4797 u78 78) u90 90) u126 126),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1967,(R (R Z5685 u109 109) u126 126),Z1967,Z1967⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3826⟩,⟨⟨(R u68 Z1004 68),(R Z4889 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z2178 106),Z5958,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2947 57),Z7080,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4217⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4265 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z1125 86),(R Z5210 u91 91),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2220,Z6042,Z2220,Z2220⟩,⟨(R u121 Z3026 121),Z7176,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4419 u93 93),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1420 u32 32),(R Z5407 u90 90),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2484,Z6330,Z2484,Z2484⟩,⟨Z3384,Z7398,Z3384,Z3384⟩⟩,⟨⟨(R Z464 u42 42),Z4683,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u4 Z1827 4),(R (R (R Z5540 u93 93) u103 103) u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2704,(R (R Z6688 u64 64) u128 128),Z2704,Z2704⟩,⟨Z3683,Z7835,Z3683,Z3683⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R Z4821 u78 78) u93 93),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z2035,(R (R Z5752 u103 103) u126 126),Z2035,Z2035⟩,⟨(R u117 Z2847 117),(R Z6943 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3876⟩⟩,⟨⟨⟨Z35,(R Z4302 u90 90),Z35,Z35⟩,⟨Z1169,(R Z5234 u93 93),Z1169,Z1169⟩,⟨Z2241,Z6116,Z2241,Z2241⟩,⟨Z3094,(R (R Z7237 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4521 u103 103) u109 109),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u15 Z1570 15),(R Z5448 u91 91),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6394,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3470,Z7474,Z3470,Z3470⟩⟩,⟨⟨(R u4 Z555 4),Z4718,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u68 Z1863 68),(R Z5568 u93 93),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2731 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3735⟩,⟨⟨Z879,(R (R (R Z4851 u78 78) u103 103) u109 109),Z879,Z879⟩,⟨Z2071,(R (R Z5830 u109 109) u126 126),Z2071,Z2071⟩,⟨(R Z2911 u128 128),(R Z7006 u47 47),(R Z2911 u128 128),(R Z2911 u128 128)⟩,Z3970⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4344 u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u96 Z1217 96),Z5294,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2278,Z6190,Z2278,Z2278⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7301,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z347 4),Z4605,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5484 u91 91) u109 109),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2610,Z6474,Z2610,Z2610⟩,⟨Z3568,(R (R Z7632 u64 64) u128 128),Z3568,Z3568⟩⟩,⟨⟨(R u68 Z592 68),(R Z4783 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1949 u46 46),(R (R Z5661 u103 103) u126 126),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2750 117),Z6823,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3782⟩,⟨⟨(R u4 Z973 4),(R (R Z4876 u78 78) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5860 u126 126),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2934 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4039 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4378 u93 93) u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1312,(R (R Z5337 u90 90) u93 93),Z1312,Z1312⟩,⟨Z2433,Z6272,Z2433,Z2433⟩,⟨Z3323,Z7363,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4642 u109 109) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1770,(R (R Z5508 u91 91) u126 126),Z1770,Z1770⟩,⟨Z2666,Z6630,Z2666,Z2666⟩,⟨Z3633,(R (R Z7786 u64 64) u128 128),Z3633,Z3633⟩⟩,⟨⟨Z663,(R (R (R Z4802 u78 78) u91 91) u103 103),Z663,Z663⟩,⟨Z1972,Z5699,Z1972,Z1972⟩,⟨Z2806,(R (R Z6900 u64 64) u128 128),Z2806,Z2806⟩,Z3830⟩,⟨⟨(R u68 Z1013 68),(R Z4893 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z2182 106),Z5974,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2953 57),Z7099,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4222 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4281 u90 90) u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1134,(R Z5219 u91 91),Z1134,Z1134⟩,⟨Z2225,Z6082,Z2225,Z2225⟩,⟨(R u121 Z3037 121),(R Z7184 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4479,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1469 u30 30),(R (R Z5415 u90 90) u126 126),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2491,Z6342,Z2491,Z2491⟩,⟨Z3417,Z7428,Z3417,Z3417⟩⟩,⟨⟨Z493,Z4690,Z493,Z493⟩,⟨(R u4 Z1834 4),(R Z5553 u93 93),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2713,(R Z6702 u47 47),Z2713,Z2713⟩,⟨Z3691,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3691,Z3691⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4825 u78 78) u93 93),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2044,(R (R Z5794 u109 109) u126 126),Z2044,Z2044⟩,⟨(R Z2881 u64 64),Z6957,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4309 u90 90),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1177,(R Z5256 u126 126),Z1177,Z1177⟩,⟨Z2259,Z6134,Z2259,Z2259⟩,⟨(R Z3101 u128 128),Z7260,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z304,(R Z4534 u103 103),Z304,Z304⟩,⟨(R u96 Z1588 96),(R (R Z5457 u91 91) u103 103),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2576,Z6414,Z2576,Z2576⟩,⟨Z3495,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u4 Z563 4),Z4726,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u53 Z1879 53),(R Z5573 u93 93),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2737 117),Z6770,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3741⟩,⟨⟨(R u86 Z903 86),(R (R Z4855 u78 78) u103 103),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z2077 u103 103),(R Z5834 u109 109),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u57 Z2918 57),(R (R Z7015 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4002 u78 78)⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4353 u91 91),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z5308 u126 126),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R u106 Z2282 106),(R Z6222 u47 47),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3233 u64 64),Z7305,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4613 u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u65 Z1700 65),(R Z5488 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,(R (R Z6492 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3577,(R (R Z7672 u64 64) u128 128),Z3577,Z3577⟩⟩,⟨⟨Z609,(R (R (R Z4788 u78 78) u90 90) u103 103),Z609,Z609⟩,⟨Z1954,Z5676,Z1954,Z1954⟩,⟨(R u53 Z2754 53),Z6850,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3787⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4881 u78 78) u109 109) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 Z2164 106),Z5865,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2938 121),(R Z7065 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4393 u93 93),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1347,(R (R Z5370 u90 90) u103 103),Z1347,Z1347⟩,⟨(R (R (R Z2451 u79 79) u103 103) u109 109),(R Z6282 u47 47),(R (R (R Z2451 u79 79) u103 103) u109 109),(R (R (R Z2451 u79 79) u103 103) u109 109)⟩,⟨Z3341,(R Z7367 u47 47),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z421 65),Z4649,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1787,(R Z5525 u93 93),Z1787,Z1787⟩,⟨Z2675,(R (R Z6650 u64 64) u128 128),Z2675,Z2675⟩,⟨Z3641,(R (R Z7796 u64 64) u128 128),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4807 u78 78) u91 91),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1976,(R Z5707 u126 126),Z1976,Z1976⟩,⟨(R u53 Z2810 53),(R Z6913 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3839⟩,⟨⟨(R u53 Z1038 53),(R Z4897 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u106 Z2186 106),Z5994,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7125 u47 47),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,Z4234⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4246 u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u94 (R u86 Z1107 86) 94),(R Z4902 u78 78),(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨Z2198,(R Z6018 u47 47),Z2198,Z2198⟩,⟨(R u57 Z3003 57),Z7145,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4405 u93 93),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1367,(R (R Z5394 u90 90) u109 109),Z1367,Z1367⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6294,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3357,(R (R Z7387 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z430 65),(R Z4667 u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1814 u103 103),(R Z5531 u93 93),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2693,Z6666,Z2693,Z2693⟩,⟨Z3651,Z7806,Z3651,Z3651⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4812 u78 78) u91 91),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z2001 u47 47),(R (R Z5731 u103 103) u109 109),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2821 53),(R Z6928 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4290 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1155,(R Z5226 u93 93),Z1155,Z1155⟩,⟨Z2234,(R (R Z6098 u64 64) u128 128),Z2234,Z2234⟩,⟨(R Z3074 u64 64),Z7196,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z225,Z4498,Z225,Z225⟩,⟨Z1553,(R (R (R Z5423 u91 91) u93 93) u109 109),Z1553,Z1553⟩,⟨(R Z2503 u128 128),Z6358,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3451,Z7455,Z3451,Z3451⟩⟩,⟨⟨(R Z543 u91 91),Z4699,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u68 Z1851 68),(R (R Z5559 u93 93) u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2718,(R (R Z6730 u64 64) u128 128),Z2718,Z2718⟩,⟨Z3722,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3722,Z3722⟩⟩,⟨⟨(R u96 Z804 96),(R Z4843 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z2052,Z5811,Z2052,Z2052⟩,⟨Z2901,(R (R Z6970 u64 64) u128 128),Z2901,Z2901⟩,Z3885⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4322 u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5283 u126 126),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R Z2268 u42 42),Z6162,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7282 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z334,(R Z4542 u103 103),Z334,Z334⟩,⟨(R u96 Z1637 96),(R (R Z5473 u91 91) u109 109),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2585,Z6430,Z2585,Z2585⟩,⟨Z3546,(R (R Z7556 u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨(R u68 Z580 68),(R Z4772 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1919 u103 103) u109 109),(R (R Z5582 u93 93) u126 126),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u117 Z2742 117),Z6784,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3761⟩,⟨⟨Z940,(R Z4869 u78 78),Z940,Z940⟩,⟨Z2082,Z5846,Z2082,Z2082⟩,⟨(R u57 Z2927 57),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4362 u91 91) u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u57 Z1248 57),(R (R Z5323 u90 90) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6238,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3256,(R (R Z7331 u64 64) u128 128),Z3256,Z3256⟩⟩,⟨⟨(R u68 Z372 68),(R Z4625 u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1736 u42 42),(R (R Z5497 u91 91) u126 126),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2649,Z6526,Z2649,Z2649⟩,⟨Z3591,(R (R Z7687 u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R (R Z4794 u78 78) u90 90),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109)⟩,⟨Z1964,(R Z5682 u109 109),Z1964,Z1964⟩,⟨(R u53 Z2761 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3803⟩,⟨⟨(R u4 Z990 4),(R Z4886 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u106 Z2175 106),(R Z5871 u126 126),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2944 121),Z7073,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4254 u90 90) u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u94 (R u86 Z1119 86) 94),(R Z5205 u90 90),(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨(R Z2212 u47 47),Z6030,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3013 57),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z175,(R (R Z4414 u93 93) u126 126),Z175,Z175⟩,⟨(R Z1415 u32 32),(R Z5403 u90 90),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6318,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3375,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z452,Z4678,Z452,Z452⟩,⟨Z1818,(R (R Z5537 u93 93) u103 103),Z1818,Z1818⟩,⟨Z2700,(R Z6678 u47 47),Z2700,Z2700⟩,⟨Z3677,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3677,Z3677⟩⟩,⟨⟨(R u15 Z722 15),(R (R (R Z4818 u78 78) u93 93) u109 109),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z2032,(R (R Z5748 u103 103) u126 126),Z2032,Z2032⟩,⟨(R u117 Z2836 117),Z6937,(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4297 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1163,(R Z5231 u93 93),Z1163,Z1163⟩,⟨Z2238,Z6106,Z2238,Z2238⟩,⟨Z3088,(R (R Z7201 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R Z251 u22 22),(R Z4506 u126 126),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u15 Z1567 15),(R (R (R Z5429 u91 91) u93 93) u126 126),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6378,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3462,Z7462,Z3462,Z3462⟩⟩,⟨⟨(R u4 Z548 4),(R Z4713 u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u68 Z1859 68),(R (R Z5563 u93 93) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),Z6740,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3729⟩,⟨⟨(R u65 Z845 65),(R (R Z4847 u78 78) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2067,(R (R Z5821 u109 109) u126 126),Z2067,Z2067⟩,⟨Z2908,Z6990,Z2908,Z2908⟩,Z3938⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4334 u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1212 86),(R Z5289 u109 109),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u106 Z2272 106),Z6174,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7292 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4550 u103 103),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5480 u91 91),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2607,Z6450,Z2607,Z2607⟩,⟨Z3563,(R (R Z7577 u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨(R u68 Z587 68),(R Z4780 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1946 u46 46),(R Z5654 u103 103),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2747 117),(R Z6802 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3776⟩,⟨⟨(R Z968 u91 91),(R Z4873 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u57 Z2100 57),(R Z5855 u126 126),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2931 121),Z7042,(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4368 u91 91),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1304,(R (R Z5334 u90 90) u93 93),Z1304,Z1304⟩,⟨(R Z2321 u47 47),Z6260,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3260 u128 128),Z7344,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4637 u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u106 Z1755 106),(R (R Z5504 u91 91) u126 126),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2661,(R (R Z6598 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3596,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3596,Z3596⟩⟩,⟨⟨Z653,(R (R Z4798 u78 78) u90 90),Z653,Z653⟩,⟨Z1968,(R Z5686 u109 109),Z1968,Z1968⟩,⟨(R u117 Z2785 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3827⟩,⟨⟨(R u68 Z1006 68),(R Z4890 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z2179 106),Z5962,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2948 57),(R (R Z7081 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4218⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4269 u90 90) u103 103),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1129,(R (R Z5214 u91 91) u109 109),Z1129,Z1129⟩,⟨Z2221,Z6074,Z2221,Z2221⟩,⟨(R u121 Z3027 121),Z7179,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4469 u103 103),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1438 96),(R Z5408 u90 90),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2485,(R Z6334 u46 46),Z2485,Z2485⟩,⟨Z3388,Z7399,Z3388,Z3388⟩⟩,⟨⟨(R Z466 u42 42),(R Z4685 u126 126),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u4 Z1828 4),(R (R Z5541 u93 93) u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2706,(R (R Z6690 u46 46) u47 47),Z2706,Z2706⟩,⟨Z3684,(R (R Z7836 u64 64) u128 128),Z3684,Z3684⟩⟩,⟨⟨Z758,(R (R Z4822 u78 78) u93 93),Z758,Z758⟩,⟨Z2038,(R Z5790 u109 109),Z2038,Z2038⟩,⟨Z2859,(R (R Z6945 u64 64) u128 128),Z2859,Z2859⟩,Z3877⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4303 u90 90),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1172,Z5249,Z1172,Z1172⟩,⟨Z2242,Z6118,Z2242,Z2242⟩,⟨Z3098,Z7243,Z3098,Z3098⟩⟩,⟨⟨Z281,(R Z4526 u103 103),Z281,Z281⟩,⟨Z1571,(R (R Z5452 u91 91) u126 126),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6398 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3471,Z7477,Z3471,Z3471⟩⟩,⟨⟨(R u4 Z557 4),(R Z4721 u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u68 Z1864 68),(R Z5569 u93 93),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2732 53),Z6755,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3737⟩,⟨⟨(R Z885 u22 22),(R (R Z4852 u78 78) u103 103),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2072,(R Z5831 u109 109),Z2072,Z2072⟩,⟨(R u57 Z2914 57),Z7007,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4345 u91 91),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z5297,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R u106 Z2279 106),Z6210,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R Z3183 u30 30) u46 46),Z7302,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u4 Z351 4),Z4606,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u1 Z1663 1),(R (R Z5485 u91 91) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,(R Z6482 u47 47),Z2611,Z2611⟩,⟨Z3570,(R (R Z7642 u64 64) u128 128),Z3570,Z3570⟩⟩,⟨⟨Z599,(R (R (R Z4784 u78 78) u90 90) u91 91),Z599,Z599⟩,⟨(R Z1950 u46 46),(R Z5662 u103 103),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2751 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3783⟩,⟨⟨(R u4 Z976 4),(R (R Z4878 u78 78) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 Z2123 121),Z5861,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2935 121),Z7056,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4041 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4385 u93 93),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1313 u30 30),(R (R Z5339 u90 90) u93 93),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R Z2448 u103 103) u109 109),Z6274,(R (R Z2448 u103 103) u109 109),(R (R Z2448 u103 103) u109 109)⟩,⟨Z3331,Z7364,Z3331,Z3331⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4643 u109 109) u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1771,(R (R Z5521 u93 93) u103 103),Z1771,Z1771⟩,⟨Z2667,Z6634,Z2667,Z2667⟩,⟨Z3635,(R (R Z7790 u64 64) u128 128),Z3635,Z3635⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4804 u78 78) u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1973,Z5704,Z1973,Z1973⟩,⟨(R u53 Z2807 53),Z6901,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3831⟩,⟨⟨(R u68 Z1015 68),(R Z4894 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z2183 106),Z5978,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2955 57),Z7109,(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4282 u90 90) u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1135,(R (R Z5220 u91 91) u126 126),Z1135,Z1135⟩,⟨Z2226,(R Z6086 u46 46),Z2226,Z2226⟩,⟨(R u121 Z3039 121),(R Z7185 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4482 u109 109),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1470 u30 30),(R Z5416 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2493,(R (R Z6346 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3418,(R (R Z7433 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z512 15),Z4692,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u4 Z1836 4),(R Z5555 u93 93),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2714,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2714,Z2714⟩,⟨Z3696,(R (R Z7842 u64 64) u128 128),Z3696,Z3696⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4838 u78 78) u103 103),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2045,(R Z5795 u109 109),Z2045,Z2045⟩,⟨(R Z2883 u64 64),(R (R Z6958 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4310 u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1178,Z5257,Z1178,Z1178⟩,⟨Z2261,Z6142,Z2261,Z2261⟩,⟨Z3102,(R Z7261 u46 46),Z3102,Z3102⟩⟩,⟨⟨(R Z328 u79 79),(R Z4537 u103 103),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u93 93),(R (R Z5458 u91 91) u103 103),(R (R (R Z1605 u79 79) u91 91) u93 93),(R (R (R Z1605 u79 79) u91 91) u93 93)⟩,⟨Z2581,Z6418,Z2581,Z2581⟩,⟨Z3501,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3501,Z3501⟩⟩,⟨⟨(R u4 Z564 4),(R Z4729 u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u53 Z1885 53),(R Z5576 u93 93),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2738 117),(R Z6775 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3756⟩,⟨⟨(R Z914 u90 90),(R (R Z4856 u78 78) u103 103),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z2078 u103 103),(R (R Z5835 u109 109) u126 126),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2920 57),Z7020,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4004 u78 78)⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4354 u91 91),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u96 Z1226 96),Z5309,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2284 106),Z6226,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7306 u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4614 u126 126),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1706,(R Z5493 u91 91),Z1706,Z1706⟩,⟨Z2635,Z6498,Z2635,Z2635⟩,⟨Z3582,(R (R Z7677 u64 64) u128 128),Z3582,Z3582⟩⟩,⟨⟨(R u15 Z611 15),(R (R Z4790 u78 78) u90 90),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1959,Z5677,Z1959,Z1959⟩,⟨(R u53 Z2755 53),Z6851,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3789⟩,⟨⟨(R u4 Z984 4),(R (R Z4882 u78 78) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 Z2167 106),(R Z5866 u126 126),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2939 121),Z7066,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4190 u90 90)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4394 u93 93),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1349,(R Z5386 u90 90),Z1349,Z1349⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6284 u47 47),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3351,Z7368,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z422 65),Z4650,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1788,(R Z5526 u93 93),Z1788,Z1788⟩,⟨Z2677,(R (R Z6652 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3642,(R Z7800 u47 47),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4808 u78 78) u91 91),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1984,(R Z5718 u103 103),Z1984,Z1984⟩,⟨(R u53 Z2817 53),(R Z6914 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3840⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R Z4898 u78 78),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u106 Z2187 106),Z6002,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2999,Z7139,Z2999,Z2999⟩,Z4238⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4250,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R (R Z4903 u78 78) u126 126),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2204,(R Z6020 u47 47),Z2204,Z2204⟩,⟨(R u57 Z3010 57),Z7150,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4406 u93 93),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1394,(R (R (R Z5395 u90 90) u109 109) u126 126),Z1394,Z1394⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6298,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3359,(R Z7389 u47 47),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z431 65),Z4670,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1815,(R (R Z5533 u93 93) u103 103),Z1815,Z1815⟩,⟨Z2694,(R (R Z6670 u64 64) u128 128),Z2694,Z2694⟩,⟨Z3671,(R (R Z7807 u64 64) u128 128),Z3671,Z3671⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4814 u78 78) u93 93),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z2002 u47 47),(R Z5733 u103 103),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2822 53),(R Z6929 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4291 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1156,(R (R Z5227 u93 93) u109 109),Z1156,Z1156⟩,⟨Z2235,(R (R Z6099 u64 64) u128 128),Z2235,Z2235⟩,⟨(R Z3075 u64 64),Z7197,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z228,Z4501,Z228,Z228⟩,⟨Z1564,(R (R Z5424 u91 91) u93 93),Z1564,Z1564⟩,⟨(R Z2505 u128 128),Z6366,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3454,Z7456,Z3454,Z3454⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4701 u126 126),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u68 Z1853 68),(R (R Z5560 u93 93) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2721 53),Z6734,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3725,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3725,Z3725⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4844 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z2053,(R Z5812 u126 126),Z2053,Z2053⟩,⟨Z2904,Z6976,Z2904,Z2904⟩,Z3886⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4325 u91 91) u103 103),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1207 u32 32),(R Z5285 u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2269 106),(R (R Z6166 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7286 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4545 u103 103) u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1638 96),(R Z5475 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2598,Z6442,Z2598,Z2598⟩,⟨Z3547,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4773 u78 78) u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1924,(R Z5583 u93 93),Z1924,Z1924⟩,⟨(R u117 Z2743 117),Z6787,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3762⟩,⟨⟨(R Z964 u91 91),(R Z4870 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2083,(R Z5848 u126 126),Z2083,Z2083⟩,⟨(R u57 Z2928 57),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R Z4017 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4365 u91 91),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R Z5324 u90 90) u91 91),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6242,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3257,Z7334,Z3257,Z3257⟩⟩,⟨⟨(R u68 Z373 68),(R Z4626 u109 109),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u106 Z1743 106),(R Z5498 u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2658,(R (R Z6530 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3593,(R Z7714 u46 46),Z3593,Z3593⟩⟩,⟨⟨(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R (R Z4795 u78 78) u90 90),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109)⟩,⟨Z1965,(R Z5683 u109 109),Z1965,Z1965⟩,⟨(R u117 Z2780 117),(R Z6879 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3806⟩,⟨⟨(R u68 Z999 68),(R (R Z4887 u78 78) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z2176 106),(R Z5872 u126 126),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2945 121),Z7077,(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4209 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4257 u90 90) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u94 (R u86 Z1120 86) 94),(R Z5207 u90 90),(R u94 (R u86 Z1120 86) 94),(R u94 (R u86 Z1120 86) 94)⟩,⟨(R Z2214 u47 47),Z6034,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z3014 57),(R (R Z7172 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4417 u93 93),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1418,(R Z5404 u90 90),Z1418,Z1418⟩,⟨Z2481,Z6322,Z2481,Z2481⟩,⟨Z3376,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z461,Z4681,Z461,Z461⟩,⟨(R u4 Z1822 4),(R (R Z5538 u93 93) u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2701,Z6682,Z2701,Z2701⟩,⟨Z3680,(R (R Z7817 u64 64) u128 128),Z3680,Z3680⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R Z4819 u78 78) u93 93),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z2033,(R Z5749 u103 103),Z2033,Z2033⟩,⟨(R u117 Z2843 117),Z6940,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4298 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1165,(R Z5232 u93 93),Z1165,Z1165⟩,⟨Z2239,Z6110,Z2239,Z2239⟩,⟨Z3092,Z7202,Z3092,Z3092⟩⟩,⟨⟨(R u86 Z264 86),Z4509,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1568,(R Z5445 u91 91),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6382,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3465,Z7463,Z3465,Z3465⟩⟩,⟨⟨(R u4 Z551 4),(R Z4714 u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u68 Z1860 68),(R (R (R Z5564 u93 93) u109 109) u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2728 53),(R Z6744 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3732⟩,⟨⟨(R u65 Z851 65),(R Z4848 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2068,(R Z5824 u109 109),Z2068,Z2068⟩,⟨(R Z2909 u128 128),(R (R Z6991 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩,(R Z3966 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4337 u91 91) u109 109),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 Z1213 96),(R (R Z5290 u109 109) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2274,Z6178,Z2274,Z2274⟩,⟨(R (R Z3180 u30 30) u64 64),Z7295,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z345 4),Z4597,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z5481 u91 91) u109 109),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2608,Z6458,Z2608,Z2608⟩,⟨Z3564,(R Z7585 u47 47),Z3564,Z3564⟩⟩,⟨⟨(R u68 Z589 68),(R Z4781 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1947,(R (R Z5655 u103 103) u109 109),Z1947,Z1947⟩,⟨(R u117 Z2748 117),(R Z6814 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3778⟩,⟨⟨(R Z969 u91 91),(R (R Z4874 u78 78) u126 126),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5856,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2932 121),Z7044,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4034 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4373 u93 93),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1310 u30 30),(R (R Z5335 u90 90) u93 93),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u106 Z2385 106),Z6266,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R Z3261 u128 128),(R Z7350 u47 47),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z384,(R Z4638 u109 109),Z384,Z384⟩,⟨Z1761,(R Z5505 u91 91),Z1761,Z1761⟩,⟨Z2663,Z6602,Z2663,Z2663⟩,⟨Z3613,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨Z654,(R (R (R Z4799 u78 78) u91 91) u93 93),Z654,Z654⟩,⟨Z1970,Z5693,Z1970,Z1970⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6898 u47 47),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3828⟩,⟨⟨(R u68 Z1010 68),(R Z4891 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u106 Z2180 106),Z5966,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2950 57),Z7087,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4270 u90 90) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1130,(R Z5215 u91 91),Z1130,Z1130⟩,⟨Z2222,Z6077,Z2222,Z2222⟩,⟨(R u121 Z3028 121),Z7182,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4470 u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1439 96),(R Z5409 u90 90),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2487,(R Z6338 u47 47),Z2487,Z2487⟩,⟨Z3413,Z7411,Z3413,Z3413⟩⟩,⟨⟨(R u106 Z470 106),(R Z4686 u126 126),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u4 Z1831 4),(R (R Z5551 u93 93) u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2709,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2709,Z2709⟩,⟨Z3686,(R (R Z7837 u46 46) u47 47),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4823 u78 78) u93 93),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2039,(R Z5792 u109 109),Z2039,Z2039⟩,⟨Z2878,Z6946,Z2878,Z2878⟩,Z3878⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4305 u90 90) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1174,(R Z5250 u109 109),Z1174,Z1174⟩,⟨Z2248,Z6122,Z2248,Z2248⟩,⟨(R Z3099 u128 128),(R (R Z7247 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4529 u103 103),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u15 Z1572 15),(R Z5453 u91 91),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6402,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3472,(R (R Z7478 u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u4 Z560 4),(R Z4722 u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1871,(R (R Z5570 u93 93) u126 126),Z1871,Z1871⟩,⟨(R u53 Z2735 53),(R Z6761 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3738⟩,⟨⟨(R Z887 u22 22),(R (R Z4853 u78 78) u103 103),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2073,(R Z5832 u109 109),Z2073,Z2073⟩,⟨(R u57 Z2916 57),(R (R Z7008 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4346 u91 91),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u86 Z1221 86),Z5302,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u106 Z2280 106),Z6214,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3211,(R Z7303 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z352 4),Z4609,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u65 Z1689 65),(R (R (R Z5486 u91 91) u109 109) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6486,Z2613,Z2613⟩,⟨Z3574,(R (R Z7659 u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z602 15),(R (R (R Z4785 u78 78) u90 90) u93 93),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1951,(R Z5672 u109 109),Z1951,Z1951⟩,⟨(R u117 Z2752 117),Z6830,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3784⟩,⟨⟨(R u4 Z978 4),(R (R Z4879 u78 78) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 Z2125 121),Z5863,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2936 121),Z7059,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4042 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4387 u93 93),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1343,(R Z5354 u90 90),Z1343,Z1343⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),(R Z6278 u46 46),(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,⟨Z3335,Z7365,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z415 65),(R Z4645 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1773,(R Z5523 u93 93),Z1773,Z1773⟩,⟨Z2668,(R Z6642 u47 47),Z2668,Z2668⟩,⟨Z3637,(R (R (R Z7793 u46 46) u64 64) u128 128),Z3637,Z3637⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4805 u78 78) u91 91) u109 109),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1974,(R Z5705 u126 126),Z1974,Z1974⟩,⟨(R u53 Z2808 53),Z6902,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3835⟩,⟨⟨(R u68 Z1016 68),(R Z4895 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 Z2184 106),Z5982,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2974 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4285 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1137,(R Z5221 u91 91),Z1137,Z1137⟩,⟨Z2230,(R Z6090 u47 47),Z2230,Z2230⟩,⟨Z3052,(R (R Z7187 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z214 65),Z4489,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1471 u30 30),(R (R Z5417 u90 90) u126 126),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2495,(R (R Z6348 u64 64) u128 128),Z2495,Z2495⟩,⟨Z3420,Z7435,Z3420,Z3420⟩⟩,⟨⟨Z517,Z4694,Z517,Z517⟩,⟨(R u4 Z1837 4),(R Z5556 u93 93),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2715,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2715,Z2715⟩,⟨Z3718,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3718,Z3718⟩⟩,⟨⟨(R u15 Z767 15),(R Z4840 u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2046,(R Z5800 u126 126),Z2046,Z2046⟩,⟨Z2891,Z6964,Z2891,Z2891⟩,Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4313 u91 91) u93 93),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1179,(R Z5261 u103 103),Z1179,Z1179⟩,⟨(R Z2264 u42 42),Z6146,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3103 u128 128),(R Z7262 u47 47),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4538 u103 103),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R Z5460 u91 91) u103 103),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2582,Z6422,Z2582,Z2582⟩,⟨Z3505,(R (R Z7488 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R u4 Z566 4),(R Z4730 u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u53 Z1891 53),(R Z5577 u93 93),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2739 117),Z6777,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3758⟩,⟨⟨Z917,(R (R (R Z4857 u78 78) u103 103) u126 126),Z917,Z917⟩,⟨(R Z2079 u103 103),(R Z5836 u109 109),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2921 57),(R (R Z7021 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z4008 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4357 u91 91),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u96 Z1228 96),(R Z5312 u126 126),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2285,(R (R Z6230 u64 64) u128 128),Z2285,Z2285⟩,⟨(R (R Z3235 u47 47) u64 64),Z7311,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),Z4617,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1712,(R Z5494 u91 91),Z1712,Z1712⟩,⟨Z2639,Z6506,Z2639,Z2639⟩,⟨Z3585,(R (R Z7681 u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z613 15),(R (R (R Z4791 u78 78) u90 90) u109 109),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1961,(R Z5678 u126 126),Z1961,Z1961⟩,⟨(R u53 Z2756 53),(R Z6853 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3791⟩,⟨⟨(R u4 Z986 4),(R Z4883 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u106 Z2169 106),Z5867,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2940 121),(R (R Z7067 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4397 u93 93),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1358,(R Z5387 u90 90),Z1358,Z1358⟩,⟨(R (R (R Z2453 u79 79) u103 103) u109 109),Z6286,(R (R (R Z2453 u79 79) u103 103) u109 109),(R (R (R Z2453 u79 79) u103 103) u109 109)⟩,⟨Z3352,(R (R Z7369 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z424 65),Z4658,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1789,(R Z5528 u93 93),Z1789,Z1789⟩,⟨Z2684,Z6654,Z2684,Z2684⟩,⟨Z3644,(R (R Z7802 u64 64) u128 128),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4809 u78 78) u91 91),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1990,(R (R Z5728 u103 103) u109 109),Z1990,Z1990⟩,⟨(R u53 Z2818 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3854⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R (R Z4899 u78 78) u126 126),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u106 Z2188 106),Z6006,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z3000 57),Z7140,(R u57 Z3000 57),(R u57 Z3000 57)⟩,Z4241⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4252,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u94 (R u86 Z1113 86) 94),(R (R Z5194 u90 90) u93 93),(R u94 (R u86 Z1113 86) 94),(R u94 (R u86 Z1113 86) 94)⟩,⟨Z2209,Z6022,Z2209,Z2209⟩,⟨(R u57 Z3011 57),(R (R Z7162 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4410 u93 93),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1398,(R Z5400 u90 90),Z1398,Z1398⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6302,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3372,(R (R Z7391 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z436,Z4674,Z436,Z436⟩,⟨(R Z1816 u103 103),(R (R (R Z5534 u93 93) u103 103) u109 109),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2695,(R (R Z6672 u64 64) u128 128),Z2695,Z2695⟩,⟨Z3672,Z7810,Z3672,Z3672⟩⟩,⟨⟨(R u15 Z717 15),(R (R (R Z4815 u78 78) u93 93) u103 103),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z2003 u47 47),(R Z5734 u103 103),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2833 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4293 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1158,(R Z5228 u93 93),Z1158,Z1158⟩,⟨Z2236,(R (R Z6100 u64 64) u128 128),Z2236,Z2236⟩,⟨Z3086,(R Z7198 u46 46),Z3086,Z3086⟩⟩,⟨⟨(R Z249 u22 22),Z4502,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u15 Z1565 15),(R (R Z5425 u91 91) u93 93),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2506 u128 128),Z6370,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3456,(R Z7458 u47 47),Z3456,Z3456⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4702 u126 126),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u68 Z1854 68),(R (R Z5561 u93 93) u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2722 53),Z6736,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3726⟩,⟨⟨(R u1 Z814 1),(R Z4845 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2055,(R Z5819 u109 109),Z2055,Z2055⟩,⟨(R Z2906 u128 128),Z6980,(R Z2906 u128 128),(R Z2906 u128 128)⟩,(R Z3914 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4328 u91 91) u103 103),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5286 u109 109),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u106 Z2270 106),(R (R Z6168 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4546 u103 103) u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1640 96),(R Z5476 u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2601,(R (R Z6446 u64 64) u128 128),Z2601,Z2601⟩,⟨Z3548,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3548,Z3548⟩⟩,⟨⟨(R u68 Z583 68),(R Z4775 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1937,(R (R Z5584 u93 93) u126 126),Z1937,Z1937⟩,⟨(R u117 Z2744 117),Z6791,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3763⟩,⟨⟨Z966,(R Z4871 u78 78),Z966,Z966⟩,⟨(R u57 Z2095 57),(R Z5850 u126 126),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2929 57),(R (R Z7036 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4019 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4366 u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1291,(R (R Z5326 u90 90) u91 91),Z1291,Z1291⟩,⟨(R (R Z2319 u46 46) u47 47),Z6250,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R Z3258 u128 128),(R Z7340 u47 47),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4633 u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u106 Z1749 106),(R Z5500 u91 91),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2659,(R (R Z6532 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3594,(R (R Z7722 u64 64) u128 128),Z3594,Z3594⟩⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R (R Z4796 u78 78) u90 90),(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨Z1966,(R Z5684 u109 109),Z1966,Z1966⟩,⟨(R u117 Z2782 117),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3823⟩,⟨⟨(R u68 Z1002 68),(R Z4888 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 Z2177 106),Z5954,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2946,(R Z7079 u47 47),Z2946,Z2946⟩,(R Z4210 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4258 u90 90) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R (R Z5208 u91 91) u93 93),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨(R Z2215 u47 47),Z6038,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3015 57),Z7173,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4418 u93 93),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1419 u32 32),(R Z5405 u90 90),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2482,Z6326,Z2482,Z2482⟩,⟨Z3382,(R (R Z7397 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R Z462 u42 42),Z4682,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u4 Z1825 4),(R (R Z5539 u93 93) u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2703,(R (R Z6686 u64 64) u128 128),Z2703,Z2703⟩,⟨Z3682,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3682,Z3682⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R (R Z4820 u78 78) u93 93),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨Z2034,(R (R Z5750 u103 103) u126 126),Z2034,Z2034⟩,⟨(R u117 Z2845 117),(R Z6942 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4301 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1166,(R (R Z5233 u93 93) u126 126),Z1166,Z1166⟩,⟨Z2240,Z6114,Z2240,Z2240⟩,⟨Z3093,Z7229,Z3093,Z3093⟩⟩,⟨⟨(R u86 Z270 86),Z4510,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u15 Z1569 15),(R (R Z5446 u91 91) u109 109),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6390 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3467,(R Z7470 u46 46),Z3467,Z3467⟩⟩,⟨⟨(R u4 Z554 4),Z4717,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u68 Z1862 68),(R (R Z5565 u93 93) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2729 53),Z6746,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3733⟩,⟨⟨Z864,(R (R Z4850 u78 78) u103 103),Z864,Z864⟩,⟨Z2070,(R Z5829 u109 109),Z2070,Z2070⟩,⟨(R Z2910 u128 128),(R Z7005 u46 46),(R Z2910 u128 128),(R Z2910 u128 128)⟩,(R Z3967 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4338 u91 91) u109 109),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u96 Z1216 96),(R Z5291 u109 109),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2276,Z6182,Z2276,Z2276⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z7298,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z346 4),Z4604,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1649 96),(R (R Z5482 u91 91) u109 109),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2609,Z6470,Z2609,Z2609⟩,⟨Z3566,(R (R Z7587 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4782 u78 78) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1948 u46 46),(R Z5660 u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2749 117),Z6820,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3780⟩,⟨⟨Z970,(R Z4875 u78 78),Z970,Z970⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5859,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2933 121),Z7048,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4038 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4374 u93 93),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1311 u30 30),(R (R Z5336 u90 90) u93 93),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u126 126),Z6270,(R (R (R Z2398 u78 78) u109 109) u126 126),(R (R (R Z2398 u78 78) u109 109) u126 126)⟩,⟨Z3263,Z7362,Z3263,Z3263⟩⟩,⟨⟨Z387,(R (R Z4641 u109 109) u126 126),Z387,Z387⟩,⟨Z1765,(R Z5507 u91 91),Z1765,Z1765⟩,⟨Z2665,(R (R Z6626 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3620,(R (R Z7732 u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨Z657,(R (R Z4801 u78 78) u91 91),Z657,Z657⟩,⟨Z1971,Z5698,Z1971,Z1971⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6899,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3829⟩,⟨⟨(R u68 Z1012 68),(R (R Z4892 u78 78) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z2181 106),Z5970,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z2951 57),(R Z7091 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4221 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4277 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1132,(R Z5216 u91 91),Z1132,Z1132⟩,⟨Z2224,Z6078,Z2224,Z2224⟩,⟨(R u121 Z3036 121),Z7183,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z208 65),Z4477,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z5412 u90 90),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2489,(R Z6340 u47 47),Z2489,Z2489⟩,⟨Z3415,(R (R Z7422 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4689,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u4 Z1833 4),(R Z5552 u93 93),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2710,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2710,Z2710⟩,⟨Z3690,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3690,Z3690⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4824 u78 78) u93 93) u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2040,(R Z5793 u109 109),Z2040,Z2040⟩,⟨(R Z2880 u64 64),Z6953,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3879⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4306 u90 90) u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1176,Z5252,Z1176,Z1176⟩,⟨Z2249,Z6126,Z2249,Z2249⟩,⟨(R Z3100 u128 128),Z7259,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4530 u103 103),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u15 Z1573 15),(R (R (R Z5456 u91 91) u103 103) u109 109),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2560,Z6406,Z2560,Z2560⟩,⟨Z3491,(R (R Z7482 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R u4 Z561 4),(R Z4723 u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u53 Z1874 53),(R Z5571 u93 93),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2736 53),Z6767,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3739⟩,⟨⟨(R u86 Z897 86),(R (R Z4854 u78 78) u103 103),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z2076,(R (R Z5833 u109 109) u126 126),Z2076,Z2076⟩,⟨(R u57 Z2917 57),(R Z7013 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z3985 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4352 u91 91),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z5306,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R u106 Z2281 106),(R Z6218 u46 46),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7304 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z353 4),Z4610,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u65 Z1698 65),(R (R Z5487 u91 91) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R (R Z6490 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3575,(R Z7669 u46 46),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z603 15),(R (R Z4787 u78 78) u90 90),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨Z1952,Z5675,Z1952,Z1952⟩,⟨Z2753,(R Z6836 u47 47),Z2753,Z2753⟩,Z3786⟩,⟨⟨(R u4 Z980 4),(R (R Z4880 u78 78) u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u106 Z2163 106),(R Z5864 u126 126),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2937 121),(R Z7064 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4043 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4390 u93 93) u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1346,(R (R Z5369 u90 90) u103 103),Z1346,Z1346⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z6280 u46 46),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3337,(R Z7366 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z418 65),(R Z4646 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1782,(R (R Z5524 u93 93) u109 109),Z1782,Z1782⟩,⟨Z2671,Z6646,Z2671,Z2671⟩,⟨Z3639,(R (R (R Z7795 u47 47) u64 64) u128 128),Z3639,Z3639⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4806 u78 78) u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1975,Z5706,Z1975,Z1975⟩,⟨(R u53 Z2809 53),Z6908,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3837⟩,⟨⟨Z1023,(R (R Z4896 u78 78) u126 126),Z1023,Z1023⟩,⟨(R u106 Z2185 106),Z5986,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7119,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4286 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1146,(R Z5223 u93 93),Z1146,Z1146⟩,⟨Z2232,Z6094,Z2232,Z2232⟩,⟨Z3072,Z7191,Z3072,Z3072⟩⟩,⟨⟨(R u65 Z218 65),Z4490,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1472 u30 30),(R (R Z5419 u91 91) u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2498,Z6350,Z2498,Z2498⟩,⟨Z3427,Z7439,Z3427,Z3427⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4697,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u4 Z1838 4),(R (R Z5557 u93 93) u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2716,(R (R Z6710 u64 64) u128 128),Z2716,Z2716⟩,⟨Z3719,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3719,Z3719⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4841 u78 78) u109 109),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z2047,Z5802,Z2047,Z2047⟩,⟨Z2895,Z6965,Z2895,Z2895⟩,Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4314 u91 91) u93 93),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1180,(R (R Z5266 u103 103) u126 126),Z1180,Z1180⟩,⟨(R Z2266 u42 42),Z6150,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3104 u128 128),(R (R Z7264 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z4540 u103 103),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R (R Z5462 u91 91) u103 103) u126 126),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2583,Z6425,Z2583,Z2583⟩,⟨Z3538,Z7495,Z3538,Z3538⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4769 u78 78) u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u117 Z1903 117),(R (R Z5579 u93 93) u126 126),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2740 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3759⟩,⟨⟨Z928,(R (R Z4858 u78 78) u103 103),Z928,Z928⟩,⟨(R Z2080 u103 103),(R (R Z5837 u109 109) u126 126),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z2922 57),(R (R Z7026 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4013 u78 78)⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4358 u91 91),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u57 Z1239 57),(R (R (R Z5313 u90 90) u91 91) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2287,(R (R Z6232 u64 64) u128 128),Z2287,Z2287⟩,⟨(R Z3237 u47 47),Z7323,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u68 Z367 68),Z4618,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1734 u42 42),(R Z5495 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2646,Z6510,Z2646,Z2646⟩,⟨Z3586,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3586,Z3586⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4792 u78 78) u90 90),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1962,Z5679,Z1962,Z1962⟩,⟨(R u53 Z2758 53),(R Z6859 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3797⟩,⟨⟨(R u4 Z987 4),(R Z4884 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u106 Z2173 106),(R Z5868 u126 126),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2942 121),Z7070,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4398 u93 93),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1363,(R (R Z5390 u90 90) u109 109),Z1363,Z1363⟩,⟨Z2454,(R (R Z6290 u64 64) u128 128),Z2454,Z2454⟩,⟨Z3353,(R (R Z7376 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z427 65),(R Z4665 u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1790,(R Z5529 u93 93),Z1790,Z1790⟩,⟨Z2690,(R Z6658 u46 46),Z2690,Z2690⟩,⟨Z3645,Z7803,Z3645,Z3645⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4810 u78 78) u91 91),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1998 u47 47),(R (R Z5729 u103 103) u109 109),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2819 53),Z6917,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3858⟩,⟨⟨(R u117 Z1062 117),(R Z4900 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2189,Z6010,Z2189,Z2189⟩,⟨(R u57 Z3001 57),(R Z7142 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩,Z4242⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24280 ok24280)
