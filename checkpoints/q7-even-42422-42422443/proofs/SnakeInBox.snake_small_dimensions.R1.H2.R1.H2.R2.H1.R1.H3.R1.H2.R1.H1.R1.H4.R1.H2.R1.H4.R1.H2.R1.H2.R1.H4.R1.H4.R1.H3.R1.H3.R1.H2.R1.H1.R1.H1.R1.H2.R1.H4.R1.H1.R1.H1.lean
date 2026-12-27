import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s33231 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3375481) (lf 1153024869840420902) (lf 90119)) (node (lf 8707709976289488486564) (lf 112162668904506) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027423944) (lf 1022420481317765168) (lf 14027423944) (lf 14027423944)) (node (lf 9224480056518695862450) (lf 6051252714582900473878) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81000834017446539126980612) (lf 14630838362) (lf 999907981276004408) (lf 81000834017446539126980612)) (node (lf 31339772698647) (lf 15435874400) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711885001) (lf 118755510943832) (lf 16711885001) (lf 16711885001)) (node (lf 1040507) (lf 999907978994302998) (lf 1040507) (lf 1040507))) (node (node (lf 10805797005) (lf 117659287601196) (lf 140752388145222) (lf 10805797005)) (node (lf 12685107373) (lf 1135024762163953750) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563847118798886) (lf 7305739392490930634764) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162383) (lf 1153035864151556122) (lf 3162383) (lf 3162383))) (node (node (lf 8486285992611741450374) (lf 12214255668) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 1022413882503069718) (lf 5973352521) (lf 5973352521)) (node (lf 8389533805) (lf 7231862345302922264590) (lf 8389533805) (lf 8389533805)) (node (lf 3408207) (lf 891800693324169248) (lf 3408207) (lf 3408207)))) (node (node (node (lf 565253) (lf 3383707) (lf 8560118009296671146032) (lf 565253)) (node (lf 97318524510351) (lf 981886979388588090) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728709) (lf 1022435875017654328) (lf 1728709) (lf 1728709)) (node (lf 8121147495) (lf 7231862349700968775702) (lf 8121147495) (lf 8121147495))) (node (node (lf 79174434898054) (lf 17046683653) (lf 7674728343549600366652) (lf 79174434898054)) (node (lf 105015642742935) (lf 17046683760) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332555817037) (lf 6493893502061884063756) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445872513900345131196) (lf 6125039693076896153626) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1812127759) (lf 9298077842039919706156) (lf 17181687900) (lf 1812127759)) (node (lf 140200551866551) (lf 9298276031209849946212) (lf 140200551866551) (lf 140200551866551)) (node (lf 66528037642343) (lf 1153029266142167052) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227943) (lf 6789149504627947126816) (lf 3227943) (lf 3227943))) (node (node (lf 11879653543) (lf 17046683700) (lf 11879653543) (lf 11879653543)) (node (lf 6107553867) (lf 1022424877887946778) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 7010591488410552565774) (lf 1957999) (lf 1957999)) (node (lf 3342681) (lf 1153049058693939232) (lf 3342681) (lf 3342681)))) (node (node (node (lf 335889) (lf 1116987273641295879) (lf 8560172052492199690288) (lf 335889)) (node (lf 62125695688745) (lf 119860458373196) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311441748167) (lf 124809469460540) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 7674638250666331865110) (lf 16577781975) (lf 16577781975))) (node (node (lf 11879456911) (lf 117656804786262) (lf 7674737351848366751806) (lf 11879456911)) (node (lf 11511308765289616048152) (lf 112157703012428) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332287299617) (lf 8559964867118130970636) (lf 53332287299617) (lf 53332287299617)) (node (lf 140204310257855) (lf 8560027925209495666714) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12013854883) (lf 1135002771930906670) (lf 12013854883) (lf 12013854883)) (node (lf 55530236715075) (lf 1022421578413490188) (lf 55530236715075) (lf 55530236715075)) (node (lf 1117020816129425576) (lf 7305586271203111387150) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3473717) (lf 8560081971703559094304) (lf 3473717) (lf 3473717))) (node (node (lf 11611234467) (lf 138546787385396) (lf 11611234467) (lf 11611234467)) (node (lf 100344237589254090412032012) (lf 1022431475360464928) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722499121) (lf 7674728318260832927758) (lf 62129722499121) (lf 62129722499121)) (node (lf 3375461) (lf 7305757420083579682852) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2885787659) (lf 100064618463286) (lf 140752387964976) (lf 2885787659)) (node (lf 12282388643) (lf 119861129461846) (lf 12282388643) (lf 12282388643)) (node (lf 8191327264458147414166) (lf 124807858061382) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956283625) (lf 8560136009401529499670) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14362534022) (lf 1135033558995271782) (lf 999913479639531588) (lf 14362534022)) (node (lf 105016045559963) (lf 7516979278) (lf 105016045559963) (lf 105016045559963)) (node (lf 107598678076773038304280612) (lf 6789140486433576091660) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326211) (lf 1153022670011826202) (lf 3326211) (lf 3326211))) (node (node (lf 125355869667493) (lf 8043699246124900122670) (lf 125355869667493) (lf 125355869667493)) (node (lf 98531217821732469624815622) (lf 846754801915494414) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941731) (lf 1153006176531857422) (lf 1941731) (lf 1941731)) (node (lf 3277117) (lf 8560136014899087638560) (lf 3277117) (lf 3277117))) (node (node (lf 33538124849165) (lf 12214730806) (lf 33538124849165) (lf 33538124849165)) (node (lf 12322920481182758518798) (lf 124805576359972) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 811059) (lf 1044913185855602702) (lf 811059) (lf 811059)) (node (lf 3391851) (lf 1153040262869221412) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 286739) (lf 3473785) (lf 1153025969352065062) (lf 286739)) (node (lf 8707709976289488437388) (lf 12483035194) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027391120) (lf 1022435874480783408) (lf 14027391120) (lf 14027391120)) (node (lf 8121131061) (lf 6936696430122569564182) (lf 8121131061) (lf 8121131061))) (node (node (lf 13758472331) (lf 15301640197) (lf 8560226100085774745656) (lf 13758472331)) (node (lf 93696104730988573316399126) (lf 17046683744) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765696388745191374922) (lf 14898978908) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2089211) (lf 999913476552523798) (lf 2089211) (lf 2089211))) (node (node (lf 12684845197) (lf 126455380754476) (lf 1153040265822011472) (lf 12684845197)) (node (lf 1564735) (lf 9298185953719744233562) (lf 1564735) (lf 1564735)) (node (lf 135805324288199) (lf 7674692288364302270476) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178785) (lf 140752387784730) (lf 3178785) (lf 3178785))) (node (node (lf 1384489) (lf 102262098051124) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 1022424877619511318) (lf 14027399367) (lf 14027399367)) (node (lf 7315693645) (lf 1153011674090078222) (lf 7315693645) (lf 7315693645)) (node (lf 3211601) (lf 7969930276531855818784) (lf 3211601) (lf 3211601)))) (node (node (node (lf 319495) (lf 3506559) (lf 7305757426680649449520) (lf 319495)) (node (lf 131403519221903) (lf 1116994970222968890) (lf 131403519221903) (lf 131403519221903)) (node (lf 2007237) (lf 140752723574840) (lf 2007237) (lf 2007237)) (node (lf 8523800663) (lf 999889287296352278) (lf 8523800663) (lf 8523800663))) (node (node (lf 1140973581) (lf 112156629106695) (lf 7969930291925018607676) (lf 1140973581)) (node (lf 9076653869361651925158) (lf 981896874993238092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1567305453124927564) (lf 639588119074684940) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 2089087) (lf 7231844337501482516506) (lf 2089087) (lf 2089087))) (node (node (lf 1318945) (lf 94565516820524) (lf 1318945) (lf 1318945)) (node (lf 1144019321196298414) (lf 9372081032898448162936) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 62129454227529) (lf 8560226075896518934540) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375405) (lf 7674593220167616217120) (lf 3375405) (lf 3375405))) (node (node (lf 12416524453) (lf 1026932871938015284) (lf 12416524453) (lf 12416524453)) (node (lf 14698504387) (lf 124804905271322) (lf 14698504387) (lf 14698504387)) (node (lf 7584210991) (lf 1153022669206519822) (lf 7584210991) (lf 7584210991)) (node (lf 3473755) (lf 7231916400593078714404) (lf 3473755) (lf 3473755)))) (node (node (node (lf 598057) (lf 95666572099630) (lf 7969930285327948841008) (lf 598057)) (node (lf 97318524526761) (lf 13691125836) (lf 97318524526761) (lf 97318524526761)) (node (lf 122610110881943) (lf 140754334220348) (lf 122610110881943) (lf 122610110881943)) (node (lf 66528305946681) (lf 6936804516513626652694) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14026940557) (lf 1135026961925505114) (lf 999913479236878398) (lf 14026940557)) (node (lf 136351858475176) (lf 9150611993433217990732) (lf 136351858475176) (lf 136351858475176)) (node (lf 1585320401054597152) (lf 693631314603229196) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 9445881521099733975230) (lf 7010555466210603302938) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 29140078338083) (lf 102266258800686) (lf 29140078338083) (lf 29140078338083)) (node (lf 11953940559313576148996) (lf 1022435872064864268) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117020815994978472) (lf 999881590177972238) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3473719) (lf 7231952427191074488352) (lf 3473719) (lf 3473719))) (node (node (lf 12550791339) (lf 126451354222644) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939109294114897932) (lf 1044959918857977888) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 111225344864161882050265136) (lf 7674737325460087685134) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3506533) (lf 999902482375606308) (lf 3506533) (lf 3506533)))) (node (node (node (lf 10403029131) (lf 918836587625283642) (lf 7674692312553558081592) (lf 10403029131)) (node (lf 31339638579237) (lf 14362214486) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798001593970114710) (lf 972891875365814352) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641107641) (lf 7674701301061115166742) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5972893719) (lf 11543150636) (lf 1044942872669552708) (lf 5972893719)) (node (lf 105015911211163) (lf 1135032458745249870) (lf 105015911211163) (lf 105015911211163)) (node (lf 134705812644005) (lf 738667310877016076) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178761) (lf 1153024869035114522) (lf 3178761) (lf 3178761))) (node (node (lf 88859811084653856798556166) (lf 1026916379263615022) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035937878814244998) (lf 1022425976594284558) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958115) (lf 6789122473134578204686) (lf 1958115) (lf 1958115)) (node (lf 3195205) (lf 7674701306558673305632) (lf 3195205) (lf 3195205))) (node (node (lf 90673421238057828838834188) (lf 9150503894947532996662) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843434573) (lf 1022413883576811558) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007267) (lf 1153049057485979662) (lf 2007267) (lf 2007267)) (node (lf 3375473) (lf 6936768496512700645414) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 999913477626265638) (lf 1335431)) (node (lf 34637904994343) (lf 136351925076026) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107586579) (lf 140752723509296) (lf 6107586579) (lf 6107586579)) (node (lf 16980582645) (lf 7674566193072293806102) (lf 16980582645) (lf 16980582645))) (node (node (lf 918828891648401546) (lf 15436144742) (lf 1044936275599786040) (lf 918828891648401546)) (node (lf 105015777091751) (lf 138553766936676) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765696388194831515674) (lf 17181728860) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 68727329235005) (lf 1153040261929697302) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1548429) (lf 139649520484396) (lf 1044957173300133968) (lf 1548429)) (node (lf 4228341807) (lf 9372081016405773746266) (lf 4228341807) (lf 4228341807)) (node (lf 9076870068535266394310) (lf 855760901188861964) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178789) (lf 6789140497428692369440) (lf 3178789) (lf 3178789))) (node (node (lf 7046766631) (lf 14362001460) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 122055857823766) (lf 14564270277) (lf 14564270277)) (node (lf 7315497005) (lf 7674593210272011567118) (lf 7315497005) (lf 7315497005)) (node (lf 3408215) (lf 1153035864554209312) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1368199) (lf 837764097751072812) (lf 8560136023695180660784) (lf 1368199)) (node (lf 7010555477762724118670) (lf 981886980865081402) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106587159) (lf 1022424880169648188) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986667575) (lf 7305658333195195957270) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731789) (lf 119855827861582) (lf 1153035866433257532) (lf 2214731789)) (node (lf 9076653868811560468630) (lf 112157702864972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967062742) (lf 6051207673089068548108) (lf 14967062742) (lf 14967062742)) (node (lf 1720444884832075838) (lf 999887088541499418) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1319056) (lf 94565516967980) (lf 1319056) (lf 1319056)) (node (lf 1597507) (lf 1022401787203895308) (lf 1597507) (lf 1597507)) (node (lf 108807751456828358694338600) (lf 140746884349964) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457327) (lf 6936768493214165762080) (lf 3457327) (lf 3457327))) (node (node (lf 15637881001) (lf 138546787237940) (lf 15637881001) (lf 15637881001)) (node (lf 51132458688581) (lf 1022413883174158368) (lf 51132458688581) (lf 51132458688581)) (node (lf 8523735119) (lf 8560136005003482988558) (lf 8523735119) (lf 8523735119)) (node (lf 3244381) (lf 1153018272636338212) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1646727) (lf 112159246352436) (lf 1153035865627951152) (lf 1646727)) (node (lf 97318457409680) (lf 14362001486) (lf 97318457409680) (lf 97318457409680)) (node (lf 122609976631495) (lf 1022425980218163268) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872496543863466033208) (lf 7969822184643240591382) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 7674638256168252850316) (lf 126452897726560) (lf 1153040264614051902) (lf 7674638256168252850316)) (node (lf 34638710399019) (lf 9298194953222417596492) (lf 34638710399019) (lf 34638710399019)) (node (lf 811043) (lf 6493974566855176880140) (lf 811043) (lf 811043)) (node (lf 141304291885304) (lf 8560081968405024210970) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 88255274378863047984037892) (lf 119858445107246) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758931139) (lf 140752723214348) (lf 13758931139) (lf 13758931139)) (node (lf 909411) (lf 6493947546356924235790) (lf 909411) (lf 909411)) (node (lf 3309881) (lf 8560118000500578123808) (lf 3309881) (lf 3309881))) (node (node (lf 6862972516324592599178) (lf 837769592691966006) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062963875027697860) (lf 1022418281489170468) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 974965) (lf 936826793993306126) (lf 974965) (lf 974965)) (node (lf 3424615) (lf 7674728330355460833316) (lf 3424615) (lf 3424615)))) (node (node (node (lf 11476787339) (lf 13690830855) (lf 7674701319752812838968) (lf 11476787339)) (node (lf 93091568025198314593337380) (lf 14630518874) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769417) (lf 114357464432720) (lf 66526963769417) (lf 66526963769417)) (node (lf 136904835801273) (lf 8560145016600784257046) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269787) (lf 94565516607532) (lf 936857580318883910) (lf 1269787)) (node (lf 9224218816401005428890) (lf 981902374027870294) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9003074085041039229092) (lf 7231916387398939181068) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293449) (lf 999903581216161818) (lf 3293449) (lf 3293449))) (node (node (lf 100617059377319) (lf 1144009971320078382) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 124804099964942) (lf 1646665) (lf 1646665)) (node (lf 1859787) (lf 7674566188674247294990) (lf 1859787) (lf 1859787)) (node (lf 3162439) (lf 8560145022098342395936) (lf 3162439) (lf 3162439))) (node (node (lf 103915728511141) (lf 8412679167994082541622) (lf 103915728511141) (lf 103915728511141)) (node (lf 62127843418185) (lf 1022425978204897318) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023635) (lf 6936669408524805292054) (lf 2023635) (lf 2023635)) (node (lf 3482023) (lf 6936804525309719674918) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597603) (lf 3473789) (lf 140752387883046) (lf 1597603)) (node (lf 91277957943850287122169894) (lf 918836585008037946) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698602707) (lf 1022420481854636088) (lf 14698602707) (lf 14698602707)) (node (lf 2072821) (lf 8560009908611962896406) (lf 2072821) (lf 2072821))) (node (node (lf 5301985295) (lf 16644104312) (lf 7969849227131725791292) (lf 5301985295)) (node (lf 135802102669463) (lf 138553901154406) (lf 135802102669463) (lf 135802102669463)) (node (lf 1126021967331868826) (lf 140753059471464) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 14020088513050138345532) (lf 1044957169407819798) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 4228128795) (lf 918828888426643500) (lf 140751984623704) (lf 4228128795)) (node (lf 69823216672815) (lf 126451354222688) (lf 69823216672815) (lf 69823216672815)) (node (lf 1908841) (lf 7674728317161321299980) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 7674584212968361459744) (lf 3309861) (lf 3309861))) (node (node (lf 3825606697) (lf 15435874356) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 1022407285701640218) (lf 15638143177) (lf 15638143177)) (node (lf 16980484301) (lf 7010555459613533536270) (lf 16980484301) (lf 16980484301)) (node (lf 3178841) (lf 1044923081460252704) (lf 3178841) (lf 3178841)))) (node (node (node (lf 598023) (lf 918828891043889196) (lf 1153025970023153712) (lf 598023)) (node (lf 8781505959783715618958) (lf 102262098362426) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12618104419557713788950) (lf 972880880249536572) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16712130743) (lf 6789194535126662774806) (lf 16712130743) (lf 16712130743))) (node (node (lf 5436088337) (lf 136348502523982) (lf 140750105575484) (lf 5436088337)) (node (lf 66524279136281) (lf 981896875395989580) (lf 66524279136281) (lf 66524279136281)) (node (lf 139652943790294) (lf 7231799293808627335180) (lf 139652943790294) (lf 139652943790294)) (node (lf 141304358887647) (lf 7231862351899992031258) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11208532131) (lf 981880382318608430) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 1022413881831981068) (lf 13624729795) (lf 13624729795)) (node (lf 136904835915945) (lf 6789077437138304417806) (lf 136904835915945) (lf 136904835915945)) (node (lf 3260721) (lf 7674638256163890004000) (lf 3260721) (lf 3260721))) (node (node (lf 3959808043) (lf 119854284357684) (lf 3959808043) (lf 3959808043)) (node (lf 51132727140365) (lf 1022421579755667488) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911023) (lf 855762000700489742) (lf 16040911023) (lf 16040911023)) (node (lf 3408225) (lf 828752497564123172) (lf 3408225) (lf 3408225)))) (node (node (node (lf 109962438246534) (lf 9060483124) (lf 122057602596912) (lf 109962438246534)) (node (lf 3691421747) (lf 917582) (lf 3691421747) (lf 3691421747)) (node (lf 122609976533143) (lf 1044959921273897028) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303956299961) (lf 1153022669743390742) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 3691175955) (lf 138547525812320) (lf 1153049060707205182) (lf 3691175955)) (node (lf 94905178124558541550600218) (lf 1026940568519524430) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1859747) (lf 7305631306099873546252) (lf 1859747) (lf 1859747)) (node (lf 17249059064) (lf 7674674281662374150170) (lf 17249059064) (lf 17249059064))) (node (node (lf 94569275629730) (lf 136351119769646) (lf 94569275629730) (lf 94569275629730)) (node (lf 15369609413) (lf 1022407284896333838) (lf 15369609413) (lf 15369609413)) (node (lf 811051) (lf 7969687072256372719630) (lf 811051) (lf 811051)) (node (lf 3440955) (lf 7674692299359418548256) (lf 3440955) (lf 3440955))) (node (node (lf 24741897609229) (lf 119858981978166) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062963875027648652) (lf 1022424878559035428) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 974947) (lf 972855591012335630) (lf 974947) (lf 974947)) (node (lf 3260777) (lf 999913477492047908) (lf 3260777) (lf 3260777)))) (node (node (node (lf 7453250302387237781643) (lf 14362001413) (lf 1153025970560024632) (lf 7453250302387237781643)) (node (lf 11363716799950966136868) (lf 136354072559706) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 103972048137830297584074776) (lf 140752723771472) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 9187586568371679461560) (lf 882787996511272982) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14698373275) (lf 8043618180232095678508) (lf 999917877820325958) (lf 14698373275)) (node (lf 68723570860085) (lf 9150611998930776129622) (lf 68723570860085) (lf 68723570860085)) (node (lf 57731273252903) (lf 999895883695128588) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244301) (lf 8560172040397571784730) (lf 3244301) (lf 3244301))) (node (node (lf 127005338427555) (lf 1035923578652721198) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028807) (lf 1022401787874983958) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 8560009904213916385294) (lf 1663147) (lf 1663147)) (node (lf 3375437) (lf 882793494069411872) (lf 3375437) (lf 3375437))) (node (node (lf 130304007577741) (lf 100063075106870) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192721) (lf 1044959919260631078) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056371) (lf 7969687076654419230742) (lf 2056371) (lf 2056371)) (node (lf 3424627) (lf 8560118003799113007142) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 548871) (lf 3408249) (lf 7674701309857208188966) (lf 548871)) (node (lf 8707655931444491223180) (lf 12482887738) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912656949392) (lf 1022424879364341808) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007157) (lf 6125039690877872898070) (lf 2007157) (lf 2007157))) (node (node (lf 9887797121270128132100) (lf 786437) (lf 7969930289725995352120) (lf 9887797121270128132100)) (node (lf 34638307581975) (lf 917600) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354006221000) (lf 124809469689944) (lf 136354006221000) (lf 136354006221000)) (node (lf 1007707) (lf 1153030366324899862) (lf 1007707) (lf 1007707))) (node (node (lf 12684894363) (lf 119858310889516) (lf 1153049061244076102) (lf 12684894363)) (node (lf 16980091067) (lf 1144031961552912470) (lf 16980091067) (lf 16980091067)) (node (lf 108203214782563297027211302) (lf 7674674273965792755724) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522835) (lf 122056126201882) (lf 3522835) (lf 3522835))) (node (node (lf 8486322021408760414342) (lf 12482723892) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047094345) (lf 1022418280549646358) (lf 7047094345) (lf 7047094345)) (node (lf 7584194637) (lf 7674584203072756809742) (lf 7584194637) (lf 7584194637)) (node (lf 3440975) (lf 999907979665391648) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1105927) (lf 3408255) (lf 1153022671488221232) (lf 1105927)) (node (lf 105015240155303) (lf 102261024473146) (lf 105015240155303) (lf 105015240155303)) (node (lf 16443449541) (lf 124806918537272) (lf 16443449541) (lf 16443449541)) (node (lf 8121147479) (lf 7305649325995941199894) (lf 8121147479) (lf 8121147479))) (node (node (lf 95667176464518) (lf 17046757502) (lf 1153029269363392572) (lf 95667176464518)) (node (lf 135802505322647) (lf 138555109113976) (lf 135802505322647) (lf 135802505322647)) (node (lf 68725987057755) (lf 7010402336126691033100) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606975676) (lf 6493974574551758274586) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 4228079639) (lf 981879282807193644) (lf 140753058463836) (lf 4228079639)) (node (lf 140200551866543) (lf 1135033558256975974) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454243913) (lf 1153030365653811212) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260711) (lf 6936723457217891975200) (lf 3260711) (lf 3260711))) (node (node (lf 12416524455) (lf 112155421147188) (lf 12416524455) (lf 12416524455)) (node (lf 13758980291) (lf 1022425977399590938) (lf 13758980291) (lf 13758980291)) (node (lf 7584211047) (lf 7231952417295469838350) (lf 7584211047) (lf 7584211047)) (node (lf 3359067) (lf 6936723459416915230756) (lf 3359067) (lf 3359067)))) (node (node (node (lf 598033) (lf 11678048302) (lf 1153029268558086192) (lf 598033)) (node (lf 62125695688721) (lf 13690994764) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311441748119) (lf 1044938474623098940) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781943) (lf 999895884366217238) (lf 16577781943) (lf 16577781943))) (node (node (lf 14026940559) (lf 1135024762902249558) (lf 1153030369009254462) (lf 14026940559)) (node (lf 136901614297257) (lf 1135019264605683788) (lf 136901614297257) (lf 136901614297257)) (node (lf 1585320401323098192) (lf 1153003977374351372) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 140203773386943) (lf 7674593216869081333786) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013887651) (lf 1144009971319865390) (lf 12013887651) (lf 12013887651)) (node (lf 55530505183301) (lf 1022424876948422668) (lf 55530505183301) (lf 55530505183301)) (node (lf 1049465172316979368) (lf 7674521152677973508110) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3522869) (lf 1153018272367902752) (lf 3522869) (lf 3522869))) (node (node (lf 12550774955) (lf 1035953265466703924) (lf 12550774955) (lf 12550774955)) (node (lf 100344827885064449117683724) (lf 1022435873407041568) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129454063665) (lf 882783598464761870) (lf 62129454063665) (lf 62129454063665)) (node (lf 3391845) (lf 7674692301558441803812) (lf 3391845) (lf 3391845)))) (node (node (node (lf 5033271307) (lf 100064618610742) (lf 1153049059767681072) (lf 5033271307)) (node (lf 12550824099) (lf 14362083414) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571222) (lf 124809469542470) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956283577) (lf 1153024868766679062) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 117659959222406) (lf 138547525812336) (lf 8560226106682844512324) (lf 117659959222406)) (node (lf 103916399648939) (lf 138546787385422) (lf 103916399648939) (lf 103916399648939)) (node (lf 107598382910851810972958756) (lf 6936714439023520940044) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3416479) (lf 7231970438291049119770) (lf 3416479) (lf 3416479))) (node (node (lf 1368103) (lf 918829987938271278) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 1022420479036063758) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056429) (lf 6051252710184853962766) (lf 2056429) (lf 2056429)) (node (lf 3350935) (lf 1153024869437767712) (lf 3350935) (lf 3350935))) (node (node (lf 59926403915789) (lf 136351656640566) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322920480632667160590) (lf 124809469263908) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 679987) (lf 140747018567694) (lf 679987) (lf 679987)) (node (lf 3457387) (lf 122056797290532) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548899) (lf 3506553) (lf 7674728331454972461094) (lf 548899)) (node (lf 1433647) (lf 125356808634426) (lf 1433647) (lf 1433647)) (node (lf 114912656949392) (lf 124806381666352) (lf 114912656949392) (lf 114912656949392)) (node (lf 8389566565) (lf 7010483406417541988374) (lf 8389566565) (lf 8389566565))) (node (node (lf 112711552835723) (lf 15301640199) (lf 1153035866164822072) (lf 112711552835723)) (node (lf 105015777091763) (lf 126459138850916) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765696388745191374874) (lf 15235530844) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2056411) (lf 8560226081394077073430) (lf 2056411) (lf 2056411))) (node (node (lf 1319053) (lf 11543642156) (lf 122059750080592) (lf 1319053)) (node (lf 34638576148527) (lf 9298194960918998990938) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108608413863) (lf 999902480764993548) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211553) (lf 1153049058291286042) (lf 3211553) (lf 3211553))) (node (node (lf 2751782949) (lf 1135009369000722484) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 1022425977131155478) (lf 14564270279) (lf 14564270279)) (node (lf 7315693613) (lf 6936723447322287325198) (lf 7315693613) (lf 7315693613)) (node (lf 3244369) (lf 936836689597956128) (lf 3244369) (lf 3244369)))) (node (node (node (lf 581639) (lf 3539327) (lf 7674692308155511570480) (lf 581639)) (node (lf 105015105904807) (lf 1135009369000886330) (lf 105015105904807) (lf 105015105904807)) (node (lf 134154915823812) (lf 140754334187576) (lf 134154915823812) (lf 134154915823812)) (node (lf 8523800631) (lf 8560027923010472411158) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214731791) (lf 112159246516300) (lf 936852082760745020) (lf 2214731791)) (node (lf 9076653869361651925142) (lf 112156629123148) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567320846489067610) (lf 999877191997177868) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1720444884832141422) (lf 7674566195271317061658) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 6509830169) (lf 963864885774172204) (lf 6509830169) (lf 6509830169)) (node (lf 139650796044470) (lf 138001326563388) (lf 139650796044470) (lf 139650796044470)) (node (lf 62129454227497) (lf 1153035863212032012) (lf 62129454227497) (lf 62129454227497)) (node (lf 3391789) (lf 747685505248051232) (lf 3391789) (lf 3391789))) (node (node (lf 15637749925) (lf 1135019264605519924) (lf 15637749925) (lf 15637749925)) (node (lf 14698504331) (lf 1044959918455324698) (lf 14698504331) (lf 14698504331)) (node (lf 8523735143) (lf 7010609502809062080526) (lf 8523735143) (lf 8523735143)) (node (lf 3490139) (lf 792723700545093668) (lf 3490139) (lf 3490139)))) (node (node (node (lf 79791760605869320014184452) (lf 425989) (lf 936845485690978352) (lf 79791760605869320014184452)) (node (lf 97318524526737) (lf 136353133035596) (lf 97318524526737) (lf 97318524526737)) (node (lf 135804250415303) (lf 1022425979815510078) (lf 135804250415303) (lf 135804250415303)) (node (lf 66527500640313) (lf 7010591492808599076886) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11879587985) (lf 125351037239303) (lf 8560226103384309628990) (lf 11879587985)) (node (lf 136351858475176) (lf 9298185946023162839116) (lf 136351858475176) (lf 136351858475176)) (node (lf 827491) (lf 8559982881516640485388) (lf 827491) (lf 827491)) (node (lf 9445881521099197104318) (lf 7231916395095520575514) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 55528894308389) (lf 112161863598126) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953940561512599404548) (lf 124803965747212) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 909421) (lf 8559964868217642598414) (lf 909421) (lf 909421)) (node (lf 3211577) (lf 7674674284960909033504) (lf 3211577) (lf 3211577))) (node (node (lf 11745452171) (lf 1117019159478976564) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082885) (lf 140752723378208) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312605488510795824) (lf 999907978457432078) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3539301) (lf 1153024869706203172) (lf 3539301) (lf 3539301)))) (node (node (node (lf 11476770955) (lf 102263641718842) (lf 1153024871048380472) (lf 11476770955)) (node (lf 33538661834789) (lf 136353804124246) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777753) (lf 1022435876628267088) (lf 1777753) (lf 1777753)) (node (lf 141303956185305) (lf 7969849206241004863510) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3825475609) (lf 918828887084269612) (lf 140750642446404) (lf 3825475609)) (node (lf 9224227824150620029098) (lf 126451354222670) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 128108474179749) (lf 999889286625263628) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211529) (lf 7674701303260138422298) (lf 3211529) (lf 3211529))) (node (node (lf 88859811120682653817520134) (lf 1035923578652573742) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 936826794463068174) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056431) (lf 6936696425724523053070) (lf 2056431) (lf 2056431)) (node (lf 3227973) (lf 7969849211738563002400) (lf 3227973) (lf 3227973))) (node (node (lf 103915728511147) (lf 9298077847537477845046) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535523155985) (lf 1022418281623388198) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007251) (lf 5903651740395191353366) (lf 2007251) (lf 2007251)) (node (lf 3408241) (lf 999895885439959078) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 8560226090190170095654) (lf 1597575)) (node (lf 26941189316623) (lf 138550948364346) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761491) (lf 140749300523056) (lf 1761491) (lf 1761491)) (node (lf 16712114405) (lf 7969714098252183502870) (lf 16712114405) (lf 16712114405))) (node (node (lf 1171471) (lf 917509) (lf 140749837140024) (lf 1171471)) (node (lf 105015777091735) (lf 139653278580836) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245066907) (lf 127558584352872) (lf 122610245066907) (lf 122610245066907)) (node (lf 14020088513050675347548) (lf 122055857766422) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 103364831690892) (lf 918828887218683948) (lf 140752388227152) (lf 103364831690892)) (node (lf 69823216705583) (lf 1035953265466703968) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870068535266394278) (lf 8560145011103226118156) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195173) (lf 6936714450018637217824) (lf 3195173) (lf 3195173))) (node (node (lf 3288670245) (lf 14630469684) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 124809469149206) (lf 15638012101) (lf 15638012101)) (node (lf 16980484325) (lf 999890386271125518) (lf 16980484325) (lf 16980484325)) (node (lf 3424599) (lf 999917875270189088) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1630343) (lf 11543085061) (lf 1153024870511509552) (lf 1630343)) (node (lf 8781505959783715651750) (lf 9150566947541339553850) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106488855) (lf 891816086956720188) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114800375) (lf 7674593214670058078230) (lf 17114800375) (lf 17114800375))) (node (node (lf 3288473613) (lf 9060483150) (lf 972880879779774524) (lf 3288473613)) (node (lf 1515577) (lf 1117004865827618892) (lf 1515577) (lf 1515577)) (node (lf 139652943790294) (lf 6493929530858903093260) (lf 139652943790294) (lf 139652943790294)) (node (lf 14093884496544902529086) (lf 8560009910810986151962) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1335331) (lf 1035922479812231212) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 1022405085738827788) (lf 4765294659) (lf 4765294659)) (node (lf 108807751488355205353373736) (lf 5682272792713718054926) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3506479) (lf 7010555469509138186272) (lf 3506479) (lf 3506479))) (node (node (lf 1400875) (lf 117654187327540) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 1022418281220735008) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735087) (lf 1153024868229808142) (lf 8523735087) (lf 8523735087)) (node (lf 3277149) (lf 6936804524210208047140) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1384593) (lf 9060335668) (lf 972874282710007856) (lf 1384593)) (node (lf 97318457376912) (lf 14630469710) (lf 97318457376912) (lf 97318457376912)) (node (lf 122609976631447) (lf 1022431477776384068) (lf 122609976631447) (lf 122609976631447)) (node (lf 113643491687329514818043960) (lf 828744800982728726) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1812127763) (lf 7516979205) (lf 122058542121022) (lf 1812127763)) (node (lf 34638710399003) (lf 1135019264605814860) (lf 34638710399003) (lf 34638710399003)) (node (lf 1876195) (lf 6789122472035066576908) (lf 1876195) (lf 1876195)) (node (lf 141304291885304) (lf 1153018271965249562) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 88255274414891845003001860) (lf 11677728814) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840311491) (lf 1022399588314824718) (lf 125907840311491) (lf 125907840311491)) (node (lf 909387) (lf 7010456380421731205134) (lf 909387) (lf 909387)) (node (lf 3326265) (lf 1153022670414479392) (lf 3326265) (lf 3326265))) (node (node (lf 1417261) (lf 112162400469046) (lf 1417261) (lf 1417261)) (node (lf 936861435992506508) (lf 846766896543399972) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 958563) (lf 999913476015652878) (lf 958563) (lf 958563)) (node (lf 3457383) (lf 1153030367264423972) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13624270987) (lf 13691314252) (lf 7969849224932702535736) (lf 13624270987)) (node (lf 11363716799950966136882) (lf 125358956118106) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 66526963769369) (lf 124809469624400) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445854497302812360920) (lf 1153025968278323222) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6107389979) (lf 100067101294636) (lf 999913479773749318) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 1026938369496318038) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003056068993060733092) (lf 7305703363693911605260) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326217) (lf 8560145018799807512602) (lf 3326217) (lf 3326217))) (node (node (lf 127005338443943) (lf 981880382721572910) (lf 127005338443943) (lf 127005338443943)) (node (lf 4899528773) (lf 1044959917650018318) (lf 4899528773) (lf 4899528773)) (node (lf 1859755) (lf 7969714093854136991758) (lf 1859755) (lf 1859755)) (node (lf 3211591) (lf 1153025968949411872) (lf 3211591) (lf 3211591))) (node (node (lf 97318390243469) (lf 9298122883533751631926) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 1022431475763118118) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023603) (lf 7010456384819777716246) (lf 2023603) (lf 2023603)) (node (lf 3539313) (lf 7010591501604692099110) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 106663500660870) (lf 3506557) (lf 7231952435987167510576) (lf 106663500660870)) (node (lf 91277957943850287122169870) (lf 8412634134196832010298) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698569923) (lf 1022421581366280248) (lf 14698569923) (lf 14698569923)) (node (lf 2007269) (lf 1153009475603660822) (lf 2007269) (lf 2007269))) (node (node (lf 81605370723237347941498886) (lf 16912449541) (lf 855787289467928636) (lf 81605370723237347941498886)) (node (lf 105015642841255) (lf 139653412798566) (lf 105015642841255) (lf 105015642841255)) (node (lf 1126021967331803290) (lf 5534662810227242549260) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 114852565098911132447113276) (lf 140752387751958) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2214780943) (lf 8412634126500250615852) (lf 1044957173837004888) (lf 2214780943)) (node (lf 8523341879) (lf 138546787516512) (lf 8523341879) (lf 8523341879)) (node (lf 62129454243941) (lf 882782498953134092) (lf 62129454243941) (lf 62129454243941)) (node (lf 3326245) (lf 738678305993293856) (lf 3326245) (lf 3326245))) (node (node (lf 7046832169) (lf 917556) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 1022413882771505178) (lf 1663051) (lf 1663051)) (node (lf 16980484269) (lf 7674638246268285353998) (lf 16980484269) (lf 16980484269)) (node (lf 3227993) (lf 140748226527264) (lf 3227993) (lf 3227993)))) (node (node (node (lf 204805) (lf 94567060324396) (lf 7305793455477668479024) (lf 204805)) (node (lf 8781505959233624260750) (lf 1144016568390123578) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104419557713690646) (lf 103360737542204) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 17114783975) (lf 6936768487716607623190) (lf 17114783975) (lf 17114783975))) (node (node (lf 5436219409) (lf 138547525812302) (lf 140752388063292) (lf 5436219409)) (node (lf 66524279119897) (lf 8412697194487219961932) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332555800657) (lf 7674521151578461880332) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304358887615) (lf 7305649328194964455450) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11476967587) (lf 95663954493486) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 1022418279878557708) (lf 14161600707) (lf 14161600707)) (node (lf 136904835899593) (lf 6936651389728249266190) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309873) (lf 7969786161343779700768) (lf 3309873) (lf 3309873))) (node (node (lf 3959775267) (lf 125351037239348) (lf 3959775267) (lf 3959775267)) (node (lf 59929625468997) (lf 1130507970812559392) (lf 59929625468997) (lf 59929625468997)) (node (lf 17114718383) (lf 999903580410855438) (lf 17114718383) (lf 17114718383)) (node (lf 3473761) (lf 8560118002699601379364) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1138699) (lf 136347495333895) (lf 1044931877553274928) (lf 1138699)) (node (lf 3959857203) (lf 16643981390) (lf 3959857203) (lf 3959857203)) (node (lf 135804653068439) (lf 140752723673156) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905775456473) (lf 7010609507207108591638) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5838921751) (lf 1035953267681312868) (lf 8560181070686570725444) (lf 5838921751)) (node (lf 94905178115550791936065562) (lf 1135026961187029070) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1876069) (lf 7674566187574735667212) (lf 1876069) (lf 1876069)) (node (lf 17249042680) (lf 7969822186842263846938) (lf 17249042680) (lf 17249042680))) (node (node (lf 1026915284316102818) (lf 138550143057966) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1026932878649893058) (lf 1022408384407977998) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 614443) (lf 693632414114856974) (lf 614443) (lf 614443)) (node (lf 3473723) (lf 7969840204539308245024) (lf 3473723) (lf 3473723))) (node (node (lf 33538393350181) (lf 12214599734) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523106831) (lf 1022425978070679588) (lf 44535523106831) (lf 44535523106831)) (node (lf 974931) (lf 999917874062229518) (lf 974931) (lf 974931)) (node (lf 3309929) (lf 8560226089090658467876) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1155085) (lf 14362402902) (lf 7674728341350577111096) (lf 1155085)) (node (lf 1499191) (lf 138553095848026) (lf 1499191) (lf 1499191)) (node (lf 12691900407449987383320) (lf 140751448006736) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 9445854497302006923448) (lf 999906879482658838) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 120409073868939) (lf 837764096207568940) (lf 1153040265150922822) (lf 120409073868939)) (node (lf 68723570860077) (lf 1035945569556414550) (lf 68723570860077) (lf 68723570860077)) (node (lf 61029808136231) (lf 8560081960708442816524) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260685) (lf 936833391063072794) (lf 3260685) (lf 3260685))) (node (node (lf 127005875298467) (lf 95665028595758) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436416069) (lf 1022405086409916438) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023323630321834) (lf 1153009475066789902) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3457357) (lf 8560172043696106668064) (lf 3457357) (lf 3457357))) (node (node (lf 103915460010125) (lf 1135007169977778230) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553310987325458780586000) (lf 140752723427366) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 693636812161368086) (lf 1859795) (lf 1859795)) (node (lf 3473779) (lf 1153022670817132582) (lf 3473779) (lf 3473779)))))) (node (node (node (node (node (lf 286731) (lf 3424633) (lf 855775194840023078) (lf 286731)) (node (lf 8707709976289488486540) (lf 117660227125306) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912656949392) (lf 1022425978875985968) (lf 114912656949392) (lf 114912656949392)) (node (lf 8389599349) (lf 6493974572352735019030) (lf 8389599349) (lf 8389599349))) (node (node (lf 9887797121270329483268) (lf 786439) (lf 936849883737489464) (lf 9887797121270329483268)) (node (lf 93696104730989123407855654) (lf 16643981408) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1794139) (lf 1044959922616074328) (lf 1794139) (lf 1794139)) (node (lf 1007675) (lf 7969930271034297679894) (lf 1007675) (lf 1007675))) (node (node (lf 1269901) (lf 11543511084) (lf 972891874896052304) (lf 1269901)) (node (lf 16980091053) (lf 1026940568519573594) (lf 16980091053) (lf 16980091053)) (node (lf 131407277777095) (lf 828739303424589836) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162391) (lf 140747823874074) (lf 3162391) (lf 3162391))) (node (node (lf 8486322024707362447494) (lf 102259816349748) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7047159881) (lf 846759199962005526) (lf 7047159881) (lf 7047159881)) (node (lf 7584194605) (lf 738668410388643854) (lf 7584194605) (lf 7584194605)) (node (lf 3457359) (lf 8560181050895361425440) (lf 3457359) (lf 3457359)))) (node (node (node (lf 122887) (lf 3441023) (lf 7010609521500759752752) (lf 122887)) (node (lf 97318524477583) (lf 1026922976333381690) (lf 97318524477583) (lf 97318524477583)) (node (lf 1777861) (lf 124809469427768) (lf 1777861) (lf 1777861)) (node (lf 8121147447) (lf 7674584207470803320854) (lf 8121147447) (lf 8121147447))) (node (node (lf 95667109314694) (lf 112159246368844) (lf 7674737350748855124028) (lf 95667109314694)) (node (lf 135801968320663) (lf 139654620758136) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718605901) (lf 7231763265011608305676) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060609606910140) (lf 6789122479731647971354) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 4228079631) (lf 94564443078700) (lf 140753059430504) (lf 4228079631)) (node (lf 140200551833775) (lf 1144040757645934694) (lf 140200551833775) (lf 140200551833775)) (node (lf 62129454243881) (lf 936825694481678348) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309863) (lf 7010510433512864399392) (lf 3309863) (lf 3309863))) (node (node (lf 15637749927) (lf 981896874993221684) (lf 15637749927) (lf 15637749927)) (node (lf 14698520779) (lf 1022431474957811738) (lf 14698520779) (lf 14698520779)) (node (lf 8523751535) (lf 999900281875922958) (lf 8523751535) (lf 8523751535)) (node (lf 3391835) (lf 6789194542823244169252) (lf 3391835) (lf 3391835)))) (node (node (node (lf 335897) (lf 95666571952174) (lf 8560181059691454447664) (lf 335897)) (node (lf 11215841098488869093392) (lf 125358016593996) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881991) (lf 1044959920737026108) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577650871) (lf 8560081966206000955414) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715085) (lf 119855827910746) (lf 7969930293024530235454) (lf 10805715085)) (node (lf 12416630952) (lf 8486529206778466173004) (lf 12416630952) (lf 12416630952)) (node (lf 1585320401323098144) (lf 7231817308207136849932) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 9445881521099734106334) (lf 8560036932408750424090) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8338730055520019054755) (lf 100067235512366) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953832472922519257092) (lf 1022425976460066828) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9150634525732254580904) (lf 7969669057857863204878) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3408183) (lf 6936804522011184791584) (lf 3408183) (lf 3408183))) (node (node (lf 11611234443) (lf 125351842578484) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 124805307924512) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577312605488510992464) (lf 8560172033800502018062) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3424613) (lf 7969840206738331500580) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1812062219) (lf 12482723845) (lf 7010609525898806263864) (lf 1812062219)) (node (lf 102266796662946) (lf 125358687682646) (lf 102266796662946) (lf 102266796662946)) (node (lf 9076770979996205891734) (lf 1044959921408114758) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641238745) (lf 7231979443291280621590) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2214797335) (lf 95669054717996) (lf 1153035866970128452) (lf 2214797335)) (node (lf 103916399648923) (lf 139646433230926) (lf 103916399648923) (lf 103916399648923)) (node (lf 107598678076771388835266596) (lf 7231862344203410636812) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3514795) (lf 7674692296060883664922) (lf 3514795) (lf 3514795))) (node (node (lf 56628540203047) (lf 9298077843139431333934) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023044291) (lf 1022421578547707918) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941707) (lf 6125039686479826386958) (lf 1941707) (lf 1941707)) (node (lf 3547567) (lf 7231979448788838760480) (lf 3547567) (lf 3547567))) (node (node (lf 90673421238059478307651620) (lf 138550679928886) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1712209) (lf 1044959919126413348) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 1044957168870948878) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3506539) (lf 1044925280483508260) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 882796792604295206) (lf 77978150488493595035746308)) (node (lf 26941189349415) (lf 126456320278586) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728595) (lf 1044959919931719728) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 7231844335302459260950) (lf 8389566517) (lf 8389566517))) (node (node (lf 13758505101) (lf 15301927012) (lf 999917876880801848) (lf 13758505101)) (node (lf 101717107957927) (lf 15301738596) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765696388745191309338) (lf 127558583386204) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2056379) (lf 1153035863883120662) (lf 2056379) (lf 2056379))) (node (node (lf 1548449) (lf 136350985551916) (lf 1044949469739319376) (lf 1548449)) (node (lf 4228341815) (lf 1135026961187209306) (lf 4228341815) (lf 4228341815)) (node (lf 131407143297191) (lf 1153024868095590412) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244321) (lf 6125057710773940551712) (lf 3244321) (lf 3244321))) (node (node (lf 3288670247) (lf 13690830900) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 1022435872735952918) (lf 15638012103) (lf 15638012103)) (node (lf 8389501005) (lf 7010510423617259749390) (lf 8389501005) (lf 8389501005)) (node (lf 3260753) (lf 999913477223612448) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1171591) (lf 1105925) (lf 7969840213335401267248) (lf 1171591)) (node (lf 105015105872015) (lf 963872582355566650) (lf 105015105872015) (lf 105015105872015)) (node (lf 1761367) (lf 855787289937690684) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 6936723451720333836310) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473615) (lf 1117004866834595916) (lf 999913479102660668) (lf 3288473615)) (node (lf 9076626847213796245654) (lf 1026932871938031692) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202699612375) (lf 1152999579327774732) (lf 140202699612375) (lf 140202699612375)) (node (lf 14093884496544902529086) (lf 7969714100451206758426) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6509830161) (lf 981879284283686956) (lf 6509830161) (lf 6509830161)) (node (lf 139650796044462) (lf 1022395190134030348) (lf 139650796044462) (lf 139650796044462)) (node (lf 66528037642313) (lf 1153040261258608652) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457325) (lf 8560036935707285307424) (lf 3457325) (lf 3457325))) (node (node (lf 12416589993) (lf 119852807864372) (lf 12416589993) (lf 12416589993)) (node (lf 981896882577490058) (lf 1022407286104293408) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7449927759) (lf 846754801445732366) (lf 7449927759) (lf 7449927759)) (node (lf 3539291) (lf 999895885305741348) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1187975) (lf 425991) (lf 999913478297354288) (lf 1187975)) (node (lf 797232803100295312) (lf 138552156323916) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311441649815) (lf 936853182742134846) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466164312) (lf 7231952421693516349462) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14027071633) (lf 125353386082400) (lf 1153035866567475262) (lf 14027071633)) (node (lf 16644513960) (lf 1035940071998275660) (lf 16644513960) (lf 16644513960)) (node (lf 843875) (lf 6051252709085342334988) (lf 843875) (lf 843875)) (node (lf 9408965512754617893054) (lf 7674638252865355120666) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 55528894341157) (lf 11677581358) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940561512800755716) (lf 124809469067276) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 893003) (lf 1153003977508569102) (lf 893003) (lf 893003)) (node (lf 3227961) (lf 828750298540867616) (lf 3227961) (lf 3227961))) (node (node (lf 12550758563) (lf 136347495825460) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323589) (lf 1022408385884373028) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312605488242360368) (lf 8560181040999756775438) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3359079) (lf 855774095328395300) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13624254603) (lf 102263641997370) (lf 7231979461982978293816) (lf 13624254603)) (node (lf 33538930286629) (lf 138552827412566) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526963769431) (lf 114355853819984) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956185273) (lf 855766398747000854) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5972959257) (lf 94563234906156) (lf 140752388128836) (lf 5972959257)) (node (lf 9224227824150620029082) (lf 138546787516494) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 130307497435301) (lf 1153011673955860492) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227913) (lf 7969849208440028119066) (lf 3227913) (lf 3227913))) (node (node (lf 88859811120685952419553286) (lf 95665028448302) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1035945575462789254) (lf 1022431474152505358) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1958091) (lf 7010483402019495477262) (lf 1958091) (lf 1958091)) (node (lf 3293509) (lf 855771896305139744) (lf 3293509) (lf 3293509))) (node (node (lf 97318390292621) (lf 100063074959414) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192783) (lf 846767996055027750) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007219) (lf 6493947550754970746902) (lf 2007219) (lf 2007219)) (node (lf 3441009) (lf 8560081975002093977638) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 1153040263003439142) (lf 1335435)) (node (lf 34637904994319) (lf 139650460008506) (lf 34637904994319) (lf 34637904994319)) (node (lf 1794259) (lf 140754334122032) (lf 1794259) (lf 1794259)) (node (lf 2040053) (lf 720658409925640214) (lf 2040053) (lf 2040053))) (node (node (lf 5301739535) (lf 1106032) (lf 1044957171689521208) (lf 5301739535)) (node (lf 135802505339063) (lf 15435956326) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245001371) (lf 17181728990) (lf 122610245001371) (lf 122610245001371)) (node (lf 14020088513050675347516) (lf 1044917583902113814) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214813719) (lf 7896125292435443646508) (lf 1153049061915164752) (lf 2214813719)) (node (lf 8523341883) (lf 125351842578528) (lf 8523341883) (lf 8523341883)) (node (lf 9076843046387410583718) (lf 1153025967607234572) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227941) (lf 7010501426313609642016) (lf 3227941) (lf 3227941))) (node (node (lf 3825541157) (lf 786484) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 1044959918186889238) (lf 14564335817) (lf 14564335817)) (node (lf 15906676941) (lf 1153012773601722382) (lf 15906676941) (lf 15906676941)) (node (lf 3473751) (lf 1153040262600785952) (lf 3473751) (lf 3473751)))) (node (node (node (lf 204807) (lf 11543085063) (lf 7674701315354766327856) (lf 204807)) (node (lf 8781442908838841073806) (lf 9298140900131284402234) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 47834326425623) (lf 936852083230507068) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 747680007689912342) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957261) (lf 125353386082382) (lf 1153040264479834172) (lf 5435957261)) (node (lf 66524279136309) (lf 1135019264605536332) (lf 66524279136309) (lf 66524279136309)) (node (lf 17047478490) (lf 6789077436038792790028) (lf 17047478490) (lf 17047478490)) (node (lf 141304358953183) (lf 1153009475872096282) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 2617548835) (lf 11677368366) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 1022407284762116108) (lf 13356277955) (lf 13356277955)) (node (lf 136904835916005) (lf 5903633721598635327502) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211569) (lf 7231916398394055458848) (lf 3211569) (lf 3211569))) (node (node (lf 3154485291) (lf 117655261069364) (lf 3154485291) (lf 3154485291)) (node (lf 51132727140421) (lf 846764697520144416) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449731119) (lf 7674701296663068655630) (lf 7449731119) (lf 7449731119)) (node (lf 3318163) (lf 7231952429390097743908) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1646737) (lf 117656804573236) (lf 999917876343930928) (lf 1646737)) (node (lf 97318323159184) (lf 786510) (lf 97318323159184) (lf 97318323159184)) (node (lf 118211661586583) (lf 124807723843652) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956300009) (lf 999900282412793878) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10109185075051814371347) (lf 7516979207) (lf 140750239793214) (lf 10109185075051814371347)) (node (lf 94905178124558541550665770) (lf 9298276018015710412876) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892579) (lf 7010483400919983849484) (lf 1892579) (lf 1892579)) (node (lf 141304291885304) (lf 7010591495007622332442) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 125905692565667) (lf 125356003328046) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543875) (lf 1022401787338113038) (lf 15369543875) (lf 15369543875)) (node (lf 909355) (lf 7231817309306648477710) (lf 909355) (lf 909355)) (node (lf 3359035) (lf 7010609512704666730528) (lf 3359035) (lf 3359035))) (node (node (lf 33538393350187) (lf 12214452278) (lf 33538393350187) (lf 33538393350187)) (node (lf 1062963875027697804) (lf 1022420480512458788) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 958547) (lf 8560226076996030562318) (lf 958547) (lf 958547)) (node (lf 3506535) (lf 7969930278730879074340) (lf 3506535) (lf 3506535)))) (node (node (node (lf 11476885643) (lf 638981) (lf 855785090444673080) (lf 11476885643)) (node (lf 11363716797751741530148) (lf 126458467762266) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12691792317210438467608) (lf 1044959922079203408) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9445854497302812360888) (lf 7305793441184017317910) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550627467) (lf 7527091331768779194412) (lf 8560226107782356140102) (lf 12550627467)) (node (lf 1548349) (lf 117655261151318) (lf 1548349) (lf 1548349)) (node (lf 9003074083391570215076) (lf 7674638245168773726220) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178765) (lf 1153025968546758682) (lf 3178765) (lf 3178765))) (node (node (lf 127005875314855) (lf 9298140893534214635566) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436416071) (lf 140752723230734) (lf 5436416071) (lf 5436416071)) (node (lf 2056395) (lf 720654011879129102) (lf 2056395) (lf 2056395)) (node (lf 3293511) (lf 7305793446681575456800) (lf 3293511) (lf 3293511))) (node (node (lf 103915728511117) (lf 981884781841825846) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843418129) (lf 1022435873809694758) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056419) (lf 7231817313704694988822) (lf 2056419) (lf 2056419)) (node (lf 3359091) (lf 7674674288259443916838) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 106501) (lf 3539325) (lf 828759094633889840) (lf 106501)) (node (lf 91277957943849737030778894) (lf 918836586081779770) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14564352197) (lf 1022425979412856888) (lf 14564352197) (lf 14564352197)) (node (lf 2023543) (lf 6789140491931134230550) (lf 2023543) (lf 2023543))) (node (node (lf 96216999387275) (lf 16912449543) (lf 999903583497863228) (lf 96216999387275)) (node (lf 105015642841239) (lf 16643981424) (lf 105015642841239) (lf 105015642841239)) (node (lf 1126020317460381850) (lf 5682236762817187397644) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304224653501) (lf 1153049058022850582) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 4228128791) (lf 8486421102795223040044) (lf 140752388292696) (lf 4228128791)) (node (lf 8523341871) (lf 9150621013826612281444) (lf 8523341871) (lf 8523341871)) (node (lf 66527500755045) (lf 999906878811570188) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162407) (lf 999889287967440928) (lf 3162407) (lf 3162407))) (node (node (lf 7046897705) (lf 16643981364) (lf 7046897705) (lf 7046897705)) (node (lf 5302231115) (lf 1022418280818081818) (lf 5302231115) (lf 5302231115)) (node (lf 15906480301) (lf 999895883829346318) (lf 15906480301) (lf 15906480301)) (node (lf 3277145) (lf 1044957170078908448) (lf 3277145) (lf 3277145)))) (node (node (node (lf 598021) (lf 963864887317676076) (lf 7674728336952530599984) (lf 598021)) (node (lf 1450033) (lf 13690847308) (lf 1450033) (lf 1450033)) (node (lf 12618104419007622332438) (lf 124807186972732) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114783959) (lf 7010555464011580047382) (lf 17114783959) (lf 17114783959))) (node (node (lf 9731956877) (lf 117656804655190) (lf 1153049060572987452) (lf 9731956877)) (node (lf 94300641405253634983526424) (lf 1026932871938179148) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 53332555800609) (lf 675616916093714444) (lf 53332555800609) (lf 53332555800609)) (node (lf 141304358756543) (lf 7674584209669826576410) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12013838499) (lf 1026916379263402030) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 846753702403866636) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136904835899561) (lf 7010438366023221690382) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375413) (lf 792721501521838112) (lf 3375413) (lf 3375413))) (node (node (lf 3959775243) (lf 126450683084852) (lf 3959775243) (lf 3959775243)) (node (lf 51132458639373) (lf 1022424878290599968) (lf 51132458639373) (lf 51132458639373)) (node (lf 139654017630382) (lf 8560145012202737745934) (lf 139654017630382) (lf 139654017630382)) (node (lf 3490145) (lf 7010609514903689986084) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1006739467) (lf 12214919222) (lf 140749300269104) (lf 1006739467)) (node (lf 3959873587) (lf 16912449614) (lf 3959873587) (lf 3959873587)) (node (lf 135804116066455) (lf 1022431477910601798) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775456441) (lf 7674692293861860409366) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84023517546404981246148614) (lf 125353386180708) (lf 1153030369411907652) (lf 84023517546404981246148614)) (node (lf 94905178124557991190806554) (lf 125351037239374) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 57731139018789) (lf 720652912367501324) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162371) (lf 999900282681229338) (lf 3162371) (lf 3162371))) (node (node (lf 125355601207458) (lf 139649654702126) (lf 125355601207458) (lf 125355601207458)) (node (lf 1630279) (lf 1022413881966198798) (lf 1630279) (lf 1630279)) (node (lf 109412288176133264657432618) (lf 999883789201260558) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3506491) (lf 846764697050382368) (lf 3506491) (lf 3506491))) (node (node (lf 26941055082509) (lf 125356540198966) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920481182758551622) (lf 1022431475628900388) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 974899) (lf 1153040261392826382) (lf 974899) (lf 974899)) (node (lf 3342697) (lf 1153035864822644772) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9887652990688889487364) (lf 14630469637) (lf 882806688208945208) (lf 9887652990688889487364)) (node (lf 34638441930791) (lf 139652607492186) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384969) (lf 118753900331096) (lf 14564384969) (lf 14564384969)) (node (lf 9445854496202495295672) (lf 8560172038198548529174) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 119859250946186) (lf 112161729380396) (lf 122059078991942) (lf 119859250946186)) (node (lf 68723570810925) (lf 9150621006130030886998) (lf 68723570810925) (lf 68723570810925)) (node (lf 65427854647335) (lf 1153018271025725452) (lf 65427854647335) (lf 65427854647335)) (node (lf 3293453) (lf 999913476820959258) (lf 3293453) (lf 3293453))) (node (node (lf 127005875364007) (lf 1135002771931267118) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973286981) (lf 1022407285433204758) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 6789140487533087719438) (lf 1941613) (lf 1941613)) (node (lf 3490125) (lf 1153029267484344352) (lf 3490125) (lf 3490125))) (node (node (lf 130304812884133) (lf 8486529194683838267446) (lf 130304812884133) (lf 130304812884133)) (node (lf 101553901283135817486237712) (lf 1022418282294476848) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859763) (lf 999883789738131478) (lf 1859763) (lf 1859763)) (node (lf 3506547) (lf 7010609516003201613862) (lf 3506547) (lf 3506547)))))) (node (node (node (node (node (lf 548875) (lf 3449251) (lf 999903582021468198) (lf 548875)) (node (lf 8707709974640019669132) (lf 119859250413626) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027423888) (lf 1022431476434206768) (lf 14027423888) (lf 14027423888)) (node (lf 8121131109) (lf 6789122477532624715798) (lf 8121131109) (lf 8121131109))) (node (node (lf 11610988683) (lf 1106016) (lf 999913478834225208) (lf 11610988683)) (node (lf 93696104730989123407855638) (lf 16912449632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278171) (lf 140752723837016) (lf 51133398278171) (lf 51133398278171)) (node (lf 2072827) (lf 936831192039817238) (lf 2072827) (lf 2072827))) (node (node (lf 1548443) (lf 125355869110316) (lf 999917878491414608) (lf 1548443)) (node (lf 138551150198956) (lf 119854284406874) (lf 138551150198956) (lf 138551150198956)) (node (lf 131407277777063) (lf 8560117989505461846028) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211543) (lf 1044957169676255258) (lf 3211543) (lf 3211543))) (node (node (lf 8486322024707295297670) (lf 1026922976333217844) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512069) (lf 1022420479572934678) (lf 13490512069) (lf 13490512069)) (node (lf 8389501029) (lf 8560027918612425900046) (lf 8389501029) (lf 8389501029)) (node (lf 3490127) (lf 1153030366995988512) (lf 3490127) (lf 3490127)))) (node (node (node (lf 188423) (lf 3473791) (lf 7231970450385677025328) (lf 188423)) (node (lf 105015240155279) (lf 102262098214970) (lf 105015240155279) (lf 105015240155279)) (node (lf 2007257) (lf 1044959920468590648) (lf 2007257) (lf 2007257)) (node (lf 8523800679) (lf 738672808435154966) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187857) (lf 981896878013235276) (lf 1153030368875036732) (lf 1187857)) (node (lf 7010591510958326464662) (lf 139654889193596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057741) (lf 7674485122781442850828) (lf 68725987057741) (lf 68725987057741)) (node (lf 1139548161054703804) (lf 7010483408616565243930) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 4228046863) (lf 1026915279751987244) (lf 4228046863) (lf 4228046863)) (node (lf 105015844192430) (lf 9298276032309361573990) (lf 105015844192430) (lf 105015844192430)) (node (lf 66528037642341) (lf 999913475881435148) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326247) (lf 7231871362397781671968) (lf 3326247) (lf 3326247))) (node (node (lf 11879653541) (lf 112156629106740) (lf 11879653541) (lf 11879653541)) (node (lf 13758980235) (lf 1022435873004388378) (lf 13758980235) (lf 13758980235)) (node (lf 7584211023) (lf 8560117990604973473806) (lf 7584211023) (lf 7584211023)) (node (lf 3440987) (lf 6936768495413189017636) (lf 3440987) (lf 3440987)))) (node (node (node (lf 598041) (lf 95663954444293) (lf 1153030368069730352) (lf 598041)) (node (lf 11216124826914660876304) (lf 126457528238156) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804653084887) (lf 140752723607612) (lf 135804653084887) (lf 135804653084887)) (node (lf 2039929) (lf 1153018271696814102) (lf 2039929) (lf 2039929))) (node (node (lf 11879456909) (lf 1035947770123173978) (lf 936853182272372798) (lf 11879456909)) (node (lf 16644513974) (lf 1026932872743518284) (lf 16644513974) (lf 16644513974)) (node (lf 1585320401323032608) (lf 7674539165976971395084) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 9445881521099734106302) (lf 6789194537325686030362) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1351717) (lf 7527091332868290822190) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 1022431474018287628) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117020816129196200) (lf 675618015605342222) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3424567) (lf 7010591498306157215776) (lf 3424567) (lf 3424567))) (node (node (lf 11745452195) (lf 1117018059967332404) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939107644646129676) (lf 124809469231136) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13577312605488510992432) (lf 1153029266276384782) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3457381) (lf 846766896073637924) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9597722763) (lf 12483354682) (lf 7231970454783723536440) (lf 9597722763)) (node (lf 33538930286643) (lf 126458199326806) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798002144061472918) (lf 140752723689542) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641238713) (lf 7305766419586253045782) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3825410071) (lf 7527055302971760164908) (lf 122058944774212) (lf 3825410071)) (node (lf 105015911276699) (lf 1035953265466703950) (lf 105015911276699) (lf 105015911276699)) (node (lf 130307766132901) (lf 7674584201973245181964) (lf 130307766132901) (lf 130307766132901)) (node (lf 3383707) (lf 8560136011600552755226) (lf 3383707) (lf 3383707))) (node (node (lf 88858040197222780681601030) (lf 95663954706478) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 963880284776317062) (lf 1022424877082640398) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941675) (lf 6493974567954688507918) (lf 1941675) (lf 1941675)) (node (lf 3178821) (lf 7305766425083811184672) (lf 3178821) (lf 3178821))) (node (node (lf 90673421238059478307651596) (lf 139650191573046) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750412365) (lf 140752723410980) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023669) (lf 140752387686414) (lf 2023669) (lf 2023669)) (node (lf 3285391) (lf 6789194543922755797030) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1153030367398641702) (lf 1138823)) (node (lf 26941189349391) (lf 12483166266) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107619411) (lf 140749300326448) (lf 6107619411) (lf 6107619411)) (node (lf 7852564533) (lf 7305631311597431685142) (lf 7852564533) (lf 7852564533))) (node (node (lf 13758734477) (lf 15435874309) (lf 1153040264211398712) (lf 13758734477)) (node (lf 101717107957911) (lf 136354743648356) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584816600607743361050) (lf 17180680284) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2072701) (lf 999917874599100438) (lf 2072701) (lf 2072701))) (node (node (lf 12684894349) (lf 138550008840236) (lf 140751447752784) (lf 12684894349)) (node (lf 69823216705591) (lf 9298276025712291807322) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805189808295) (lf 7674701295563557027852) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277089) (lf 6493992592248802672672) (lf 3277089) (lf 3277089))) (node (node (lf 3825541159) (lf 639028) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 124804636835862) (lf 14027399365) (lf 14027399365)) (node (lf 8389500973) (lf 7305658328797149446158) (lf 8389500973) (lf 8389500973)) (node (lf 3342673) (lf 8560226086891635212320) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1237127) (lf 783720902222528556) (lf 999902483180912688) (lf 1237127)) (node (lf 131403384938639) (lf 981886979791339578) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106587207) (lf 882808887701962812) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798647) (lf 7010510428015306260502) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957263) (lf 1135019265344110668) (lf 8560226102284798001212) (lf 5435957263)) (node (lf 9076653869361651826838) (lf 1035940071326990412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139652943790294) (lf 5903633720499123699724) (lf 139652943790294) (lf 139652943790294)) (node (lf 1720444884832141374) (lf 720660608948895770) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1297089471455625232) (lf 9298140892434703007788) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 139650796011694) (lf 1022399588180606988) (lf 139650796011694) (lf 139650796011694)) (node (lf 66528037642281) (lf 122055186677772) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522861) (lf 6789194540624220913696) (lf 3522861) (lf 3522861))) (node (node (lf 15637815465) (lf 7516831796) (lf 15637815465) (lf 15637815465)) (node (lf 1679437) (lf 1022408385615937568) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 999902480899211278) (lf 7449927727) (lf 7449927727)) (node (lf 3195229) (lf 8560081973902582349860) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1384583) (lf 1105972) (lf 8560226095687728234544) (lf 1384583)) (node (lf 97318457409704) (lf 139651667968076) (lf 97318457409704) (lf 97318457409704)) (node (lf 135804250415255) (lf 1022435875420307518) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543863466164280) (lf 7674674279463350894614) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14027202705) (lf 126450683084807) (lf 972881979291402302) (lf 14027202705)) (node (lf 1531963) (lf 9150621000632472748108) (lf 1531963) (lf 1531963)) (node (lf 811075) (lf 6125039685380314759180) (lf 811075) (lf 811075)) (node (lf 141304359002361) (lf 999895884634652698) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 88253503491431971867082756) (lf 117659421818926) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490495683) (lf 1044959917515800588) (lf 13490495683) (lf 13490495683)) (node (lf 892971) (lf 5903651735997144842254) (lf 892971) (lf 892971)) (node (lf 3277113) (lf 999900283083882528) (lf 3277113) (lf 3277113))) (node (node (lf 12550758539) (lf 102266795671606) (lf 12550758539) (lf 12550758539)) (node (lf 114912724033677) (lf 1022413883442593828) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312604388730732592) (lf 1153030365788028942) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3408231) (lf 1153025969217847332) (lf 3408231) (lf 3408231)))) (node (node (node (lf 10403045515) (lf 13690830853) (lf 7305766438277950718008) (lf 10403045515)) (node (lf 64325524332597) (lf 139652339056726) (lf 64325524332597) (lf 64325524332597)) (node (lf 66526426882073) (lf 124808529150032) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303956054201) (lf 999903580947726358) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5973155865) (lf 1035922479140732972) (lf 7969930297422576746566) (lf 5973155865)) (node (lf 9224227824150619963546) (lf 139646433361998) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9003074085041039229124) (lf 6789194529629104635916) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260681) (lf 855768597770256410) (lf 3260681) (lf 3260681))) (node (node (lf 88859811120685952352403462) (lf 1135002771931119662) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575395639430) (lf 1022435872199081998) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958059) (lf 7231844330904412749838) (lf 1958059) (lf 1958059)) (node (lf 3342661) (lf 999903581618815008) (lf 3342661) (lf 3342661))) (node (node (lf 103915460059301) (lf 1135007169977630774) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843434513) (lf 1022424878693253158) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023651) (lf 6789095455934860443670) (lf 2023651) (lf 2023651)) (node (lf 3457393) (lf 1153018272770555942) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1597579) (lf 3441021) (lf 140748629180454) (lf 1597579)) (node (lf 34637770711055) (lf 918836583800078394) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728707) (lf 846777891659677752) (lf 1728707) (lf 1728707)) (node (lf 16980549861) (lf 999887088273063958) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301723147) (lf 16643981317) (lf 7674701321951836094524) (lf 5301723147)) (node (lf 101717107859607) (lf 136354877866086) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126021967331868874) (lf 17181925598) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 14020088513050675216444) (lf 140747555438614) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 2214813711) (lf 8043699245025388494892) (lf 122060286951512) (lf 2214813711)) (node (lf 4228309039) (lf 1135032458745249888) (lf 4228309039) (lf 4228309039)) (node (lf 9076870067985174806694) (lf 7305793435686459179020) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260709) (lf 7231862355198526914592) (lf 3260709) (lf 3260709))) (node (node (lf 7046766629) (lf 15301640244) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 1022405086678351898) (lf 15638077641) (lf 15638077641)) (node (lf 15906676909) (lf 6936768483318561112078) (lf 15906676909) (lf 15906676909)) (node (lf 3490135) (lf 122056528855072) (lf 3490135) (lf 3490135)))) (node (node (node (lf 335879) (lf 11543830572) (lf 999903582692556848) (lf 335879)) (node (lf 8781505959783715651726) (lf 1026922976333529146) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12618104419557713788998) (lf 1022431477239513148) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16712130775) (lf 1153012774138593302) (lf 16712130775) (lf 16712130775))) (node (node (lf 3288604689) (lf 126452897726542) (lf 122058407903292) (lf 3288604689)) (node (lf 66524279136297) (lf 963882476886474828) (lf 66524279136297) (lf 66524279136297)) (node (lf 17047478486) (lf 7010438364923710062604) (lf 17047478486) (lf 17047478486)) (node (lf 141304358953151) (lf 6936714446720102334490) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 2886000675) (lf 95662746533934) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 1022408384273760268) (lf 13624713411) (lf 13624713411)) (node (lf 128108608659657) (lf 6493929531958414721038) (lf 128108608659657) (lf 128108608659657)) (node (lf 3244337) (lf 7305703374689027883040) (lf 3244337) (lf 3244337))) (node (node (lf 3959791659) (lf 119853210615860) (lf 3959791659) (lf 3959791659)) (node (lf 44535388872717) (lf 1022420480244023328) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 7969849201842958352398) (lf 17114718439) (lf 17114718439)) (node (lf 3375457) (lf 7674674287159932289060) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1646761) (lf 6442876935) (lf 1153040263674527792) (lf 1646761)) (node (lf 1466419) (lf 15435874382) (lf 1466419) (lf 1466419)) (node (lf 135804653068487) (lf 124809469526084) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303956299993) (lf 8560117995003019984918) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1237015) (lf 9060614240) (lf 140752388079678) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 117655261069390) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1859779) (lf 7231844329804901122060) (lf 1859779) (lf 1859779)) (node (lf 17249059068) (lf 7231952423892539605018) (lf 17249059068) (lf 17249059068))) (node (node (lf 125905692598437) (lf 11677859886) (lf 125905692598437) (lf 125905692598437)) (node (lf 13758963909) (lf 1022405085873045518) (lf 13758963909) (lf 13758963909)) (node (lf 811083) (lf 7674539167076483022862) (lf 811083) (lf 811083)) (node (lf 3391803) (lf 7231970441589584003104) (lf 3391803) (lf 3391803))) (node (node (lf 26941055131661) (lf 117659958689846) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062962225558880396) (lf 1130506871569350692) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 958515) (lf 1153035863346249742) (lf 958515) (lf 958515)) (node (lf 3211625) (lf 936838888621211684) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13624369291) (lf 1105998) (lf 8560145035292481929272) (lf 13624369291)) (node (lf 11363716799950764785700) (lf 14630649946) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12691900403601495359512) (lf 140751447810128) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9445854497302812229816) (lf 7674728322658879438870) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14698111115) (lf 102266124582956) (lf 1153035867104346182) (lf 14698111115)) (node (lf 33539064504365) (lf 8486529212276024311894) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892455) (lf 792710506405560332) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 7674728324857902694426) (lf 3195149) (lf 3195149))) (node (node (lf 100617059360931) (lf 1026916379263762478) (lf 100617059360931) (lf 100617059360931)) (node (lf 5973286983) (lf 140754333843470) (lf 5973286983) (lf 5973286983)) (node (lf 2056363) (lf 999887087736193038) (lf 2056363) (lf 2056363)) (node (lf 3342663) (lf 7674728328156437577760) (lf 3342663) (lf 3342663))) (node (node (lf 130304812916909) (lf 9150566945342316298294) (lf 130304812916909) (lf 130304812916909)) (node (lf 62128917192777) (lf 124805710577702) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056403) (lf 7674539171474529533974) (lf 2056403) (lf 2056403)) (node (lf 3391859) (lf 828753597075750950) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 303109) (lf 3359103) (lf 999900284157624368) (lf 303109)) (node (lf 105015240155307) (lf 9298077849736501100602) (lf 105015240155307) (lf 105015240155307)) (node (lf 1777875) (lf 1022431476971077688) (lf 1777875) (lf 1777875)) (node (lf 8523817079) (lf 6936714444521079078934) (lf 8523817079) (lf 8523817079))) (node (node (lf 783705509597364358) (lf 16912539772) (lf 1153025970828460092) (lf 783705509597364358)) (node (lf 100617327796375) (lf 16912449648) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 5903597691702104670220) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975724) (lf 6051252716781923729434) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 4228128783) (lf 9150503889449974857772) (lf 127558247841884) (lf 4228128783)) (node (lf 105015911309487) (lf 9298194966416557129828) (lf 105015911309487) (lf 105015911309487)) (node (lf 57731273498665) (lf 8560172032700990390284) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211559) (lf 8560027928508030550048) (lf 3211559) (lf 3211559))) (node (node (lf 11342766245) (lf 16912449588) (lf 11342766245) (lf 11342766245)) (node (lf 6107537483) (lf 846761398985261082) (lf 6107537483) (lf 6107537483)) (node (lf 1135037413527748780) (lf 1153018271159943182) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3293529) (lf 140752387833888) (lf 3293529) (lf 3293529)))) (node (node (node (lf 204817) (lf 94567060602924) (lf 882802290162434096) (lf 204817)) (node (lf 62125695688749) (lf 117661435084876) (lf 62125695688749) (lf 62125695688749)) (node (lf 122610110882003) (lf 122058407960636) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783927) (lf 7231916392896497319958) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805715087) (lf 1026938371845161046) (lf 7674728344649111994430) (lf 10805715087)) (node (lf 11511308765289750265880) (lf 1035940071327137868) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332555735073) (lf 999881590043754508) (lf 53332555735073) (lf 53332555735073)) (node (lf 140204310388959) (lf 738675007458410522) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 11476983971) (lf 1035923578652360750) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1022420478901846028) (lf 1613893) (lf 1613893)) (node (lf 1117020816129425608) (lf 7231799294908138962958) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424565) (lf 999895885037305888) (lf 3424565) (lf 3424565))) (node (node (lf 11745468587) (lf 7516979252) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 1022425977802244128) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856913457) (lf 1153025967741452302) (lf 62129856913457) (lf 62129856913457)) (node (lf 3514795) (lf 7231970443788607258660) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1812045835) (lf 918834388602028086) (lf 1044957171152650288) (lf 1812045835)) (node (lf 12550856883) (lf 17046683726) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571270) (lf 1022435875957178438) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775325369) (lf 846759199492243478) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12215050374) (lf 1117018059967332359) (lf 936856480807256132) (lf 12215050374)) (node (lf 105016045559987) (lf 126450683084878) (lf 105016045559987) (lf 105016045559987)) (node (lf 107598678076773038304280644) (lf 8560009903114404757516) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227907) (lf 8560117997202043240474) (lf 3227907) (lf 3227907))) (node (node (lf 125355869642914) (lf 918829986730311726) (lf 125355869642914) (lf 125355869642914)) (node (lf 56630687948871) (lf 1022418280012775438) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958125) (lf 8559982882616152113166) (lf 1958125) (lf 1958125)) (node (lf 3522875) (lf 999902482107170848) (lf 3522875) (lf 3522875))) (node (node (lf 33538393350157) (lf 126456051843126) (lf 33538393350157) (lf 33538393350157)) (node (lf 12322920481182758551566) (lf 1022435873675477028) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 811091) (lf 122055320895502) (lf 811091) (lf 811091)) (node (lf 3359083) (lf 999917875538624548) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9887797105876965343236) (lf 14630469639) (lf 8560172056890246201400) (lf 9887797105876965343236)) (node (lf 34638441930775) (lf 15301640288) (lf 34638441930775) (lf 34638441930775)) (node (lf 16711885015) (lf 124809066020952) (lf 16711885015) (lf 16711885015)) (node (lf 1024123) (lf 7674737329858134196246) (lf 1024123) (lf 1024123))) (node (node (lf 1319067) (lf 11543363628) (lf 140750776664134) (lf 1319067)) (node (lf 1423205656064114732) (lf 1117010363386036310) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 108203214782563847118798918) (lf 7231952416195958210572) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326221) (lf 8560226083593100328986) (lf 3326221) (lf 3326221))) (node (node (lf 6715398561535624495238) (lf 9298194936729743179822) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047028805) (lf 1022408384944848918) (lf 7047028805) (lf 7047028805)) (node (lf 7584194661) (lf 6936714440123032567822) (lf 7584194661) (lf 7584194661)) (node (lf 3359055) (lf 7674737335355692335136) (lf 3359055) (lf 3359055))) (node (node (lf 6936768500368374268044) (lf 9298276005921082507318) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553901350691461164236816) (lf 846773493613166640) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1728691) (lf 1153006177068728342) (lf 1728691) (lf 1728691)) (node (lf 3252619) (lf 7674692302657953431590) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p33231 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x201c3c1529584be0aa2949c47f08bd4a463f887c6a51f16ac27f46ed8ffe1bb40255269a4d2012a937c04b24de053a946c7c5100e205a945c0c100b14a2611181808e0b1e644068704a50f1f4c3d447f7902a1fdc2f25285a50a23dc17c88e8a50b0bec17e8982a50749e4375479b8f361ffc386c70d025d462e25284a311551bde8c586f6a503201c3a3527f8c1e49f640387f98ff2179293dc7ff0f351c064068700a4f3203c37b52778502464293ac0cb00b149ce0668058a4e3012c0a8926f8e261baa936c7d30e8149ae23d86ef80961bbc3ce52698dda1ffc3c547158ffe1c52933c0c300b149960db82fb05b144c63439130a4c70b649298490a4c3064c0a7525fa45e12742bd841b24bb071492dc1c10035496619d83350855495e0668130a27b0c0489e525584c647528f6c6890b7647b2929c75f0eca1eb2928c6890c7616dc363515b8d0a0c3c8f947a3898e456c3d1522d8c6248b28cec68b2339493e343919ca49b032c0984793900e1e4a8e1c415092d1f7e2ae85c523861f7a925c7bf0f0d49262d2862923c9491e0678058a48b1d943af47d38fe21f4a8d1c685061e468a40fc68504ba0c3416a46ad903e1d5434086ad0bba0b52921d15d102149062e3823d046548fe2078488a47b1a14079848ca477033c205923980ae095291bc8150f7148c634683230b7615ec24a83ab075248c4179477f90421dfa8d6c4cd235948d631385ab0d5548ce06080a0a463098c00d522f8ae217ec24e522d81b60a22915c35f09fd48a6215922786a2006a912c1ad0599488e1c98058a4430e9420a849ca43f1a3489582f1225a098c8eb521d86061a3430c86d90d45486e377804aa2571a342bc81cd039e44aa3a6c7ff0e991f860d585468f3f1f8440a87808ea31e7c3da8750a433103c21c52178d1a0c8c36552158b4a1ef2909c5a50d551f8e3f1855ca423036c74d520f8c7a1b12905c68d24161262906c68d01f2126c24c8579241717fc17946e38dc6204a904c3e90b9546fe341839f0b1a46fa373c6e710221a52903c1c90af548168ea857aa3fb1a340e483230b761b342f982f2a39f0d641e847bd8d061ef48fe91cea4071a340e483230b760bac2f986cca3ff16748ff520183860c048ffc08f040947f63d186ab0dce17444088692a3f720843d151cf8d0612342458553239d1ac634086b0a3f31ee426351f78c321a8a8fac5b10d61455e3469156a3e718ac35747bd8cfe207c41186e70dc620443d291f28dcb1b943de51f3891a122c2a685d50d2547c62d291629c5f3e5c260910a84a3105c00d424f84a2014c127446781b60c5c0b28e2e88c3119c2f88460a3df1a0431385ab0d59140e2668502a3db0c8c36351eb864a1b1a8f4c1a5033e13c28f3c4d509b206028f2d1390d55478e37387df0ab947862ae881110421f7a3d5c6e50f55470634691c0a3bf163425291dd8d02476c349915190221b9c3d1881f22a1476e1d085b10d0217442ea86ab080e12228ecc8150f49475e1d583a9003547561d383a30035474e3558407880e1e928e8d1af1049473e2ed86aaa39b135c26c801aa39718a4355477b8fe21dea8e4c5c7238f204c40a87eaa38b44cc3f451c390421fa28bfc59d22fd470618186a6a37f208c37187a5103e1b9c40884a50d26175424451bd8d021ab28ddc4d30c2e164c27851b98282097c0c351b7839208da8dac4d30b2e45fa8d9c08f040546c68ca881ea35f201c3e85137a26e15728d6c35f0a0546ae10391a9818e094a8d3c55d0f521fc43f151a5811e081a8d1c25d05a946862a7855b0b96083c1ef519f8372097416e46ab8d021aaa8cec6190d3d466e24483c523331e8c4108778a32f1e8c8cac82110211cc63f88730a32700c40bf85b922d9464615f804b0e9e1bbe3f386eea31f0cd41b4518d833e04e40ae518b901e1c2a8c4c4190931461e06f864501c144a63219128887f10fc2238600a30b4614797819d1e8146160cc819b1ea10ba601982e8a30745fc2bd868b01f946068c08f7b06f63e3a7bacf7506ea0dcc7bb4f759efe0dec7ba4f85a3063e141b98f7aa3070de41bf8f7485d30ce41b3422b84560ba409f81d0a3030e0c1bf8f76a2ff1a340e1857aa2fb00c40d18058a2f70c9c2dd832aa2f306fc2ce83a50af545de1c48408a2eb00cc1c68058a2e73e842e18f90a2e31354344863b0c0145be1cb866d0a8d1c4e4078712a2db067c0188139030545ae06380c91e7145a601881a103091dc64068770a2cf19fc3aa875d0dce1b9440887ab091612342ea854d0d35459634385930c2e1a828b1c6810c560c6c3595161872e01628afc7f9100e1d623f2c77d0aba1b943f2515d90421d528adc8210f6d101e37188228803100402a8406a2b30f9c1ce83c4a283132c307858b228113be26984eea2af0bb417785ed0ace1a9a8aac6450c01454e34583a50939454634085b107421aac2ed8488a29f03cc16e514da2661eda8a5c4d306b213d28a4c60d0b1e0bf434a51478d021abc35885d10a961a528a2c8230eaf20543ab514384b60b528a0c14d09c944fe1c98546a27b070c177513b84be0cba89cc55d104644de40a87e0a26b1a0c07982d8a267208440f51318c321a9a897c6e5105144b624e85ff05e144ae24e841b003544a626a85b902fa145a893c63f0d9915061ce835f07b914fe29f80570a81) (ReplayFast.packedGroup 6 0x1bc04f531f8c2a120433b531d8362150a98dc6070a3a193a98cc1c305e14c5e0d682c4a62b0e8420787cf0faa4764925879709220f8c090843ca6271e4c3d353118e761baa987c1c905d54c36983848ca617096c16b530980de0292976c59525d94346739843321a14c1e8cb869aa60b1054981c35908554c0630b84eea39f16548e752ff80de48ca97ec06f01414bee2dd92f98c661b1297bc4a1073e1fc297ac5bb241d4b0e25092c28d9716ec36552f3894e4bc62c68692a5df165430d92ed86b213ba2a0c3e70a814bae2c9924ea5d31814973c58d094a4b5c8cb8692a5cb030c05152e38eaa1ea2970c117098d4b7e2228482a5bb1b9426152db8b321a7a96bc40f094a4b0e1cf8488a56f35ec08e8d4ca55706648c85299834e058294bc1af0a854a3e1d08488a5130e7c24642478dd61cec123527588da1932932c1b905b9498e0d78546a4c30304051525f836a1f72924c33506d548fe89b87cea463183c955522b803a4a5a8f9c68b24bd47ae0e49230a34b1a1493151a18d0249228cfc5b52341466e341919aa29f00b496b514389a64b0a896c62d24552086346912c902b1a148a745418b5a1502407c68b256d203634491ea900f1a3494c48058d0a450a3ffc4cd251d1ff601892888ff706b493a47f58d0a49923f8c683247d1fbe00f92608fcf16748d247e38616467a3ecc68123e51f361ca840285b31a1416c44df8996137a27fc4cd09fd054600f815082a7007c0a9414f803e053a1a5c02106950d1e0108346868b00841a2434980420d22040c01d0101020e00e808280fb007403e407f803a01fa042c01d0109037601380dc8137009404d4169805205a20b5c02902d5059e014816682df00a40b7434d80420d320b6c02902d90d8601583608d5f1a043574501899a1402395c8150e551f0e40a87c28de3208437847bf90421f32391c7e70e451c5e3f387168df71f9c37d478d8fce1f6239cc7e70e711dae3f3878c8dbf1ffc36f47658ffe1daa390c7ff0e4103563b280d48e871d943a1472f8eca1cba3cbc7bf0f2d1df63df877c8fbb1fc43f147db8fe21fba3e2c80710091cfe403873e8edf201c3e247638ec61dba3dac7630fb91e863b187a08f1f1d8c3c747778ec61dda3d7c7b50fb51cee3da873a8e4b1ed439247198f6a1c623b4c80f0f5d1c7640787688dbb203436e4703901a1c722f2c7fd0bc91bce3fd85e48de31fd42f240d58e060352025c6f300951bae378804a8dd31bac02546e18dd2012a006c6e100191b7e36f800ca5b3051c272475f8ebe1d9441591bc8f4b0c5407982d70bc61a0416c855b0bba15548de8823102a1e9424851f58d0247d216ac68505a90b7634282dc85af1a1416b42db8d0a0b6a349c67f0d251a6e33f869a8d3319fc34c448d8d061232248c68309211226341848889171a0c245448f8d06123a270c4cb09c1138e26584e289cb132c27252cf80664b3a966c02d25994aee26b92baa46700b491952018b3a480289ec68d2279485e2dd9216a41f1a249075187805e461a8dcc0312371464e0cf9192a3ef1a1c8fb51e989a647a28c7c033231d4b462d891caa3131a2c8c4422b80ea08aa8b5c0c522d545be0d8916e82ff00c40bf4181806206020c1c0310305061e018818686d700cc1b5436f80660dba1b4c03306d10d9e019836686db00cc1b646c98d121b22363c6890d8d1b2e34486ca8d8b1a2436246cd8d121b32893c689224d0616018818489371a2c24d44998d161262179c68d05e5127e345849e892f1a2c24b449d8d1612728e1c68b23851a8e34386a2828b13640a2433d89ae0cf2052c02d0149145e26a851681c300bc07040e3805e038a051c02d0145027e016809e814300b405040df805e037a278c4d309e113ce26984f28a2b135428a451389aa144a288c4d50a210bae34682ea85db1a3417642ef8d1a0bba178c68d05e1452633f914889eb134c27a46a78d0e1a9a352c6870d491a8634386a08d3f1a1c34f522f805a4b42588c67f162148863459220a3cf1a2c917479f8062479a2aec79f0ab933b60ef81db19d91b7636e800ca5af027c03892d580e615ea969cde9022e3c2a897ca9f12b608fc487433b86d6135c19d86008f0f15cc2b8807923991ace34085b107be1acc8978786a5a3030c96652cf86720da2966c07301414b2e016803104694b2630984d309e24b1e33a81a925714b162c5814d03c92c46341868116214b0e26c857302ba080a960c39d07ce0f7a95fcdbf0426402295ec6370c2a11fc33b467d88fe118233dc67b0bce19f295dc38b07220cf295cc2c50ce94ade30a84150c010b0e1618058a56b2a641af8a6ca567013c008815ca56335bc70681211d514abe7578e15024235d2956c615090219ca373c67f0dcd48de89987c08c5f13342d7862f2559204e91b8812a55b059428046ad8cfe1ab2955c4cb0f821cf427082710a320acc33a52a98c16161c34ac67f0d291d1e31880db100e1d1c14352a78c6647b2952c7410e5b1fc4396519586be318a34bc67f0d2d450e0dc91428f0b06748c846ad8d2a465435647558fe21e12373c6e70ea911062208600a54715e41eb52a184ca180294fc2710f8f1f1c3f887408ff3201c20687f8a5070e04941515fa2be179294ec14d17a94a6e0c58bf8a5074a0c02552998442089c179529780964a0c04247d18fa2)) (q (ReplayFast.packedGroup 6 0x3d941b98f6706fe3dc40048f33035e45d2004c0091ece0dcc1a14009880a3dac0048f69285e11147b7434b817a5072004c00919aa03241b884088683074c0ac403d827a0572004c0091e2a10147b5804300920dc45dc8bbb06823a9c02f8425083e109c7b28f6d06fe0dcc1bd83bd1ee23d9c7b4807f035600cc37c80590e421d94061803d1ada13dc28585091e4a1804109816d027a09ec0ac913d04c90d060048f15080a3dac0218371084a3d947b6837f06e60dec1de8f711ece3da40d59175018635b402e807f0df21bf43b2873b020e3d5401e850b1e4a084ca16403da892136c1a5833106d10026a218f6506e63d9c28281dd0012512c0d28f25026a06c47a384051ed6010c01e803900920dc47b683bd010a1be438a87210fde054413683411eaa041c753805f0dbe034c705844d01c609ec0b584f706d9512e2028f6b22ea3d9c1b9943ea88f1134070543f884a3d92004c0090a0b3dc41bf8343a8863d92004d4431eca0dec7b480c31ada01740ee80430a0a014ca218f6506f63da40618d6d288e00241b98f6703ba10147b5804906e2054426d8343289213dc285943f1e495126029854508fe0db2a23c05d06e63d9c0ee84051ed6010c024837100fa1be437a8715288e054409a8f250a160db423f8546a88f0dcc7b3803d00720dc426d83410dba04d479294458a16150aa21c405084a3daaa20c299051e1802a1dc29f0c0150de38c86fc8a0b1c5437c807c880b0e047b48405018635b4a1b83811ed210140648cd5018635b40678f3300a60df47b283771ece0cd41c28f7106e22ee45dd83af07960f341b484f70a0a142c2bd8f25287650fc09981351e2a50f6275815ca877074c0ee8f1509d604ec0ad4405a876382c1be8f6506ee3d9c19a803307023da41c28f7106e22ee45dd9223034a06ac0d881af1e4a3c547a38f33026a0a0420283af079e0f2c1e68cd503ba50f46b683690a0a50e6a1c857aa87b010c024821300ba50f40b35437870a3dc41be8f6506ee3d9c19a837106b613ac78a84db07023da40248369080a13dc28580c9019e3c9466a8f33026a084c0ee8169286e0542a1fc0430092084c02e8169287b020493c871ea8770ddc7b3837106fa3d9419a8f6f08b20d9aa1cc071014150de3818710a86b0a0409a816aa8672a2452784a7154d50c6105809ea85f0dc41ba837b1ece4d0c7b2542d808601240ef8244a85749e403f542980ce02f405054278bfa17bc1565425a37a508e8a282d4a843069c0ae51c9a3921a4aa0fd285133e243c17b8a12a83b019c048541b8f8a193aa0cd28d09bd505e2ee82d4a82b02e40578d66a8270e0463a541198be2fd427c8c848a671bac3d78532a81f3cf482984c1209549261c39248829f04d40a7540d83e6056aa05c6b1229a131aa04c68d04be4552a03c1c305dd4fde12f93f6a80b02fc0515403824235b2a00c73f04e54ffe2b382f0a7fb097c155477f8efe1de29fdc25f06424f849f153f984be0c8417653f7863e4fd60e482f2a7df486c9f747058e0a11da9f9c9bf162a053449853f18c3e1aba9f7c79d08ed4fb60be82b0a7d7163434c53e98bb6154c244421b836a086a9f3c1c306020baa9f2c6b10d5e152c2e88692943b289c1f38a1ca7c718fc19086c6a7c315bc1795135837244d29efc315141d4f7612f8600a79f1eb43d5924510524f3a9edc1b305e14f661cc8548a7af053430784e0a7ab0c6c3ec53d38ab60b729e8c31d0d5d4f3e18a86b10d5e15542ee82dca7970c749e553cd85f220129e5c5b30d61203631f85bb10194f261308180a78f0c440dc8814a78b153c34d53c3837e08129e0c1bf046d4efe0df857aa77b02c404253bb81e60b6a9dcc14d04e14ede2dd83230d994ed61728600a7670e7c91e53b1880e12329d7c69323621aba9d6c4d50c8218029a2c61326894eae2c68ac0a75318cc36453a780ce006a9d2c58f0d254e8e31a8516a74316c48b153078b1a4c1a9cfc6410a2528ee1868a3aa4bf16d492f539d822a0a1a9cdc5190a254e6607982dd0ab648f29cbc1b705f6207a10dc0990b6a086a735c115023239aa9cac6f110214e4e12e922ca72303c4246538f813216d4960538d850219429c5c60525e54e262bc8204a70f036c3189218a70b068c0c253838a3213c29c0c05502614dfe8cb848ca6fb0d44215537b8c7a1b3298cc301263107f60fe857aa6d716c48fa83e726d64b029bcc59709e94dde07c921ea6eb0e949ac537381f2454a9b8c59b26df0c14353536d83860baa9b5c11f098d4da617881c9065d4d9e41186e30d254d962c3860b0d254d8e1819156a6c301c4052535f839a073c128535d874a125a9a2c63526894bb629a92eca6b718ec2db86c4a6b3167404783d4a6af146433953558a320d7428853458a6a144428a855f0b7247a49a2817ea6a714649a8c46b0c994d3e20a842aa69b46c434a534b827a05629a4c0c3046d4d1e2cf857aa68b04e4278533b84b60be499d5343866a0d9a9a0d30525da4cfe1cc8482a67b129c97983e725bb4b7440d533b8d2a490c16b53398b6e18ec1c583990a214cde2db863b0a2e14440d28548a66b104c2155333822a39ca04ec1cb013a08da998cf911f0e0f6c6bd532f834a05fa996c81b0d254cae8ec8488a6530d143b1804aa64f181c26f53258f7e2002991c7ab0bc94c062c99300a643) (ReplayFast.packedGroup 6 0x17c03e4aff89a61364a104af989a6135457f927115f127364e689caaa67065c0c88bccaa630e0c1bf8c52a4df04d4937552f816202e45a3552d805200945ad552b80ce027aa94d4af0b8d549ea938c0d031a2fe2a93c19b03222fa298fc38b263d54963ee875b05b5548e02982ccaa43015c1664afd98de2bee2e18c0a95ef134c26a8af715fa149c57d548d8afe5232a8fc51b152d273628d89ccaa3b06c4166551b89a613645bb4c7f9846192c63f5519aa322c4c2938b18aa3314742908b14aa2f457439e55158056009c5c54247816e091aa89cbb3097a308aa88c5ef0bf6135426b836908c930a664c8c870c9630a2a87c4bf18e954362f785fd09aa13640c18181064a0aaaa85c6bd0db15406a8084c1097e31faa80cc6f097a31aaa7dc4d309b206ac0ae546b8356080aa2ec40f09154c7e26a84d7088a0daa46bc04b0ec60d3246ad235062a208c3ab82d6919f134c26a8051009e150a466c4d309aa2344466851b11ad232e26984d51196233c28d88d4a32b4c441224c83a31a08ca631c0c908052e4e2f785fb09aa00bc01988d108d222f48ca88b296ef06a40ae48df8c1e1374138485b98c6320c2198b92908306c4162478d80d247323a9c3970ea3033c2044705860a1bbe30b86a68a1f03dc00d450d8b4a187c8de445d858a0b3413d86470e0a037201bc027006e353222ac6ef08e905d615f875108ed00e62af8567046d00de01580291b9e365422a850b0a1a143c98f80370ce619d4226946a806f2dd45bb80291b2a00ac6e784550a1e4c7c285845d006e3774a7e829f02ea0d0c27784f30b2e53e201bc45d09b600a46ca945d1b5200ac6e784550a1637a427b8035007200dc32585310f6a1e343a9879d29f6038c13d82be88bb00a46ca945d1b522dd45bb802b1b9e1154287931f0a1637a48c68d892a02377422e864b10b6237c136814d1b66210421083010c020a7ca84c14104c954060148d9516ea2ddc0158dcf08aa143c98f94fd053e53fe20f8600a63f00ac6e780291b2a11542858de90c2a186ca2e918d1b5254246c44455805236540158dcf005e2ddc5ba80df054a0a7c14b8da9263e113422a92bd1bba186c8c695011b1253fc6f4531f9b5200a46ca802b1b9e4c7c30a861b231a3624a808de92a1353fc2138ddcaa030694a80531f8056373c9248da9005236545bb833b00ae0e2c1c6931f1bba1174a83d18d29f254162cb84ee88bb37a46e38d8909e61172a81c45501c554061c68544a9ff186c30a845d0852371aa7ec44d01c553ee0158dcf006a00e4216844d08ee377222ec64b09ba237a22ac45508ba1802a1dd1872876037a445c84d106a053444554f982720562a7bc61925b53fa610b8fe8927b1834305893ca9eb05748c681ab0a2553ce13181cd05d553c628b932f0a2153be27a81ab09dd257e1f983ed12bd53b62ce8206a907181ca414d0b9a163f240ee902ea9d719643318600a9d302fc99054e7874a126aa72c40f0921538e1909126a9c318ac8de54df83520582983d2d7094a4c1aa6ed34d0d55534e20794d2801b1d8c006512d899a44b2a6dc1271ad5536615a908ea9af17fc24994d5a2560bcaa69c4a329a31a4c8cb928ea5c30fb41d085a70b02128c34988191022206c3aa91fb0dca0f7c970848ca65b1eac2c0932ca8a7065ca2954cf895a1b32a66c61129971b3c96d54c9a95e1712a63c38906d953163df8810a98720643ed85c4a983106422f54bf8dc61a52386c6ed0e194f7631c93dca97b165c10254bb873a0f72a5cc5270c994f7634693dca96f44cc91a514b8c36452aa5ad48109c11cd6059824500fa49e439a54b38c9a4c9427f54b1a37a155416a54af8f8a1fb2a56c6410a2152ae12f82eaa9531dbc27046f38fba1bcaa53c77d0f9152960d58160a947096437854a18a6a19e2a4fc35f25a2209c3aa83dca93b128c947949b8f56206c34c54998bae17442ea860325021e4c1438439056611ac33b54978b4a160c1f985c4a92b06dc16a54938a3208f42e354918a324bbaa47c13902fd52362d2861f0a4e51b48de548b874a0ea41ad5479a8f2209aa44c7c30fd5506ea0d8824a90f149c2709485a902193aa41c52709bd52063e18802a8ff16541e883d709de0324a3ec53d0a760162a3dc51b09bd51e63ed85c6a8ef183417c8694a8eb4714355547381f24882a38c0f928df10648a9546da38a1712a35c6710cbe144c14b80e2a74716e411946e1a8621b821ecc543274615221e9c3d90aca0f4aa34c2610589519e13181cd05e1519638c876ca8c70554a30c59709e1517e000807ea8bb068c14b82c8a8b70a0c27c816aa8b31ddc39354318e0650c40b3545780920114020879b8f3611d2a2ac5b70d99514e014801f026a3d9c0b487030e221b842948150a8a30d14a27c7630dfd513602b82c4a897033c205544981921022a21c253035a06bc33d543f871a0db2a17c3a5238550762af856d07a94efe2ce93bea4e3146c57e51c98b8644927b3c01f0a46146c9384f6580ae3c9602984089e2b19c42a34d6d8b02472266ac3790dd92eee06784090fdf015c12945098c8616e40be851282e300c402c817101bd0abe0ca801f004e039c90d42a7855e17cc153450583620e643388548880b120c30a86350c010d0e20e84230c0100262028f6b00123ccc1a180cf1ed20deca1f4343a886))) (q (q (ReplayFast.packedGroup 6 0x369472a5649822a392a904c5a724114c960b29324ac8f0c8cb22c1c905dd126e24c849b0bfe15e41784b278a4e2c9a9fac32327e9521e2bf9486ac8715fc29394832912171ab20c33f07a156c6ad882f0ac7f16a42e3563d8a6a58ee31a85129b5b36b47ae811b1cbd56a618f95a8a6d34da417656398a32051c278563780660d9400d5635834606023dfc7bf0fd158ce97e8230a74705f49d153ed8c864fb2b18c0cf04a9482e9058579093558be2ff82e5093958b61199233047558ae06f8468ac53151c2785627a9f244fab12d4ef0a8e13bab11d61b00ae0e4c0ac84f0ac4352ac2b79126a64b18842d185210a024c9432741e78b0a079ab0fd1d507a947a68f4913f89e244fc27a561d81820952b0dc4f529de0562b0cc7d30a054cae8e5840f2656208ab0bd1e30fd158560d8838d0a91584e3988748a92716e411994930a25584698480a500e20bc20a2c1c702ee0512b07c5870c161382b05d60b0a1e126c1d5801aac1b05ec0a2560b88360ea424b5609874a023c2ce83d6ac0f0e948bf537f873e12949bf9364ac0b15fc29392910fb6520c1da85c4ac071a54921881eac03070c100541b8a4e506c28655258d0a5492a3cc5a50afe14342939478abff06d496253e3a7c615bca7052418b7214240be8519248157f60e194aaa34b03cc35886af0aaa154c2ed91a4abf744a4ac38508aa8f183c29395f4a9db097c17854218b3a53b4a108204a61b0e7c252930c8c5f15fc28d95470c5d57e617e81b5047e4524962872f10394d369a691bcabef1604306861f0a1a149c413882510464a443e286e309c2193c1368694a79b51dc92193cc8c5f146c317549584b60bdca4a55f5856a1894327417581de05d27b3c5251ecd51fe309947e880b135420255f38c364c0a89cc68122714d9e2c09366a4b7160492d556186e65582a1bc18b286d555e0c89556aa7f013ca9f433b80660cea8cdc39f23351d7e315875eab9b0e14ae6416d832205b287cc61f21f155be058956ea8b70644a2d549f8b62527a9a0c61b2681450e2b09142abdb0974af655eb8b6e57aaaf1c63d2bc511ee1c2847aa4e700bc939554b8182552a78ac1b11e294c6e310931a83e7031c0f9543d835650f2ac5c1b12b15053e0c5814ea90715fca4147058b261c12a9ec5612a7944b62d6912ca81b069ca06541581765052976c61325d94c1630d93048fff189c3ff47fd83421ff23f1c6850fc5523e0cf948e806f009401b54558c765152af8c599226157be1c492cea32704e48c9518f870e463a3afc30f0ebe468aaf6c1b7061e0b52af5c63b29e157a629a86d8a273133489c91ee9b4b046c6d254e1864252aa9b3d36729c1496e9a694e0a3e7023c26983a523e60f5c2bd80f706a6496aaf3d245103a1a5aaf2c54b0a9e5092af1c5b728aa116428b55e1835a01620f9c1a703e60952aefc1a702b157760d78548abb7186c27955d98b321a9aaebc42108521802aeac02701d21bb2ae9c19109ba04d40a855d18c2613c2a27c04900820214a278346845f072c11792d4ab9f030c97e55cd833a572e07786ec88f703bc325847aab9300843b286ed0007000c1a255c781824c8237bc6f7025d571699b853ea2c3030c04f4077835e458203ac07700ea15eaae1c0cd081557060618402ab7f03d48e655bd873a0efa8e3d1c70b9556ee2f585f10ced56e61c48368847301542414231847215bc11855b7899a168c8f155b58a6a1422ad9c61113391bbe2c986eeab63159c35355af90561ac2ad6c49b093a106425b55ab90324a4427255a984be4c3aa3dc57f28f54536909914d0991569e20c84ad092d56962c09476a1f31814a6e4ddb9bb6441c1ed90f8ab47157c36655a188b20382acfc29301bd567690d879d08f1560693c9580ab3713744cb55998772565602e9594a29716548a5416d842e05b2acbc05302615656054807eab2704d40b3559180420dec90d558f87160162ac6c6bd096905b627c816ca8a30edca2895848413030c05041ff83fe159c104558b8ce20b223b9c3610ee60d22ac4c1592a0a0572ac3c38d06cd561605a83b700fd560e1dc958180be01faabfc1b100b155f620a849caaf702fc0985579818a04c2abbc2972aeb068c1625573aade55ca151c29d05461802ab9c70b025d0a561da834485170a541458600aae306ac8ba556fa4f21c74ab3556d8c7e1b22ab5c415093155a61ca8482aacf0ef41a2800700fd33560158cd4aacb04f41325563877a01fa19bc33706b55586015833326512c160d8854480db2af458284a5162d01ae035806d0af553e60cf94f8aabf104c234555d868a1dce38e8772aab7181434a4221844208a42bd5437810650dc0a744e989d24632aacc44901c1555e014837909f21bac392816aaaab114c070555386da0dbc02a8017013d55469c08482aa9f062c09a8152aa9b06c40d484f0a6870e1c9a15161819e4582aa5c2250302005404f554980420df490d554789c21f0c3e7554594fe146c540554380de4732a9ec5732a7955060178031284d49de0759276aa7f00b4026823b04a52db60558b6caa7b081c57f8204aa77170c5e0536f8b3617a49b755338a422a2a4e3c7db0f51271628d8ace9387134c26a89c3138e14844e25531aa6231641bd8c74a53754cc94d8be4aa730a5c0c1552b817a54aaa9bd21b0c9654d63a782c0a4e3) (ReplayFast.packedGroup 6 0xf861f0924b0e65598619f85192601520e4cd9479926a08fc4745353856a24d29a8c1b905a948262c19208a60b169c1f69660a2b71864b5e47f9a3860ade2b2913085130e1422a4273a2b60adc14488230eae209c948882504e60c3c312825d0c321a148988593260a1fe4485949513354c164839495132d0ade144859b04e644c2144c2cf2e0e5ca49429707051218941878605260a5ca417c89970b0e520c4ca4289ae0e4c14b9482f904ba1894187882525020a2441186e3132e4d944cd9479056d4c16b9482f90c0a20943e2830f0c4a165c42793052e6226348a58359011e4d440aa83d7074e0942982c6252e520be430288250f8a5cf49a988230dc6264c982898d25e62652b9ec61b0b2e13c4277884f132605541aa84150a1e475c24e573b866a0d6a9e9c75723b24f4ab9cc61b2a095cde849908b097e3d4ab83c30f059e191c35486d504f60cac323827b058e5c1c4cf573587da172ab99c3f30b06172ab8cc5a50b895a262c18920ac0b1a2c26a85b922f155261f68ad2a9770f9ca5d42758e7e09d248bc4a3094e245aa46c3592c114d4630d92ef06b214649a8842aa5474a8c8ff548389464ebaa3cc50d104a1f14a4684bb29710a2601480270511506e2e2968907850ade302970d0a1a20943e2882725221694312947928365234a4194b92c0a02ec15c82b72a921ecc25453d3a7a61242a1ec13928795a062c696808b13132c2c49718ae63163425293ae8ff31f143fc572f8ada0f5ab8cc6850b6606e43ee56b58c0e097415a814d292a0bdcb8c87588ff3132c30387f92d6957d630495f4ae5b1a140db85850fb95ad6a4194b9067e11ac21554b98c0e52e2af6c3ed07e62ab2a58d6b52bc909ce17a95ed2e52267c17a830f04ba1894a58873f056a1824139572b88da130a8d2c7a5228a4692b94c6250c0a468aaf6d7290c1257b2b94c2f5061e097431294b10e7e57b415a8272abdb57b418288e8abdb0bd4af692451056456ab93c3f329195c969758a8cae47177c24757218b6226baaf2c5b12379468e12e830f2bca1a548d1934cae3f06fc11a571d8c8216e4289421b847e086ab6fc089074e0f52a5ec1c329795b2eb6596a8a69b57949a651a3902215548ae91a2a95b16e4a5642dd84ba0b72b2ec5272cb947ceb6f91f2a4b7169492d56518b6e18ecb28571b838250f2b8cc73f04e15c5eb1b8516a83b157ca0e57158b021a4aa0ed41d07ae0e3c2045401a802205ab89c51d0b161f1a3afc1b70ebd58661ce85c526aa0f723cad6190f29524e0e39492a78b1d5c37193c505a95c4617e934cae1f0e5c201570d8b4a4d9aa60c4ad29815c2e0d28184ae130594280515f8ab6155c8af8814ae0f0ad483c41e3861a0974079965683b307640f187dcae0b187c9094407880e472ab81c5a523955c0626a853f19315bfe12d8276adfb038415347c7829a4f5c3e38276adf7096c0db814d05b6545ea8b8276adf30c54a4a5425862616cc0dc9424adef1064a0456f58b0a160c48c56f385b65bc68ae87c0addf03cc34293c72cae1d64a948490addb533c2b695a6acfb0e84b3e46c989621b22b75c59723195ba62b78204adcf16cc87c56e582ee0aa224fc0f70756127ab71c1772c595b862d886aaaccf1334b3356df8ade47fa281c5ab0a052c4e2938b12abcf0be4af3539584b64e54a3b56dd8afe1f72b14c1592c4658a2aa5c1a12a955b6e18893cca26b0c4489a56d995862b8c1f48b1aadaf03e498c56d5895a449ab69c13d0c015b46130801aad9f569c2b696a8ad9b42d485e864b20d55b2e2b696c8ad5f18f4300517bad5e45ecb5456c9883212b424f56c78d4e1594ad356c58b76533e31e94cead873ccc71e811b1b315b062f986ccad7f206c97856bd8db21a8ab5dc0f3279e122ab5cd1330a19539e07c94e6ad6f17b412b86a705ea0b52b5ac407251d52c63ac88252961579eaf38804849b068412656b38d1216ec90340fb81f64732b58c3a52b4d5abe31e84ad0d911fbe02a87eead5b1a242dd9178ad57377408d8e90a25703e489556a9895a483ab53cdb91cda046c7b656a5828e185c9c15049897e4122b51d63729e15a8618195a8ad3f070ca70530f86464c3aa51c62529455a762db85108fcb1f94ade569b8b2613d2b4cc63d08bd5a5e1d283d4ad2b1dec1df5693899a16b41d087dcad231d0c40e568f8ab2178416a549382f2524ab46c7af0a610d1e26e8346ad170e0c37656898a320cfc27756878c6a1442b42c5ed0be619e2b41c5952ba15a061ce87dcacff1c840b5567d8b6a1f72b3dc5190a1159e601880330a2d59de2bc8202aceb0c049bb45018b4614843108500a98318f4a60567381f2126aa71c5210c42193a9f0c25f06424f84a71562186425882b38c7bf0b8d59be2d385c6828b09840a2566d80324a82b35c3e92b7959a620c8600accf16b48f1435380320d4cb0d56658b4e597ab0ac5092c2a44a2b31cd03076a33fa94fc585029a149ca4384e10bba4a7ab30c57f0a4e1712b2fc3e90b895976a419489a9121712b2dc1a3046154a62ab927ca73715fc29395292a8d086639887db0432171c0b1939aacb316dc31d8512acaf1a143d387ad24fa49142ac82dcacab0d7c98a912caca7515429f51278b760c94893565182c6144ab27c5830afe2b2aa15d42b0dd159360638090ac97046c6d74da59e9e)) (q (ReplayFast.packedGroup 6 0x6acab8839907b1608e26c84d7304560be2b085e90d3d5676076959cb05b15842f4810f0d4d2bee57d8c8cb0572f9c60881dd16a160a60d2879eb04f134c26a982580aa014c2a147178bf617a4215414f857a1c5c0a758238a1e479ac10c10702221e1ac0fc5c31821607636b8674b037030412998198bde17f411382250551605e26984d903e260560d3815a95fb2bf4646553b979254ec5d85813854208da952c25b0c1e06dc0a692c5254a09c2c08cbe109ba3152c07c67707324a5ac06c5ef09a613542f4853f034a602e33b98098732150ac03c3950811499e2699266b00b0e7c1d08a3ca4cf104c30d94088a0711941ae8502a3bb0e5493351d18b024772281d23523a2140ac01c951047e240ac00cf9b2232130488757e388265f8abffc4130c325022bfec4bf097a4422bfdc47f0ce54556b689154aff315043e8912ca5e31634302852129864bc2bfbc5e70bd611a287ed10b1bbe0f6c87e57f5a22644041ed8de6afe743cc88990110d9e13e42a39110afe310649ae57ef8c7a1064234572989465ca4bf6d1d90dc65fae96185d52fad5fa61538264a93f0e74a4f57e78b625db2b3cc5b70c7659e27c0c11b1f020f6c7c54469805e00cc234562b8be658aabf2c64504c21802bf1c61528115f8631c880eafbf10cc74d56c9850205aaac7c0332b1d584e2cd86a6a99f03e489e421da45a584c10e5287ad9215b4a6751ad87ce129c88747f187421fc494391acafbb209439f825b05ee183cbedc14d04ed5f66075870ca27316ac0db859122715c462c79710afaf12949785393861a4e4abeac3a12eaa4b8c1f157d3822e36eabe8c38906d55f3e31491bca35b18b48d657cda3ce1a2c24c849d07520eac25b96d10c7e1802b6ec4cb2db95f2e04483d6a3c3132c2c391e125511b9e37382da879313943b7881725510b660dc82d887830f242a683c0a847135426985448d5b1ab4be585d728455f2e8de85d10d595f262c086948673145c28983392b0d5f1e2c986daaf8b5d0c36d57c38c36134c31f86890ace06fc0e582510c02586c1aa96d0af8306c416457bf8356056a0e6c263039a0bca7aacdab1eaa046c72d57bd9cc6046c6d957bba3da093a8d6c5ad23594e0e34e93830b8d5ee60a68ce8af6f069415357b586aa586ab34c68b2cd15ece18a91bc84eb09d44f357918a2e5e4428957b19ae6049c70957af8a4e147454a579d9b52396408d8f52a4df00a493753c78d0a4f1a245c0f32776178c2455243881e03cc24851b38b3a46ca3fac2fb0fea490c95453c781e60e84bce875b0f524f1c2f18490a967188c1af85ad29655eb67cd86bd1f2d49d63119274acbf169cb2f57ab8af20f42bd4c4b7092d0936060822504995e9e1898319139d5e9618d89d8a9671474a59565f8a4e597a2c4c39d0b115e8e869811f1bbd5e868d886b085b30c4416c579f8f521232a0bc6b10d5e1554a0b579d837259f2b2bd65709215e6e41393caaf33162c3ee47178e2e1d3a3cac79508795e5e2d286b0af2b146c89656558c5a5952bc9c51b0e65468e31591a287c316a404c821b07da0f82bc8c38d03561522280c5810a025314349578f872a1d4204fc0bf013d25c62d385a912e15e3653c852714e52c86290851b16415e2e30a8676af13047c6f1578787160daabc2c6370cf1470eab591c3020e0adabc1c5992be204441eb57818f72183437192f2aeff0d44b04546d8b4a51b4909577d8c1a4b82bbdc47f09615de603a80fcaeef032c12a577580de03f2bb9c19d0e195dc61cb957eaedf379c08d8e9aaedb187c355576b829a3c72bb4c4a326c95d9e0a18264aecb104c23f8462aec7175434957618c661b32bafc75507c549be0c5926eaeb7184434f5753826a555ab9fc47f085550ce0638254a1271a0c97b840f264509d68498aa704ea285431283030dde2a4c303973f2e8624445509753290d44ae895973ca127191c13d82c72e7e5d6c34786470daa50cc849575baeb62444302973f1342096417e9149102e1cfc1388147029a452c549575d896a4482badc275142a070c18087e7028e181445186252e7e5d64549948715415d662ce81c306021f9c047835902aa47541eb5757865e4f9ab5fc7ab2d7d5d56207928eaea31f6c3ad574b85ee2682a00c39f0fb909d6139825d04ea1814b9f974f13422a84a0095a484eb09ccb9f97512e9624444d08aa704ea2a4a401d1bb29f2144a13ac1b705ee200c30481b705ee0974312864f0a3246ec0a382750eb2207aba5c2732e7e1894303974b290e2444ba9c14d13415d461399743154d5d3e17c89a0a34b0c548d2570189a65c021a3c37f068d45e6345917886a716541a945038c4e140ab27c5812c9d5836130960ca7af162c9eb4f1587323c525bbc13d16ed5cf618180f905e217b4b9e88208dc300a4370445d81d21172ba6c3970a92014c205480390061d5c40f574b84e62a82ba4c58307e61dec3ed974503be173aba3c0530a915d161cf84a107895d0e18296a58b3644c2af4d5e925dd520632386d8a637162c28e93d729024c6a329c73f0f8a09c4b528652ae83157c907573f856a2682b4ec63b2d3915663d387ad24fa49142ac82da827f04fc0c351f38d1647ca3f2c39d0fc956f61f395bcae7b159435357318fb65c1aa57c527297252bcb8357298f72130ab83c5a707da1712399c5a30b89) (q (ReplayFast.packedGroup 6 0x1641c3986f06ae13545e283b9148d28ae5d98bc90bde17a4235864b0cf228aa4e6d51b17662f244e685ef09a613642f484252fa22f0c33c864b14565034c0b8112945754ec54e49cdaa36134c26c89cd144b074c0af49cd9766109423b4985816648aa23bc4d309ae0e3c1ad83af079e2ccc5e1838501de192cbe88b972442017c04186f924f611dc21684b1178d1bfe04d86ff17951bee37d879c9247134c26c81d32f7e61320b6c39302d9231e26a89cd138505b62b884d30ac2135c0b648bf89aa00b40188b6916e62dc45ad84f9118d1bfeabd8b7482db0d6c08583d48137238404d86ff02d920f62bf965c8dff2384049883d0dfd215663a83db18c920f647083cf01266224470842509aa463c1e7892310b617ec2f784650126134c26c9835021a013c45f953d02ba215441e814d17c5248e21284d5231e17ec2f784650ae203fc24e84b082db13548c78bbf07b62f0426984d7071e0d6c1d783cf1666565437c927b079e2ccc054801d071e134c26c842517860ddc0b68b7b08665754074818908ee05743238bad2846065c5e4416d8e422ccc054801d0126134c26c802f304254f406f815f02da09ec5d68bc90e02604c5d88baf0326084cac9409b91c2135404d8923231e2efa493c5710ac20f52491c8e117b2024c4918b8b005e60d2491c12101fe2e8a476c0330f0d0e46574892705f6289204dc09311c20e4404d92570dfd1c0626984d5252d0ff61bb95ca8137134c26a84d717820e3c1e7835b16660ebc00e805d015201fc37c86f50e02026c10583fd30522ebc109929717610ff65e4816d084a2f0a0b6c3790e420094ae68bb32a362eb40cb95d516f6037cacf827b052e2ee40b68bae87230e445e283fd11c122c617d869a87fb024c1f286fe8723024c1f2837511c20ff41c886ff82161bfa3c4c98513620bec47646ff8ae2134c2b084d707aa0d6c028983487232e5c08280af07ca15c4269856109ae0f54599835b00ba0ee403f83910dfe2f0c3c784bb07f50ff62b883e50bf6158426c84d701e212745f783fd094e128c55488b12dbe006a1fecbef097617ec2b880f1093a0f94269856109b217a41fe8ad915b64dbc3538923135a057c0a68bad17be043cc2c43fd97de12ec2fd857101e212741f28375015e158426c84d709421e241fe8a2b07aa5b7c55688bb00352ab62b085e902221a9a515c4d309aa135c1ad8aaf155a2ad41c9851b30bd1e2603280f1012602bc3c49279024a01fc0798c3114562d045a6958d16a128ae2b985fd021e60b41788a2a986361dc5e18bc7089212c25f7c09317de135c26983af06b601446189821306a2eda618c5fb0ae203c424e85730bfa15842f482f505e21a9c6188a2b01e62b6a618c4a514420be44d64bef8bf615c4078849d06ea15cc2fe8bef05ea0bc450180f314a52fbe057806507f61e2493c807f17de2edcabc8b3e97df04440868b3297b313548c74bbd9932607c63c4ba18b5653721e7c4d309ae0e3c1e74b89805e1e325b3c66b0a7d2d0e1c5983891c31c5c4708c5708922e245d08b4300622fbc027805111c2315c62a931f18a215c42fd856109aa17a407f810d093a1a9c463847f09f2508c62c4b4391c231542b085e9304611f48e697cb16ce2ef4085810d306a2d0ca9e8c310d4e57045ec8c53310f248448b891896cf238462b844916ce2e22c0ad519150923860708b8911c2479c07f8ba196ce2ef2470c4b118ad231e46388d1094623825b3c11502362e84be88b66aa33134c26a95188e47039c1409887057e1c8c3a757d1805a550a601c4d509ae5f425ecc1e103be2f64c0a8c02844b0684112879eb1370774c4cc05f016601f2c4bc05d00f962561139320b127082c984589187720212c47c0a7014156e626a84d72b7162361139260b11700a40c886e8b0b70dc4c2d9530b11303fc0178786b10f063c1408166b10b29cc0a68902b107309c5f2826d1889604e2b4857330ea604cc145881815602dc5ae58478ae61584c23580d8bde17a4c068674b0ff147428d8a9cb0ef61dc08a811716a561f60ee8734b0f70a0c5c1580f8bde134c26a85e9301e19d2c3cc4d509b206840c1587796f604845ab587589aa13640d2818296ff2dfc5ca84f9171561c6c388c5cb0df61bc5df5413a8260e141c18c6aa827504c642587386f20ddc642587198ea13e45f9586f975e13e45e44bfb97f63262c36c5870c1656ac9b2586b98a213745ed4bfb97f613e46335869877a48aac33c1ad2c61619633782c698b7326462d84dd17cd618e13a8aa4b06f15cc2fe9836b0c3285418589e6ade34f5cb789494b0bf32342b0913118ea12fc0868bc8b0b30e44c2c585d8732616e0d79422b02b134c26c981498a72d0c1dc8c52b0b315c4269856109ae0f541ad58579762076c5db5855954e614eba78a14b0a32cfc61883b7186d613e5ca8115175561365998bb103ba2eb2c25cb7916aa046c5cb5849834a06025cdcb99173607745985847810e081ac22c3992845610e11a832c98032f5460081dd167d61066058be103ba2d2a5fecbfd17a2077459d583f832a06645e7583d87421232c1dcbeb09f230721e7c3cf06b560e626a84d7089a0daa5e6cbcd09ba2fba94ec2fd253960deadf82f0a84f17bc2fe84d509b20aac3fe9426b06b042c07f8786b067007c0ca870caf9715c42b097cab063) (ReplayFast.packedGroup 6 0x3b437f959f023e313a04ec02f0ad2062494d879f00b20a84067809c8f3b231c5a78b4916962cd407684bd1245147e4708169071e134c26b835b079e15cc26c851f01261e740af92b3304250823cec09b01561354470838f2a22492446988cf2a2a0f3c463879d169e2d245a58b2f168a2cd425e84331247065c22a479d91c20f3c463809b0156134c26b838f06b60ebc2b484d509b2565437c86ed03124a6c3cf80310306006c02c80cf013a046cc1f82911705147e26a88e102d20e3ca889249079e026c26984d90f3a5f44083851f119754f40af479d813623841e7838f09aa544492488d30f3a134c465851f25661e1a465c09b0162007426a88e1071e5444924951509a6135c1ad83af079e136401680c30036016402d818911951e765968b2f2fa21e7248dc0b701622ce2465c8cf1195234ec398c5f070a3192467c0ed01ca2e32465c6e924f201fc597879d822a2cc228fc8c72a2a2dcc5b78b7116b22cb45a98b69070a03b425e8197016205b6219845482d3026c0b6885b11c21e2423d94132a02246c0b48b73190a2f94606802501da007c0c9870c82d3246c470878908f605b43ce809b10b6504ca8084d309aa546446588cd02d20e1c49188cf16322c54469851f130a268c9f98bda93470f6c1af959d16dd261662e8c6b06be5672467c85b130a31ac5ee80ed003e233a4c2c5c316ba0f6c602492389a6135456e8adf0a362b8248dc09b2a02221c470878908f605b43ce816900aa09523cec57109a6135c9ac835b00a26084c2391cc82db23843c4847b013654042b084d5005a2f640b48055239a019cb6f879d044a0954540816d11db00ac0148bf08f3b15cc269856109aa080c3ce8a4311da2a04541851b14fd23b663a83b9169d22fe9428a868f3b134c6378be115f64fca23bc315282d05b60b688e117b200b43c4847b2826026ca8091cd00ce231c8a18225253661c4a0880b901da49aa0b6c16d11c200b40b486472a4105b6470878908f6026ca8085ef0bd219e423b816d18522a123c4c057009e05a223dc4d309b2057223bc09b10b61bfca09950111c211dc5b98b5f16b2067400f870d0056008c5b4838702d111de04d885b0dfe504ca808025117e1e2423b8ba717562e640ce801f24361e7423d4477a826026c37f885b2a0222fc3c48477004a041c0829883118e5dca3c4c025183e308c6138b9d17a2065c082801f0dd22cec93c95988dff03b40758c2088ef009404d885b0bd2504ca8088e10ae215cc269856109ae22fc23b8107020a1a9c10383d506b601441c398232b7e231c37f878910aa233e0cb870c8f1315842f486a713461e244d889ad094a30f237fcbdd17b61bfc5ea48c7803e007459a48bf822e026a3cfc1890f3e4a6a23bc02517562e7423b8b99033a007c90d874f057a09ec08d80df16f1216e05c8b6c8dff0f6c3c4416dafa22384016816900ae2f64c11809b0bde17f426a84d90dfe05b40c08183045a0aaa0b6d84f0bde17f415685fb08ca17a433c84d302da22fc57c8af70a3a27c20b6c5ef0bd219e42fd846502da216cac685ef0bd219e426a88ed118e233c15a899891db2facc3d8c1a919f135454b88c7a8222dfc219827f189522fe2f785fd055a17a433c89e308ee22fc3258c1d08662e0a45fc115171905b60b68af915ee0ad4c1d46ffafa2026c01684d709b2238400d806700b605a402b84d302ba0d5c02a8bd93046037c070827b085a22fc150981b085a17bc2f486792a02028c10586ff118e02e4467878b07722d145a48b3b166a2cdc077801f2ea51e2e269878b30fe291245fc27b09b2134c0ae85ef0bd219e4a09809b2a0215cc2fe84d505e60aa411281812286082c37f88c7119e22fc3c5987f12362aec50d80f31735233e2f785e90cf231fc57d8a9c918f2d1c6038bdd033661f245fc0b907722d145a48b3b166a00ac077819d0c96007c8c8478b89a613545668acf0a4e2b1237fcc85181a2d3c5f2945730f905a6269856109ae0d6cb6f91cc813705a4abd809a88ef2e9c5d5864b173905b626a89c3118e61fc29389c8813705b40b4809b0ac217a408680ff23ce042c353983511da22fa0b6c16902da233cc1a416d91c205a40b68169017e23841c9840882d31bfc04d88e116ae134c26b816907260d6c01685710ac2136423b93a707a911de26b84d302d210945e1839306b60ebc26a83cf231e45bc3808b330a862efc5d98bb112460624015837701de26120b4c02d0f160e3c06181692bc210945e184d5231e05a4112986f139a2eb45e485ef09a617a45d986790c9611dc58e814d139505a61e78b33176202cc4e6984d179213548c784d309ae0e3c1ad83af01862eb40cb84252fa211dc5cb8bb300be01fc8be86f9175e61bc390813502d2082c972478b979227345d68197003e00b42b9856109aa13645e08383084a2f0c5548bb12a7628ac05d878b2baa2dec8e68067309a080c4998aad034654e2556c4d30ac2135cc3783872dbe0d6a3c5c0bb084a2f0c016878b178a12ec1ff91cd0772019c5994aa9978200b426c84d7155202d45564aa9939a0894060802d09b2135c5548aada74e2cca554cbaf005210945e18bc917820e0c5d68197003e2aa490d879d155a2ecc23d84bb17892ab65e48bad175e007c5548135035a01641c38bbf2aae09ec1624aa9884a2f0c0778bb3035a))))) (q (q (q (ReplayFast.packedGroup 6 0xccc14a4b758c7219e25b7c4130c6e4a4a5b6c05500a6151a3e8c4ff0fa20f725b3c0ff2ad50aae15393c905552d961ca944a96bf0dec1c190da96bb15fc311846d295d2d6e311846d29712d662d387db0eaa0fa4b0c42858f8a4a0431282b52bea0a1428c965096af0e742d383dc96ab18dc30a97fa8f6f0fcc97b91fb0f6e5caa5a9c585036a08fc0f24b4985ee096c0a6860f102e1cfc13b45f98bf249549034aaf84b20ad45574a2381ca03ac69c408b8b3a07140458202903b0fcc1f48a22891f1d7492287ab103a123c2a68698968b07241194b4183fe081409d815c96770164af081af0ce901de06780772bc219d259cc021076e0dec9944b378abe15bc1034b3582363272598c099165f0c446de4b2d847e57fa57dc60d2e292be62c096da95ef0c040ff4ae98a32596256fc11f024e381256dc40f091d2b6631f832125292b3ea4a814d22ba48c2566d03319fa07847d84abb8c661b3c3088ab58d8e157c34f4aaf8c1e4ee2556c3b920792aa612d9424945714646b64a1b894e0fcc88746ad85f61ab24fec39b07ad27c612c88e0939b484c8d897149397169418d93669387184c2794477a2ba44cc23b49b1904e1f6cb8c49ad8c164bca4d1c5a50b025372138c2b504b209c24c2d7e723624e2a46fc8df2281248e2ed921292370fcca6148e1899649fa469c1df1f591e8e3d192f6919f103c2c0949c918f160434c448ba47a156c245485b8b1a4c323fec1211c2d1f5e75394031c151f1e78c8f8f09ba3dda38dc59d04050d1e18a825b05f24d32040c0b303ba574c38d87150ec61be41a3800701011e7e0d2838d28891e761c3973a8f33084c122478992ba1e1618a89488dfb107c213860082eb192c0ba46d380821b4c085810504a661dc5cb46d381360cfc2fd85e908561e1437e80b500821b4c5e04785814e601a3a6c5710ac20f5a38bc79908e91c0604d833f0e2d1bfe1c583688dfb010459986d3814e04c2020c0b1008202ac596802d2a86010405886fd01562cb41128b372a5e1bfc5a795b9168a13e42b985fd09aa2cc43808b3f05e2283416986d316811c0602080b10dfa02ac5968225166e54bc37f8b4f2b722d1427c809b09a61354c0b8b3509ba2a2a369c22725c90106020885b04a700b403391cc8083136437e80ab09aa1c0402087fd16ca094c5c4811916a9094e5b2811d16a5010605587010e9a56e45b4809b0dfa1bfc5b984d909a650345ac84dd008601040538b5b09f21e1412985310fae1c4cc3381d32ba5094e0d685690ae6191c5ba986704a60b1c9b7823b064a1b4a3c2cb6f16e617bc26984d50bd219e45af864b16391d3605587012b722da404d86fd0dfe2dcc26c84d3281a2d6426e80a709aa0e543c28b530e9a2d6c27c88db2bc2509c5af828113f91e161ca809b01561c04adc8b6906661bf437f8b7309b2134ca068b5909ba010c053802f2bc201645af81a116b613e43c2876d06911e1609a804300821c9438c87af02d6553c15a85308e9b00c4c3c95e1284d1cee04d833f30d613e45e6470180ce48cc37e46ff872e1c0237ec91b2852620237dc4d309aa2d9a37bc0b7025d026e47084250135147e1ba921a88bf134c26c9527281a4a6a1e7c0c131290aa6ac086e882e3066c0c9819917ca546c61341698ad215cc26a84d9034606040c1917d0522033c9a4409d8c1e1f1a04dc8e109a6135404e839301360f3c3c485428137027447094fb0726026c4638701123605a41548c0918162f3c07684bd08be61d40b8818b17d1117e47086fd08bd05c61c9870118121354c3a80df17d254445c08029249205c4602445f91c20e4c26984d706b61c0404d891b075e1364aa0801b00b61bdc03f42a982d2026c04e88e10726158426984d706b615c41ea870112360ebc26c845f055200bc06f801b00b601fc37c92790e9a1c2c37e86ff04f61bec28f46fd8726134c26a931c8df709ec26984d50a7e191c094812f057e544a28fc4d309aa147c61082bf0c8e14fa154c8e1013a0e4c26984d706b653ec22f816901361c0448d88c7075e1354a8888cf24920aa45c68bdf03ba021437e873b048a046c08a820b304e2dbc9908ba68a3f13548b78c8688bf134c26a81890a850aa6a8a82a903ba2f845be8bdb097a05c2154d515245602141bb927918c21c2c25e812e82d3026c04e8b49169612f40b4417186ee05b20b4c8e107261c0459c94fb166a064c463809b01da23841c98701123613548c78b4500560ddc386409d813623840b4838f079e147c017809d01be05c405380b7016201645968b39035a6064972417191c205a41e7838f0a3e037c13d84d709b200bc00d805b09a60d6c1d7809b09aa05c402280ed0dfe2d24a8d8297231e01fc5ef8bf528221be409a967e82e323840b483cf071e147c06f809d09ae1364017801b00b6608c269835b075e026c22f81712fa22dcc5b78b71165a03841c284bd00fe10b437d847482e32384017838f079e17bc2b485730bfa1e1c061805925ca05c415481ad0465117e06f802f11c20f3c2f785fb09aa09ec14982a10f0a1e1c8c780e108be4b9419284b48f0b5f445b98b6f165a2d7ca968385003a192c3c2409d91c205a41c784d709b2147c017801b09a60d6c1d783cf0136135404998212a7a037c0af80e1085a02743ce918f11a51e7646380ab004a1e74aca86f90dda) (ReplayFast.packedGroup 6 0x1f023bfc8830efe226c2c98c6b11421b3cbad4c6b912631fcb8143c1803a00841e0477f910631ac3bf887c98ff31fc43a4c9d905a321c642886e990f4bcc306884a98ff209c3aa88250a8231fc437477f905a1dfc43783a5190b0d64a3f4c7fa35e5244896477f8042163425388752b7a1dfc2a04c6b910631ac43783c723324bda635c4a3105a14ee00e802125de0d6429e853b18d6346a1e3c58d078d13962c384e498d7023402c4c5f8c6619da62cccc31a5a10cc6914c5783520b1262ac3ab2af9138e2bf84e298a70074010839d0b060fa41e14c51803e0084c3643c7803a00841cf84a5078d313e00f82f92dfd138e00f80210a36138a1e0c3f30781139630584e49897280417c898c82db03a40b64aad98962ab482583b7207d2ab61de8aac989733dc67a83b519e130c60ef81db19cd30a60738844984334340ee8fca983b1a24b574c1b830a4e140d2867a8fef132c30782590fed302620d841906dd3016bd097c897eb16ec2db818097e30e549234befa56e049c08f8e1a8a3f00ac28f43fd80560ff2391c18f0e452fa633f91e097bf17fcb154bd9803e49ba5e8c57f2cbd2f3e30394b2813b162c04e4b5787d22d5a3dbc4a10f6d1e1618e8784979b0bdc95248b18b1e22c25e1c02f30410ce62b6833897731364bf24ba78b625eca5d1c5ad2ca91406302850090d70bdc43549718b4a25c25c9c413174d2ce625697ee935b0c44b7748dd8b2a47ca461c6092e2522de2b6941c916b182494f48ad8162559a436c67f2d0121ae30796fa90d31834af348618d0659f242fd6d522f5214e30494a290a3181ca4348458042558241fc0312a7d20ee2c1966a90730edcae486f900fe00040038b3890635554a1d451f8172147a417cf9f21ae047c6f342d58dc61d5c12d94770a9e0b52410d141151903ee07d91e6900b03e441047f58c22470233ec6110d4d0eee74b81211bc50b2608b8d4684e7045474b41f981e64f3c91e415b85ea4692084c3030ddd008e01188a2812b12dca174023910e056c04a867d04e60fb40118831074a56b4078937501f2238c46e886d0fea20fa04ac0230212025209bc11f024e3842084c67d074a56b4418802f02121b4420a935d174e12da084ce8d023603fc7c8409584e619f4009802d00a2374c6eb84b7083202546e0835b10622e9c36840958cfa00b46e984b708320cfc0119153020a0f4a011c873110e056c2d882730d0219f40198031002600b402883af07ce0e741ad82c900464b046e98dc91b222dac6e087810eaa12dc1dd833306e644dc413842d026e4e849e5923506c251640b7402387ce0b2425383af009a00cc0188023001e00bc04a88051c6639fc73b8021077a0dcc65d809103a62eac708812b022e37dc08487991c8207e4898889e8f3306349888798900b0f9c16484a7075e16c4026811b024e47d441388290eaa1b94a5d84c908d610cc4028839105e0ef40988f76907301340078838905f01340988cda900b2e4c46142c9805a00bc417415b84e6221c33e804d001e004c02888b50592209c41492910dca201445d8831114a0d6c0ad8839ae8602420adc8b50022013c41c974302b620ec429814d22820ef41da8ce6907301344228851026220e2428c8b50022013cba1815b10760edcbdc8852908b00b40178e871ba2046c2634839805a00bc7bc8dc3023639e2418c67d074a1664ad69697021257c2402c2c910461b8c4d688a5082a4884078937326ea21ac41d87f5862a1fd2139c8870cfa201413988530c1a0b2441186e325e64524452937510750b2601993d5279648d445b886122522112139c887100a19f42d88bc3106221443068273097612fc164841917722e9c456861f2fce0d1c41288690f8a499c32882b510bd0b2602684b7173909ce4188887009a09cc25b8ba302623e32139c8050cfa2f0c44388510c1a16c4017804f08322ee45d388ad0c3e5f9c1a3882710d21d5407c92672b5a0b2442f839b056a0f7c7278419006600bc08d812723ea208c41486e30dca132423584650be619148a48bb904e65b5c41c48319786201433e8b99096e20c4428cbb910a120c64398419005a00bc2ca969722a64dd407c8109020236b417e82f910612f0e4438805005a00bc25383e7105f3a1c6e8804d006604c47c0427390d2217c1398ba71159201640286ef113d201643b889f05ea19f41818867109e185c026804f062a096c8fa88230eae2014a4a82d705aa03c40d995ad0ada4dc4417825525952e760988b9c97730e948e74ba7806600bc23f863708c90fae1ce83eb012a0f7a5c9c419006600bc9a785e708c922ce2198dda8cfb12d44518ba7118a22cc5c983a117562e745dc91f5104a208c3e291d90cfa00cc017811b177f3a041ed8e888cfb23140198031001e00b40178d931a9204546ae849101fa10342ea85db081e22f4bfb84610cfa50242358a85271a218a5dcc02d005e047c08e8d48975701340984ba3805a00bc5d14ba7809a04c443b802d005e2e645ce8ba3897e374c08d8e88973b00cc0168f8d1aee0f6c7c14b9b89763e325ccc033005a43f22a2c39306b215125cbd2f725c615025c6c29d0c012e2ea91813097135554a2080de97030f5c1ea838f16ff030c20444378b62103c1d094b1086e12ec1ee42a9803a0aa25bec33306e60d225bcc37b004202e407586e8852b)) (q (ReplayFast.packedGroup 6 0x19bc36d53b99d3a046c6f453b383be625a9d8c11b1d3139c608d811f1ce14e9e0669806a74b045472753a1920a08fc4a95395814e1022001c02105821d2c3a7871d0006486a9c6c22d291d4dc61c29536a6cf08b40908d78a69b1b6c36c95a322614d263e5895ca63b165c30984eea1d70e2c22684829ff30dec7fc4d319a6243ac782805f1ff30ccca2846d58d7a1b523c3c0df05420a748c3810b249a00bc09880ff017e1e1c37e868d0ad615dc34498429fdb00a40128d649fcf3fb47f3819b031a3fe27f3cfed1fce06448104fed831e06740cc8feca6233fec0c69022a61b06440ce8f209ccb3cb40c78f5080bb009465b8e651ce239a402e819d2b0a49e45bc53038af61254bbc52e381d660ca965c19d2d1534460888d3a9953047408d8d11079e32a284ad01f210e170c84a4947863a0c6c4a34ab3953a0fcc1f68ab29d4f4ec4bb642b985720a1c07486509be744a4afd93430032586a6a9cdf31d4e046c6a952b7a56e049408c81231a694ade3eb8117022a34f25c6c44317191cc69528731022a3522952ceb10e6235da872c3f311f934aeabe977a9a4334ac8728d31076a348294fc6cf0c224a5608686a2a1cb0edc1dc90ea9a57439469583bd221d33b60ca81991f6130861bd8838959b2b346768c20a52741447ee908b0e4242c293fc4a1276522260dc8888a4df0cfcade421d82ca0d7c10e52558b1e06d433f83a10b6a49543ee87a910324a3c2ea93a4a4ab177c2e994d0a48f1fb4b8349c7938e1222918c35509e548b62f985ed28fa19d20fcc4a1073e07e2903c5830fb61dec1df96610b891f8e50987e313c945fe8ea917ea3e70334bb84749837e134c2cb857a8bf317f42fc46ad836e1ab210ec0990b6a48b410e87490ab65d7a8eec02d23b9478689386d8a38304ec0ac51b18bda17fc21551a399ae077478b519d872e102243cd3f703920c942dd8878a33319fc9ca47fd8b7258f2398c1170ff9086e398821aa2df3544751811b1bd9450e00a8264a1fb05040c150db81ae4abc08a811b1ab5434e19d8cc306d53eb68ce85652af924961f989249d3f358c70081211d3d3e0e2af85169f031694b904f0b805e00c41534e978a362afa696c315292a4514bcb4d0b8062069402c4cf9827a057a567c25b05ee2b3a16ec1b705b930c66188d2c99d716a42d385a312d5234e68588d303b6078467c48d391a633aa359c0990d65237e17b88de92f725ec1f489669c1709740db8814924b0fa44924dc983c213744834a1dace213fa50cc6372ec9285e40e8a1d1471207640e8a1907da285a6b6ced31e02170c7854d2d9f8607746844ce58042007c00e8ce49a4718d429a880291bf096cb7894950a321d6c3ac867b25221cfc15988de998700641324c9d9bfa046c6ae453389ba0dfc2994c87826a1c8a63fc39f09421232635c60d05f2468a629c0f929a931460a1857a989f038c7464ab1864255b246ac1990e19204e26388130d31228620095cf2441225e28d93d691270e74b0b488fa99249d2444c5a923c5220e2c28683036a16a411f85cb0fd64764b91913690fb1a8c35285ed27fd0c7e2dc81c9063e05f49fb8879ac5a01bc11d48758c664944c0586748e67160c1f9873290df1634a4d92f68e43076c0b3c26d11d1001610880b1031a1cd412280050e6e1c840b34865835a06a40ff4833803a02cc90d42d585f20b52416c3e912991f2ebd38945061e25223e4ca49047e252a3e0c4d30c2618023bfc5550d5e1ac43d593e88efb165cae84779abc2596a21bc5550f2e492c1af84368aab20a435788290aaa1ac23a1c4132e7d1556314862b10524fc4bcb8743153a47bc54a875d0aaa16c43bc877d094218d426a8aed13da2b5c55886870c225a842cc8413144e5adc300477d8ef216c42aa862b0bba20a4bcb86a90eba12144f684b5102a434c18f8a268ef320a4bcb85b10b6625b23a1c8291036128c9f24077872a01da035c06b01211c1611f963e8a771a0ca0044e38b2a1a342bd917f039e0d4c00d43c7911e220c44b874310f21c143a1887911061df443e84e311360f1c437801f004261b44448613082611fc98143c789c6226c1e387790ef647ec40c97ea89c7224c271886f078231fc3bc888922661dfc97544e3912620b42cc975b0d9e228491a88272522138c29d88888efb1d0c43c86371106008404d84190efa226c308966904ae1f041d29153299a5764b1780f111420bd446a88648f8321d4441889307da0074437840118fe349444481110ddd1df643a801d00421df4437839d0b1a0f9c1e1877b1032321a3bec01f00425fc41d284ad114248d4c36882311121b8c64e47058c6e20b4447802101361c1444d84a3094e21f44378419101e0e9430a847f2afa10ac8c780f706a21194b6880de8e0b224c3be888925d61b3c4509235104e1dec3ed87c10a321f242c2870510651f26b8388748f8321d462992ef10dd1df64498611003a007c010857f09c61f243e5877d0e5e31acbad86a30b36166417a883310de07a41f9855b07851dfe367923511411d0e441877f111231443a184e311251d0e661886f0f821f2c89987431a46226c30584a310fa51cc4328c4f1095348e2cc975b11261b3cb8188a09987224c28d97f910e931464448c5110de224c63fc4e3294e0f02628cc5111361664bad8c6b91261b3c27188a1296e) (ReplayFast.packedGroup 6 0x2c3448d352bb60f9405783d307ea2164295814b0dc23932295cfb9032e42420a5c4bf076a269c55e852b02963eea42cc195033a38ac08d8d8687eb0f941e995db07ea216472b8cb51c9a26ce70e8e530772137425f8abc90b3339405c83e5004e0394370837b1072012c6708d051a0e1d8c26e966306991b8608d8da287eb33941f283d30172576c07586e107ea215e1bd8839198232c465e84dd097e0ed455e43f59a7e32e473e8e79004a0fd2370c0eb01721b841bd8839107f047408d8ca30d7a32aa38cc11516691b8601380eb07ca0f4c05c83f10dda5f6437c83f3097e346caca8dc2895312fc1f8870c88bf0dec05c84bf076a12a41fd8845157a2adc55f85a70c5a4c54bca43f5a5961be4acc40af80161a2469a8105018e07d4a6680af0312117ca1991a900b218040f685bb2c8e004441f82af864a0992057c0c72bb602bc1578d7d1c3a3ed47dc802501ca00841fa42af855e34e408b8dee855f007ca669659004e039415790db07eb02e41bd83f4855f41fc28f907c815f031ca6696592bb602bc1578e2b1c4e147e25f9544855f009c157851f1b0a045c75f451f817203ac1bd802107eb12fc38642af822a3ae2057c1f5018e02bc157826d1a22045c6f842af81d602e4157837b132a0fcc00142af938239e2057c01f004e02bc13682af1b5a0dec05c82bd897e4b8a157c1151dc502be01380eb2a6a02e428f83f72435002e3448d352bb60f9405780c11cca5334b2c800b07a60abc7a68cd31ea23c447a483b909ba57b455e42afabb6359467283e507a64604aed82af0dc20af41fa8caf10723832370cccd1e2e02d441c43f5804e0f941e9918104da0af466e86eb00961bb439287630df21b847ab810707e91b8641c83b5199e0d3466f851b28690fd666b95831d510af605a83f907ea337c66b84dd15790abe1f283d31ac60abc1fc83f5134d002e06083e52302576c088800b1e9a3d447888f211e923d1426e83b5069a1db438c954f2ba60bf4548400b857a039c00542bd87ca460470a8e1910ae5192005c06707ca4604aed82bd10ae009c42c8f1b1e3e3c5c7868021076a0a04aa283f90dc2002c994485980ce0f948c0826d1ec23c8c7ae8f57050204d426e83b528621d9c1a642bd87ca460450e82af1c3238047018e0d003e04d4c4584dd0e26054a157c027055e3c5c786959113790abe01383e52302007c157804b0e9e1d8c15e8f2d1e5635ac79340af8d1234d405789b310b235a60ca819d1e3d34d657f81a72da6562242ccd352bb626cc6b288589a6b009c69a49b387ca46047a68cd31ea226cc7888f4907721be426e93709acb0f941e980e71c2a32bc70c8e011c1a0ee426e8a4490b333941f28c9f2302012c37687630df2216466e8d651ad220e46664cdd99ba20e47bc4d699ad6359666b95991add358e1f283d31c2a32bc70c8e011c1a0ee426e89a8815f041406381f303ea3994a668d6510ae02bc6b48ea4815f3fb41f2918101ce358c0578e9f003e09b40258f611eba3d5c3b18d6b89ba0ed41a64d639ac609b46b54d659aca3a82a66c031034201626b2c3e5230228746b280e71c2a3864a32ce011c06383409a84dd076a054ca32834c9d433a947038d69824235a26b2cfed07ca460474f801f1aca1bac70c8e031c1a1c6426e954e9acb0abc3a782bd1aca04847504a1d87f226524e0c4bf132926f63a782bc93673d3466995991ad121667cc8d792b32337a42bce011c0e09b4704451f847a216442b89c1136601642c081890342486c28f9659070626f42d1862d143939960c494cd1cc907d60fa824f28660c1c2dd81a103920c8c11d553fa8ae1c32a9bd5371d92049c6f655399b3e3b4c0908e46aa6f04940908e3caa5f4dc437c552d9e86367c08d8e46aa4f3d0c08a8e46aa33130482a4bef97de36fc7b9811b1ce5544e1db958510721be429593718eca0d3269ac0251a694c360ce93709bf337e408e8eeca0a70fe405c8b131e81392e8298b1396262a1202ec11b023e01747254e65a61a39922e7c5cf0d7a45baa88c0e710715406297852b0a4a2c72945c02d251553560538c9f005a0162a66c03100b15326827837f207932fe0ce8b78996f32fc35e8cb6a96f4adc6a9811f023a34ca15ec28105792aae0908e4087df0fe41fa83ef1555328665080b1017233d2650ccd1016a3ce2054cca11ace02a46684c9fa96e327ca6454afa95e35c264fc0b5015e327aa64ccdb015235c2a5bc0b1017202ac65354b39d6a35ec0908e1aa95f04dc7b454a782363672a51cdd702363a32a4dd059097e4132983c02d017a01628b7c73122dd2c4e2908b12a0a72acc29395eca0934c1c8249052a60f130425e904a994302c40558ca08b9f4adc8b745cd8c164c1a2a5c5cf0a961732a43c4bf20a151fea3e8a1b09462902a3eca43094a29c219ac393066a1e7429a8368a8b3158c2ba83d4a8334aa43059418a88b1f2447e5425847e2562421c843047e20daa0ece591dc204846d454179e023e4408a8e8ca8272244443887310f65fe443b52d583964b5411a541187e60fa452a497b92be25ec4b1482da1ca08fc41687c8a81b19ac36d5403a852350a035c59f00d54396872890487e30fc41fb8a42a803046c6fb53ff816e02ec7c753f383ba02126a0c0251a814fa605680b3193d05b6013816ca7cb241c11f8954a793))) (q (q (ReplayFast.packedGroup 6 0x3914a898e3e87f30fe4a64476999e20aa4765472399a23cd470291812a223ce21a6c197069913be37c945e86d74e541e9434d89523e920a9c15320820dcc822415386fe0de481d406b814e102c65040438952076a001c00b0cae19bc240847f0cd61854323841f084a04140888003008601ac0a994490f65054e2e18e57022a3b7a035ce39022a3b1a021c6470c2a19ac23f84810cde195c367800b083e1094082811100061a241a684ef00860dac631806b0042054c1bf87691d15054e05b819901d6191c39181d3263a46340a98e3300521e64a014723869653e40a98df7022e350a0a9c0eb004e04548c882811d8501ae0a98e76808702dc0cc80eb2bb6010c1d7808f011a01ac391888b0e4210247ed488b881242ba391c8450e46222c71291771c45222e08a8ebd22ee3aea391c88b026501ae20489bc8087318c03590af1fb64434136804280d72874391806a943b397408a8ee4937b3f4439090a089df185434486e109de0dae977808f01120daa277c5c3016e066432383f10b9e0084277931d231a26f474a83b5138312fc52149bd81d6009c08a919105023b12277c68909de26ee67c815f10af136430044efa9f20d2c277855f0ace08d441646e18b8626ec04786e10e42215a4ddc6e110ae09b44d9c99507e6263242bce2b022a3b02370cee7022a39822e7ce7d022a3be21a6c00b020a0d32254c1892a0e3f9a1fcc37b070641021a6d4290b9d076e0ca819d1f5d03261bd870c80071a248c2800300ce3d2c7978f511e922ecc7a280c90c02102c977808f19f23c4426e814f83b6241a001c14f000651241a6436ba56633e48e68600869b384475581231ed21af47c6400387ca02ec2e191811f323d8470c8eb31ef60ed401380e700424644001827b050209fc1368f2d1ee23c7c9b3948e829f1a247028f4117623cd479e8f31004e039c300814f1e7245ac20592ef011e33e43708f0e829f3d0479a837f00420ed40a7804b108a4ca409987631e6e0cc4787834d06d604f426d85b729e9053e7988f41282a0fe4983814f033e5964aa292ef02ae0d2a0a7cf351e82576c78784dd04da26ea033cf2f0b863d42021c995133e129c4c6400b8cae19bc240866b0c2a002c033814f008612a421288570ea2235e7279069211241ec7db8d03210a009c07281e106fe065c058986890af041c3a88e4f211241ec7db8d03210a3b6401380e506fe065c05883bd055112a6240866f020a12a43d9d3a51db1053e3448425083e34d2021c06700161b3c32b866f090211fc33586150c8e107c21280430ea2053a0f6d14301f907ae19282a6829f3394aed80eb029e38947eb8ce71fa23f6c01380b106fe0674ab786e8829f0f4c344814f03425334a86860103d607b488690af1a52438c13683bd131907b60ca83d301d607b4391c26d131a265c4cf899509ba1c4625390de83d706840a08031020e07ac180824b04ca060414d97cd096251520f5c24f060e167c8fe91eb0961053e075965903d61c4474590af1a5207840a74711832a03ac38881ed9cba009c8558d09214202c442b41eb832a0f4c07582f5020e1c8c0e9830103d607b47438e771d1632ec719837f077a02c4014922a83db59640f68769822a3bfa0f6c02703a606541e9964f01d608f43d980b111ae07b4125876891af026c6378857877a04ca0f6c0b10d1207b430047b3822a331a0f6c11d01d61a243d982a721a607b23d9c257004e1af467585cb0fd61d5c808813528a63d9c9a88a0c8ed3074c344820b0b760924945805929aa08ec0089453064a2fcc9504723849e0c1c2cf85bb27ea072419185fd04765acc06092cc83db03ac8018d0f21820a0409a80b12aad010e33584252bb6107c033800b0d9e195c337848108fe18543238105022212a4021806b9c4a045475e4043818e5334021806b1cee3a2c3708e5c80d701ac08a8ba480d71a24300806b03d9053e0ca90af202609b40a741edaa56046c0f6471184da0abe4cc851b132d07b608a8d5680d707b406394cd0b760924b23930700b208ec00882ae808759640638689049e16ecb2381f31cba30dc857860100d60ebc02141f384da4a144cf4043804e065407580430266054e08a8ef68267007c26e837f11ad010e10580430156054c11382a721a6099409981f309ba0d344cb876d04da1c947ff90a528b6425a0f9c7232015054e6438d9080cf002c0338152829f0a040a741538d1218543358657083e109469a95db0902054c3a88f1882a71d447c78f8b1eee336c1e984dd077a2912033c66f090219ac06381f31cca53342128105022212a47088f8f1e323ddc26e8f4b1e5204d47ac845f050209b403394310e22054a254c0c70811087e34486012d6615ec10f81432fd1117e75581211ae102be01580291c61002e1f286cf0cae19bc240847f0cd618543238689083e109469a95db001602bc060928b299a0624b2c942907a63394254851f08be395c4d98cb488bf0dec05c802701ca20e4ac8804b1a0a1ecc3c7845e8a3f0f941e9907f19fe41f41dc84bf1d2e2af2254c3e507a6596405c95db01d612a442b851e895303ac67283e507a6596405c95db004e12a41bd883916f2012c3b4878f08be04546548cc88953009c67283e507a602e425490e9201a0e0c93b44a9804e03ac67280b909511b86136959a8a3f39e428f8e7c815f) (ReplayFast.packedGroup 6 0x547a1b5d3b11abd002e000800b058e548436d863f0d1218642418413022244c49a685610515002e00580010db60d3630c81112bb1082602b848280d33bf408a8e88801750a421280010016015402b8399072a1b6cba19301286602440b08069254a0444104433ba9f25ce48c642bf9aaa046c6fa400b820a000436d97430c32318c0058425057e0cc431d85b70906557c088850b2262159c11a873122de20b477e43318a8e14fc0d5969a857f000415f811109060b0631e934c857f4a9400086db084a4c04ba1861918c6002c34486b7083e044489885610c0233e4104cda50e6245bc3708efc80170824082800a826f350c09b8e688017002c952420980025f1410440c9804202e406440af804e02ba104c6b7286659340d781a1002e59641b4955f0905002e042800a82cf1f5c95b8d4f024e37aa0a9c0bb20a5021608a811d1de101ae942912e80174adc6a9811f1a65001e377940c80071bbc36d40018c8e1854335847f090219bc32b86cf0016000c212806b02a60fc41a683d3000e059c104800106fe395c08d8b7f1b4d00061e992ef075e1a2415f80011cae2e0c0048e1d083e021430040018042039400042bf804232d401380e52652211419883671a01082697783af20fe33fc726820902360b02104c0e5004e48ac15481df1dae041c833416787a64bbc1d783f101d608240b3884500020dfc15f833b06d62dfc6a5436b9ce21af49d8433b87a6046c5bf92ef0d12373417483d70b3a0dac6c38cf9231a596419d436b9bc207743908905121e36c4251830728e6240a15fccc1022a20fcae78cca8003572437c82bf00fe00043b442bf857e2dfc43842bf96fe20fa0b3d2ef02ce0afc1b58e7d0a460de429482c11cea2a2c04982e90b6e0f5c73d85670b3a1af411b93e486d70f4c08d82c116fe3712160c3d30a4614a454596592d3a463417483d70b3a241c9f281dd02e647746c042bf87a64bbc68f8d1b0a460de42948d1714fe2a4454582e9094616dc1eb8d1d14e6159c2ce86bd27ca228411b416781364bbc10480eb07a60ebc3448167057e39e416081d303ba388467c94fe85830ebc9158835110a2274b0484a310fd0afe0758027245620cc8c8858503ba1d3c06d82c114da299430695ab2291059e0b38cb8841333941b583c682cf045466295cf107d001e1e992ef075e054c34480071e922ecc6698f51083e18040048f11010b3c9401e400986fe1374a9793f2800f0f4c97783af02a61a240b380071f0a0dfc1748e1919be3e641eb859d00121d2c93c807f2b2a016c1048d788013011c97782c1057e0a0413f8f2d0012463435e8f1f285e0774c4289050946243a003c00716f632bc20f860109861d9437c808527e6074c67c8e0089870d14198833306ce383a254d5c909de1eca003c021004e039c42293292b920cc400386f900fe0d9c66c4167875e38347bd81671f0a148c29482e907ae167448391a315160dae8c6965882cf039c0138cd7003a48ac0e991a329f2059c8c8434d8c2a19ac337800b084a01ac1f884810006054c1b5834c87e3066c0c9819909523eea1b5c6cf0cae19bc23f866b0c2a191c1b583f106f60dfc1b98401090211fc30a8e8b1a5243d408d8dd50986014c3888fdb03ba44341de88fd03fe444408382e91a551c46ac4801906cd130e240847f22220ba497e8d2a87e326f4200888b0986026c023868907e2107c300811b1b821c4402989c1022a0afc77b874f020e1ce485098932859270613d828104fe402c85f8141045a05fa388c11b1b82045497e8ef68987347c2e18d1886d70dac26184010e2121c664d811f196d1c4638888711cae170c727487181d620e44e08871077a3a1a4e0c0eb10721ecc74347119976170c66044c388020394013802108d61c443d98839210a0394013921b0e9e1c348c882c101b6130c51f978114d91c463888d030b86341a388c0e5004e1c348c880db147e29b41f984a71a490dae1b58711137b39f42e184011ced1c4600e84010e22222e83d85c320fd1c4607280270e1a464406d8a3f14da0fcc388436b9972347c2e18d190f9a030c08d8ca4869b1094335834d080246021a6c66b0cde000c212806b0902054c005834d06d6019c70c85c308023842033d1851116039c03384011e95222e01388390f6610047c547b380421bb437c83bd2ac61da6003932886d7337c2e1840119b50d367bd85c308023dda0b3c2811e4d054e05380b7017602cc2048cda80d71094001800b0cae19bc240847f0cd6185420f806b06d60d341e992ef075e185434480430f661da40a98c0305d218041eb859d19f2222c1bf8cfb1c8a3ebc4de8107206207840b349bd822a3b42445ccf11c7e41047d48529120e07848138107022a3b2a3b4c6890f6603ac3b480212b92211437c888b26520cc4003807f06ce33ca445c027000201fc6594769813633c471f8601004e1da4915810703a6409c67c81e11f511ece6688f351c0a3d045d8802701ce0dfc099860124563c3c0e98cf880d71094001800b0cde1204335861500d61ecc1a6ccef1e5e406c71c9021203a007401380e506fe55bc1a686e88f671204005800300d61094337866b0c2a010c20083f88f3351f454343f9955a1c8c07583f90f321ecc01095c926521be4003807f19ee270467a47b3a07e270481e479987f2009c0008cb31c82)) (q (ReplayFast.packedGroup 6 0x5484a9182c72a3a0b349e4848322fa4c04b4e953b009e12b4a048c872eea1de202ec3d3244a20d435c86bd0d125484a91951d059a4f248be93012d3a54ec027869d190e4b540508778801b1c8c16040038002003400184012be21b6a001c00d02a61ae435a86bd001600043448427083e1094089883515160fbc001804302961b6c89885610aca159c300833d00ba00b4037801b04c6050459a823304724c8202ec6bd2d3a0af40898a8b00b9052e41a804325fe052a15ec5230ed243d41b990e282971af436d974307e25a740a5804900b9052eb4e8ce5057a1da4445405d87a6339402e95010296130c46b414b8a5621640a5851e80bb26a42e784ef00961bb43b1805d0df237446e088ad194d26a6445805d1445222e44589a90e1a017425f8d469117009c386805d023a12fc6dc450b823a046c6da43ef8016054c212800d02262a2c000883507a63dd4445800300865a7428583ee80070034000800291173ddc7c58cdb1e9638444458f4b032a3c62545c0a725fa327a4d4c02b1a8120e62e78f751efe3ddc7c58cdb1e96384419983bd0332039c99448339066046408a8e3c90673b2408e8dec8f8f26cc40e897b04b616a40dc85c72ea20b6a2e7c02b004e39fa1e3c4b100cf4b34abe400d82a61af400086db0c321a7421284f5008600341ca8409020e030c05e4043873220d4ae2400d801600340a980010d7a1b6c34e842507a6019c30c84f5020e20d4b4e8043057b20cc057c3c72a662a3a021c6db0c325a740218a8b0e460f4c3b48e4b0b9e20e4689811d198100360a980010db61a7430c800b0606109427a9743083e041c492847d02925774057800c82933d94b1840af87a620d405784ef0292026ca1386d330b661e46379515168e4a6c3d94149849e1ae435a86bd0292093405e40afad3a093c27a86b90d6a1af405c87691c9602f412680af0292309c64682bd17c905263448601054e087c8a185792c59003621283d32e8620d4b4e861909ea142c8c0810707de0f4c6728f8b19b63c647088f770f8e3aac7bf83bd004e241c02f80d306662df44d4814900190fbe1f78e4b1ef6337c70c95111ea12cd625680fc82a7054c59a8ba518050016865904f1a52404c6188004990f10041608c871e723e2c7c78cdb1e323ddc004c3bd0011321e725897b1ee23d041088f2c98070004163863f26992e9600098652a46449c051810701792cd600081532a3a5484a91917d2cb2002c21295db058e449c3448b3496bf109c20f828a966b547491282c72a4654849e484830c325d0c209828b300e54ec4e093a111a623ac63940438a7e010a58ec33f01360cdc9a343f181ca03ac65a8e1d1c9a395c6e48e4880870fc4a80804320412a2e54584ee80870fc40214a8b81ca03ac71c85c31cad248626a853f2a75222e07384a9877a12a243fc06f045a0292391c0b719410b0665080bb0166336a0a9c87f02a60eb40008723020e0b04ab4472390fe054c1d6800128aa14fc005888b2e8626f421283d300ce041c898934d0c7a08e41b592fd00710dae29f89c127424f941e388d280cf46041b587230b863ddc66d8e110166019a475cb130b86526a1d6d4550016000421283ad072a55a431e955f0d9a4b3c200855f07ad0eb600584250002515429f83d311165d0c4de892111d60eb24dec24f0b761b3431e8925847248e424148eb937a01a2469c8eb22210eb629f949b162624920a9c87f0016000434486b711161864ba18a8b02a60e642a4853f2b8a014c0d781a509aa4cfc209836522e210241d684252386041c1e981ed224e2c744e09803274220b4469910a963b3cfc4168f8c875b1a2400586b715165d0c35d81132ad6109434e83d3075a0f4c05192a5138220b403443ad8d12449c96a8265075a3142545c619060644c40898561083e0fd6173860082a7222c0a981072be210041fa48d38942234c47e48a1894251121fac6890d6e107c445861902a6041c89885610c0257c48e184252e86002c07e81ed00de449c14d824f1fce24844e083f51b4a22843908fd8943b030cc0349c187a62ab4a4d8a428e47461465087231e5d054e00086b71116186420f842507f2054cab4955f2bde5e0c20043f9acb245c4111c141053609920a9c00b084a222c1e9800110fe5d0c111892100d2054c1fc89bd8b86249678381151d310fe61e9901f03b60fe2490c36b1e7e170c7c6436ba3023d047bd8cdf1c324ffc0334223849e089c11196592f1e327c9528731057e0dac6d280691626540429180eb097e20e469748eb897e447a450d64b1cb9222e00086da910b186caed84f5267e157c9bd487f8c3600042128871af8e13d241fc94f12961edc4ac483587164b7a419ce8b023a432a21fc4d30c36576c21f933e8faf3c5499f84450a2d1da61ba8b5e8a4714a42968523163914ae2958195033a3f923a7c74f20e239a414090028e9f1d3c727827d1c651d3e13f82831fe91d2e13f82831fed1ce602981608b83170440e897b047e249449096db11d51c461a683688dc3159cbd5450b8a7e35a4a808f5089df03940758e4e855718fc15544c3832a3f6a1a6c4d72cd9002e082800a82cf50a405ed4b702cd002e00580bd300e000436d9743084a002c1a58599017a4b341e8400b869a002c35e94b6869b000436d974309860d341a544c380161af40b343c78a4e) (q (ReplayFast.packedGroup 6 0xa2c14d96d10cea013c1ec42c98ed2436c16492ae974b048c6da4b8da82228f41f68a42965f45cc7a14b279e0604547494ae7823a047c69d486f894621ba568ce15024e35d2565cf691c22048c7554ac59e66048c7514a8ba74244bc251980293df4ec46f249eb81f212c24e0c11107a526a61d3807891df145caf5814122e123ae2b0857107a122b68ea9227067520d614f823a8f0f148c4bd8a1715f2222a3b4d0db1bf51d3e09c8bf48e43390c08a8ece8ddb601c1e94657835e4a2a317ce151eda048c757430b86162aca0d0c1a121f915262b08573040d14162b08573040911a61508182880b15949c443f98abe5ba21eac5270a422b121c5c38b06d907f60f781fc875b16741ea407380e602920a9c1b72a4901760d7961c808715fc30394b52971001ea12890c80030004003866f1715001e02e863d08fa11fc2098ae70a0a00042138425021603fc00386bd0d76054caaf84690262493436d81ff00a6033405f86ef2be244c4c1a85490aca159c03c80432ffe519cb2396a30dda1da2021c13100a61524066924d021607fc21284270d120fe41b4834d064a1bb43c3400780ba11fc57383ad000e010a1d6c0010a0a2b9c02e847f0c7a109c08584052f8a109420986890262493436d925700a602fc37795f12262001401c82ab075a1e1a021c0432ca51016545969c80d7186ca30405d80020174035965915a204c4029848115ce1a2420f80ff080a050431793f92c8e05fa317c00100ba01acb2c868915a2120420f8405028203fc2db8131009a18541fc82652ec25f34258406b80022b4494f86570c2a2b2c02e8ae70a0a1094035426f931a148c062c2fd11f901ae09880cd018a0f4c41a80bf009a014c9268689083e03fcc1a86012696576c03590fd0e9e591c90f84b104de0024826872127ca30c4897851b13d623ba137c3d3136625ec475882d155a40bc4d4826f04da18bc4f7474f8262014c9a595db019a03141e980bf249a09940a18b27064e22b43a78009250a2702593c5bb046922b609880cd249a22b2035c3d327f25f342589127164e0024035904c964f170446b902e96434a1417b890e95a355440004acb800201745738689084e107c212810b2e7254f4be28657026249343008053007a07fa317cad10c5e2b2a4d5c4a114f526964d589a50946269a58fc32127f92b9e086800095573b345558d9a9567274c1f989da95171114a2a4a23a3aa4d62475d01f0b8623aa4f7c9fb07da27ba4f5c2fd0c1a23fc482890129a6240a4dec9bd130127068978aad13d526f617e88f293530bf487248ad884a042c1e988ac9243392483282831fe123ae6d38e5702423b7a1fcc41f07f1235e942852291a71594b3b48ad936625ec41685230b9e2ab4afc88fc883b10741a6835a9117263c1f68994910b16042bf8a9090e3283428d8a0a875b093c28f89b312f616a42e7882d27360eb242cc94d047e23fa42bc721215d1e1e0858769801202bc390cfdb21121c8482740099a1242bc7e190a1215640ac05980088ddb392c4d9882d0d9b3ebc818826d20411416aac85048a3f2acc54245058dda00040988239089e1e1c086934c8677006c128833c85832c4c293852107da2b9a02ec66b267d0006000955900b90206ac4861b02b9017604080010d1214143b4805d06765964213841f058101761cc866b0356152430d80e108260172282c08100021a24a2a8427083e1094160c0e108fe113c36d9743058226ea277d2b514b902060008505084a02041cc842701c2113443895c486d7045c77e408186d6000428284252bb61adc36d84ef01be5d0c07084270d120a848938b8d049e15842b8809b22625e0c0888401168e2fcc6378c0717ba31d41de808089df037c1f2974301c2109c875969d0d12449c5c6824f0ac2248489888eb0222215a1b5c4250a0a51541b588850a7d0dae2128505000213bc23e844f0d9a157c2b6851f0002515436685bb0d12107c21385690c02216420095db0db64d34ba18111137a0daa42cc29f0282061a42bc9c111a64e821b5c36b190d20d62c085852d111f862c094c305791f5e5908b27163d1de681a8f3902323b323b4c33f0136108c34486b701c21c8e5c680de8ddb11fc07045cfabda29fa291ca4d07e62a1a28fc3d707a20234204450588fe13be0708000857b1834be44003805600a40128d8e8003000400182bd03520b3215ec00300021a2415e86b50d721094213841f106a1b6cba194f91376145c16044c395fe069c0f8934b0c010fc600a80fc875b2ab44e942bd857a000c00083f1075a041c36d934d2e8618f41048160887f07c412743f1884a000c00082bd28aa0fbc98086da87df0e643f042c1a6020e6419842bd884a000c0008427083e054e35b868900ba5f144dd405d8d6e1a242698601027a1b6c005d7430b26586a002d589007a215a001c001000600141ca95230811001602e800b0002000c0a986b90d6a1a2421283d3057a0b0408988350a0a5a7491286b90d6a1af4a909523058e4f248be827b22620ac42b392fd04be08cc1f780af00090fbe725881d12f639c459742c18002054c00186890d6a1ae435e98652a42548c9e4917d0d3a0ac42fe8107017a4b34a1c414b83460a3487e405d8002000c0a9800b084a01740898427083e052a15ed5db087e562c14687d682970f4c91288350d7a) (ReplayFast.packedGroup 6 0x18cc2b4810d040a4d6c1c58425084e107c2408caf0c020cf42008257058220b42a18cd1009e5b4413742c1883e109c004800125f215a49d486330d1204c402982c08907185433a43f592a212944ad430b8732498a115c4811675031e10480c6844727bc7ce41838306249210fd88d0d9649820c1d739030507ce0f98f3e815332dc05441f3a94e390a09dc4010b8103ee08b8de481a31cc478440818e423cfa004c223020a002465d8009084a088c3198001195e1b1c65e83d70b3a1a24213874d083e1804173810707a603fcae7848109ce55643a88f6526962b344d99285121d00260048223010208e497e4081801255a411195590002120c99f933901fe020426981828103088c00480ff09064ce499f8427084a55a4aac800101a21b0404080fa81a3088c00484b101fe120c99c841f092a4aec99f8c9f084e1094ab4955900021a2406880fb89e6060a040c0090962120c99c841f0446125495d933f193e082421295692ab2000434480d10d7e18fc8b6808101fe03dc09d962d0fde3322068c41f084e180409e850e8013088c0828689044618cc00497d1020e109c20f86012b9e109400092ff26124a9c406956503fe348456688fc801321d43448001044618cc27381f30b3e0c2c36180090ce2120420f84272ab2100425883f5092a1354b3c853922e201d42bd805901f603fc115814301a2087c0e844e7820e32921fac42504460c2c2588495083e0e2c19e800903e612042a1804f0d8621d421386330d12167cc11850f18a2180207dc0fb07e909be6908acd122a244c47a891d043a239a0f9c009084a109c43a86890c66107c3e0882d09ce088c18582e700024bac08386710902556407f87692896348413790b11fba07cc845426f84de26cebde8f628ed3088c07f86890c66107c3e08009000214d43388519080203443b4430b801219c443a8481083e109c212863304465564000868924a20aac363855f0ad216ecbad8601020e20b494b8cd1080227ac1859292905b14f49a584f48013000431984270cea21d4004824f0a3f203498b4009844621d40008633084e19d43448425083e147c0048107194a167c11186c3000218cc21386750d12100425889eb177a203c9818b5f2ecd002600082230c66109c33a8107194a1a24212841f0a3e0acc43a86c70ad216ec3008b7701fe27ac1278401165e326c4d98009105a4a14897948690eb088c0008b370ce221d43618ccf19ae15842b99827301e6034c18820299af00041118b3710ea333c240841f084e18ccaac86890c020b9c6688107194a07fca25924d252e06bcb3c80590496334e3c38cc699a306ac01e4ccf8d86088c28c841f084e1094319868909a614d43e0859726f20b9c03a815501fa12541c59413067521d659b86710902107c21386332ab21a2492882ab0d8e157c2b785690c02333c43a929728d5333e213842526f227acab24b37883e109c21286330d125ce433a8107166e1b1c667951b0a91333e4328b5f05892cde4328569166e00f43004183999a4ee47258cc68303060c406818089db4704276857a999b3e847258f909997391c08e903899932cbc9dc952d0b86331a590c0ab016232b24bac4a7094225d24b9c97d12e612944b149aba50a2c844cf45c18b82331a46bc9ab149920b69d08aad14850aae92897b705550c2e18588d7105a4092185c81d061625ea2e0c5c12a59087618b821c998f528c7c840c7818e023c12a4cc59bd23e8408d8e9c9983038405e4cbd874a12c2111c223244212c265dd569084a0f4a65cd877309532de05b93e8996b16741024cb381ca03ac72c4cb1884a2702657c55f2e5d32ae141828120f132a67398e3704fa396222fc45f174b2e9408b9400974b355c08a8d42919323246fb8d57024e3baa464c8c9174a350a464c125024239a2261c90505fa2652160c67505164ae2111c2c10446044c070942900022f32111d55101c200041608223022650a45e642238c6612c48f3880f0c2a000426186c305824934abe8579082a55ec098804d243e5f341938223046922be65388af09422322497c4a1125d329e45588d9094a231259dc0c72352013c59d4ca58c221a8a651cdd71e02048474649ad881e26b21ddc3bb1e09147e28f87c09943031c59d4c07965e35b408a941717ea170c74e451fa63a576c0d4934a878f328475a8e1b02463dca174cd3121fd0b060008c0705d2120c11c810d26724cfc0708427084a55a44929505078e505ca59851f05824b4a603c2e904720f1c070800105d255a499f8d6d021a301c59742ab901a0aaa650cca11dea04746ff4ca182324cca64fc05109051c667d684b089871b1c364856d2af90ba600082e9193d0f66a5983d9076a0ef438c8cba87b326345228a012de223f2174c41f0902185421286330d12130c258957d23ce203c2b2856d07560ea417484f50d8e0f6416f9317044619d419c9296993f107c30a80e10c6600042588d2b1f5a479c2b6880f0d8e043408882df179a00b4be6956511a60c1a64dd10f20ba170c8914839801a2cbc79c8cdb0ce2007441c42bfa5620afc08b81151a7d2f36a598c071ac2046c6ff49b3903a26cc2e7882d179a4392643c1ab2695301e08b81151a9922869d088a13005300e0608b3a84e709ccbd6445f88be38425fad5271da51da6a09922c84e709cc78243d98c02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5eea403d101224a13e480c47c791ae128c2538a408e9f04940938dfa8e4725d44b084a312c918be53b84a3153d147e50984a3140d117e2c781b70dcd1136226862e889f113c08e811b1b71113e736811f1a8d1136226811d022a3bba226cdfb023239b221fce89023a432220ec3952b810fde04d837f06e631921ecc31110d10f464ea82b5131d0eb692295ae86d3377c08b8f028617163425383e710250c168a291ee857f5254481424d862a284a114c4a323b6454434b406b8b162b3a006c06b0ac20034114824d057e247492742bfa6de093c367851f301d093603582290ac211fc36c924e845301ac2b885610e9e026c19f83d109a6135423f86db2e02392c63c422797f6236a110d7410d3d01ae035800d060a093c23f847d123a4bacaee8221049a5c744f582270c3253dc91283030d0e1d3c1148449088e0a9c20e8d21018e0fda114c00d08fe11f4aee8229249a21d2114c47f16260fda110c06b08fe247430c869f0aca157c182800d25d611f4aee94f7049e0c0c3a7810d020e0444212957d044211242238445295a12d4363830908be0afc1648e4b07b10886035847f123a53dc22741f581824b3411040fb805a300a035c47f0db60034035844701f600b4c46923325fe08a4363801509ce12d207dc00d00d6112423f8107249a1b6c5e6406b88fe1b6c23e874f001a08f417a924d06d2113497a920f26b607d421f824f0ada0c2c18083ad00d6593c66680af01f61f1c88a4369805a030491992ff24c2195ca6680170ed25c741b4830717be201a226c47f0db61134227c74f171a444a226c00d249a11fc36d84130e9e0bd49ae8a1f10ea20bc226844e845308a4930444f849e0c04196444da5ea0c24113808b089e113439197f50c062b946028ae2834316ec58f81c9034208ea43ad121222612fc7cf47cb8b0248523a7d78f00191cc67cb8e930236377a376c581238e231a288d2bf042208546ca44238846144409181251a9914466b081271bfd108e6df8e7302423bd2198d537164d0ba63e59861269107f63988c9d2549043e0cb819d1fce46347d2400d99a6003426a84d3021e2ef423f853e821f003404d833f19a60e5423f81fd021e1d34ae141fdb05e026c26984d5182232445e5970103360104c0a87d70256129c64a8845088a319a045d76f1f3d0036088810708fe0034224808b05d207f423e844f0886334c24c90eb084a109c1988d21138a4482198c687249e0cc4a1d8f8287ef2e3488a42e999a6022c006844910e907f623f800d011643ac669811129ee11242278443005e0f4ca2c842306862f7c06f8bb914460c1a045c401072a512423f800d19a643ac4f78443005e10942ba8caf01be109ca048bb9060e22b48ea81fd01150036086800c85c72e34651400d8a220b8c37681110e9e334c083800d084a3484a0b80d1088a239c52183f7097e0ba2376c2e319a6041c603451199620b8e92b8401072a11fc0888413084a109c2ba82e319ae16548a586ed07ae589402691d50c825b4a171c47f072a4bbc21384250826041c0888cd919a610247b28a1d009a33140578575195e190428980050c0214444898141060e58dc8ea82e300f1336666994f699af3d949ec4cd388fe2472610c0b5184130162d28c04999f071cbe14cc9816a624235fc6190d7d1cc6078873099771a0cb494cb78b0e50625efc25f17bd327e1868e0a8e0b16143824c9b8b025c1a64bc18b28692c7e31f8b1e83b706640ed474f8ce2547229ec61b2461055e29e8156833f067c3a74c5189ee5fca614cf0b24092d7e2c1941a843316a410c46538b26194a59dc61727051f462d687d0855302c415443478c1a0d1a59bc5a325e12cbe3209716964f366469b81231aa12b7eb618adf1a6e04746b34ac9af463e5a50fc4b5192d1e269ee80de8f0b1e243c28311142927bea7b840093d753dc182834a938b51fc52645758ac615d41eb4925971a443a48ec0010db1245634693b49227167446983d691eb09fc13e8e3491cf3d4c7a18e1b1f0e3df40cc8c2890eb444c8e490609073522427043d59072442c69783b721cd031e1ea80c6907320e468e83b51a4d20e61dc83bd21c120b62af856704651e1ea76832e8ed3092c12480588e4303ac0728e528d7f57c4b09834a8b8303e4259456985fa0bdc50f44f391fa240448292f71205139e8eb957c892b291428d8a46867b00c40a088ac82af055c3be42c1819a1f32115d4750b95087e2bf8585120d060e5938f9681a303447cf413b81864c82068cf09022a3a6a063c9c515910026068822b043e031c10f800100120384115813b285210949ad80d106162d940c1421f884a0004004935b01a208ac1c59569043e0f4c69097f5147908ae06895690002034409d933f01c208e460392fd199104eeaa880d18012000409d80d125f618cc213822a81a30004004813b249a038497d87ef25f2157cbad821f0ad24ea43198689084a109c20f8caf0c021d4406882e719a504ee000813b01c2042ca14826f820a2f3209dc0e10012000413782c125f215bc2af86890ad218cc083820527524bec984975b084a109c20f8caf0c020b9c09d42c18012000497c826f0abe5d6c070856925f64ea4319935b07161a242128427083e32bc300840102260b7c3c38069107109be07f800900024be42b692fb280a15bc03c855f0d12) (ReplayFast.packedGroup 6 0x381c08c8dee906720cc5628e04995740246558e729acf42e485a84bb21613596188897a801b00340044d4f83fe5c6c1024d419a9e35026b1c4dd162924866ad986285070a0c7fd47119a8a2632288caa3133e0ad44f2427d84fa248472d82811ff9115e28890391fde085c6cf445188ae11443884d5f88ca1e7421548f5833a065c7d9427d924209fc13e8e2c8e971d2c47a8e529abb0ccc1b9955d06c10a2625e82889a972a146a589949ab7187c31589e29a8f351c4c14d59882611926a7c2111a9d355e7fe9025042636aa6aac0071539112e4a2935312b1110622584408b87170c1ff4d53a782464c1184d519f12192c7c74bfb81da2fea618cc312055353e10a8d8a9a874dbc6a14d4b856a276a6a3ca11056a273a66dccdb171a2a0a6a2ca4b056a274a1e8c3d114b511e61c084788e230e343884d438386166c1fc84050af535067f48d969a7f014c1624b418b3a2d020f4c14d0b1607a269dc04f059a3c2a3d1c3f30f4534e68d7854d248d34de0db86852ccd0d1e1a38a0a9a6b43c42198e8690eb183c43a4d338c2a4d5a698c313075a4d42697c519193534aeb98875a9a530f9caa44d1987163462693c6810b6606d48f24d21b00629da41cc57f1071101e20784069a3f294c1f48a409a3b264c4ec82b514f1346e31889f09a3349641b74d178c0a5c52689c58f24bd34462dc96869a1f185412893dc9a1308fc4a740438a4e010a29cc1730a7258ea326c6050c99341e309867299cf14d467393449a0b18344d1428584b20a1267ac59519e91efe3df85c49a0717cc33b4d01a89a19ea67fc3a1234e5d5242dc60d10b533ee20b937c99ef18649a74cf586b2186cb0d4cf38a4e4f5a678c6350b722d662c18b588fa30d7c3e8455984b61824342855899df18348cc4ce7a6864c72672c6350c26528201cc03919c34e845414bdf8c1a496a0edc215042e3faa087c1db021e3eec0c99020810b2f7c0428f6e99bf063c0cc8fee99b72e3466d4cdd849e0c1c9fb931699b729641f38a4899b318549ee825f19b1043e0cd810e99b34d7c1794cd7a9ae1272658c0af151a5ebc54e4acb99622b2a3a7c74f1b7239b40908eee8e9f1d3c6ad81231a8d334e5368a0505f2264264ecc9d1d5a3dac0918e129907219416647498e9206fc6414c95992a3dac64a8ead024a35ca032c05f00ca32b2666c11f024a3aba5efc08517bd24be4979058943f287cbd846a58d4a1b5a651cca302325f4a651cef1023e3572042cca3010a37f2662c58127551976333865d0c0132c66588119022a39a2658ceeb023a37da651c119022a39ba64ece6b1bf1325664a8eed022e36da64ac119023e3562568c2512451113e2278ad12d4d272e30689ca98cf09dc608d6910d290f262c3860b07911b9e306825b0dcd2fee0748bfa9807067466a4bfb81de381a5edcbdb1bb12f7e75881231c2d2f6e6e884c11ae924be82a84bd1e7d245e48b892f310d07162f8842a8383167420291ff07ae07140e09226856f0adcabe4661a092503c3308f38947727ac51d466189763cea32ac6610caa18024d8c9b12f2d2f3e02a9746947728ec4f04b9b91f60bf44c44b758a422832593c11d1d0915f60be82a68a3f15f428f84bb097a3da2571c06300c21f7250fc11d023e35124f5c31b13c11ec6077930c8afb147c86284bf1ed5147e86790c709823db211ac56704690d1e2368bce83f30d1c0fc851f0f621bbc89895f12d4a15f45318a71151229fc4828a43150618a4341840f09960e7c2d291a1239606d441189532b52276c3fb89948f631bbc89895f12d4a15f43d844078b4a101c24847b194c629c45048a8914fe24145218a83073e132c0db91a08d5f49ec3d845c18b82287a0fcc34703f212cc4f586af143d27ae2e086afabe210020fcd37703f113ce4f58ae283f30d1c352859b0b32147c25981f914fa2854527891109425d2c85b41f989e6298450281f9147d13ce31486af104647643ab84f3164e5be45884b27940e4bdc5004b1193264bdc4c646a58d4a19f436c46afa4264f7c357451f868e44c420a85652f510d1e28f93771622298c5048a89150e2a0c31485a5068e2652588c6d7096e18ba4d5c9ab300118be317912095cb18549a74ae3a1663d7426090aa93d727ac567c4bd097e42a2299c1970a65288e20a84b70931287e717911693fb51045ba49abaffa3e5425d8f9092eb18549be45c18b822e6c7c945c1897a12fc883451f944625d44d5851f0dae27f426187992402023c08985c101ea0384919808a93fb26ac54349c593260bf448149ab8dae12bc317cf9f097a447228fca1f1426287c28f8acf14f62c44536840f154e18a454f85a526560e7c4d58a4c8a3f2714317851e93d73d6c25d8f588c5f271450f89eb14f629b42078aa70c521f1c588862f1357484c41288231356267c8ec859d011e096c08988e101e22a44248835913f9287e50f89c4959f12bc85b4a1f943e288e36b84af2241287e28f84a313de27ae36b89ea93df0be44c949eba16a12f47b149c592ca25d636b84b3217525965438a0905f226524b0c4bf1b6a046c7344133813604cc4228bda923b2a744f082b51335239ea148b7f07a5236e04d83bd076a2d1a390cbe11846065404d8bc516961c846108c6e905f0c5441748d790d21d6243ac82510d31cfcbed482fa92a45149f848138db6)) (q (ReplayFast.packedGroup 6 0x30da036c4d909a6057c2f485610d4e22fc134806c8083053c38080050136136426b80bb072a55a40648bc90082006c02d8c63169e0ef403f86f90eca05a46498b65263e112460683f72a2a05c43d941698136011c0728345172a0ccc5a18c64819302ecc13970e81771c040a78005013615cc269856109aa136426b80c917922f04c2e982707321374685837b076a02ec582818903562ebc5d98bad0052608c00d805b02d22cccc2682030f6650dc15d891e82d315842f48111010e1a9cc2b98868193026c19f84d509b2135c064953118ea12fc00d805b02d22d3ca2883330dfe31920b4c5610bd2044404386a707223112064c041000a026c26984d530ba609c1cc84dd1a162c140c481ab04a6236c06484bf18e62fcc60f8b47263e00a40758168819315cc2b08203000a026c2698a8511522af448c89a717fa0aec0a680c917b9094ec1185610bd2044435382a882d331743d9414f8e02001404d833f178a053c475874d2ad21e345d48169022a2e3a0b4c4491915053e380850509a6136426b825316ca05a4088801b029e021c0af416984a61c042828c8d02d211ec02987cc82d3026c19f981102d10e46c1b88be84a7026c3808505191a0dfc19f84d30ac2136426b85e918de006c02d8c8b263e318419994511696044412980870d4e30f4c1b8b7102be0f6cc0883908a0b001426984d50a7d13760029844848f14745844227805a00cc04d833f11d600145c18c7516e60ed442a88a4844b00143c54133a3c2093a063c927000a026c19f84d309aa61441348c45018e2b1a002c133175600120d6cca7115e462c25388a6800b001492b8132800b04cc9269823035a158433e87010266089c123866b000908061128c40800b60dc100809b067e17bc2fd85f509a617a4acb800484031584352809b067e23ac2b984d30402053ca0f8c3704d200041da8ac6848f026c19f88eb0ac219f409985730a0a08040858c9111b62b34c4342278e0219c433781332a36042c65442258136134c6498b4d1b922f8a0d6c10d026505a62b984d30ac2080cc2089068267091c0b48701035a19ac1128031044e00bc5bd8aff02660ebc5b284dd020a236c39044dd805a00bc65c426981362f5426e8c44844b1c04123978f048e2bfc11285610cfa1c040d6866b02d2026cc1b82692a7a35aca0f8c19188a30dc47a8b3f01d63082134c225048e1c042b0867d306e026c19f88eb15fe06b433581690c8e008426984d509b2135c23f9787003623b4043941f176e30645ea8c45186e010407584dd0b9e14ca113c227033a06445f54227984e063c5fc41ad848e603c0b4c2470e0217bc2f4866f0ce206b4a8d8269072a033c0b480772b1e026c19f84d309aa316c11342698e0219bc338852b0e0219c4337951b044a17a412385ef090209a2295cbcb193231e464884bf119909a665085490136134c6238c9916a237245f341338da6026c26a84d708fe2114bc38c652a2a04ca123c701048e026c19f874d020a11fc12982688a0b17bc26984d50bd235b433a4247844a134c26c85050e0208942b0867d048e19ac2b98201029e17343e3852a829f15cc2b0820101360cfc2698c3d181632345f09811029d14160af92b30a0a021c8e6426981c232e2123c7010bde17a413486752a36091c1ca8c631951091e11285ef0bd209a433a951b0e0211fc2b085e90d422ef42b982010bfa134c6488ca9020a479c178941f048e2edc25f8c3684d308942b085e90d421c0423f8269055253ec2e6c5730ac208042e6426984d21c022e6c5710ae6134c8f39823100a03c4433888d109e21ac41b452b89a626545438a7f253a2412154c7c70f3109a65e28afd1815091e5608b1515ea2c6c58388bf0b99089604d833f17ee135426b870108fe5e1c12388ed302e026c0888bc30cde19ac5b283f70552289411286cf095e31cc5a68c2519262f1cab78cbe844b1c041238bc3302e135426b847f2f0e23b4088866f0cd62d941fb82a911b626943e3981705ea134c26a88ab157a2afc55b8ac315726084954862d0cfe103c11288170e762384613826917c90aa6083809b178a31bc611852b16962ea407583b705512f0e12387010bde17a4083848101f62f0c65c4c5d81360dcc1bd8c5c848f026c19f8bf7048d2e863168ba0848f1c041238d71872a102420e804d30412fde088874c95fb026c26a84d72f0e31841b9802b0082191c0108671184603ac955827b30ea2fdc0718281171d091e04d833f09a613544758d71048e044446d8a49148654ec24a950e944b041c8f342479ae2026c19f95310176135426b870108fe5e1c323802109a613645e28c6118162bf4646802b033632443378c2301d614cc1238a2517c135c604d833f11d6135438084d30cd660240d58c910222236c6b88bcb097e31e26b8c5730ac2080cc158918995315cc2b0820301360cfc2698ca896d35764a0f48ed96d208944764d6b8a92026c2698d6a976301440268402817701045e080bb176135be433884f05f2227a5b4c02b004a2da26b6c1ab301135ae5d68bb7166637245e44899911a226428e88909ad30e14aea4ca998b660ac4834b8380a2013ca114b7b97062ecc0738b7a970703940758b82850712f4841427f995209fc1414cdf99be4c420aec3f903fe10148da815c80e701cc2bd4ac5958a048c08e8ea4958b) (ReplayFast.packedGroup 6 0xa6414784270886137248ad48720b923d6058942919f923ae1bb80bb08aa391c3f3c42d01c10a566f18dc71bae0dec14a47cd8f9a42323d8cbbf1a9107e618087b128ce53cc0e187e72402069c9bb88eb019e2fc407f805907121fbcad4832301be12d423081f891d7023c1e988f50f6200540e1830128ce4804346923329e61f9c09e9377122a23ac25a4915811e0f4c07f857b230e022a47ad74306021ec4900868d29e6070c3f3813d011e23d448a86b7177615ec1e94915ae861b5a47ac3230dad23b607f85c091d71b042bd484d89824232425c129198e1304b5547b183860c0404797592841123625183a125c2326c2ea89c686d712344c6899b07d2169c8ef89a10d1212942c6839f109621344ca84012fda5ca43c087b90fd60f7c2639707012602ac3d892e106d6045c5d286030d5a3b62246c98d13360fa42d384a50b1a0e7c078899526fe1234bf689970f521eac3f5877b10365c1cb9997452b7a4fac28c81df067e5ce447448dba5de265a3dfc5a90a421efcb8448cd81f2139a465c47f2f091b562dd86c68c931b5435e96bc887336541408d4c850f0a1c3248438915f19dc33d8603145522ae0b29018915319fc6894417882e037a217c435085e3a42218d0fb08623a0a335c4130c3219aa453d319227644f2452c3df0eaa5e6a44cc325274517d631b85f48f93184c31b8535268a1114339475f86b24cd224ac5832cc9121e2d684cd07421a142c781b702a634dc3798811090e22c210cc1b50d52292c30c974311fa5af4181898d105e28020daca3f036a274c52485a52e8623f410c8a4502121bbc50082f50ebd0866524898d2e8623f4314868124262094bee8d1b1402103c44c8a40836b28fc0da8a491402263412d974311fa0bdc0db85a50c52484c554882710465f744a58757148a0b6cada80f1148e1334b96839b2afa601452041b58c7228fc31483032d42252c18e93d1104e1f6c524894b2e8644c437788fd043e157c38287c9036a086424a47878f0e0bba44cd73d0ace1fd223bc31505ab0be423b82d51022208c8a3488d8946122a435c6150ad1219e9b0800490ab044ca9580df05910e0e31b861500eb104c26e4017802e01d41b3838308b202f23efc46d22111e5e26585270fbd13163d586e50f2e5174262811524312116bba8112906f163c34a48358b4e478a418c28b058d010e0a68042901f051c59d4805a2924a3467947d1aefe49721e6c2a310690f2e1e683cb0a091f3621990808e9b1d3406842ad81c20ab23caca11141e28345008795166d1f1e04c8dd28f470c744a84799863a252a3c6c78d0f4d1e5650183e9141d1e3631994988f17036c4f24789ad721fa23a6d32101151cee31687d08d672e4493e4073863a1aca002c00500e5110600284408e4700146874721800a336232ec0050cb90a8e00282a28cab001432a4701800a53aa37fc005122913b600284ec8dfb0014a8146fb800a45fa373c00525a9138e00284e28da7001441846ad800a2e22352c00518511a8600294408cd7001460e4667800a1bf2329c0052fc1180600291548bfb0014bff45fb800a5f8a2fac0052cd117be00297788bd30014b7b4075800a01d22e7c00522f1173600296ac8b870014b03422f800a08ba2bdc0052bad0a2e002828a8ae70014a1d4571800a4efa2b4c00527b90d0e00283428ac30014a044549800a453a29cc005101d14ce00291ea8a5700148c14505800a15ea26ec0050c0113662d2970522c627fa26bc005082618543c48a188633254418c89d8818f178c06344d59b4236341408d3c89a71834305899688f74cb4c1e41f5800a07d221bc19b2329105e00289fc87ef0c6c4f243b7979a62341e343919a1224021c1c38319463ac40928d768707328c7b742c18bda340a15cc0050cce2e22134c3830b85094e25087a2848f0be437342278b6634c2112c46b125d080666b920a835b105c4ba4171851a55d20b6c5b90a7105a625291bf242617441cf85db2d7e12220a7c6090ca5032631282b8818f18b43ca40bb86ee05b204dc72312e5002e30b800a80db163c35640418c5a10da002c5e90ac215c404d833f00820014036810d01fe042c35391e707ae06b2002c0410ac217a405d8005021a1a9a05dc041274e1c02002d823000a01b4020809b067e134c26c88eb021a042ca9e983711b6621c0af89a50ad2031a002c0410e0201b404d810b000a0ef437d8b50800b026c19f85710ac20014380804102160f5c08698370bd21a9ca9e982309ba06acc2e806d134a621c2b48c0080db1c042828c8d0082026c19f85710ac2042c1eb8b4b058208941db8c6e8083010400284d309aa22640028041170601340288c8d0812089a020c09b067e0104be591cc8083134c26c80410a3205a403680bb119635aa05dc7011ae202ea036c06d0176608c0a780410e0215842f4817101921a9c20e982082e3053c036816901760104c1185190e02134c2b084d90bd235c43539837022654f448b89a52fa2057c10085692ab22d8c08d8b8680db05a405d814f0082608c28c87011ae260dca9e806c82d31c0405d839518c5032600284d309aa129c2508b0f048e2c2a05dc14f008202ec46d82248177136426b814f0082006cc118519013615842f48111010e1a9cc1b806d122e02ec5e08bb7076a15a44d240bb8bd2158435384bf283e))) (q (q (ReplayFast.packedGroup 6 0x571400b800113c21094144891d058e542483a906f20e23fcc83b906d09f20ed46ae40178006186435186cf088a11240a0958d08261a1c5dc8d3b0c321a9c2b38565084a0cec003957b021601e2003c1670225000e30c866b0c7a078400186bd29ee4bac002847f088a11f400693370c320c2434f859b25d65c944cd8a0f121632c4b784005853a0712001c6870c32104c31e866b156a1b3c35c8017001a4cd40b8810d067e001469d8bb90d3a07840a0815308b215ccaf19743022207d40018c950292093c675823b000e2a149d0964300b657cc20087791aca207202dc53f16262b7451b8b3112ed001e12780a919d60cfc17a80070cc20f942008f6507960ebc56883590a8a4d2c0d9805b043e043c2e587eb0eae1cac0f38959142244d453c41e7843e590c2388473120e07940f3801f2855001e0038295080222846668bda852b0cfc1ac961f27ca0f9441e423b849e0cfc11d8ce1000e147c1f28401107a0d649f2423b9e66366408b8ec8829308c411d8149199e587c29f82a70a3e2c4c7b88ef3022e36f20fac86703ea08cc05086e7199e030c5b688ad052a0a9e5c680af1dfe04647c742958a3e2c4c5c690ca82a7104c23282a7017a4964433822f2da1028643386e70141005e0868017089211f421280bd11ce107466d8aca802f186431e8ab50d9e2a7434380051a7619ac20986b90d3a0bd412b81e102824cd40868171002e15ccaf1974314b229dc4cd8a0f12162a541d080f3099a16b44618153151a16441ac8a48802f4cd42098465054e49648c7838702fa5b44433801682e31ab40b8951d08ca144c8c740058c3218f455a86b90d3a19ac0f0868700090a261868a0e800b450c06f810d04ca54240a1800483c3078430c830322ae1af435141e18c320784137c3032b6107862fe86190be60c0caf886ef01be071423f96bc838b104c6af4141882612741d4868707561864910956b095a0784300856d028210b40e28447056e043406f849d0606121434782c7065609bc91780bc84df0cac2268c9d159612ec5fd838109561abc23a41c59f5a0adc209849d07521a1c1d58619244255ac25681e10c0215b42bc84dd09ce098c06f869d0d0e04340e241e19762008a0e2d50906560016b1680050179050691084130c6e0e0c23f8b932da24cd406f846509ce463c19a81412c75062e50491a5151104d623f800881cf12b400440dd8c8a49040be85b92926072c5974083873e101a032c5e7038900de01b8db3020e00dc6d9810d1ac200bc6a681151af500de0c58d7b0216062c6bd80331b9e00c46ca802f1a9a00440278037195a007407f8d611bc6019406980dd1b8e0dcc19983bd068a1d9c3b286dd0df204d404183411b1103760178d4d031635ec07f8d6101a603746d480331b9e013c07384251bba10cc22e418b831636240f08cad1642007495984db009e00440ac81d3005e353407280331b9e00c46ca803704de371c27584251bd2378c6ee819108660a22137c0331b9e039c00e803706662df438e86e904de513a0c5c18b03c300bc6a6810508a5062e0f08dc7006236540c5801f005e353407280331b9e00dc59080e7084a378c6ee843303f712f422a41e1806236540c5802f1a9a03940198dcf006e0dcc0fd8cad16420784915826f877a378a0fdc129005e09ba073c37306ee0b4c6e340dd909e0a54018802f0872004402784091b124acc0ac80dd03f636cc8b2846881bb32b40278011081236240ac81d3052a00c401784391a9a039c6f1845b1af603fc6b080d301ba1c1c93c8cc924ae375a22dc04f002210246c481592e864acc14a8031005e10e422d8db308d335bc42e926710f5116e0178d4d020e114e08a8d60881300bc1368db3021a041c5e64295852a1016028804d08110a566eb802f1a9a00cc6e784331bba00c46ca818f01ce00dc2128dc7052a1c746108b79195a042c6bd42d3884a377203fc38101de1baa030c07f00c23d0c169957b2a7101fe030807e86eb07fc1fc84050e910b4e07f8ed306ea55ec6cf810d20660a7481c82d301be0a7c12f8fef0462085c4a4429d853a037a1bac3752046305422980df230e042c33382a119fa415c82e8fef19be03bc014801d0262495c05380bf20a2367c941959888a7417481c80ff1da600bc085810d20660bb48fb82d312ca507c50981c107ff129c6254375982a418435681310c2a548a03fc0ff1e85018e1cb8d0a80c304a42298bf52a5a11a472390612b9e41441ba806f311e009c66589191826303c22d905d290e1c34283812f11d633f4385870f077249e43b593bd00fe0fec1ff858500c60184b3785a72c2d23ae0cb81911f623fbc148938c8a0f114c09494292a59116e094845317ea11a422d812908a62fd4a9695cf122911a600e810519f9116e2298e4720c204a4a968bf500de623c48c95cf20a20dd40138ccb0e1a21fc66f437587020dd41bd9057208e410c222934288a7418448f905701c210b422c904708a63b4c0158919020a33f482e801d016212f4a2b88ea88a7247c82b80e108b2411c1bb802b08b6114c2168919182a045c08c8d9f2072567c23480df054610a482e9043097a008447a845488d3408c0c48cdf033a33b409c8469045a0a84831850729e1249e06f9187053a199a48fd55920c1246660a80ed01d6039482b90231c8e245e06f844381c2) (ReplayFast.packedGroup 6 0x3c10044eb801e2b420e0c00f0381139e007876889c7003c27344d5801e22b2255c00f0df512360078c528913003c271447d801e17e203bc00f00ed11d6007957e88e7003c6674471801e1802234c00f2f99118e007912a88c3003cbac445d801e5b4222dc00f2ce9114e00795e0888f003c9bb4445801e143a21cc00f29ad10c600792228587003c161441d801e1fea202c00f0a650ffe00791d484a3003c128401b801e006a02cc00f00b10f6e200908a84ab5464826422b909a421a10dce1b09823a32028d4c32ab5013e00184b2809b169411540379c6e403c2199014806715fcbc94031a23a5f7c880402f800612da016c42f0861003e202800e8047086c413400f801e21dc0268131005a00cc9988037005e331c08d83db1d05003e01183ff0d7a003c25688950012221c0268131005a00bc227851f005a00bc22280118976287a007c3ff001e1af4008401381320c5c26a40119102221c0268131005a00bc251844e801f10e444f864707fe0134018800f002600b40278051112a0044a4096790d7a5d0c20e825501220d6c1188843155a21ca0e8c39f1d4d004632386d90b320ffc3438647009a00c40078011005a013c35e86b91a765d0caf8825503c208c413281d10cd632f4282443988720ffc01186bd0d9e2a1454e844507da22e221cc3ff11c6236436b86bd08711116026802d005e04c409b4439809a00b4017813111760fb409b43ff90ee008c1ff8439005a11146e983ed112911160168033005e1ec4026811b173910e6b3c8033005a00bc46288d1167222f41af87b11b96036c04c8863224e21221ffc02307fe00cc0168439088a376c0008033005e230431e955e888b0ffc0118439006600bc235846110f510e6443802d006600bc3d8842d08720fb400488b321e510e64438b990946238a204c31523e90ffe1ff8408883b164c30b8011009e5d0cb144409806600c40278051110e21dc4519679112222541f68c5087ff1aa401143bd817a1af40fe43878cba5f021bcd2dd0d310dae07c956a866b12b4a1784190d1611fc30a8a1916de105c19a8ae4868b441457280e1268634d21a0c5a72e690b46ab5942f05a10cee7a78e55022a3b7216ec63b11dd0b4e000892e859712ec82c4245aed22a32104c99113ae0ad4535412b84120b2a003c965012e507c17a889f03ce001a033c51b1071001e04b8245153e148c526941f05ea2974200812b05a612b40048cd305ba12b44cf825b113e038419d86bd000e03c407f8175026e019c4ad40079192001c0339404867718cc29c86151356317cacb80ff28d2139a16ecaa30db61f7a169c4010256025c54f85232ad6444c00082d1880223b2153c5b32f9d05d69c783110f021d5c932412ba83e025c9ba8a5d054e615412681750256106c20c84b721920cac19695fb181213bc8794175812e6154126941f26ea297415385b108d61b5c88991f5096e209c41484490eaa1b9474684c902364b04526412b812e507c9ba8a5d054e04ac0ba42a787ce0a9a0bac6d7221104ae04b9855049a29742d8941f26ea074c0ba8d290dae47d4866940b113622745268a9f104e0cb4096812b0b0626c43ed820b0b960e1421b42a7812e29320bac097283e4dd425d8a5d0dae05d425b911282eb615412685b123ea209c3aa842d0dae12ec12686b1219a209c19587db04f619145268a9f2976160c4d8920906ba0ddc0cd846502ea0a4c84542459426025e04b82f9141e35bca0f82f5048a079c6254245812e0be45018581048a614c04b860d05f2507c17a83af12ca0a9c97988190ef61f6c8ac883b2cca482403d833f047a0fe4168863b16b10b4628c8871263a1e52153cd6f283e0bd44b281e707fd0a562d3839d07d20f7a122c09705f21834501824518960a544b242a38b6202644524295894e4bcc40c881110361d5489986e526d50916a0f8d6f05ea079a033c68b28520dd412592ff00cd025e4c7823b1326266c4c1899f052a5d3c2d28581109e507c17a831523ea209c9488097131a5234b04859d011e1f444cb833f040e182c96c40978fb61d543bd81d3073a0fa45ab83eb2cca48241ef83790a32066c04c8097126a091439a873707861d9419f833306925ce45e882af19e2267214ac99b133e160411d89930cfe260c427941f05ea259414a82a32c16263c0f3888b080200242d38c4b235a129c36d86bd18da2b94863833f05a21f92151c9651336267c11d8993083212b49ae8c4b07e6129c200910a852b507c00a801912ca266c11d89931306267c42782f503ce222c6258401094e07d488586db0d6a1af429c90c72da20c344c0423b931e267c4cd836b12ca123497085190c16236a110c38b287e19ca0fac4011435079e9ba9609071e023c7b2875111ba2d020f0c3030db505c608393f482cf1ea441389230911054e07580b711a904dea57850b026d0526079927f24a60b720a0c4130c321a1c31e822100024cd4b4c846301be0a8ca2a918e821f2a3c4cb82b513b900162f9800480f33da435e8f9080b7494c93f40179aaa0182001c141096a07840a084130c321a1c31e866b00061a9c35195f12c261bbc2af85672b1a1b3c00b81c50d5a037c2b995e31376016c41683cd249a50a4422405b8a7e32c4127840119b6215a00bc619000657c420086a30d9e0504ac686ef0cd60784216844508fa)) (q (ReplayFast.packedGroup 6 0x1ddc3d083fb04d2011c23c83e30c9e1f143c14047899e13342198360807710b4219803a8043008426784cb008e310c1bf8348808f008426784cb06921344265804906f60dcc61a8c330ea62ffc0228bb5008e033438f95710e262f4c0a881dd0ff501160148b85022a046c5cf95cf16c100860148b850eda1c940228bb500420dc4024837b06fe30d4621807f0186046c5b0407f80522e1426884cd08ea342c60b96c917d900860228bb50ec60084031c029170a009c01a8115023604745cf8b61185a0f3c5ff80b7009606640c6819b0326305c5f68c4317a604e4148822d265d011e0148b85099a0dec1bf8373186a310c61980cd00c6143cab88bed182e325c5e940458ece008401fc029170a009c26884cf021603fc59e8b9f00be034c36e40298052037a01dd343186500a601d8c2f00520a641478b2b0af500ee0148293185a01145f6803b187209ec26884cf099a132c1be8047032206346218bff06921db43b387250ee205bc10b8b610cae0e3461987e706c100a601d8c39182e09ec26884cd008a2fb40c7816b0e4e1ed401f8c430e061c2438f9279008e30bc1c98c3b025e2ed407f810b173e2cf400e8029035e06ac5ff989b17a500a613d84d1099a01145f6818f02d61c94014803b1872016493980a700fe30d2097c035097a1bdc0978bff014e03a60d78430808f09ec26884cd008a2fb40b5871f0e3a00ec61c84cf09960df41a44045807630e459584cf09960a5c14f82a5182e15ec617837d06921db43d7803f1886011427484dd08260382022c03b18720a5c60b84cb099e0a7c1528b2b0af630bc1be83490eda1ebc01f8c430e3a1d8c010803517a606540228bb5008e029c025802b01c230cc22c8c3e808f06948ba8063186630d40158b78808b00d40858c3b167a12a461080a700c630d201fc4cd0996192c0ce83850a6100ee022803b182e2cac0c7803f17d9011613d8b2b09a213342658425185e00fc5f6816b0e3e1c745be9447186500fe14f82a50ccd00ee5958916806b2cac01a8bb501da03ac0728c39182e2e142218035176a03945c280ed1872011c26784cd0996038ca7e842d084a30cc3b98c2e806b03fc5cf8045007e00ec01a84d1099e042c61d8b3d00be037c5c280e901a61bd461c4045807e011426884cd04f61dd461c80e901de2e1460b80ff051e0a5c14c8b9f17da05ac38f92791656042c61d8b3d00be558c2bd8c2e8eeb1dd45c2803f007600d426884cf01fe042c61d8b9f167a034c02f86f58dba1bd4ab1881d884a30ba3fdc10b16791f7e07f8b9e8eeb011c0228b2b099e13340709447230e10b461983610eea1c943ef8bed053e199a3efc4d1099a05ac13d80de8fa3185435692bc8f93352c6d247b1a98a20da3cac5a50b4e297a10ec1b90e69031e10e80db06be031a3bcd335231e35623b5c6cf253e17e400689aa8ed318dcc0e47658a4e053441c45e186220e8407993c70bbe174c2ec85e12cad01b618a806c8e0b33cc3b787ed0e091cf634183a110691cde0dc8be88e470cfc410470f971a412a228c60102cd0eb630883032bb10d1e0e780f505dd0886b7c83150759079e1f6862728d900160f38a07075e100450b8005141212848854005941e088400284510d9e2842110c2211426079c50480050d6a16ec503839f09421edc5028003140603c41a3979e88a3284c110ca0904422814347800508a20cd436d4451941e281c4c1977d140508860f38a0713061834973400583ce1c3c1108a0d0b7618cc36392f9101a1a241d784b10f92185423f8005070508862dd870f25f218cc406868909ee1c8c11084b108264af45aa847f0d5a11442324221844216ecb548a048e47185438742218e1e20343918615085a13dc31980e30442280c1af8e8301b62742391c3af0e1e203450b8401140610b427b97f906be146487b836d07163402387c7231426079c40692eb2e86284438791f705ea282c4c1873d0e6e23e239ec9cf081e1a0c26588530e7a2abc47b47379a3a22d451847238d1e079c38787370e4628d45108a2f0e931814236933c8e6f284c38792e90e4728a4519870f085a2a145cb8a0d09624d6a387ca0525ea217c387880d14261c8600181ed0cd51c3e50885bb140a18f4504938b1032280c1a38a0e8e171834302899c868f160c3ed8b5916ea59920f3c1e70e161c3c5098619095a10542dd87210d6a1af4391846901ee041c89886ef0ace58b40be8a0d1422280c502834714111c8e3448619082a13742dd914304cb0994a8481c72c591c8630c87210d451c3e38786cf0bf21c860838fac8e1f079c509470ba386284a2c6c91d210d079e5048a0307ce079c253858d0d1e284404b869906f22064235877b24de2b920f3ca030e161c3c23581e714091c3e302933c8e171814236933d14051c1e18a8a108df70b3c3c246eb88ba0d0a374d25702251abe18a979688131024529422b84563d3a353c219149d1a7e06d8e5888734edc19184388d3b375ca0280e12612505a32ec147231a2ba4b0745e3ad76178c18a93988c0312841cf83f3240d17e63678ca48bcf093c03045b38c12187cb88459b8ade159c06185488af30ffc2b842d18372091a0f3c4ad05a1003e00781e683f3003c0fc4573801e23322a2c00f0fa114ce007925c8a1f003c8f9450b801e1c8a283c00f190913e600787208403) (q (ReplayFast.packedGroup 6 0x191c90e443f88f229cc0a68a79087e34744ec862510a229da21fca7314f210fc53b84890e0a2542244d78d14ed10fe2c58a71087e29dc9eb876f0fda5c1c529443f8a32147421f4479ae86240a0f1c68303c50e4e1c995c48343169c39e81a083d329f45398993140e240c53b8a412df207a43ad44758b4a1e242e24455849e348403044518bb647ec2484449aa465bf2221c303142110fe2848a7488731cb40e982f512b235545968a8f0b0a0bd439687db101e0792137c61904be09ba1ead7972e0a1c1a048c09107a902d63e2873f2bea58e405a42b1863e2a5a153c081261207ca117c3a50349072e1a9822f03961174356954d27da589c15841cb84461a940e5801a80470c7401182a68853188c20795292485109e311860904b626b2210c6070c12265a20fc597179d107634b86990baa175c2a7848f05b50ff6066806087f735447a543e3a3f6103c92185570de1078e12e830d081e457c921840f03c50ee66a08d5685034d6404783d3074e0e8c14040518b0201421d9c56f033e552c10141db8b52169c49b412f8896076c09743ab8b7646da1cac7cd1ca90e3608394f2870f038c5628ed52c923d1a1c2d0371b3a047c79f40b3aa56571c059437d8c6a14521bac671267d01a60348e89087e046c1e78dd284ab095479f437389420e7c2d2845086e3096c67981b705ee5bca0f4c72d2522132c0db82f722824f5c96281e90b7e0eccb9643619976209c91a42dd85ee0084b9642cd873e0672156c3ab00350a968a4890683d744a40be96152b4207aa14fd359011e234a14cc6150e0218e432a8678852f02b49d942918f1629b20edc1db1b2608446ce428f86aa021c00d428ba90a4c9a140c45d0af509fe209856101bd09ce1cf84a107e65a540b3427185be14e2017c02f2ad509a69108243820e57c211bc401220908d635e95ad2b1908be0e586e7045e08da111c2612dc908162af823482bb53cc0ae41c1837e08142b183748363042c059d673038602cc65a80450dae0aa48904045838601142f982f101fe0114b4f81c30be60bc431e80e30c7618cc90194bd044501160e18045297a07fc1fc969f2406523cbc881b103820bc407f80df04474c2429f8cb104450116b4f804510ca0b12022c3f9038607fca5e81b103820bc407f94bd07f202cc0e18cb503fe480cb4f948f03621b140e082f1048658ec34686550a2e011407c82a926121cc2121c3f9038607fca5e81b103820bc407f83f9038607fca5e80b3196a5a7c0d881c105e2480c121982501be4c8439885390551090e34682418c2a137420f867883830b9c01e9597022506c6b60936c835f1b4400f41a5a5de0d642ca91cf07ae0e5ca2441a3a9f205220d0c7e90b91067691e9253277506660db82fb01e6459c44682db0f56175c40d88b0832b459c40891fb1119064e3bf88230eae15543d585e283230904121921a83135f9c8e2930482df0e94283416b8c66341a0a9d4f926960ab20a8c307283e007a0a4c5172b0e144a09cc9d901b62982097d007206e084c6dd4125873a1a140dc938f0b6a1572077c4db0cb9034e3428888819b0e4453440c38b6e0b7205cc30d029102de04781c0816b182413840978d1e025a059c68d1a8501162fb8044815715dc2cd40a78be210e203fc2730899018e19181a080bf1a0c67f404989da0582023c3ff091101162f586fc807f120402c403584fe32aa014c74b200a1d2c736828120e9007e0148db3006a3ba400f81211cc500a6abd8028806b03fc014c0291a1a42e401a90b502263d8c25e80b1003a007c73180e5004e312408e89b3213e573c1e790b100c20ee41c0815320d600ec851842908420a2c01f90bd033649a4134403f9ec602c400e801f1cc603940138c49070e5f0417395090c8e40040c6926a807702c4ab94035a1723d8c00f8035097e42c41ca8b7f136500d668684252146107c2138113003a007c7318f6301ca009c624811d1366427cae783cf216201841bd8c2102a6066c83590bd0516562a014c0291ec6007c08a8e6280530414774401fa176556401a801f0052343405a9257216100a60858034803f00d4023803b003e00a40228ee9006a0384216804880530114774805f003e41ac0cc819d005240cc85e803f0ea642c2024d0b9216a0ddc015807b003a41ac07783fd08aa1ecc9f786f91ace428cb669271019a1d4c21881ab1599007eacf909f003e36cc02281251dd1011e0858d0c808b03fc01a401f803e038201fcff92145007e01a8c490d5a50a43e8861b19060b34a6f801e806b00d40704029a0d606540148fca806b112485a8459214e3d8c01a803f216a0ddc7b180ed085a1e6a01ac0b1015600d4686403f897a42e201dd5a1214d00d6a148db2805341ac0c7819d200250f485e401f9f96068c80081b1217a015c20e8061003e062407f810b1dd2343456680b331321be438a95d3214610a40148e63084a35a485a40299892108435080de804300d401d87df004230bc01a838f00522e140908b7f16c100ee0228bb4806b00d461c8021103900d661a8047176a00ec61d8049070200d425d803f0e2d012600e87fa808f30d40148b85022a2e7c61d8105167a011c01dc021185e00a401d8b84808f00a45c2811d185a04545cf811b16c20f3c5ff84c101720e0401380350bb215442ab85d3003a0ee403188d50f1e) (ReplayFast.packedGroup 6 0x462099c64702825d0cb7a80af0266164c0a9861d0c7618fc06f806524922c4c1638d4b067e0e541458af282a7470c0a080e102a64edc8939775058e1f220a9d743028203849d0824f054d04ce0839130816b57c40838647001602d40a080cd0266053e1638d4b01c60cea099c0cd0c8e002c05a814129ee5d0c8938133274204660708080819b0434af840b584d203342584043858e352c1c3400b808602d400580cd8486000a005c2750016010c08c80b52e8612b4094863d0802336c30c866b015e000c06689ab020e1af437784f30a3e071467c826d023e09fcbba8d82823302d408c82b30086002c13a86470c32104c0578003085603fc08395f10dde100466d879d07260fea08cc2750086002c05a80cd8c7a1a1c30c80af000603fc08395f10dde100466d81c50d5a0a0a05ac2750016050402140af801a00048fb40aba36219aa021c0cd0c46010c323800b0c1211b43288801015e57c417a8275015618fcba18269060602d421f811911ee22d450541198d06053a05ad7430b32186405a40cd815e57c417a859904ea02ac31f86190086002c3239743120222d453280b5a5de547408c40af8156010c00582750c8e18240578a3f2e860fcc48080b514ca149c0a6931b1072299c2d481eb129d02d6ba18901147e1864377810905ea0f545028a6105b6096c0db82cc815f1864021800b04ea002432386090d0e11b4311865110161b945c684c9015e04a4a909523081644242e086bd0d5a2c9c28f40af8802420a055c043001609d400486470c120b1c05580af08da188c8468651211e202c35e86e501c641cc728811d01b62acc26440af801228fcba183f3120202bc2318a0508020bdc834810d050502be16d8401210902ae32382c70c32010c005827500121664af880e305ea02ac4eb974304d20c0c4808a61140a22d464f8a65016a1d62055d5f129ee1664343846d211a394435c86bd20e6048c13483030bde3b6a021c00b04ea182432382b52e86010c10488f30c46038c05582692be2347417a83030d06103c0f689ce81575d0c15a88f30b0a191c104862308da00243048ab31a8a1edc68e83d108c633dc2d3839d139e10049a1868504b606dc6348e8521de10d437940438086166492780430b3205d413a863f2e860acc00586190232576407080af064a02aa057c10d020e12c404240abae86093c34380e10c8e1664aec830302a6002435e86bb0bde02ac057905f223611b406640ab8b3218fc3439659053605ec26e825107fe5b7c28280ab24ae07f20a9c687179e14fc07081310b6e07ac2f78549077904661ac914b29de054a021c1752e860acc323800b04ea010c11b846d0c9628fc530890107e6089408c92eb221e5d34891422587e604a407084c7163e1eec3dc8a052e9247643ab848a823328fc530839f07e65d0c4808119224e04cc1c8822482331af42008f8b218e046408f88831df6374441f96a12ee908de00582750012099c11b8a3e84cf002c133823787e608da133c623190231f43048a41081e10a426290b304ce1792021c1752e86002c16d846d0c460f8c52088fd08521bbc0218a448853103c341974311fa188c30482f5060628040f6c25b036e03cc0f643e382ea09d4323800b094210fc97586ef2e86002408680e1020e327435e83250266600c49742db947e12845304175ae86118c0ba82690c320b6c23684bb097a2814480841507aa0bdc234840101fe3d6216dc61905b61bbc1eac415020e11a216dc275001609a430c84150c7e5d0c004868708d226ec5c684011faa09b408390a882eb118cba1800b04ea09a40048b8d080231c48828c6d08da192c51f8a051202294424a8583036e169c449414f84b60f8a005c2750c12191cba1890b001629dc341814f14d2188c2078175141e096c07981b705ee07b616d855908521d620bac303021257c48988a8d1492159c26594e1212609644f0414f94ee5d0c485866b029e283c2fe83030212098c163891d2be22a340af8a49029a12847dc414f8cd6095c2098a772e86242c30c8687059e03cc0db82f705b61d6c3ae92910f5649fc524814f17720ffc67a87232f05053e33582c7123a1c840f68edc8017186413a86470d0e10542318a0f04b6002cb5884ad2dda0f542008cdb10621632005d7431216118c50782f7036e096c13a8a59082a1864304868714d211b4311814f0c7e11a400584dd01e203dc4ab845d02ea0ea452483512f05053e17b81b704b6191c4f0891d061a5ad440f8a8d029e1d62005c4150c32191c343863f08d2137407880f708ba098416d87590f8a49d428c850919620d5400543d5ad6212b48c496d514922964078817512ad0a0e7a58283210907ae0f5912684eb191c90e974307aa191c50a915b04ea134453e42758c32244417b825b0d0a06dc13a86090d0e4eec3ad87590eba4a443d5842924fe29bc5278413177233d454983ff22820cfcbc143d5ae8612a417a83d504b620bc18a91a512064fc4411875705ae03c401743d589120ad423c974309520bd44e788f707aa13a450584ed140a2d6c50744ed8c321a1c209864509ba095c43a97e7140513a632384db8db24baa268c107005d12a6323915a89131224323848f805e041c8ad448988f2187c304864722b60f54328846b021a041c02786d90c5d0f5640091330c8e4fc41ea93de88f3))))) (q (q (q (ReplayFast.packedGroup 6 0x1245064119829a4a4439693d716a614642848948816b09640058611075a576417a8a0f10ea47c2050c627112e48dc90940499406281cba188f7141e01242c28a012922079a024c10914120dcc507403388ba194a001c4b72e8600cc488800b014202d450a82f71526053454480490c22046453e85f519f2297c1f6800304d210047e14119ae86244417b81b704b62a4c066c60f11ae4eea05ac463007212ca019c0b5006500e631b83ad0c2211fc13f81c4806701242d297430142087c25b803311ee282c307814d0072209c8b19797246a273c1848785013a037428487ed0a3252a201cc049014212dc0198a0914165d0c47b800b0c6e087c94887db27ae146443884b514060d0411f89490b725c746888b5902f20d9408c8a008067002c31b9743043e184412d8315017e5be401c8905120e1abc47f882707da1f6c01989b1013a146406688e50b725c746888b5902f20d9447e8119888a51ba066c2270b120bd45b488fc817f491441586ae80730c5400586112e865be401c890501e61e949e782f516d249fc47e40ab84b60c5416b40a180161bbc03a84b30007041c001409d8b4a5d0c5068221121101d62c984d10cf9013e2d085a31a462a6a024c04902120124ba1800b12162a8450793df2df2491441591ef152a348c2d086b080935d0c005890b15422a340a6804f00922a0cba1846306060eb4a798a7714921fd40af84a10ace3f34a5589ea809f5d0c005890b15062a84184807508c60eb453b8a49073e155425087ab2722013a03acaa10093283c05f96f880175d0c005890d150a027417b81b7153a1614024814700ea079439787f30682296a03ad743009253e400580ab019a2a3c03a92eb0d721af42c9868701410126ba1800b121a03345478a9d0b0a02740db82f700922a148dd851914b634ac40f40cd8c1e5d0c005890d013a06dc17b804904b2235c40f409d815601d4ba1800b121a28442218463021229e4547814d013a033408c8fc703be33a408293630d7a21f208cc00b19f24c3c6aa40cd8016110c508846314f2027408480ab2e860334a7c94a525325964658905a819b002c2218a1108c629e404e9743121a0424547814d1f562a14af88a9d149648ec1f98fd6813b2a1425095f114950126055800b13c60124508844329c2159c89840498016278c055863f00ea5d0c48686870d0a0bdc0db809d0b264bac37786bd0d72033428c8803260246ec54b94f90092028611e8d55046208cc8e080530141012600580ab153a168c0a386ef001a5d0c486858500ea4bac35c8a850d0e0794394872f2b6e1fcc1cd85cb00920f940d395970cc103360058a9d00ea1ae435e9743121a06dc17b8119019a25642d484390eb60c44a4a40cd8c2e164c31f80752e86033491282232c46586caef91bb24c603a4894817d0afa116422440cdae86002c4868a9d0b0a185c2c98687019a2a5c2d185c70fd61cac0f28147227e47a402980a1046104660058a9d0d0e5d0c03a85930c2e08f46aa80cd152e168c266890d0b0a06dc342863f150a072c52587330fd644dc1ce8a5a819b11cc44c409d80165d0c4868a85151e162c04e851927ae1dbc3f68a9d2e0e296a04ed7430016243454782f704b60274ba1800b121a2a3c4f180bf292a32c4284831112b102fe0a6860f05ee096ca8b40ab801602ac05f84db151e002c4f18a97154a5d0c48680cd04b60bdc18a82272de259ec4ac40cd801601d405a8a10817f002c5529743121a0c6c3ec88230eae5be490e8a108157002c55280752e86243405580b588c612d2055ca110e0e0c14b7c4075801601d40558aa5153a470c53c814114d604a45428253019a292a055c6a9243a456c50882f502064694ab58a7880eb470c0058a7900ea02ac05a80bf14222a14ba1915b23ee480c1278d5505a62a7205fc0b500165d0c48682f7216d02d60059743121a0bd4221825b036e06741d08a5a81575d0c005890d150a128425e8a4b0b3257c492782f50886096c8d281b727762a943ad87590eba1e4c3d58a9d028229ac9c3924313c6154c893843880eb002c5428a792e8624347cb84a1149657c4221830301e63ac41f88cf5151e057cbb54011826e147c008844e80df4bbc1ac8b6d233a2702021d14b06a6068a01cc2bf140d00be32280748017002c01c804305ea01bc017846301e22a24504861f04b60c5416b924510562e9c52a406f8072191c90e804305ea00e4005818b14e1010e254803980162a0c323800b0c32046405f8039020e000c037804307aa12c2037c0030d7a1c6201cc64700165d0c05a8119017e44c48fb86bd00de02ac0708039247604ce66d8136807300e456f40aba3ee1ad489885670abe1bbc05797430c321a1c33584130156071467c879d07261ab406f86d30a2e0f3458993a1049e1b32037c00b023202bc05a80bf23ee1af409986b50dde1864037814f038a09fc59a414f8016046405f91f70d7a04cc07886ef2e8612c4231890514120dc453f41338006044c35f8cc0817f5d0c30c95972eee03fc08692950262000c89886bd017e038401c8330823302d40058609023203fc00580b50282182408c80e124ae565cba197770266449c9d08131017e2e3455541338c8e002c30480b50232352c92b95972e865ddc5c5810d02621bbc5e790948233191c0a097430266053c89393a1049e) (ReplayFast.packedGroup 6 0x4dc24986fe826f02d4054865904e2030405a4119816a02a432c8271241a02d60548003060e10540838111016a1274024931711a5033629c82630ae503060e6820107520ab205dc68b08360d32054c66f15ca196429c80a900ae51341a79469006603dc27140a98006196429c84150212033422380070d16198c337866d082e0cd49a1969d0296046407b80ff020a04dca4584970d7a1ae406084d5001e09840a18d3f262e58b41e592fd01520ee4279884719c202ea060c40106b613cc66182c3027203040ff840119b630c44824139880204ca09bc003082a04240668447000e198c337866d0efa13c4b41853d0aca1004019849709e634fc98b86bd25fa58cc6708ade82334884abe83370aca13c2084c0030dad02ee81690311f4e40a471d81970175033633180b50cde03dc62b934f0ca600cc1aa8b76816b012462b40afa136425c25d90988157000c54340a1800629ea041c003154501d6672879e80df128cb8a88190fb61d542c083ed29a2467c2ef886080bf000c0a84053800629b2021c61b008501061ce82a2807303d498c4017849e005a001c0392e86000c4744039800600e40208647016a01d402f80a08083000c01c804100a6186405589930b0a26444ce8075015e4cd419f898f1116169c037883d036e265c084808280df000c4c785a70742222c19f80b50d061e5c4cb8359131a10042508c6d0fc900e605a86a90082000c4c8861900de020c0848039243901be0378003062a46940c982f5094257644c6406f80a6000c4c9406b849e0ff202fd5b329962672020c0b50006014c4c98619000610b4ba1804100ea266c057805f2bb253dc67d86cf133a01ac4cb92ef034a452c1ac806f2b0e15b4a7c80650a2d01ae5ae898e80bf000c4cd898d0f6e02844ce40418d52000c4c780410612017c4c193630606487407a94f30a1601aa02fc003131e01042d8974311d21aa42168053095e06dc1878313130224d406686a709421644644805e819b000cba188e9131e18a430c842d0b325b8441180cd0b0a02aa066c003131e16c41d086832e860d8489b8999099637cc4cb40418b620e84001974311d218a4354840f0d06186421694b1008257942508999104e208c10c87572bb253dc17a83032bd2260c4cb968f036e5e6205fd56509b900f60d3803c8157000c4cd4079a09a0b2c82a4053815601d41348cdb016a01e40018053131e26344cd8f81073a5e5c2c182a3104e26c449a87550a3252ec1ae8d112e86118c4cc88e92272260a05ac003132902ae001899504d201e4050c00308021dac4cd407980062654134848f0802336c30c805301421fe435196c7056e192407f90c700f2147c11c80e125fa2582050c269091e10040018053133602bc8e1810d0a3e542c4d54091a2161af48634053814202441848abb00a6470c25680a10006263c4c189951322266c4ce830d16ba26044cb861707a902861818053a3861bbc001898f132e26542318053095a17e44c8899b16ba267204ec28913c1014e0298074812301d418a80838006260a03ac003134101ae18d80031301014e18a8982809f4af44208b548093194c13084e280172fbc98483c68007002c0018049009e002c00186330d9e184455a830923ee0c0c02492db2e8610043b5890b00d6283a027c6110d9e4b6cb9284010ed50126ba189050016000c36786330c2217e49758ab515060c0c0068a7f0612237c50440038006470c03a804f0016014c1d6813700161844aec82f5075a01d4024804f234a283c505860f029a028405a809d139e04643a088272426177413b40538092013c340800b00a602440558a4314fe02fc504803914c618a420780832e0603c4412826f13e2276a05fc0751a5a013a055c04f0122014c2d280750b0a002c3088221015628041cf84a104e64cac19f8743140902ae02780530122169403a85850092000c055882710461dec3ed91d9017e0e7c25083f325865ccc1e285df03ae14ea05fc04f0092002c01c81b481570c0cba1921323e25e5c2ed85d9061253cc0af80ab13a65a843cc40ab8b4a1614340839f09420fcc8cd816703b21f6c29d8fc903aa5cca048c0530092013cba18a4103d2024441391f12f2e2764b5087a28123002c0278a7100ea012453980a114ea5d0cc4285a500061f6cb99980300725a840b680e302720584714405394ee01d4024800300165d0c5418a8d1492053425081411fc6057c0b08019002a014c1ad840b012101d6024804f00165d0c03a890312165d0c48286110b4a087c05588fd073e1284139932b067e1d0c48040ab8c225d0c0664075809e5d0c001846311ee242c05f956b01e202ac17a87f88093013c00597430092242c0a780751205053eba189050c220dcc47e80cd875a57640ad88f68093002c0278611019a0eb4aec82f5029e12140c591a500910336066814f8016013c0848075026f281c6968a76819b013c08486ef05ea062c8d28a0f06e62802027c13714fa5d0c4888a8900162a842c280cd02121bbc02792eb142a0bd412d81b727761d6c3008a4f2bd22a6c65d8a5e819b002c5508a89026e29f4ba1891100062a4c0a68141019a293c25083f322163f8c39c840a819b2a4c09b8a7d2e8624440058611075a576450a82f504b606dc066414180ae12049c081611fbe3c7425e8fe2826f000c8e14049a5da)) (q (ReplayFast.packedGroup 6 0xd7c3ea924b16ae258c2d08581235e1fb42e283e5069a06944bb434d8c165904a3d41e58a32146c0b5897682eb0c1418780090c661b1c2d086d524a204bc4a4817503ca0cde69983368677185433941e587da079449f82f91a661f8219bc3ed0e7634e489641758c661b540978949060a0c3c36385a124a225ac0ba893686274344861417580120c4c31684cd02ea1604ad28cef10321f4c27f80e1085d04be1828633025e1b22189c5190a3605ac4b4430f8c661b544ab4305860a18cc36a800b280a03fc2114307aefa2532182d3a90d121f42181c0a102f2062c2f081de85ef54ac08942f39dc23d4c08a8e5885d7050410c814d0441075658c8ae103aa24c458389bf0c42181412d848685b712d486b42d794d20d7c52c42d3864234fa166c2fb12150b2e1138060858718541ea42bf814e4dca14dc6150c660a7a13ec1092225094e113806b08da005a03ac63d01be0b142328075119508e614d80df1196017405e407f8776501403f422b84a6129425389b683074c5c95e40b3a4061cc40598182836349340d840918122443a114c4a323b21b8cbb1928e841f24dc49c893b03b208a44a1420d8476264a104c3691f2d07864a793f713ad070e48d92f282af070c2cb81572356580202dc05b1029061e0b8818708b629e20c3c99d010605c41808227047a4804525818515f620644ac85a90b020c0411e8c8f0a76083410790171bc654ac57b94bd23190616252844714f105de01493b6827f0c4450741038202040c1fc40f5827e2034ad493f710f2078407a81770a1504fe09f822702cb0c8412f93e727c64fec08180f501f2093c052816108aa018467084a31f365e2486a4151898602aa09fc13f02a203e42fd84b082a30c8427c413f8642097c9f3824f2c4248349f0810301ea02941c28ce1046234842518ac882570b1c4f0891d0d3d049e4f08957152a031c52c4085a61203fc5f74035a0f236a40938e58805300a40b2863f0c76276c54080350646254c0638a54806b18ec0148a810c7e18cc54280350c0a17cc9f38905010a0bd441b8d4b102e1f14a718a82810b18ec0148a810c7e276c0b2863d0be64c3c17580e3027e254a01ac0ab005300a431f803502ca18cc042863f11e618fc31d86330c3a278c0f489df1302452440b87c50c9a14844f04035806a00a42f993e70d821adc88e81650c7e18cc042c46d13c500d6319863f0c7a17cc01a823927ce038caa886c10d6e0c8c3a640358c7a18fc07180350c6608e4042955102561b04097c0f90181021601a80848257485c3a640858c7e18f40718633047212c490b80a32aa2022a01ac6330c7e18f435b86b5005205940f480e32aa24834479808501e22764251945d0f56206c8a489808053059431f86330c7a082401a802908d604ac0719551025e1adc90680db010a39540788d1d09464e1c989945c825f48440b24029806a059431f863d0be600a409793e6805300d40b2863f0c7a00a4097c6b701c64842014c0350c6600a411386ca805300d4161822b241a082431f863b049e0afc097959702060614014827d09462712097c22b0c7e18ec097838d030d04be2f98151006a059431f863b0c6618f4097422b806a17cc176810d010904be163812f0456531c1ca42c38c7e037a0b8c227002d00d631f863d01c618cc31f82c3058e1ad4360863b006a05c40c38107039905c62f9817085871ad4360863f0c7618cc31e85f3261e53cc0718187058e00d2104c63f01be0afc10486b502ca18fc31982a90d3d0afe31f8633058d0826319808302ca11b40b2863f0c6618f406d80e31d1e04ac1548e54827f04fc233416582ca18f4531415182a24c2417941658c7e18ec319863d0be60afc5338a6b0c0a059448082c3129e4c3c17a8837102e1f1410494e314d10b0e31e81650c66082c0354165857e18f43198a6b0c76299c31f89d70c3a0b0c4a7816514d10b0e2f9832327cd059629085812e121efc0b287d30a02202425d864c857f18f4029406b844e01aa15bc695255218344c342b589462732063c1650b5e031a065c0cb28850a7e33c80a90ce50a464de81e88333111c003416d894606620b0c2310bcd05460e49360829f169c94887db09c21714b37814707ca08f414f406799d6019a09cc1d502a204e40b68161172e053a001c003052106be00181ae855b000c3b440078006001a11dc00304750aa60018510854f000c1fb424d80060932151c00309b10a6e0018cdc8517000cb6c42898006507a141c003117d09d6001881284e7000c1544271800613ba137c00307e9026e001809a84db000c545426980061f5a133c003110909860018b1c84a7000c4d242438006148a11bc0030fc508c6001912e844f000c36d422580061b42111c003162d08860018a90843f000c44d42198006243a0f6c003149907ae001889c83d3000c4f241e7800627ca0f2c00312fd077e001895a83b3000c4a041d780062b520eac0031635072e001898a836b000c58741a7800627ea0d1c0031531065e00189fe8327000c594418b8006284a0bec003158505ee001897c82f3000c52e4175800625ba0b6c003160105860018aec82b7000c553415380062a7a0a8c0031619053e0018b228287000c18341418006267a09cc00315a504de001859e8233000c58440b59a7e513420140a98152196433180b50232) (q (ReplayFast.packedGroup 6 0x2ec9ea803110461b8c060c245150502ee016815327aa46fc524409d8dc619fc3fb82a4812f128c541405582f62922016c10b14d2030413d810b01c600b4113812a805b29dc0168055005a29dc08580f91445015631980cc805b067c060827b005a082c1938a77013a18cc0858a69024e296406d84150c2a038c06180991a7a04bc02a80a2805b283c0858a691336054c306819f0c6629dc30a80c104f602ec04b86310216038c04e80db1506255c2dd8a5903621d143c8939302c605241b78a9506be10ec7408e67087a11ac35e802c836309740a98757278a4e5c253890b0b9e29220cfc0c104f628ec1958109021612dc86b410b94ee030408584ad06d6042c13d819f044e45ea0cfc3350217054c550810b141e31ac4cd410b84f62a0c55081090832054c0278a9d14b24dcc4c28a488183042c53b89e101825b3c0c0c335044d03060a980c113362a8423b8a0e8183266c0a980c105ea0bf4ad4890b01f2229a060c5e90c0617ec54e926702a62a84546861f0b0e5374b7385b10b56030454a410b94ee29a44f0810b154229642d8815904be194c54e8181061212320c0c153133616ccb6b890a82f700c45464159941e4f7c0a982d51335042e0a98a83133618340ac82270ca6185412b825f141e025c0858a4908022964185933d025211ac1ea84f28217054c3069221006203c4546845f0b0e242c168810a82b310544cd8a8302a6203452c895702b229240188a8d0b0e03d4b6d8a0e82b3054c253874907b22a744358a0e8223054c2c38cc500622c52085c5cd12ad030618f896c817f0c8c060405981462f32021c0f9040100c6046805902f64d048a592ef03560d6430d83af06a653e4ac380bf0a8e13dc02184af044a44048768d5d0216190c071933f0061042e19c81a4808718ec2db8042817f452c97781ab02b201640bd9341153a0d640a98399072e14dc1e9810b020a0444a3380bf09e6075451c417b82f602368a58155011905ee0a9817b12160bf44cd417ba5de05bc97680590a3205ec496893312522e8c495417ba5de05bc97680590a3205ec4da89b913922e8c4d7417b82a6163c0bd914b25de53e4643816f25da01640a3861b0c1a06041598c1104f10606a1f8519030206c42578a9502a618342c791492032440440c881109fa13ec3e9913329ba067c58141b18d1a00a43338c5e8303054c306858f0d1a146432a91490302103440b87cf10461cfc13b82590362067c56c89f913da52744fa41b182a62b5c57a949d15e1067e0a9819f15de2e84575419fa25a4b4459241818c1a52fa0bdd2ed00b24bbc28c8153017e05ec5068989145a23ec513912d0c1a1ec20bdc16f25da016497785192296051c0a9867f02f6163c0db8181136a26e44e489af099a16b489683a1247d06062c7914b028e183412d8c6682f7054c4788933125224ac306825b04ee49b489640bf859a2e6a02cc0590d1a104c977914b0c361d7c230847f07de321c9d6405988260162046c3ff0349016630d859522964bbc1ac875f03560e6423f83ef00b2190404683d70aea0e9c1d18471017d05d69fb88a702c105ae29a93452c7a339c9a194f91385052e18081b0827300a48f6412f81760d9a07dcf5f1b5e047c84e40cb9e2635fc08d8e1e810b0f3c9729416806f30ac0768cb3124e423a00cc019060a294400c830514d2006418286330daa253c00c83050c661b5453183ed006e015e04c869c806f1b5492b80e1001500663198085029604bc02b833702ea015c00c817915f2263a00cc6330daa00640b28a02803304bc01b86330daa05d4182801880af04bc0a5808502ea0c1431986c70daa494400c80cb01f6015c16b90fa81f715b424284a30272058430a808f034a22dcc128672819718cc36a86c7060a05d400c814b0b4205ac02b82d7218629643f882172fa9015e0a5830505ae18cc36a830502ea00648618085025e05d418286330d8e1b54928801900ae01840658bbb1f0e130487b40578c66084407d900f00be11548dc853880334944aa9836f06da006402b87ef0302115a0b5c12f223104feb859385090504be097817502960c140049251071604fc16b90c282974944182814b00122a520a5c0850c661b5430a8673029605ac030414b829600dc31986150ce65e2c04281750daa1b1c9d492510d121ab41898211042a05ec0cf84331a9a38dca029849043600548b0419f8abe377480a952b033e0ecc62c8fe103ba24220bdc6330daa1b1c92880fb01ea017a01bc633010a05d418286d524a2306c071831302f60184108803682f71854339816b8ea6032c4d5414b82ea0c1431986d524a2554c1b7836d287e006433d96350fde115a042d251010a2a0207dc55f042208548078dcf2a560eca042c3050c664944042943f02f50216182863301f6052c36486330c2a19cc363856d0daa4ea4344957d057202120a5c6332f1503ee0a58175060a18cc36a925100122b841af90c3220619941ba839901f6038480782ab2e15052e0ba83050c661b1c928851902d60d7c0bd90c303ca120c00486890c6614640bd855f0cd24ab407d900f0296067c1a184f51fa6358c86e40fb8422085c03080fb1b9d079628c8633067505ee956836c82d7146457080090a3605ac56e4175860a0c3c004863302ea1b54363855f0ada05ec928897912ce079489687cf0f86) (ReplayFast.packedGroup 6 0x5df44a84013808e011405980132b2e0404926815c81670d1c052923328520702009c08b008e004c139844f0206011a045d4cf008f1a34a7980470b7607249878139044e0d1c00d85ed005a04d48d8835509d60d3c130404781ea002c47281df008e0bf449a40478016011400f82270116077c4a288e529e624d412c860d2292205c39f80472fb62552023c613008d022e0168953003e1ae4984894d01f60fb492b90ac808f24d40ef80f1008e252c42d80f912a10116a79800b2c8e501c17793f905da159c0e785ed00365ed4a0388e5126a077c17e94f302be25540a68eb71f7a048c06f8e1e802753cc255400b8026082c3f7824f001607e4a2580f5008a571c06f924d0265002e1058013049e011400586bd249a03d406f830101f207e413980b2808b004c10580f5049e037c005924d0fde089c0169319227a4c5c35e81fd0cae0004b424013808a002c009959702960c0435e815d020244f2009c045025200b4045823f041633841188581016a02f40058227008a00b4045823f0152565c07a80130d7a0daa009c8f304160734943817f280a23fc0718012817b03e4016808b041608c42c08ce1008a04a411f80b584da240c47f83ed045247e2022c02d011602d400586bb0d7a08fc10580bd04c60b9c16f849b0216011411888ff11d25df448140458936098c02284ab2a5609cc104410b805a022c00586bb0d7a08fc105890514aa011425580992a5610045c68dd2817b042c05a820b011602f4b08802d00160c8435e823f025623fc47989010132036c0718d48825707e4b6b827301be1cc205ec2e1017a042e346800b0706089a05ec2f50016089c016823f041600a498c8539017902d602b80b482075a7c06f40bd805a338411889031202233c47f40b5816a022c016820b017a03e4227826d01a307e413940b584164b94016808b047e624c89e8acb19c20fb447f408b816a0434016800b011602d435e814b0002034492b807881a31af4817407980f20542063ce431d9e04846ce40b58016022c35e820b005a015c04081f305c204eca958045205e05440008254811703d404580b501be2b7a05ac08b01ea082c06f93091065022e105940500ae03fc198405781ea037a00cc58106821fac3718229120645244c9400b80160064190805726b602d40458a551502276c0638a628117082c014800b00ae4d6c00c8321016a04fc184802d01a2040c4eb89df06be022c1f088f2820722ac53380e1242103464ea88ab14ad02d6005805709ad028e1f683de80af002c051820b00ae0064190868d257a1f4469f80598262016202bc4b10016006406880a30d860c8401685a900525b2c0738057016a170c0818179147a129c0309317115d02d610585e680af082c016805710b20fb404c869d28e602d4bc54057841600b42e18401171a042c02b89d4821700b45c684010206294406d8c4e820700b45c684010416015a068c0a300160064361820b005a034467081032d96170c52a8b8d0802015a081c0190642276c4ca825914e24c6413184ab1486013c08140d1932a082c2f3800b00320c844ed8259014600b498c81f91486034453882730206060c200870e820702ac00c83090012298c16092d705661d1c3d340d180320c844ed802d2d96039c0718a6308022e3416080db262e3902051c00b041600b40518061047e03e406881f904e6100449240d1805a0584482845529065df447f40a380320f3c19080df249a1fbc12781f92896336c663400b821604ac105808b096203e4016808b0d1a4fec071800b280a495c0fc82e2801700b40058bcd076e1b0c05192e510ce107c603408b80521b14558808b0296038c068408b81c64c24045924d0205000e16382a900063962085c02d0256002410581710062018411f8ce12906042c12982c729b223ca035c02d02e201ac018816100c216043028ce110b2534c20a8454825704ac07c96ca8257082c08582c70256352c0978a55013236a498480df05e504be10594051b52026452a412b82160b1c105802d0256294c22a8d1d025d04ae08582c7005a082c095817902c20aa4097c3ed03f20f6a095c02d0b02128c385869300de205c52d89d507a2263c18b8285264a295a02ac1c700a9049e30d875e8223001c106410b82720592066c3230755030e09c885e818305bc9a040bb880a05da04bc5ff082d015600a96e2806300a413a402d812e015405d802d02a62a844cd8a0f0c1a03d40608a83102e204425191fb01860c0448580cd12ae04e419182270c2a042c0188a4910de31fc53480f104fe0434226410b9216278412c81530c1a21a454640cd82a600b4251925514b1030e0a9899b0c1a025c50780c1102247ec02a801f01762a840a9802d1506128c07a89e1216e1af484d831712ae5914078983d14b1030602a802d02a61a5c34a84a30221025e4cd8055005a054c12d80970a9e153408884a30339025e0a9802d00aa51dc40891fb22ba22345414055805a054c02a82cf05f208ea02ac02d02a6025c0608a0f02a62a0c061895700aa1e044cd82fd121607e4524938f14b1015601681530dc65fb49b280548187054c54182f5005a0c8cb22899b01e2183417e890b03f22924beb919718fd030655080bb82b200b40a980bb104646fc3718a490062030205dc0bb279648d44ab831f152902ee4f0802d02a6)))) (q (q (ReplayFast.packedGroup 6 0x146402c406587a646c4067875308a6090202cc57f099632dc2e381cb03b2034c3f44027802a003403181350d1207c401e8615011e092412585bb004e19e416281450af1009e8ce80e907a50036006803d002a0bd4031806b0c2a0234047859d004e463402c8caf07ae15d4a7a8517067204f4220933480b3051c19f8064804f023c013400d811e0034013c9130e360d44299400d807a00540fc806300d60234047859d028e46340f7802700b201a465783d707a658242ba839b074e0e8c1f2845d070600340848067064a08ca033c1db00ea076449e8067127d01d617a89830e6e0502000c0010211003617a86150ce601840068a1d095e5c7c6f390190426083a034c33f002a051c17a806b00cb0f240a04059811e0234013803d00c6185402c813500c90166031803d011e0234013805880cb315c33c4027835660940138431072e0f4a02cc61502124b1a01ec1f900c6023c2ce85f10c7218cc31a803d047a01648a983a50a8a4dd407b852b0656573c1018d530b79016601e823d00c618d43198639011a023c2ce810900b206b403283570a66080c62b80270cf5016603186370c6607e4084803d047a18d431c8615011a196c02c82e906520abc86c4059811a023c2ce81bf040612bc68c918d100e266201ec015021a018c31a86330c7200540fc806b011a023c0e9810900c207c401e84810cbe196c27382e9065245a48048d1520f23dcc86c8fcf01d602c42948bd8807b18d431c806506ae4c5c94b867a802b07e40318015021201a200ac615011a023c3198135002a01640ff8b41035219e200ac015026a06b4319808f0d1202342ce80ff0a66081c01e857b0dd20f4a00ac135035a18cc0fc808d011e167408980b70a66081ca10803d002a14e407e406b811a265a031c08d132e07e4031822700d3044400f40638afe2674293808d0842023c17a8069264e138419f814707a6244c1f2823d0a961fac371806280d30bd42bf876f102e018e34a814080a3168c290805080573d54573802a80774f0c0ff96eb040900aea6d8e08804f06ac2a14025832a231a00ec107020a03fc7e38f1319c602c400e8025004e03842168fc92b9e5564ad08fc31f8a2b3c7e080ed070200aca9f4027804a041c0828ce301fe3c4c7e38e1f01ca573c7e184bf004e3f142128fbf06f600ea013c1071f8e03fc78980252b9e3f0c25f810519c604747de83cf1f4e0394013801d01620e0443f8fa3031a1c32012c107020a338c00e80ff1e2602c45eb8fc71afe032c012811f01c2037c7de8fc9085a116414982a1124e3f047d98fa31f8a0ddc075818f03f501760b0880d0432056c2d2814100be4fdc078831f01f2068c05086270d56209c411929123b2225c110805d24ce014a02ed4e5074205e202cc59d011e353c95140558ae201541ff4045844e05d2009cd4b00860aa438583d1008a1c449798013267a129c1f388191022206c235875523f61b94a5d92c1098e0d7404981290236045c9448d1d0052530407082c9020e397a022c04305520114014822f28e648840878d4701e24aa4408915d05b2112c2e6822700bd0116154870b07a23474970802c8087618c154870b1a9600b4021802912420ad468e40439ab6268a018c48509465d72014c2f50331006612b80e30d65004e2d3802c8017004c014800b0032252c137895103be00c419080430fde00b4926944b12a60fccbf697290f7211ac06f84c700d21af4042884a8063010c0098045049d004e19180130602010c191924d006200a4258817680af098c00d402980860064014868d005a015c191813902ee5b1405d80a70026089c05480e703ee03d409b80e30c261f04672806300ba0a7a02bc04308b6093a021c04308b6002c0218057126a077c00c802d11ca0bf403580e700b101ae1b5804280b3254c0ef894b094e00b41f98581095a0de4200894f068a094a02bc04301f202fa021c057008616ec1918b4500260c04a7c80cd00320d2c2008273005a336c6928fd703ba23fc482890304325df44744057803210041398cdb2095011e4a881df1296253c49e92e68087010c00580190136011c18080130612002c00c802d2f5a495c4bd8090808f002c00c809b00860c0407a812910aa25440ef894b01e24dfc4aa81052979010e0058019013600b40218953008e257c825404780321002021c02d1a42338411883072905006602b8043064603d40098019020e022c22640438032011c1d280f528e2038ca7380f9008608d403f40478016077c0fc800b005a16044a98951129a08a43f583412efa520a00cc02d0032089c09c804703f2093c13682ca808f00641d295a7044e04e42239373060201aa00cc02d00320e94ad38009057e010c19080e329ce03e49b986bd2b760b4c02c401980320c840238615005a04d434681f9049e09b403a808126120b9c1c180e3096207cc92b8079205d0206a3384eb039e02240899405135101d634682df05c20e0c25880e3010250140634019808e002c016801306020062023c0290d1a00b419185bb02ee004c00684b101ea0c0430a8413070609fc086810708fa1de411c882d02e601d200cc26d129a077c00c8952806300c4009868d008e0b941c14047849e00c400993f7008d022e06f957b0e9d011e11c85ed27e9011618080138116002c01680130b7625340ef8953126a) (ReplayFast.packedGroup 6 0x3fc27940578b0605e404281de808b00440128583064a077c2008179013204945b580a52612315201ac025007e000c2c184b1224e0c0a001c0ab031610040228035007e0044004800300b603847468e890d7a39a402b830d03cd016e0718e8480af01fc23681968007089c06b8002808b18cc01a803f00120114014861508020a7c420867700ae1af428f810d015d015e5b385c0808b0c340f44035814200fc029802500b6015c1cf803f044e18cc05592f70f521d54012858303be05e401a85bb0089016e01280ab25ee1eb4922823701e6062a02bc1e9004a0e7c0c5830d0c62036c02b81e301061e34921403f807e016c0c080c280b7100401f84ad0832127c00880a502f21f1c0ef403f807e00942c1830304860c240128583000a0c940f5821f02f202ac13980a103d20e742d3923d01e602e412e87a90f5a016c3bd8755037606f4ba283bf16ae0fac03e83330df21b7c06c841101a900fe31e80250b06090c200818b02f202ac042839d03be16ecb628273014248f401f87a916b2068a042c311189a0492012c02503d901fe18680db1cd10096521802d131a183401280850286280447e81b705f616040b682472c06007c52080f113a601241134025810a280403f8a4101e600f40168a4304e6009203fc98d0c1a0214500803d005a160403f8a4f082a28f42008a430022169cad287e110322044b6d85190eaa1f6c8ae894b068216ec11e808713a60c3440f933b0ab603c405184990126048425693c10d7a313a043c4150d125b544068009044e02a4b428298810b01fc0058a4e80ff00b40f6808500fe0c6c3cc898d13a61834ad4831f05ea291c31389a280ff0214043845b00fd021e35484b5010d01fe0f6807f0c1a263203fc1ed00fe3012043c087147e07b4bcb88230dc647641398afb1622269a043d79710461b8c0f68581010a135c006807f00d50216500831503da280416a898c8103037cbce407f931a03140f64071810201fc144808529d2027c0388786810b020498482f6810301fc14495a9058e004cabd8151044a3d4cc31892105220c6c9ea8825250202049b48ee104ae4e72040d5cf2e6d01fe005828880f724d40ef82fd11c901e6489875107a500ae1968569065d004666d96b1082a004466d80ff22a5004666d9153020e336c1f29375005a0024005801113560a0c00f401181c201e435e86b519b6454c07b83e526ea00b400483a50016004497f930928522e0441683d3044e4d0c19e853880230044141802a80f350bc66d407794122be44a94075839256a41638043002a03fc178829d283901060bc81ed0082077a035c70b0d2901a650a895d279a268202ac6890b760c9402a40678c1a4cea031ccfb0a6646ca02ccb59008a05f202bc0f3081e188c12e81e301b60c349e987450f220a1a022c3ed0b4e1d543ed83dd26aa5c1a01fc5a3099a03cc2c1839f07e631fc3d4877b0fb614ecb9697452e6617140dc81bd0a4a1cd201ec2f9022100ee31d8148806f5ac4060403580a6068c0bc854103d9009e004810880370e0c30a8096802b037c01a400d805a002c00a800d00365b5a006c00b002a29f40fc800d0e16002c00a802701e2293c252847b14bd009e00580152632006e12f9862802b0034385858103f2169400a802700360c24a67913d01e20c6c4f489f7094a1ef200dc3010036009e005830104be56a44538a4b030a5b5c07887cb14f1006e52581852e1a278a00ac301001a1c2c00d8015060256a418494cf2f4a44f407894cf0b4a00342c080d10f7900560068301002a009c18495fd299e05a418c4027802a0c04006870b0a1a208c37197d72716111c5384015801a1c2c0fc8301002a006e28688230dc65c5422380d0802b0c0418495fd128d0036006800b02b500360fc81ed060207e422d801500161b642c1800d004e0c2400d824308e9006e30f83010a32149c111861b2e72518c1aa801b0516021c026823d2979009e00583012bfa069c18d82da801b0c040fc845b002a00349f395fd227a0d1c07880570546209c41187db23b2525c63f85190a4e04641aa9738801b0fcc2c1830103f2116c00a861f0b4a0c248de972708ea209c28c87db2e6608f400684a10232186cb9c94bd28c60a3a006c5a5060207e4006845b002a187c18491bd104e1f6cb99877b0b060fcc23a852d00161b640d783c1004e00dc02280a101e2074201bc5a50c3e46f441287c5250214b430482cf03a60bfc3b0800b2eae077c0f581e904ae03240c840278612169418081d3041656a400982c7281604b401b81eb086d00560058193036a075c54285a5073e12842c183f32656059c535877b0fb65d14a4b973300f6146411e8187297a0fe401d81c104d208b49cf400d8282267400581f906020034223822b1a2e2044899850d134100360058301061257f44d0831b1301000604780630c2a00f4006802700020cfc1e9875302125e3c3394001802a0bd403580010a3232dc0a0400180c600340008249049600fc0334001801a00f40318615011e167402c8069000219d403b931726b20f4cb6f945907461baa02cc027001a08f400a82f503f201ac28c875326b20e6c4b8805880d3018c033c027007a1854032c1090ce5009e00a800d047a00f417a81f900c601ac30a808f0d1204d401387ef03b6019419f8bbb05024d6498b839b0cf2)) (q (ReplayFast.packedGroup 6 0xc0128007094a0034005803d118e20448fd927e800f00340058007004a000c2c08993140e27bc3068a531a3e169c1398a7108021a6c0e1881900221bb2006c003003a16940068007004a05a44c98903229201b44088a07226647c4b8189d914c217ec9338a79100a29ca006c00d004e001c53e80250006129450a803d134218342c0869b102247ec50a80f3307a297a013c00d000e000c2c080271326281c015d477102244cc2044027800605a4012400d801a00760038a7d0037000c0188a88801b006c001800d06021a3400380250b0219fc0b4899314e61854306801d04be15a4ad4802f081a011c3d18a612e0618a49d789a3104e209494888e104d613941d883b500e6294a00ec003000e00940b480268037001c0128003003600740b48993004f276413989ca803b0034180825f2b5200e40ab81550a15006e00686130602001c0128a7d0036097c2b495a90072055c0aa82508037000c4d0860d073e129433f89e704b20074084801a803b00342f9861d0c6a18dc98c8a9b14de03c4266840f26462b6a00dc0031342183400685972592146429a8a9b0b46000c2c081c3151100460cd83e9073a000c2c0877b10760f141bf8011099613342678c770692089c3b686472d1900461ce85a70b0219fcb96886d15c60872003c029004a000c2c0800708022e3400796cf14361e544ca8a890fc2146487c8b551509003e0c08108800f00a401280030b02001c5318991094e0af440c877b001e089c0138ae524de2942007c1f50049001e0038029004a000c2008b8d001e2a2452a899500060af440c87550fb6125428c8b5706ba0d7cb4e8a80801f129c50d8227004e0d12003c0290d5204243148003004a100450d8d051329000e001815b000e014c0559703104e1f6c00780250086525a007c00700a6000c0ad9703104e05e43e99291000e014c001815b0022010c03781410442099c30793d7029e0862003c007001e000c084805c801f000c0ad85a503d2458c413801d0155001e008800302b6003c0508007004a090c2c1802b003626c2015c309299e0932003c003001e02840ad947128de062c12680f10d5e208c3ab818b0282001c985400f8156000c0ad800f003a209cbcb8035049a0c7c153401d8022006c23f800302b61f6ca4b8025024e0132007c00302b612140ef831d000604240088615082600ac16d4003802204d4354800b0006003c0938221007e099c0a0860f0c2a4cd419f84df0ede1fb403e80aa801f002c00780a1002204d4354800300a6007404682670442132c0a080ab081e185467d818b0d0a05e42d383a100860fb439d81a30b6e00ec8c68063047a06842e481b90fda077c68d95fb03d10076005818b0282096c00780a10432050c1448585036e00840bc85a7074203cca92400f8d52002c00180110c665ac40048615006e14e49108029053e3344083801d001e0baa008c0410d52002c00182270106017c0a0808d0c1208841338527002207a4aa38809029e05e2008c08300821aa40058003044e017c04682210a4e099c0a08609031620340ef85a90096014c21380ab01420044447404b901a5ac41814041844e020c0ad80ab0096209c3ed805900ba0104a4b8025011a0136133807c8083013421680830a32148402040598106056c026804b104a1f1421681410c1207a400995f529c61464020c04103450136055805301060504304815b2e0620943e2804324e9012ebf3817880830504029804125de0884041852702f2169c30480ab07da06243b2883d1072056c10c833f028e5a74047836300f101060bc85a70c82089c04180250486160c1ce8401222a31dc63d803f02b65f9c41387550fb601643ee919f0b72077a00dc04b0c6e146430a847f053e028401f82ad02b6104c012858300b601940d1862700fe1de40bc824306c201340d9823d2b3e006c020856b046501fe0b195770a05019612180652aea142402040658ffa010202dc615007e146423f9335055a18dc11081c50f3a146cabb837d0345012e01f815b02f218dc28c861508fe0a7c05083a1055a4bbc11082670a36068c02585090bf60c0a025d2ef0442132c0f49575262e315c315971d00c6077c6938218807f1464344800b007e4bbc11085270a36020c0d1861508fe0e0c2db939f2f0a0a34a8440438a3210b4021815b0016002400192ef0442149c28d80830346185431981ad2d3a596433c8367268646341c4944d0dc210acb0683d301120942021c1790b4e14640a0821f03d61aa4314805b01061824b8285270a5e14b4413882504421dec3aa87db0e7e1f1430d92ef004a090c2c1839d16ae0a5490480ad008619442378cd500961be43b18b7d0786625c14b81dd04f1010e04185270442089c0a0821f0576010c601805d0df2074c2cb989716bd016e03f861502f2146402d829f0c6a068c28d822125de0094121949e80b71854354851900b64bbc110851b034618d4032405b8d5210b4257805a80ff1aa4216817908d601fc04a84b700b501fe0559703104a1e4c31483ed229a028490c83a1022a101a03ed70702f101be97792ed0a32068c13887fe80b710045c6827c80af002c018c109006101264c1860d129201bc501404581e6128c0ca841c806b48d40d1400382b602ac0c580350022000c01f8009004a01142008057101a089c01482c30092) (q (ReplayFast.packedGroup 5 0x5e945ef400f80522712006ca750c4e5b845294009800207e4002400180060034004801303a611dc0004009801200140078011154a004c9ba960907ca0cfc00a895d0b5220f41178a92802b0014007801326ea58241c783e5011e00240088aa50006173cb02875107f22a6c17a80508023005c008805f0012003c002800326ea582404785cf037e0cfc1c7875107f246cc17a81470792005200bc009001a000c2c086fb00d100560b78a928027017c008c0090211003e004800d000e29f400380030b0200ac4c94009800616040068009000e264ca3b8819000a294c2d3800f1206050c5a482dd14e60e6c0d2400f8fb64a440018007132618340028581011a29cc0a7978d0a36185409a8a7514e203bc1a0823d00c500260078003000a5ac4004800d045e488401484d301e25f2440c88110fb6457416c8011129e25344aa8b5d1936256428c829a8023488407b942f2d6200242e685bb00be089c35a86bd035a14e40198264801f000c002800d045e00a44ca84d314fe5f2403b8b490b9a2412006c005000e281c9108029001a28140078107003d00360018581000e281c002822f00520adc4089133102e1f1440c87db1412282cb818b5b142a284409a86330c2a280c697829e800f001c0068a090006006c3858227000a07e400c85a5002216040099267002a43e4a6e80170c4e0ac200ac227000a07e400182f52b52093c0b8807b00c20c74a3c823f2bee241a009c00300361c2c113800503f200642d2800b0b02356c00982c729ba0bd40388015065e01d4040401b8022002c2fd8109009d0066005801a8023002c0068a890006002c24287950b02004431491cb081e209441187930dc600744c780010742474425c8023080e24d407881c927ee260406d843d06be26642dc8019106e01ac0b584d2803319fc17a869100320bc200ec00300161e548e588230dc6209c2078629000a07e433f9149057a23fc17a83a1080e03c4a338cf5013a241c47996dd04be4f6a008c00503f2000c005879514a224044c883a10c1a452417e80111032268c07885d90c5622a40f0400d801a015c001400d801a001c501400d8006001c018800b2efa260a003c00d0006011452a800d059e000c2c085a70742001c0e9814300425cb440c94771329001e0008007000a000c2c085e1120a254c00e830d00aa276a000c005000223a200ec0f3000616040334007800e006a008c0110baa17448e9849080235f244d184511021003600182cf0079001e1678003007a4692002c00d0016000c008803d000a001c01280f310b62652008c005001a002c5044005804a000c003800d0016004400280488023) (ReplayFast.packedGroup 2 0x5a0024000800b000e000c2c0800f000a29f448189930b4a452440c88110fb644ccb818a6100220c243d180dd001900460038005000600040058a7d0012240c4c99149102244cc8fa8a52800b0004a398004801f000400294730006001c00480010016003c53e899313b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33231 : (runProg 6 (evenMask 217) (s33231,get4 s33231 0) p33231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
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
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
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
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h74 h78 h79 h96 h103 h106 h110 h112 h120
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s33231 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3858,(R Z7596 u64 64),(R u1 Z8 1)⟩,⟨Z1124,(R (R Z5509 u32 32) u96 96),Z1124,Z1124⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z6454,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u121 Z2945 121),Z7188,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z251,(R (R Z4440 u32 32) u96 96),(R Z7715 u47 47),Z251⟩,⟨Z1349,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1349,Z1349⟩,⟨(R u106 Z2282 106),(R Z6675 u110 110),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7275 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5118 u32 32) u96 96),(R (R Z7831 u47 47) u64 64),(R u78 Z680 78)⟩,⟨(R u78 Z1534 78),(R Z5812 u120 120),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2635,Z6832,Z2635,Z2635⟩,⟨Z3382,(R Z7387 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z966,(R (R (R Z5314 u32 32) u90 90) u96 96),Z966,Z966⟩,⟨(R u4 Z1836 4),Z6186,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2755 53),Z6951,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3682,(R Z7470 u110 110),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3881,Z7641,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1158,(R Z5534 u103 103),Z1158,Z1158⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6514,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u57 Z3001 57),Z7207,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4465 u32 32) u96 96),Z7742,(R (R Z329 u79 79) u103 103)⟩,⟨Z1384,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1384,Z1384⟩,⟨Z2350,Z6719,Z2350,Z2350⟩,⟨Z3206,Z7294,Z3206,Z3206⟩⟩,⟨⟨(R u15 Z716 15),Z5136,(R (R (R Z7850 u47 47) u64 64) u110 110),(R u15 Z716 15)⟩,⟨Z1592,Z5860,Z1592,Z1592⟩,⟨Z2671,(R Z6862 u64 64),Z2671,Z2671⟩,⟨Z3501,Z7412,Z3501,Z3501⟩⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z5351 u32 32) u90 90) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1885 53),Z6262,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2806,Z6983,Z2806,Z2806⟩,⟨Z3732,(R Z7488 u64 64),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4179,Z7665,(R u4 Z153 4)⟩,⟨Z1189,(R (R Z5590 u32 32) u96 96),Z1189,Z1189⟩,⟨Z2217,(R Z6558 u47 47),Z2217,Z2217⟩,⟨(R u121 Z3039 121),Z7232,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4608 u120 120),Z7776,(R u68 Z366 68)⟩,⟨(R Z1420 u32 32),(R (R Z5689 u112 112) u120 120),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2472,Z6762,Z2472,Z2472⟩,⟨Z3256,Z7318,Z3256,Z3256⟩⟩,⟨⟨(R u65 Z851 65),(R Z5206 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1715,Z5994,Z1715,Z1715⟩,⟨(R Z2714 u120 120),Z6910,(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3568,Z7432,Z3568,Z3568⟩⟩,⟨⟨(R u117 Z1056 117),(R (R Z5401 u90 90) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1946,Z6326,Z1946,Z1946⟩,⟨Z2875,Z7010,Z2875,Z2875⟩,⟨Z3775,Z7524,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4328 u103 103),(R (R Z7686 u47 47) u64 64),(R u1 Z181 1)⟩,⟨(R u121 Z1276 121),(R (R Z5617 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2237,(R Z6638 u110 110),Z2237,Z2237⟩,⟨Z3089,Z7255,Z3089,Z3089⟩⟩,⟨⟨(R (R (R Z541 u73 73) u76 76) u79 79),Z4704,(R Z7805 u47 47),(R (R (R Z541 u73 73) u76 76) u79 79)⟩,⟨Z1476,(R (R (R Z5734 u103 103) u112 112) u120 120),Z1476,Z1476⟩,⟨Z2582,Z6795,Z2582,Z2582⟩,⟨Z3327,(R Z7352 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R (R Z916 u66 66) u90 90),Z5250,(R (R Z916 u66 66) u90 90),(R (R Z916 u66 66) u90 90)⟩,⟨Z1789,Z6061,Z1789,Z1789⟩,⟨(R u117 Z2738 117),(R Z6931 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3602,Z7451,Z3602,Z3602⟩⟩,⟨⟨Z1093,(R (R (R Z5439 u32 32) u96 96) u120 120),Z1093,Z1093⟩,⟨(R Z2002 u47 47),(R Z6386 u110 110),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z2927 57),(R Z7032 u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z3803,(R Z7560 u64 64),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R Z7604 u64 64),(R u1 Z15 1)⟩,⟨Z1128,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1128,Z1128⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),Z6474,(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z2950 57),Z7192,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4445 u32 32) u96 96),Z7721,(R u78 Z263 78)⟩,⟨Z1367,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1367,Z1367⟩,⟨(R Z2316 u47 47),(R (R Z6689 u47 47) u110 110),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7280 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z5122 u32 32) u96 96),(R Z7836 u64 64),(R u78 Z686 78)⟩,⟨Z1553,Z5826,Z1553,Z1553⟩,⟨Z2647,Z6842,Z2647,Z2647⟩,⟨Z3469,(R (R Z7396 u47 47) u64 64),Z3469,Z3469⟩⟩,⟨⟨Z970,(R (R Z5336 u90 90) u120 120),Z970,Z970⟩,⟨(R u68 Z1851 68),Z6202,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2759 53),(R Z6958 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3690,Z7474,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3885,Z7645,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1165,(R Z5539 u103 103),Z1165,Z1165⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z6530 u64 64),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u57 Z3011 57),(R Z7212 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4487 u112 112),Z7754,(R u4 Z335 4)⟩,⟨Z1389,(R Z5655 u103 103),Z1389,Z1389⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z6727 u110 110),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3211,Z7299,Z3211,Z3211⟩⟩,⟨⟨Z758,(R (R Z5144 u103 103) u120 120),Z758,Z758⟩,⟨(R Z1601 u96 96),Z5872,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2678,Z6872,Z2678,Z2678⟩,⟨Z3527,Z7417,Z3527,Z3527⟩⟩,⟨⟨(R u68 Z1010 68),(R Z5357 u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1914 117),(R Z6278 u110 110),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2810 53),(R Z6991 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3738,Z7504,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4228 u112 112),Z7673,(R u4 Z157 4)⟩,⟨Z1209,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1209,Z1209⟩,⟨Z2222,(R Z6568 u64 64),Z2222,Z2222⟩,⟨Z3068,Z7238,Z3068,Z3068⟩⟩,⟨⟨(R u68 Z373 68),Z4644,(R Z7784 u47 47),(R u68 Z373 68)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5695,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6775 u110 110),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3260,Z7334,Z3260,Z3260⟩⟩,⟨⟨Z869,(R (R Z5222 u32 32) u96 96),Z869,Z869⟩,⟨(R Z1736 u42 42),Z6010,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2718 u120 120),(R Z6914 u47 47),(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3577,Z7436,Z3577,Z3577⟩⟩,⟨⟨(R u117 Z1064 117),(R (R Z5408 u90 90) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1950,Z6342,Z1950,Z1950⟩,⟨Z2882,Z7016,Z2882,Z2882⟩,⟨Z3782,(R Z7528 u47 47),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4376,Z7691,(R u65 Z206 65)⟩,⟨Z1290,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1290,Z1290⟩,⟨Z2241,Z6653,Z2241,Z2241⟩,⟨Z3094,Z7259,Z3094,Z3094⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5075 u32 32) u90 90) u96 96),(R Z7813 u110 110),(R u4 Z555 4)⟩,⟨Z1487,(R Z5741 u103 103),Z1487,Z1487⟩,⟨Z2601,(R Z6802 u110 110),Z2601,Z2601⟩,⟨Z3351,(R Z7361 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z940,(R Z5262 u103 103),Z940,Z940⟩,⟨(R Z1814 u103 103),Z6074,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2742 117),Z6935,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3633,Z7455,Z3633,Z3633⟩⟩,⟨⟨Z1101,Z5451,Z1101,Z1101⟩,⟨Z2033,Z6402,Z2033,Z2033⟩,⟨(R u121 Z2932 121),(R Z7036 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3826,Z7568,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R Z7620 u47 47),(R u65 Z26 65)⟩,⟨Z1134,(R (R Z5518 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u57 Z2102 57),(R Z6490 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2973 121),Z7196,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z277 u66 66),(R (R Z4452 u32 32) u96 96),(R Z7728 u110 110),(R Z277 u66 66)⟩,⟨Z1372,(R (R Z5641 u32 32) u96 96),Z1372,Z1372⟩,⟨(R Z2321 u47 47),(R (R Z6698 u64 64) u110 110),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3177,(R Z7286 u64 64),Z3177,Z3177⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),(R (R Z5126 u32 32) u96 96),(R Z7840 u47 47),(R u78 (R u74 Z695 74) 78)⟩,⟨(R u15 Z1567 15),Z5837,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2660,(R Z6852 u110 110),Z2660,Z2660⟩,⟨Z3488,Z7400,Z3488,Z3488⟩⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5343 u32 32) u90 90) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),(R Z6221 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2763 53),Z6965,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3718,(R Z7478 u64 64),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4136,Z7650,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1176,(R Z5562 u120 120),Z1176,Z1176⟩,⟨Z2193,Z6538,Z2193,Z2193⟩,⟨(R u57 Z3015 57),Z7220,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4524 u103 103),(R Z7758 u64 64),(R u4 Z345 4)⟩,⟨Z1393,(R (R Z5659 u103 103) u120 120),Z1393,Z1393⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z6750,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7304 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R Z5174 u112 112) u120 120),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1659,Z5966,Z1659,Z1659⟩,⟨Z2690,(R (R Z6880 u64 64) u110 110),Z2690,Z2690⟩,⟨Z3540,Z7424,Z3540,Z3540⟩⟩,⟨⟨(R u68 Z1016 68),(R (R Z5371 u90 90) u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1929,Z6302,Z1929,Z1929⟩,⟨(R u53 Z2820 53),Z6999,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3745,(R Z7511 u64 64),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4268 u90 90),(R Z7677 u64 64),(R u68 Z163 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z5599 u32 32) u96 96) u103 103),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2226,Z6602,Z2226,Z2226⟩,⟨(R Z3075 u64 64),Z7243,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z384,(R Z4656 u112 112),(R Z7790 u64 64),Z384⟩,⟨Z1449,Z5700,Z1449,Z1449⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6781,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R (R Z3311 u112 112) u120 120),Z7341,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨Z887,(R (R Z5239 u32 32) u96 96),Z887,Z887⟩,⟨(R u106 Z1743 106),(R Z6026 u64 64),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2726 53),Z6920,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3586,Z7442,Z3586,Z3586⟩⟩,⟨⟨Z1070,(R Z5424 u112 112),Z1070,Z1070⟩,⟨(R Z1971 u110 110),Z6358,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2914 57),(R Z7023 u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3787,Z7540,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4423 u32 32) u96 96),Z7699,(R u65 Z213 65)⟩,⟨Z1310,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1310,Z1310⟩,⟨Z2259,(R Z6659 u110 110),Z2259,Z2259⟩,⟨Z3098,Z7263,Z3098,Z3098⟩⟩,⟨⟨Z599,(R (R Z5084 u90 90) u120 120),(R Z7819 u110 110),Z599⟩,⟨Z1498,(R Z5792 u120 120),Z1498,Z1498⟩,⟨Z2608,Z6821,Z2608,Z2608⟩,⟨Z3357,(R Z7367 u47 47),Z3357,Z3357⟩⟩,⟨⟨Z948,(R Z5267 u103 103),Z948,Z948⟩,⟨Z1818,(R Z6086 u110 110),Z1818,Z1818⟩,⟨(R u117 Z2747 117),Z6940,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3642,Z7459,Z3642,Z3642⟩⟩,⟨⟨Z1113,Z5475,Z1113,Z1113⟩,⟨Z2042,Z6422,Z2042,Z2042⟩,⟨(R u121 Z2937 121),Z7178,(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨Z3830,Z7578,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3877,(R (R Z7631 u47 47) u64 64),(R u65 Z33 65)⟩,⟨Z1151,(R Z5525 u112 112),Z1151,Z1151⟩,⟨(R u121 Z2121 121),Z6494,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7200,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4460 u32 32) u96 96),Z7736,(R u15 Z301 15)⟩,⟨Z1377,(R (R Z5645 u32 32) u96 96),Z1377,Z1377⟩,⟨(R Z2344 u110 110),(R Z6710 u64 64),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3182 u64 64),(R Z7290 u47 47),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u15 Z708 15),(R Z5131 u112 112),(R (R Z7845 u64 64) u110 110),(R u15 Z708 15)⟩,⟨Z1571,(R (R Z5843 u112 112) u120 120),Z1571,Z1571⟩,⟨Z2666,Z6857,Z2666,Z2666⟩,⟨Z3495,Z7405,Z3495,Z3495⟩⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),Z6238,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2787 117),Z6973,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3725,(R Z7484 u110 110),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4144,(R Z7659 u64 64),(R u4 Z147 4)⟩,⟨Z1180,(R (R Z5568 u112 112) u120 120),Z1180,Z1180⟩,⟨(R Z2212 u47 47),Z6549,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3029 121),Z7227,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4544 u103 103),(R (R Z7765 u64 64) u110 110),(R u4 Z352 4)⟩,⟨Z1404,(R Z5680 u112 112),Z1404,Z1404⟩,⟨(R (R Z2453 u79 79) u103 103),Z6756,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3245,Z7312,Z3245,Z3245⟩⟩,⟨⟨(R u65 Z840 65),(R Z5200 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),Z5982,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2701,Z6906,Z2701,Z2701⟩,⟨Z3548,Z7428,Z3548,Z3548⟩⟩,⟨⟨(R u53 Z1038 53),(R (R Z5393 u90 90) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1939,Z6314,Z1939,Z1939⟩,⟨(R u117 Z2845 117),(R Z7005 u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3759,(R Z7518 u110 110),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R Z4288 u90 90) u112 112),(R (R Z7682 u47 47) u110 110),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨(R u57 Z1239 57),(R (R (R (R Z5604 u32 32) u96 96) u103 103) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2233,Z6622,Z2233,Z2233⟩,⟨Z3085,(R Z7247 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z505 15),(R Z4668 u112 112),(R Z7796 u64 64),(R u15 Z505 15)⟩,⟨Z1471,(R Z5726 u103 103),Z1471,Z1471⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6786,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),Z7347,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R (R Z911 u66 66) u90 90),(R (R Z5244 u32 32) u96 96),(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,⟨(R u106 Z1755 106),Z6046,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2732 53),Z6927,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3593,Z7447,Z3593,Z3593⟩⟩,⟨⟨Z1082,(R (R Z5435 u32 32) u96 96),Z1082,Z1082⟩,⟨(R Z1976 u110 110),Z6370,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2920 57),(R Z7027 u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3797,(R Z7554 u47 47),Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z225,(R (R Z4433 u32 32) u96 96),(R Z7704 u64 64),Z225⟩,⟨(R Z1314 u10 10),(R (R Z5629 u32 32) u96 96),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2267,(R Z6670 u64 64),Z2267,Z2267⟩,⟨Z3102,(R Z7268 u110 110),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z635 78),Z5107,(R Z7824 u47 47),(R u78 Z635 78)⟩,⟨Z1507,Z5804,Z1507,Z1507⟩,⟨Z2623,(R Z6826 u47 47),Z2623,Z2623⟩,⟨Z3375,Z7375,Z3375,Z3375⟩⟩,⟨⟨Z956,(R Z5293 u112 112),Z956,Z956⟩,⟨(R u4 Z1828 4),Z6170,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),Z6944,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3671,(R Z7464 u110 110),Z3671,Z3671⟩⟩,⟨⟨Z1118,(R (R Z5490 u112 112) u120 120),Z1118,Z1118⟩,⟨Z2050,Z6442,Z2050,Z2050⟩,⟨(R u121 Z2941 121),Z7183,(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨Z3837,Z7586,Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3859,Z7599,(R u1 Z11 1)⟩,⟨Z1125,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1125,Z1125⟩,⟨(R (R Z2078 u103 103) u112 112),Z6462,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z2946,Z7189,Z2946,Z2946⟩⟩,⟨⟨(R Z253 u14 14),(R (R (R Z4441 u32 32) u96 96) u112 112),Z7718,(R Z253 u14 14)⟩,⟨Z1358,(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),Z1358,Z1358⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6678 u47 47),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7277 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z5119 u32 32) u96 96),(R Z7832 u64 64),(R u78 Z681 78)⟩,⟨(R u78 Z1536 78),(R Z5813 u120 120),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2639,Z6833,Z2639,Z2639⟩,⟨Z3410,(R (R Z7392 u47 47) u110 110),Z3410,Z3410⟩⟩,⟨⟨Z967,(R (R (R Z5327 u32 32) u90 90) u96 96),Z967,Z967⟩,⟨(R u4 Z1837 4),Z6190,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2756 53),Z6953,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3683,(R Z7471 u47 47),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z88,Z3882,(R Z7642 u64 64),Z88⟩,⟨Z1160,(R (R Z5535 u103 103) u112 112),Z1160,Z1160⟩,⟨(R u106 Z2176 106),(R Z6518 u110 110),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3002 57),Z7208,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z4468 u32 32) u96 96),(R Z7747 u64 64),(R (R Z332 u79 79) u103 103)⟩,⟨Z1386,(R (R Z5650 u32 32) u96 96),Z1386,Z1386⟩,⟨Z2351,Z6722,Z2351,Z2351⟩,⟨(R Z3207 u110 110),Z7295,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u15 Z717 15),(R Z5140 u103 103),(R (R Z7851 u64 64) u110 110),(R u15 Z717 15)⟩,⟨Z1594,(R Z5864 u120 120),Z1594,Z1594⟩,⟨Z2672,(R Z6868 u64 64),Z2672,Z2672⟩,⟨Z3503,Z7413,Z3503,Z3503⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z5352 u90 90) u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),Z6266,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2807 53),Z6984,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3733,Z7491,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4204 u32 32) u96 96),(R Z7666 u64 64),(R u4 Z154 4)⟩,⟨Z1192,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1192,Z1192⟩,⟨Z2219,Z6561,Z2219,Z2219⟩,⟨(R u121 Z3040 121),(R Z7235 u47 47),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4616,(R Z7781 u64 64),(R u68 Z367 68)⟩,⟨Z1429,(R Z5691 u112 112),Z1429,Z1429⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6763 u64 64),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3257,Z7326,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z854 65),(R Z5207 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1724,Z5998,Z1724,Z1724⟩,⟨(R Z2715 u120 120),Z6911,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3570,(R Z7433 u64 64),Z3570,Z3570⟩⟩,⟨⟨(R u117 Z1058 117),(R Z5403 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1947,Z6330,Z1947,Z1947⟩,⟨Z2878,(R Z7012 u110 110),Z2878,Z2878⟩,⟨Z3776,Z7525,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4344 u112 112),(R Z7687 u64 64),(R u1 Z182 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2238,(R Z6642 u47 47),Z2238,Z2238⟩,⟨Z3091,(R Z7256 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4716 u120 120),Z7806,(R (R Z544 u76 76) u79 79)⟩,⟨Z1478,(R (R Z5736 u103 103) u112 112),Z1478,Z1478⟩,⟨Z2583,Z6796,Z2583,Z2583⟩,⟨Z3331,Z7354,Z3331,Z3331⟩⟩,⟨⟨Z917,(R Z5251 u112 112),Z917,Z917⟩,⟨Z1799,Z6062,Z1799,Z1799⟩,⟨(R u117 Z2739 117),Z6932,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3613,(R Z7452 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z1095,(R (R Z5440 u32 32) u96 96),Z1095,Z1095⟩,⟨(R Z2003 u47 47),(R Z6390 u47 47),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2928 57),(R (R Z7033 u64 64) u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3806,(R (R Z7561 u47 47) u110 110),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3863,Z7606,(R u1 Z17 1)⟩,⟨Z1129,(R (R Z5515 u32 32) u96 96),Z1129,Z1129⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z6478 u110 110),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z2951 57),Z7193,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z264,(R (R Z4447 u32 32) u96 96),(R Z7722 u64 64),Z264⟩,⟨Z1368,(R (R Z5638 u32 32) u96 96),Z1368,Z1368⟩,⟨(R Z2318 u47 47),(R (R Z6690 u47 47) u110 110),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7281,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R (R (R Z5123 u32 32) u96 96) u120 120),(R (R Z7837 u47 47) u110 110),(R u78 (R u74 Z689 74) 78)⟩,⟨Z1564,Z5830,Z1564,Z1564⟩,⟨Z2649,(R Z6845 u47 47),Z2649,Z2649⟩,⟨Z3470,(R Z7397 u64 64),Z3470,Z3470⟩⟩,⟨⟨(R u4 Z973 4),(R Z5338 u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),Z6206,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2760 53),Z6961,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3691,(R Z7475 u110 110),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3886,Z7646,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1166,(R Z5540 u103 103),Z1166,Z1166⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6532 u64 64),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u57 Z3012 57),Z7213,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4488 u112 112),(R Z7755 u110 110),(R u4 Z339 4)⟩,⟨Z1390,(R (R Z5656 u103 103) u112 112),Z1390,Z1390⟩,⟨(R (R Z2371 u14 14) u42 42),(R Z6728 u47 47),(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7301,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z765 15),(R Z5161 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5914,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2679,(R Z6873 u64 64),Z2679,Z2679⟩,⟨Z3528,(R Z7419 u110 110),Z3528,Z3528⟩⟩,⟨⟨(R u68 Z1012 68),(R Z5361 u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1917 117),Z6286,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2817 53),Z6992,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3739,(R Z7508 u110 110),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4261 u32 32) u90 90) u96 96),(R Z7674 u110 110),(R u4 Z158 4)⟩,⟨Z1211,(R (R Z5595 u32 32) u96 96),Z1211,Z1211⟩,⟨Z2223,Z6574,Z2223,Z2223⟩,⟨Z3072,Z7239,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z377 68),(R Z4651 u112 112),Z7785,(R u68 Z377 68)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5696,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6777,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3261,Z7335,Z3261,Z3261⟩⟩,⟨⟨Z879,(R (R Z5235 u32 32) u96 96),Z879,Z879⟩,⟨(R Z1737 u42 42),(R Z6014 u110 110),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u53 Z2721 53),Z6915,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3582,Z7438,Z3582,Z3582⟩⟩,⟨⟨(R u117 Z1065 117),(R Z5409 u90 90),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1951,(R Z6346 u64 64),Z1951,Z1951⟩,⟨(R Z2883 u64 64),(R Z7019 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3783,(R Z7530 u64 64),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4380 u103 103),(R Z7696 u64 64),(R u65 Z207 65)⟩,⟨Z1293,(R (R Z5622 u32 32) u96 96),Z1293,Z1293⟩,⟨Z2242,Z6654,Z2242,Z2242⟩,⟨Z3095,Z7260,Z3095,Z3095⟩⟩,⟨⟨(R u4 Z563 4),(R Z5076 u90 90),(R (R Z7814 u64 64) u110 110),(R u4 Z563 4)⟩,⟨Z1495,(R (R Z5743 u103 103) u120 120),Z1495,Z1495⟩,⟨Z2602,(R Z6803 u47 47),Z2602,Z2602⟩,⟨Z3352,Z7364,Z3352,Z3352⟩⟩,⟨⟨Z941,(R Z5263 u103 103),Z941,Z941⟩,⟨Z1815,Z6077,Z1815,Z1815⟩,⟨(R u117 Z2743 117),Z6936,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3635,Z7456,Z3635,Z3635⟩⟩,⟨⟨Z1104,Z5452,Z1104,Z1104⟩,⟨Z2034,Z6406,Z2034,Z2034⟩,⟨(R u121 Z2933 121),Z7173,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3827,(R Z7575 u47 47),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,Z7621,(R u65 Z27 65)⟩,⟨Z1135,(R (R Z5519 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6491 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2974 121),Z7197,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z281,(R (R (R Z4453 u32 32) u96 96) u120 120),(R (R Z7729 u64 64) u110 110),Z281⟩,⟨Z1373,(R (R Z5642 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2334,(R Z6702 u47 47),Z2334,Z2334⟩,⟨(R Z3179 u64 64),(R (R Z7287 u47 47) u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5127 u103 103),(R (R Z7841 u47 47) u64 64),(R (R u78 Z702 78) u110 110)⟩,⟨Z1568,(R Z5838 u112 112),Z1568,Z1568⟩,⟨Z2661,Z6854,Z2661,Z2661⟩,⟨Z3489,Z7401,Z3489,Z3489⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5344 u32 32) u90 90) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),(R Z6222 u47 47),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2784 117),(R Z6968 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3719,(R Z7480 u47 47),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4137 u32 32) u96 96),(R Z7651 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1177,Z5563,Z1177,Z1177⟩,⟨Z2198,Z6541,Z2198,Z2198⟩,⟨(R u121 Z3026 121),Z7221,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4528 u103 103) u112 112),(R Z7759 u110 110),(R u4 Z346 4)⟩,⟨Z1394,(R Z5660 u103 103),Z1394,Z1394⟩,⟨(R (R Z2450 u79 79) u112 112),Z6752,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨(R Z3237 u47 47),Z7305,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z811,(R Z5183 u120 120),Z811,Z811⟩,⟨(R u1 Z1663 1),Z5970,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2692,Z6901,Z2692,Z2692⟩,⟨Z3542,Z7425,Z3542,Z3542⟩⟩,⟨⟨Z1023,(R (R Z5383 u90 90) u112 112),Z1023,Z1023⟩,⟨Z1931,Z6306,Z1931,Z1931⟩,⟨(R u53 Z2821 53),(R Z7000 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3746,Z7512,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4272 u90 90) u103 103),(R Z7678 u110 110),(R u68 Z169 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z5600 u32 32) u96 96) u103 103),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2228,Z6606,Z2228,Z2228⟩,⟨Z3076,(R Z7244 u110 110),Z3076,Z3076⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4657 u112 112) u120 120),(R (R Z7791 u47 47) u110 110),(R u1 Z398 1)⟩,⟨Z1450,(R Z5703 u120 120),Z1450,Z1450⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6782,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7342 u64 64),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z888,(R (R (R Z5240 u32 32) u96 96) u112 112),Z888,Z888⟩,⟨Z1744,Z6034,Z1744,Z1744⟩,⟨(R u53 Z2728 53),Z6923,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3587,(R Z7443 u64 64),Z3587,Z3587⟩⟩,⟨⟨Z1076,(R (R Z5431 u32 32) u96 96),Z1076,Z1076⟩,⟨(R Z1972 u110 110),Z6361,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2916 57),(R Z7024 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3789,(R Z7551 u64 64),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4424 u32 32) u96 96),Z7700,(R u65 Z214 65)⟩,⟨(R Z1311 u10 10),(R (R Z5626 u32 32) u96 96),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2261,(R Z6662 u47 47),Z2261,Z2261⟩,⟨Z3099,(R Z7264 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z5089 u32 32) u96 96),(R Z7820 u47 47),(R u15 Z615 15)⟩,⟨Z1499,(R Z5796 u112 112),Z1499,Z1499⟩,⟨Z2610,Z6822,Z2610,Z2610⟩,⟨Z3359,Z7368,Z3359,Z3359⟩⟩,⟨⟨Z950,(R Z5285 u112 112),Z950,Z950⟩,⟨(R u4 Z1822 4),Z6094,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2748 117),Z6941,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3644,(R Z7460 u64 64),Z3644,Z3644⟩⟩,⟨⟨Z1114,Z5479,Z1114,Z1114⟩,⟨Z2044,Z6426,Z2044,Z2044⟩,⟨(R u121 Z2938 121),Z7179,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z3832,Z7579,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3878,Z7635,(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1153,Z5526,Z1153,Z1153⟩,⟨(R u121 Z2126 121),Z6498,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7201 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z304,(R (R Z4461 u32 32) u96 96),(R Z7737 u110 110),Z304⟩,⟨Z1378,(R (R Z5646 u32 32) u96 96),Z1378,Z1378⟩,⟨(R Z2345 u110 110),Z6714,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3183,(R (R Z7291 u47 47) u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z710 15),Z5132,(R Z7846 u47 47),(R u15 Z710 15)⟩,⟨(R u15 Z1572 15),(R (R Z5848 u112 112) u120 120),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2667,(R Z6859 u110 110),Z2667,Z2667⟩,⟨Z3496,(R Z7407 u110 110),Z3496,Z3496⟩⟩,⟨⟨(R u4 Z989 4),(R (R (R (R Z5348 u32 32) u90 90) u96 96) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,Z6246,Z1871,Z1871⟩,⟨(R u117 Z2788 117),Z6976,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3727,(R (R Z7485 u64 64) u110 110),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4148 u103 103),Z7660,(R u4 Z149 4)⟩,⟨Z1181,(R Z5583 u120 120),Z1181,Z1181⟩,⟨(R Z2214 u47 47),(R Z6553 u110 110),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z3036 121),Z7228,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4548 u103 103),(R (R Z7767 u47 47) u64 64),(R u4 Z353 4)⟩,⟨Z1410,Z5681,Z1410,Z1410⟩,⟨Z2465,Z6758,Z2465,Z2465⟩,⟨Z3246,Z7313,Z3246,Z3246⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5201 u90 90) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),Z5986,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2706,Z6907,Z2706,Z2706⟩,⟨Z3550,Z7429,Z3550,Z3550⟩⟩,⟨⟨(R u53 Z1041 53),(R (R Z5397 u90 90) u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1941,Z6316,Z1941,Z1941⟩,⟨(R u117 Z2847 117),(R Z7006 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3761,Z7520,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z175,(R Z4303 u90 90),(R Z7683 u110 110),Z175⟩,⟨(R u57 Z1242 57),(R (R (R Z5605 u32 32) u96 96) u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2234,(R Z6626 u64 64),Z2234,Z2234⟩,⟨Z3086,Z7248,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z512 15),Z4676,Z7801,(R u15 Z512 15)⟩,⟨Z1472,(R Z5730 u103 103),Z1472,Z1472⟩,⟨Z2560,Z6787,Z2560,Z2560⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z7348,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R Z913 u66 66),(R (R Z5245 u32 32) u96 96),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R Z1761 u66 66),Z6050,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u53 Z2735 53),(R Z6928 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3594,Z7448,Z3594,Z3594⟩⟩,⟨⟨Z1087,(R (R (R Z5436 u32 32) u96 96) u112 112),Z1087,Z1087⟩,⟨Z1984,Z6374,Z1984,Z1984⟩,⟨(R u57 Z2921 57),(R Z7028 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3799,Z7555,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z228,(R (R Z4436 u32 32) u96 96),Z7706,Z228⟩,⟨Z1341,(R (R Z5630 u32 32) u96 96),Z1341,Z1341⟩,⟨(R Z2268 u42 42),(R Z6671 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3103,(R Z7269 u47 47),Z3103,Z3103⟩⟩,⟨⟨Z645,(R Z5111 u120 120),(R Z7826 u64 64),Z645⟩,⟨Z1509,(R Z5807 u120 120),Z1509,Z1509⟩,⟨Z2632,Z6827,Z2632,Z2632⟩,⟨Z3376,(R Z7384 u110 110),Z3376,Z3376⟩⟩,⟨⟨Z958,(R (R Z5294 u112 112) u120 120),Z958,Z958⟩,⟨(R u4 Z1831 4),Z6174,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2752 117),(R Z6945 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3675,Z7466,Z3675,Z3675⟩⟩,⟨⟨Z1119,(R Z5492 u112 112),Z1119,Z1119⟩,⟨Z2052,(R Z6446 u64 64),Z2052,Z2052⟩,⟨(R u121 Z2942 121),(R Z7184 u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z3839,(R Z7587 u64 64),Z3839,Z3839⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R Z7601 u110 110),(R u1 Z13 1)⟩,⟨Z1126,(R (R Z5512 u32 32) u96 96),Z1126,Z1126⟩,⟨(R (R Z2079 u103 103) u120 120),Z6466,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u57 Z2947 57),Z7190,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z254 u14 14),(R (R (R Z4443 u32 32) u96 96) u112 112),(R Z7719 u110 110),(R Z254 u14 14)⟩,⟨Z1363,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1363,Z1363⟩,⟨Z2295,Z6682,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7278,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R (R (R Z5120 u32 32) u96 96) u112 112),(R Z7833 u110 110),(R u78 (R u74 Z683 74) 78)⟩,⟨(R u78 Z1546 78),(R Z5817 u112 112),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2645,(R Z6835 u110 110),Z2645,Z2645⟩,⟨Z3422,(R (R Z7394 u64 64) u110 110),Z3422,Z3422⟩⟩,⟨⟨Z968,(R (R Z5329 u90 90) u103 103),Z968,Z968⟩,⟨(R u4 Z1838 4),Z6193,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2757 53),(R Z6955 u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3684,Z7472,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3883,Z7643,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1161,(R Z5536 u103 103),Z1161,Z1161⟩,⟨(R u106 (R u74 Z2177 74) 106),(R Z6522 u47 47),(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u57 Z3003 57),Z7209,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4472 u103 103),Z7748,(R (R Z333 u79 79) u103 103)⟩,⟨Z1387,(R (R Z5651 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2356,Z6723,Z2356,Z2356⟩,⟨(R Z3208 u110 110),Z7296,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z5141 u103 103) u112 112),(R (R Z7852 u47 47) u64 64),(R u15 Z719 15)⟩,⟨Z1597,(R Z5865 u120 120),Z1597,Z1597⟩,⟨Z2673,(R Z6870 u110 110),Z2673,Z2673⟩,⟨Z3505,Z7414,Z3505,Z3505⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5355 u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1905 117),Z6270,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2808 53),(R Z6989 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3735,Z7501,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4212 u103 103),Z7671,(R u4 Z155 4)⟩,⟨(R Z1203 u32 32),(R (R Z5592 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2220,Z6562,Z2220,Z2220⟩,⟨(R u121 Z3041 121),Z7236,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4624 u112 112),Z7782,(R u68 Z371 68)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5693,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6771,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3258,Z7330,Z3258,Z3258⟩⟩,⟨⟨Z859,(R (R Z5209 u32 32) u96 96),Z859,Z859⟩,⟨(R Z1734 u42 42),Z6002,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2716,Z6912,Z2716,Z2716⟩,⟨Z3574,Z7434,Z3574,Z3574⟩⟩,⟨⟨(R u117 Z1059 117),(R (R Z5404 u90 90) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1948,(R Z6334 u110 110),Z1948,Z1948⟩,⟨(R Z2880 u64 64),Z7014,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3778,Z7526,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4369 u32 32) u96 96),Z7688,(R u1 Z186 1)⟩,⟨(R (R Z1282 u73 73) u90 90),(R (R Z5619 u32 32) u96 96),(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨Z2239,Z6646,Z2239,Z2239⟩,⟨Z3092,Z7257,Z3092,Z3092⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z5060 u32 32) u96 96),(R Z7807 u64 64),(R u4 Z551 4)⟩,⟨Z1479,(R (R Z5737 u103 103) u112 112),Z1479,Z1479⟩,⟨Z2585,Z6798,Z2585,Z2585⟩,⟨Z3337,Z7356,Z3337,Z3337⟩⟩,⟨⟨Z935,Z5256,Z935,Z935⟩,⟨Z1805,Z6066,Z1805,Z1805⟩,⟨(R u117 Z2740 117),Z6933,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3620,Z7453,Z3620,Z3620⟩⟩,⟨⟨Z1098,(R (R Z5441 u32 32) u96 96),Z1098,Z1098⟩,⟨Z2030,Z6394,Z2030,Z2030⟩,⟨(R u57 Z2929 57),(R Z7034 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3808,(R Z7562 u110 110),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R Z7608 u110 110),(R u1 Z18 1)⟩,⟨Z1130,(R (R Z5516 u32 32) u96 96),Z1130,Z1130⟩,⟨Z2083,Z6486,Z2083,Z2083⟩,⟨(R u57 Z2953 57),Z7194,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4448 u32 32) u96 96),(R Z7724 u47 47),(R u78 Z269 78)⟩,⟨Z1369,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1369,Z1369⟩,⟨(R Z2319 u47 47),(R Z6694 u110 110),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7282 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 (R u74 Z690 74) 78),(R (R Z5124 u32 32) u96 96),(R Z7838 u110 110),(R u78 (R u74 Z690 74) 78)⟩,⟨(R u15 Z1565 15),(R Z5833 u120 120),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2658,(R Z6847 u64 64),Z2658,Z2658⟩,⟨Z3471,Z7398,Z3471,Z3471⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5340 u32 32) u90 90) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),Z6214,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2761 53),Z6962,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3692,(R Z7476 u47 47),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z3922 u32 32) u96 96),Z7647,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1172,(R Z5555 u120 120),Z1172,Z1172⟩,⟨Z2189,Z6533,Z2189,Z2189⟩,⟨(R u57 Z3013 57),Z7217,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4504,(R Z7756 u47 47),(R u4 Z340 4)⟩,⟨Z1391,(R Z5657 u103 103),Z1391,Z1391⟩,⟨Z2439,(R Z6730 u64 64),Z2439,Z2439⟩,⟨(R Z3233 u64 64),Z7302,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z767 15),(R Z5168 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5954,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2683,(R Z6877 u64 64),Z2683,Z2683⟩,⟨Z3531,Z7421,Z3531,Z3531⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z5365 u90 90) u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1919 u103 103),Z6294,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2818 53),(R Z6997 u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3741,(R Z7509 u47 47),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4263 u32 32) u90 90) u96 96),(R Z7675 u47 47),(R u68 Z160 68)⟩,⟨(R Z1229 u96 96),(R (R Z5596 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2224,Z6577,Z2224,Z2224⟩,⟨(R Z3073 u64 64),Z7240,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4652 u112 112),(R Z7786 u64 64),(R u68 Z378 68)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5698 u120 120),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6779,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3263,Z7337,Z3263,Z3263⟩⟩,⟨⟨Z882,(R (R (R Z5236 u32 32) u96 96) u103 103),Z882,Z882⟩,⟨(R Z1738 u42 42),(R Z6018 u47 47),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2724 53),(R Z6916 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3583,(R Z7440 u110 110),Z3583,Z3583⟩⟩,⟨⟨(R u117 Z1067 117),(R (R Z5412 u90 90) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1962,Z6350,Z1962,Z1962⟩,⟨(R Z2884 u64 64),Z7020,(R Z2884 u64 64),(R Z2884 u64 64)⟩,⟨Z3784,(R Z7535 u110 110),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4408 u120 120),Z7697,(R u65 Z208 65)⟩,⟨Z1299,(R (R Z5623 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2248,(R Z6657 u110 110),Z2248,Z2248⟩,⟨Z3096,(R Z7261 u110 110),Z3096,Z3096⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z5077 u90 90) u103 103),(R (R Z7816 u47 47) u64 64),(R u4 Z564 4)⟩,⟨Z1496,(R (R Z5748 u103 103) u120 120),Z1496,Z1496⟩,⟨Z2605,(R Z6805 u64 64),Z2605,Z2605⟩,⟨Z3353,Z7365,Z3353,Z3353⟩⟩,⟨⟨Z942,(R (R Z5264 u103 103) u120 120),Z942,Z942⟩,⟨(R Z1816 u103 103),Z6078,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2744 117),Z6937,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3639,(R Z7457 u110 110),Z3639,Z3639⟩⟩,⟨⟨Z1105,(R (R Z5460 u103 103) u120 120),Z1105,Z1105⟩,⟨Z2038,Z6409,Z2038,Z2038⟩,⟨(R u121 Z2934 121),Z7176,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3828,Z7576,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R Z7626 u64 64),(R u65 Z29 65)⟩,⟨Z1137,(R (R Z5520 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6492 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7198 u110 110),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u15 Z290 15),(R (R (R Z4456 u32 32) u96 96) u120 120),(R Z7730 u47 47),(R u15 Z290 15)⟩,⟨Z1374,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1374,Z1374⟩,⟨Z2336,(R (R Z6706 u47 47) u64 64),Z2336,Z2336⟩,⟨(R Z3180 u64 64),(R Z7288 u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z706 15),Z5129,(R Z7842 u64 64),(R u15 Z706 15)⟩,⟨(R u15 Z1569 15),(R (R Z5839 u112 112) u120 120),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2663,(R Z6855 u64 64),Z2663,Z2663⟩,⟨Z3491,Z7402,Z3491,Z3491⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R (R Z5345 u32 32) u90 90) u96 96) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),Z6226,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2785 117),(R Z6970 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3721,(R Z7482 u64 64),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4139 u32 32) u96 96),Z7654,(R u4 Z145 4)⟩,⟨Z1178,Z5564,Z1178,Z1178⟩,⟨Z2204,Z6545,Z2204,Z2204⟩,⟨(R u121 Z3027 121),(R Z7223 u110 110),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4532 u103 103),(R Z7762 u64 64),(R u4 Z347 4)⟩,⟨Z1398,(R Z5661 u103 103),Z1398,Z1398⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z6753,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3243,(R Z7306 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z5974,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2694,Z6902,Z2694,Z2694⟩,⟨Z3546,Z7426,Z3546,Z3546⟩⟩,⟨⟨(R u53 Z1027 53),(R (R Z5386 u90 90) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1935,Z6309,Z1935,Z1935⟩,⟨(R u53 Z2822 53),Z7003,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3756,Z7514,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4280 u90 90),(R Z7679 u47 47),(R u68 Z170 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2230,(R Z6614 u110 110),Z2230,Z2230⟩,⟨Z3083,(R Z7245 u47 47),Z3083,Z3083⟩⟩,⟨⟨(R Z410 u10 10),(R (R Z4659 u112 112) u120 120),(R (R Z7793 u64 64) u110 110),(R Z410 u10 10)⟩,⟨Z1469,Z5705,Z1469,Z1469⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6784,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R (R Z3313 u96 96) u112 112),Z7344,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z897,(R (R Z5241 u32 32) u96 96),Z897,Z897⟩,⟨(R u106 Z1746 106),Z6038,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2729 53),Z6924,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3589,Z7444,Z3589,Z3589⟩⟩,⟨⟨Z1078,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1078,Z1078⟩,⟨(R Z1974 u110 110),Z6362,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2917 57),Z7025,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3791,Z7552,Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R (R Z4425 u32 32) u96 96) u103 103),(R Z7701 u110 110),(R u65 Z218 65)⟩,⟨(R Z1312 u10 10),(R (R Z5627 u32 32) u96 96),(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨(R Z2264 u42 42),Z6666,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3100,Z7265,Z3100,Z3100⟩⟩,⟨⟨(R u78 Z633 78),Z5090,Z7821,(R u78 Z633 78)⟩,⟨Z1500,(R (R Z5798 u112 112) u120 120),Z1500,Z1500⟩,⟨Z2611,Z6823,Z2611,Z2611⟩,⟨Z3372,(R Z7369 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z952,Z5290,Z952,Z952⟩,⟨(R u4 Z1825 4),(R Z6098 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2749 117),(R Z6942 u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3649,Z7461,Z3649,Z3649⟩⟩,⟨⟨Z1116,(R Z5484 u120 120),Z1116,Z1116⟩,⟨Z2046,Z6430,Z2046,Z2046⟩,⟨(R u121 Z2939 121),Z7180,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z3833,Z7582,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3879,(R Z7639 u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1155,(R Z5528 u120 120),Z1155,Z1155⟩,⟨(R u106 Z2164 106),Z6506,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2999,Z7204,Z2999,Z2999⟩⟩,⟨⟨Z310,(R (R Z4463 u32 32) u96 96),(R Z7738 u47 47),Z310⟩,⟨Z1379,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1379,Z1379⟩,⟨(R Z2346 u110 110),Z6715,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3199,(R Z7292 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z711 15),Z5133,(R (R Z7847 u47 47) u64 64),(R u15 Z711 15)⟩,⟨(R u15 Z1573 15),Z5854,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2668,(R Z6860 u47 47),Z2668,Z2668⟩,⟨Z3498,(R Z7408 u47 47),Z3498,Z3498⟩⟩,⟨⟨(R u4 Z990 4),(R (R (R Z5349 u32 32) u90 90) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1874 53),Z6250,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2789 117),(R Z6979 u47 47),(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3729,(R Z7486 u47 47),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4156,Z7661,(R u4 Z151 4)⟩,⟨Z1182,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1182,Z1182⟩,⟨(R Z2215 u47 47),(R Z6554 u110 110),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3037 121),Z7229,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4596 u112 112),(R Z7768 u64 64),(R u68 Z361 68)⟩,⟨Z1418,(R Z5687 u112 112),Z1418,Z1418⟩,⟨Z2467,(R Z6760 u110 110),Z2467,Z2467⟩,⟨Z3247,Z7314,Z3247,Z3247⟩⟩,⟨⟨(R u65 Z845 65),(R Z5202 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,Z5989,Z1706,Z1706⟩,⟨Z2707,Z6908,Z2707,Z2707⟩,⟨Z3563,(R Z7430 u110 110),Z3563,Z3563⟩⟩,⟨⟨(R u53 Z1043 53),(R (R Z5398 u90 90) u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1942,Z6318,Z1942,Z1942⟩,⟨(R (R Z2857 u103 103) u120 120),Z7007,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,⟨Z3762,Z7522,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4320 u32 32) u96 96),(R (R Z7684 u64 64) u110 110),(R u1 Z176 1)⟩,⟨(R u57 Z1248 57),(R (R (R Z5606 u32 32) u96 96) u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2235,Z6630,Z2235,Z2235⟩,⟨Z3087,Z7251,Z3087,Z3087⟩⟩,⟨⟨Z517,(R Z4680 u120 120),(R Z7802 u64 64),Z517⟩,⟨Z1473,(R (R Z5732 u103 103) u112 112),Z1473,Z1473⟩,⟨Z2576,(R Z6789 u110 110),Z2576,Z2576⟩,⟨Z3317,(R Z7350 u47 47),Z3317,Z3317⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R (R Z5246 u32 32) u96 96),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨Z1765,Z6054,Z1765,Z1765⟩,⟨(R u53 Z2736 53),(R Z6929 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3595,(R Z7449 u110 110),Z3595,Z3595⟩⟩,⟨⟨Z1088,(R (R Z5437 u32 32) u96 96),Z1088,Z1088⟩,⟨(R Z1998 u47 47),Z6378,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2922 57),(R Z7030 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3800,(R Z7556 u64 64),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z249 u14 14),(R (R Z4437 u32 32) u96 96),(R Z7708 u110 110),(R Z249 u14 14)⟩,⟨Z1346,(R (R Z5631 u32 32) u96 96),Z1346,Z1346⟩,⟨(R u106 Z2270 106),(R Z6673 u110 110),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3104,Z7270,Z3104,Z3104⟩⟩,⟨⟨(R (R Z651 u73 73) u79 79),(R (R Z5115 u32 32) u96 96),(R (R Z7827 u47 47) u110 110),(R (R Z651 u73 73) u79 79)⟩,⟨Z1518,Z5808,Z1518,Z1518⟩,⟨Z2633,(R Z6828 u64 64),Z2633,Z2633⟩,⟨Z3378,(R Z7385 u47 47),Z3378,Z3378⟩⟩,⟨⟨Z961,(R Z5296 u112 112),Z961,Z961⟩,⟨(R u4 Z1833 4),Z6178,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2753,Z6948,Z2753,Z2753⟩,⟨Z3677,(R Z7467 u64 64),Z3677,Z3677⟩⟩,⟨⟨Z1120,Z5494,Z1120,Z1120⟩,⟨Z2053,Z6450,Z2053,Z2053⟩,⟨(R u121 Z2943 121),(R Z7185 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z3840,Z7588,Z3840,Z3840⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R Z7602 u47 47),(R u1 Z14 1)⟩,⟨Z1127,(R (R Z5513 u32 32) u96 96),Z1127,Z1127⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),Z6470,(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z2948 57),Z7191,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z262 78),(R (R (R Z4444 u32 32) u96 96) u112 112),(R Z7720 u47 47),(R u78 Z262 78)⟩,⟨Z1364,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1364,Z1364⟩,⟨Z2302,(R Z6686 u64 64),Z2302,Z2302⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7279 u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),(R (R Z5121 u32 32) u96 96),(R Z7834 u47 47),(R u78 (R u74 Z684 74) 78)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5819 u112 112) u120 120),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2646,Z6837,Z2646,Z2646⟩,⟨Z3424,(R Z7395 u47 47),Z3424,Z3424⟩⟩,⟨⟨Z969,(R Z5334 u90 90),Z969,Z969⟩,⟨(R u68 Z1848 68),Z6194,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2758 53),Z6957,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3686,(R Z7473 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3884,Z7644,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1163,(R (R Z5538 u103 103) u120 120),Z1163,Z1163⟩,⟨(R u106 (R u74 Z2178 74) 106),Z6526,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u57 Z3010 57),(R Z7211 u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z334,Z4484,(R Z7753 u64 64),Z334⟩,⟨Z1388,(R (R Z5652 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2362,Z6725,Z2362,Z2362⟩,⟨(R Z3209 u110 110),Z7298,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u15 Z722 15),(R Z5142 u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5866,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2677,(R Z6871 u47 47),Z2677,Z2677⟩,⟨Z3506,Z7415,Z3506,Z3506⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z5356 u90 90) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1907 117),Z6274,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2809 53),Z6990,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3737,Z7502,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4225 u112 112),(R Z7672 u64 64),(R u4 Z156 4)⟩,⟨(R Z1208 u32 32),(R (R Z5593 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2221,(R Z6566 u64 64),Z2221,Z2221⟩,⟨Z3052,(R Z7237 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z372 68),Z4632,(R Z7783 u110 110),(R u68 Z372 68)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5694 u120 120),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6773,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3259,Z7332,Z3259,Z3259⟩⟩,⟨⟨Z864,Z5210,Z864,Z864⟩,⟨Z1735,Z6006,Z1735,Z1735⟩,⟨(R Z2717 u120 120),(R Z6913 u110 110),(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3575,Z7435,Z3575,Z3575⟩⟩,⟨⟨(R u117 Z1062 117),(R Z5405 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1949,(R Z6338 u47 47),Z1949,Z1949⟩,⟨(R Z2881 u64 64),(R Z7015 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3780,(R Z7527 u110 110),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4372 u32 32) u96 96),Z7689,(R u65 Z202 65)⟩,⟨Z1289,(R (R Z5620 u32 32) u96 96),Z1289,Z1289⟩,⟨Z2240,(R Z6650 u64 64),Z2240,Z2240⟩,⟨Z3093,Z7258,Z3093,Z3093⟩⟩,⟨⟨(R u4 Z554 4),Z5061,(R (R Z7812 u47 47) u110 110),(R u4 Z554 4)⟩,⟨Z1485,(R Z5738 u103 103),Z1485,Z1485⟩,⟨Z2599,Z6800,Z2599,Z2599⟩,⟨Z3341,Z7360,Z3341,Z3341⟩⟩,⟨⟨Z938,(R (R Z5261 u103 103) u112 112),Z938,Z938⟩,⟨(R Z1813 u103 103),Z6070,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2741 117),Z6934,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3632,Z7454,Z3632,Z3632⟩⟩,⟨⟨Z1100,(R (R Z5442 u32 32) u96 96),Z1100,Z1100⟩,⟨Z2032,(R Z6398 u64 64),Z2032,Z2032⟩,⟨(R u121 Z2930 121),(R (R Z7035 u47 47) u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3823,Z7567,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R Z7617 u64 64),(R u65 Z24 65)⟩,⟨Z1132,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1132,Z1132⟩,⟨(R u57 Z2095 57),(R Z6489 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2955 57),Z7195,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4449 u32 32) u96 96),(R Z7726 u64 64),(R u78 Z274 78)⟩,⟨Z1370,(R (R Z5640 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2320,(R (R Z6697 u64 64) u110 110),Z2320,Z2320⟩,⟨Z3158,(R Z7284 u47 47),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z5125 u32 32) u96 96),(R (R Z7839 u64 64) u110 110),(R u78 Z692 78)⟩,⟨Z1566,Z5835,Z1566,Z1566⟩,⟨Z2659,Z6850,Z2659,Z2659⟩,⟨Z3472,Z7399,Z3472,Z3472⟩⟩,⟨⟨(R u4 Z978 4),(R (R (R (R Z5341 u32 32) u90 90) u96 96) u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),(R Z6218 u110 110),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2762 53),Z6964,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3696,Z7477,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4124,(R Z7649 u47 47),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1174,(R Z5559 u112 112),Z1174,Z1174⟩,⟨Z2191,Z6537,Z2191,Z2191⟩,⟨(R u57 Z3014 57),Z7218,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4508,Z7757,(R u4 Z341 4)⟩,⟨Z1392,(R Z5658 u103 103),Z1392,Z1392⟩,⟨(R (R Z2448 u103 103) u112 112),Z6749,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7303 u110 110),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5170,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5962,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2684,(R (R Z6878 u47 47) u110 110),Z2684,Z2684⟩,⟨Z3534,Z7423,Z3534,Z3534⟩⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z5369 u90 90) u103 103) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1924,Z6298,Z1924,Z1924⟩,⟨(R u53 Z2819 53),(R Z6998 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3743,Z7510,Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4264 u32 32) u90 90) u96 96),Z7676,(R u68 Z162 68)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5597 u32 32) u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2225,Z6582,Z2225,Z2225⟩,⟨(R Z3074 u64 64),Z7242,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4655 u112 112),(R Z7787 u110 110),(R u68 Z379 68)⟩,⟨Z1447,Z5699,Z1447,Z1447⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6780,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3291,(R Z7340 u47 47),Z3291,Z3291⟩⟩,⟨⟨Z885,(R (R Z5238 u32 32) u96 96),Z885,Z885⟩,⟨(R u106 Z1740 106),Z6022,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2725 53),Z6917,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3585,(R Z7441 u47 47),Z3585,Z3585⟩⟩,⟨⟨(R u117 Z1069 117),(R (R Z5418 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1963,Z6354,Z1963,Z1963⟩,⟨(R Z2885 u64 64),(R Z7021 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩,⟨Z3786,(R Z7538 u64 64),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4421 u32 32) u96 96),Z7698,(R u65 Z212 65)⟩,⟨Z1301,(R (R Z5624 u32 32) u96 96),Z1301,Z1301⟩,⟨Z2252,(R Z6658 u110 110),Z2252,Z2252⟩,⟨Z3097,(R Z7262 u47 47),Z3097,Z3097⟩⟩,⟨⟨(R u4 Z566 4),(R Z5083 u90 90),Z7818,(R u4 Z566 4)⟩,⟨Z1497,(R (R Z5749 u103 103) u120 120),Z1497,Z1497⟩,⟨Z2607,Z6818,Z2607,Z2607⟩,⟨Z3355,(R Z7366 u110 110),Z3355,Z3355⟩⟩,⟨⟨Z943,(R Z5266 u103 103),Z943,Z943⟩,⟨(R Z1817 u103 103),Z6082,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2745 117),Z6938,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3641,(R Z7458 u47 47),Z3641,Z3641⟩⟩,⟨⟨Z1107,(R Z5462 u103 103),Z1107,Z1107⟩,⟨Z2040,Z6418,Z2040,Z2040⟩,⟨(R u121 Z2936 121),Z7177,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨Z3829,(R Z7577 u64 64),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3876,(R (R Z7629 u64 64) u110 110),(R u65 Z30 65)⟩,⟨Z1146,(R Z5521 u103 103),Z1146,Z1146⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6493,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2977 121),(R Z7199 u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z296 15),(R (R Z4457 u32 32) u96 96),Z7735,(R u15 Z296 15)⟩,⟨Z1375,(R (R Z5644 u32 32) u96 96),Z1375,Z1375⟩,⟨(R Z2342 u110 110),(R (R Z6708 u47 47) u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3181 u64 64),(R (R Z7289 u64 64) u110 110),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u15 Z707 15),Z5130,(R (R Z7843 u47 47) u110 110),(R u15 Z707 15)⟩,⟨(R u15 Z1570 15),(R Z5841 u112 112),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2665,Z6856,Z2665,Z2665⟩,⟨Z3493,Z7403,Z3493,Z3493⟩⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5346 u32 32) u90 90) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),Z6234,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2786 117),Z6972,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3722,(R (R Z7483 u47 47) u110 110),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4140 u32 32) u96 96),(R Z7657 u47 47),(R u4 Z146 4)⟩,⟨Z1179,(R Z5566 u112 112),Z1179,Z1179⟩,⟨(R Z2210 u47 47),Z6546,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3028 121),(R Z7226 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4536 u103 103),(R (R Z7763 u47 47) u110 110),(R u4 Z351 4)⟩,⟨Z1403,(R Z5673 u112 112),Z1403,Z1403⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),Z6755,(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3244,Z7310,Z3244,Z3244⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5197 u90 90) u103 103),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),Z5978,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2695,Z6905,Z2695,Z2695⟩,⟨Z3547,Z7427,Z3547,Z3547⟩⟩,⟨⟨(R u53 Z1032 53),(R (R Z5390 u90 90) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1937,Z6310,Z1937,Z1937⟩,⟨(R u117 Z2843 117),Z7004,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3758,Z7516,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4287 u90 90) u112 112),(R Z7681 u64 64),(R u68 Z173 68)⟩,⟨Z1235,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1235,Z1235⟩,⟨Z2232,(R Z6618 u47 47),Z2232,Z2232⟩,⟨Z3084,Z7246,Z3084,Z3084⟩⟩,⟨⟨Z493,(R (R Z4660 u112 112) u120 120),(R (R Z7795 u47 47) u64 64),Z493⟩,⟨Z1470,(R (R Z5721 u103 103) u120 120),Z1470,Z1470⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6785,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7345,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z903,(R (R (R Z5243 u32 32) u96 96) u120 120),Z903,Z903⟩,⟨(R u106 Z1749 106),Z6042,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2731 53),Z6926,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3591,Z7445,Z3591,Z3591⟩⟩,⟨⟨Z1079,(R (R Z5434 u32 32) u96 96),Z1079,Z1079⟩,⟨(R Z1975 u110 110),Z6364,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2918 57),(R Z7026 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3794,(R Z7553 u110 110),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R (R Z4428 u32 32) u96 96) u103 103),Z7703,(R u65 Z219 65)⟩,⟨(R Z1313 u10 10),(R (R (R Z5628 u32 32) u96 96) u120 120),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R Z2266 u42 42),(R Z6669 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3101,Z7266,Z3101,Z3101⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z5102 u32 32) u96 96),(R Z7822 u64 64),(R u78 Z634 78)⟩,⟨Z1505,Z5802,Z1505,Z1505⟩,⟨Z2613,(R Z6825 u110 110),Z2613,Z2613⟩,⟨Z3373,Z7371,Z3373,Z3373⟩⟩,⟨⟨Z954,(R Z5292 u112 112),Z954,Z954⟩,⟨(R u4 Z1827 4),(R Z6100 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2750 117),(R Z6943 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3651,Z7462,Z3651,Z3651⟩⟩,⟨⟨Z1117,Z5485,Z1117,Z1117⟩,⟨Z2047,(R Z6434 u110 110),Z2047,Z2047⟩,⟨(R u121 Z2940 121),Z7182,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3835,(R Z7584 u110 110),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3880,(R Z7640 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1157,Z5530,Z1157,Z1157⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6510,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u57 Z3000 57),Z7205,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4464 u32 32) u96 96),(R Z7740 u64 64),(R Z328 u79 79)⟩,⟨Z1381,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1381,Z1381⟩,⟨Z2347,Z6716,Z2347,Z2347⟩,⟨(R Z3205 u110 110),Z7293,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u15 Z713 15),Z5135,(R (R Z7849 u47 47) u110 110),(R u15 Z713 15)⟩,⟨Z1590,Z5855,Z1590,Z1590⟩,⟨Z2670,Z6861,Z2670,Z2670⟩,⟨Z3500,Z7409,Z3500,Z3500⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5350 u32 32) u90 90) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1879 53),Z6253,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2805 u120 120),(R Z6981 u64 64),(R Z2805 u120 120),(R Z2805 u120 120)⟩,⟨Z3730,(R (R Z7487 u47 47) u64 64),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4176 u120 120),(R Z7663 u110 110),(R u4 Z152 4)⟩,⟨Z1186,(R (R Z5589 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2216,(R Z6557 u47 47),Z2216,Z2216⟩,⟨(R u121 Z3038 121),Z7230,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4600,Z7770,(R u68 Z365 68)⟩,⟨(R Z1419 u32 32),(R Z5688 u112 112),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2469,(R Z6761 u47 47),Z2469,Z2469⟩,⟨Z3254,(R Z7316 u110 110),Z3254,Z3254⟩⟩,⟨⟨(R u65 Z849 65),(R Z5203 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z5990,Z1712,Z1712⟩,⟨(R Z2713 u120 120),Z6909,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3566,(R Z7431 u47 47),Z3566,Z3566⟩⟩,⟨⟨(R u117 Z1053 117),(R (R (R Z5399 u90 90) u112 112) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1945,Z6322,Z1945,Z1945⟩,⟨Z2866,(R Z7008 u64 64),Z2866,Z2866⟩,⟨Z3763,Z7523,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4324,(R Z7685 u47 47),(R u1 Z180 1)⟩,⟨(R u121 Z1274 121),(R (R (R Z5607 u32 32) u96 96) u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2236,Z6634,Z2236,Z2236⟩,⟨Z3088,(R Z7253 u110 110),Z3088,Z3088⟩⟩,⟨⟨(R (R (R Z540 u73 73) u76 76) u79 79),Z4683,(R Z7804 u110 110),(R (R (R Z540 u73 73) u76 76) u79 79)⟩,⟨Z1474,(R (R Z5733 u103 103) u112 112),Z1474,Z1474⟩,⟨Z2581,Z6791,Z2581,Z2581⟩,⟨Z3321,Z7351,Z3321,Z3321⟩⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R Z5247 u103 103),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨Z1782,Z6058,Z1782,Z1782⟩,⟨(R u117 Z2737 117),Z6930,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3596,(R Z7450 u47 47),Z3596,Z3596⟩⟩,⟨⟨Z1090,(R (R Z5438 u32 32) u96 96),Z1090,Z1090⟩,⟨(R Z2001 u47 47),Z6382,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2926 57),(R (R Z7031 u47 47) u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3801,(R Z7558 u47 47),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R Z4439 u32 32) u96 96),Z7710,(R Z250 u14 14)⟩,⟨Z1347,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1347,Z1347⟩,⟨(R u106 Z2271 106),(R Z6674 u110 110),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7272,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R (R (R Z5116 u32 32) u96 96) u103 103),(R (R Z7829 u64 64) u110 110),(R u78 (R u74 Z679 74) 78)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5811 u120 120),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2634,Z6831,Z2634,Z2634⟩,⟨Z3380,Z7386,Z3380,Z3380⟩⟩,⟨⟨Z964,Z5305,Z964,Z964⟩,⟨(R u4 Z1834 4),Z6182,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2754 53),Z6949,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3680,Z7468,Z3680,Z3680⟩⟩,⟨⟨Z1123,Z5506,Z1123,Z1123⟩,⟨Z2056,Z6453,Z2056,Z2056⟩,⟨(R u121 Z2944 121),(R Z7187 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨Z3854,Z7591,Z3854,Z3854⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33231 ok33231)
