import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s31837 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162439) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 98967589650476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399365) (lf 6789077437138304417806) (lf 14027399365) (lf 14027399365)) (node (lf 614443) (lf 7969822190140798730272) (lf 614443) (lf 614443))) (node (node (lf 7379454317793767374980) (lf 3539315) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304812916909) (lf 117660227125306) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858267791) (lf 846759203250028564) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419347153) (lf 7231952435987167510576) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1812127763) (lf 12482723847) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 103364160151574) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 103364159553558) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436585663037532) (lf 140751985410136) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 51129237069837) (lf 1144016568389681180) (lf 51129237069837) (lf 51129237069837)) (node (lf 140200551866527) (lf 972854491231764492) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731139018789) (lf 972865486348091418) (lf 57731139018789) (lf 57731139018789)) (lf 3277079))) (node (node (node (lf 1597575) (lf 3342673) (lf 1597575) (lf 1597575)) (node (lf 3825606697) (lf 9298239971626505338924) (lf 3825606697) (lf 3825606697)) (node (lf 13893197963) (lf 140747018027022) (lf 13893197963) (lf 13893197963)) (node (lf 8389501029) (lf 882793494203629600) (lf 8389501029) (lf 8389501029))) (node (node (lf 80999653353768227677749252) (lf 3473791) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11142328842320922066958) (lf 126457528238156) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 101553901283135817486237712) (lf 6789122476433113088020) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974947) (lf 140750240481328) (lf 974947) (lf 974947))) (node (node (lf 98966248267908) (lf 14362386518) (lf 98966248267908) (lf 98966248267908)) (node (lf 103915996881045) (lf 103366441852984) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311374549144) (lf 720658410059857942) (lf 119311374549144) (lf 119311374549144)) (node (lf 14093884496544902529118) (lf 1153035866970128452) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 52228882915351) (lf 1144031961552699420) (lf 52228882915351) (lf 52228882915351)) (node (lf 14161584323) (lf 8117306059743079727116) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 96763331870746) (lf 1892455) (lf 1892455)) (lf 3195173))) (node (node (node (lf 1105927) (lf 3391845) (lf 1105927) (lf 1105927)) (node (lf 3959791659) (lf 9298086850338686091310) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939107644646129676) (lf 7674638246268285353998) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584211047) (lf 846773497975144484) (lf 7584211047) (lf 7584211047))) (node (node (lf 113810124955787) (lf 837756401169678366) (lf 113810124955787) (lf 113810124955787)) (node (lf 8781505959233624260750) (lf 138552290541646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948497) (lf 792714904586289172) (lf 16174948497) (lf 16174948497)) (node (lf 1108019663920054450) (lf 1044938479991849016) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3825410071) (lf 1144046255204073479) (lf 3825410071) (lf 3825410071)) (node (lf 3825639465) (lf 639588114645499916) (lf 3825639465) (lf 3825639465)) (node (lf 52232641437727) (lf 828744801116946454) (lf 52232641437727) (lf 52232641437727)) (node (lf 3260675) (lf 972891875030270032) (lf 3260675) (lf 3260675))) (node (node (lf 2214830105) (lf 8486285987109820284958) (lf 2214830105) (lf 2214830105)) (node (lf 1026932878448541828) (lf 990895281510514700) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870067985174806694) (lf 17181425690) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408175))) (node (node (node (lf 598057) (lf 3391851) (lf 598057) (lf 598057)) (node (lf 24741897609229) (lf 113261777895476) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 7969885230639977381902) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 1153018272770555942) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288604689) (lf 1080958476085460999) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833297) (lf 139653412798566) (lf 132503030833297) (lf 132503030833297)) (node (lf 6241689621) (lf 8117450179329202356244) (lf 6241689621) (lf 6241689621)) (node (lf 7986798679) (lf 1153049060304551992) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563942553) (lf 918828887084204060) (lf 14563942553) (lf 14563942553)) (node (lf 855787295844221098) (lf 7969660049559096819724) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 17248690337) (lf 1153030366324899862) (lf 17248690337) (lf 17248690337)) (node (lf 3162383) (lf 140753058463838) (lf 3162383) (lf 3162383))) (node (node (lf 55528894341157) (lf 9371909846634584522782) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489704943750) (lf 972854491634925580) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388489) (lf 140753058463770) (lf 132506789388489) (lf 132506789388489)) (lf 3440955)))) (node (node (node (node (lf 286727) (lf 3293511) (lf 286727) (lf 286727)) (node (lf 8486285992611741450374) (lf 9297996777246626889772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 7305586271203111387150) (lf 15638077641) (lf 15638077641)) (node (lf 1941675) (lf 104466222415904) (lf 1941675) (lf 1941675))) (node (node (lf 1812062219) (lf 3219847) (lf 1812062219) (lf 1812062219)) (node (lf 130304812884109) (lf 131953878499386) (lf 130304812884109) (lf 130304812884109)) (node (lf 1071971074416656582) (lf 1153003977911222292) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 141303419314353) (lf 8560118009296671146032) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14161191059) (lf 13691297868) (lf 14161191059) (lf 14161191059)) (node (lf 11363716797751741530132) (lf 101163324604442) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 135804116066455) (lf 936831191234068502) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224522429) (lf 140753059151976) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51129237020685) (lf 13690830876) (lf 51129237020685) (lf 51129237020685)) (node (lf 139650796044446) (lf 140746883809292) (lf 139650796044446) (lf 139650796044446)) (node (lf 130307766132933) (lf 140748226035738) (lf 130307766132933) (lf 130307766132933)) (lf 3244315))) (node (node (node (lf 1335443) (lf 3473751) (lf 1335443) (lf 1335443)) (node (lf 11879653543) (lf 9372080991117006307372) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921869) (lf 7231844330904412749838) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389500973) (lf 8117504229121800667168) (lf 8389500973) (lf 8389500973))) (node (node (lf 774698310208405636) (lf 98959536390151) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015240155303) (lf 138552156323916) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027448525) (lf 8117288049742616723476) (lf 14027448525) (lf 14027448525)) (node (lf 679987) (lf 7674737344151785357360) (lf 679987) (lf 679987))) (node (node (lf 84023517438318590189256710) (lf 15301640197) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 6936804533563976614036) (lf 107764756799556) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14765670602) (lf 7305658333195195957270) (lf 14765670602) (lf 14765670602)) (node (lf 140754603131118) (lf 1153042464039993412) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 10551960966121102950414) (lf 15435874332) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 1613893) (lf 846773496364531724) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 936849882931986458) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3162407))) (node (node (node (lf 581639) (lf 3359079) (lf 581639) (lf 581639)) (node (lf 3959775243) (lf 9371909855430677545006) (lf 3959775243) (lf 3959775243)) (node (lf 112713566560397) (lf 855785093800067086) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735143) (lf 7231952429390097743908) (lf 8523735143) (lf 8523735143))) (node (node (lf 7600770206283894702214) (lf 1035914784774340638) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7583703087) (lf 126458199326806) (lf 7583703087) (lf 7583703087)) (node (lf 1761491) (lf 7674674278363839266836) (lf 1761491) (lf 1761491)) (node (lf 8389566517) (lf 104465953439800) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972893717) (lf 17046683653) (lf 5972893717) (lf 5972893717)) (node (lf 12416614568) (lf 7674485122781442850828) (lf 12416614568) (lf 12416614568)) (node (lf 1576312102153994270) (lf 891816090379272214) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3383707) (lf 8560280156475442823248) (lf 3383707) (lf 3383707))) (node (node (lf 10805829777) (lf 8855274911780210950174) (lf 10805829777) (lf 10805829777)) (node (lf 56630687948871) (lf 104463000649740) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243913) (lf 990900775847247898) (lf 62129454243913) (lf 62129454243913)) (lf 3309873))) (node (node (node (lf 1384583) (lf 3285391) (lf 1384583) (lf 1384583)) (node (lf 11068532859376786292748) (lf 9371909858729212428340) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1695823) (lf 936826794127523854) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 8560118003799113007142) (lf 1974385) (lf 1974385))) (node (node (lf 10805715087) (lf 963865986829303854) (lf 10805715087) (lf 10805715087)) (node (lf 1080961229026328720) (lf 9372081028500401651824) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12544308438262711091220) (lf 936830092662407188) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 17114783959) (lf 118760008024152) (lf 17114783959) (lf 17114783959))) (node (node (lf 32437673631771) (lf 1135001672419213340) (lf 32437673631771) (lf 32437673631771)) (node (lf 104466155454634) (lf 1153002877862707212) (lf 104466155454634) (lf 104466155454634)) (node (lf 140752254009504) (lf 1153040261929697302) (lf 140752254009504) (lf 140752254009504)) (lf 3293455)) (node (node (lf 99517145063587) (lf 9298194927933650157598) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973286983) (lf 140746884366348) (lf 5973286983) (lf 5973286983)) (node (lf 8855486620552901755048) (lf 747685505382268960) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3350935)))) (node (node (node (node (lf 548875) (lf 3457357) (lf 548875) (lf 548875)) (node (lf 1384489) (lf 113261241024556) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 1153003977508569102) (lf 5302231115) (lf 5302231115)) (node (lf 1859787) (lf 1044938478381236256) (lf 1859787) (lf 1859787))) (node (node (lf 13624254603) (lf 3441021) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 9372080998813587701818) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1071970524325265550) (lf 103364025335828) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8892402629997261095088) (lf 891816092124102704) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1220629) (lf 13825064967) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 103365233893414) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076770979996205891734) (lf 140747554897942) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153060609204125884) (lf 17181425758) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1302559) (lf 1080977167783411740) (lf 1302559) (lf 1302559)) (node (lf 21475295280) (lf 7231844329804901122060) (lf 21475295280) (lf 21475295280)) (node (lf 128108474179749) (lf 990883183660941338) (lf 128108474179749) (lf 128108474179749)) (lf 3359007))) (node (node (node (lf 106501) (lf 3342681) (lf 106501) (lf 106501)) (node (lf 12416524453) (lf 102266258800686) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 8560009904213916385294) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177933) (lf 1153040262600785952) (lf 16175177933) (lf 16175177933))) (node (node (lf 918828891648401540) (lf 1089564) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 131404458762415) (lf 9298122896727891165262) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027448465) (lf 6493992585651732906004) (lf 14027448465) (lf 14027448465)) (node (lf 2007251) (lf 1153040263674527792) (lf 2007251) (lf 2007251))) (node (node (lf 711652314142883974) (lf 15435874309) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9002857884217955877012) (lf 120958896332892) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6241755165) (lf 846773497035620374) (lf 6241755165) (lf 6241755165)) (node (lf 140204243271870) (lf 8117504250012521594950) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 105014031999119) (lf 1144046255204073500) (lf 105014031999119) (lf 105014031999119)) (node (lf 55530505183301) (lf 1153018271025725452) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805324288167) (lf 1044936275599491098) (lf 135805324288167) (lf 135805324288167)) (lf 3309863))) (node (node (node (lf 1630343) (lf 3539303) (lf 1630343) (lf 1630343)) (node (lf 11611234443) (lf 131953073193006) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 8117396132835138928654) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735087) (lf 104464611262500) (lf 8523735087) (lf 8523735087))) (node (node (lf 1187857) (lf 10604306462) (lf 1187857) (lf 1187857)) (node (lf 7583703081) (lf 126459138850916) (lf 7583703081) (lf 7583703081)) (node (lf 1728659) (lf 1153022669609173012) (lf 1728659) (lf 1728659)) (node (lf 16980549861) (lf 1153030368606601272) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893333) (lf 918821190502694940) (lf 10268893333) (lf 10268893333)) (node (lf 101716906541208) (lf 5534689831825006821388) (lf 101716906541208) (lf 101716906541208)) (node (lf 17248788697) (lf 140750106050582) (lf 17248788697) (lf 17248788697)) (node (lf 3260681) (lf 1153049061915164752) (lf 3260681) (lf 3260681))) (node (node (lf 2885984291) (lf 9298077834343338311710) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 882782499087351820) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108807456308923179341512744) (lf 990910671452045338) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3473717))) (node (node (node (lf 1384581) (lf 3457393) (lf 1384581) (lf 1384581)) (node (lf 103915728511147) (lf 9298239976024551850036) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535523106831) (lf 990869989656068110) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510795824) (lf 140750106181670) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879456909) (lf 1135002772535476270) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 1022405085738827788) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 1153040261795479572) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040507) (lf 990899682778251332) (lf 1040507) (lf 1040507))) (node (node (lf 10404098780955983101962) (lf 1135002771930857500) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 139100905971885) (lf 8117243009348296425484) (lf 139100905971885) (lf 139100905971885)) (node (lf 843875) (lf 140747555454998) (lf 843875) (lf 843875)) (lf 3195157)) (node (node (lf 125905692598437) (lf 138549069316126) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047028805) (lf 6789068429939049660430) (lf 7047028805) (lf 7047028805)) (node (lf 909421) (lf 7231916398394055458848) (lf 909421) (lf 909421)) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 117659287601196) (lf 7046766631) (lf 7046766631)) (node (lf 1679563) (lf 104463134310414) (lf 1679563) (lf 1679563)) (node (lf 7584194661) (lf 140750240350240) (lf 7584194661) (lf 7584194661))) (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 26941189316623) (lf 117661435084876) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418185) (lf 81370168901652) (lf 62127843418185) (lf 62127843418185)) (node (lf 974965) (lf 103365904941104) (lf 974965) (lf 974965))) (node (node (lf 83417800140907063963435012) (lf 1135020364855738446) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916265447573) (lf 96763667791920) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973401625) (lf 855771900197208086) (lf 5973401625) (lf 5973401625)) (node (lf 14093884496544902529118) (lf 7969930296323065118788) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 18144022421519) (lf 1035945568885194780) (lf 18144022421519) (lf 18144022421519)) (node (lf 4765294659) (lf 720652912501719052) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 882802288551657498) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244321))) (node (node (node (lf 1155205) (lf 3318163) (lf 1155205) (lf 1155205)) (node (lf 15637881001) (lf 7896134300734210031662) (lf 15637881001) (lf 15637881001)) (node (lf 51132458639373) (lf 7305658328797149446158) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676909) (lf 140748226543648) (lf 15906676909) (lf 15906676909))) (node (node (lf 81605370651179753903570950) (lf 138547525812252) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 131404458745999) (lf 9298194954321929224270) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174948557) (lf 1153012774004375572) (lf 16174948557) (lf 16174948557)) (node (lf 2023603) (lf 1153049059767681072) (lf 2023603) (lf 2023603))) (node (node (lf 963857191810515078) (lf 16107044869) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1396180759429398550) (lf 17181409403) (lf 1396180759429398550) (lf 1396180759429398550)) (node (lf 2072797) (lf 846777895082197014) (lf 2072797) (lf 2072797)) (node (lf 141304291885296) (lf 972886377472131142) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 855771900802154638) (lf 7895981169550786134046) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 125907840344261) (lf 828739303558807564) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394310) (lf 12617236506) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440941))) (node (node (node (lf 335889) (lf 3260777) (lf 335889) (lf 335889)) (node (lf 12550758563) (lf 139649654702126) (lf 12550758563) (lf 12550758563)) (node (lf 130305886822541) (lf 140750105985038) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194319) (lf 846773498109362214) (lf 16175194319) (lf 16175194319))) (node (node (lf 5435957263) (lf 918828887084204039) (lf 5435957263) (lf 5435957263)) (node (lf 132503030849709) (lf 139653278580836) (lf 132503030849709) (lf 132503030849709)) (node (lf 6241853509) (lf 140750106034196) (lf 6241853509) (lf 6241853509)) (node (lf 2023543) (lf 1153035866164822072) (lf 2023543) (lf 2023543))) (node (node (lf 10805780629) (lf 1080950779503951900) (lf 10805780629) (lf 10805780629)) (node (lf 1414197357163397146) (lf 6493920523659648335884) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 17248788641) (lf 882787996645490710) (lf 17248788641) (lf 17248788641)) (node (lf 3195149) (lf 1153049062452035672) (lf 3195149) (lf 3195149))) (node (node (lf 11476983971) (lf 9298086841542593069086) (lf 11476983971) (lf 11476983971)) (node (lf 7896134315035445444742) (lf 8117504218126684389388) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789404901) (lf 1044956066809085978) (lf 132506789404901) (lf 132506789404901)) (lf 3473719))) (node (node (node (lf 1646737) (lf 3359091) (lf 1646737) (lf 1646737)) (node (lf 103915728511141) (lf 9372080995515052818484) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644900102929465358) (lf 1153049057485979662) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507191877809) (lf 1153035864956862502) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027202705) (lf 12080701492) (lf 14027202705) (lf 14027202705)) (node (lf 12550840499) (lf 140752723230734) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151174) (lf 1153049057888632852) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1711436586065756268) (lf 140750777450566) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 18143888236557) (lf 963872580610506780) (lf 18143888236557) (lf 18143888236557)) (node (lf 138551150198956) (lf 792710503452590092) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892579) (lf 103364830691354) (lf 1892579) (lf 1892579)) (lf 3326229)) (node (node (lf 8412490009117514285188) (lf 7895990184446622285868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512069) (lf 1153002877996924942) (lf 13490512069) (lf 13490512069)) (node (lf 909411) (lf 1153018272367902752) (lf 909411) (lf 909411)) (lf 3195205))))) (node (node (node (node (node (lf 548869) (lf 3211591) (lf 548869) (lf 548869)) (node (lf 127005338443943) (lf 9371756731943835041836) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270277) (lf 846759202847375374) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133264657432618) (lf 8117396142730743578656) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 8855464078357723643962) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405666967695) (lf 7305586274501646270484) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419347121) (lf 7969822198936891752496) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 82814444134824463330082835) (lf 1026932871938015239) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1482805) (lf 124804636852246) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 104463671181334) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224719037) (lf 120958896291932) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 18143888187405) (lf 927853678659469340) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551768223) (lf 990868890009681932) (lf 140200551768223) (lf 140200551768223)) (node (lf 107598678076773038304280644) (lf 990879885126008858) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326231))) (node (node (node (lf 1204363) (lf 3375445) (lf 1204363) (lf 1204363)) (node (lf 7046832169) (lf 9372026947921477763116) (lf 7046832169) (lf 7046832169)) (node (lf 1663171) (lf 6493974567954688507918) (lf 1663171) (lf 1663171)) (node (lf 7315693645) (lf 891800693458386976) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000833945388945089052676) (lf 3506559) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318524510375) (lf 131955086458956) (lf 97318524510375) (lf 97318524510375)) (node (lf 12396716465226540220432) (lf 846764700808249364) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 974899) (lf 8117450194722365145136) (lf 974899) (lf 974899))) (node (node (lf 1237015) (lf 14362001415) (lf 1237015) (lf 1237015)) (node (lf 134702859460773) (lf 104465953480760) (lf 134702859460773) (lf 134702859460773)) (node (lf 14765670602) (lf 8560009908611962896406) (lf 14765670602) (lf 14765670602)) (node (lf 141304358953151) (lf 972885277960503364) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 52228882915343) (lf 1080989262411497500) (lf 52228882915343) (lf 52228882915343)) (node (lf 13624729795) (lf 855775198061051916) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 140749299908634) (lf 57731273252903) (lf 57731273252903)) (lf 3227941))) (node (node (node (lf 122887) (lf 3424613) (lf 122887) (lf 122887)) (node (lf 3959808043) (lf 9371873826633658515502) (lf 3959808043) (lf 3959808043)) (node (lf 100344827939109294114897932) (lf 792711606051405838) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523751535) (lf 855780697229885476) (lf 8523751535) (lf 8523751535))) (node (node (lf 113811198697611) (lf 918821194462494750) (lf 113811198697611) (lf 113811198697611)) (node (lf 1450033) (lf 139651802185806) (lf 1450033) (lf 1450033)) (node (lf 8855378520966094717072) (lf 1153018271562596372) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007157) (lf 140750106329144) (lf 2007157) (lf 2007157))) (node (node (lf 5972893719) (lf 16912449541) (lf 5972893719) (lf 5972893719)) (node (lf 466985) (lf 5903597691702104670220) (lf 466985) (lf 466985)) (node (lf 69825364418591) (lf 8560117995003019984918) (lf 69825364418591) (lf 69825364418591)) (node (lf 3416479) (lf 8560262142076933308496) (lf 3416479) (lf 3416479))) (node (node (lf 2214830097) (lf 95668115193886) (lf 2214830097) (lf 2214830097)) (node (lf 1026932878649892996) (lf 103363489021964) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1908841) (lf 990899676335603738) (lf 1908841) (lf 1908841)) (lf 3440943))) (node (node (node (lf 79791760605869320014184452) (lf 3441003) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 9298086853637220974644) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 8117459183229922230286) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718415) (lf 855785095410679846) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436088337) (lf 11543085061) (lf 5436088337) (lf 5436088337)) (node (lf 797232803100295312) (lf 9372081023002843512934) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308438262711205956) (lf 1153029266679037972) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 974951) (lf 107764891746372) (lf 974951) (lf 974951))) (node (node (lf 14564139161) (lf 963864884028997660) (lf 14564139161) (lf 14564139161)) (node (lf 104466222637234) (lf 8117234002149041668108) (lf 104466222637234) (lf 104466222637234)) (node (lf 140752254075088) (lf 936831192174034966) (lf 140752254075088) (lf 140752254075088)) (lf 3211535)) (node (node (lf 88253503491431971867082756) (lf 8855464062964560855070) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 1153040261258608652) (lf 1646665) (lf 1646665)) (node (lf 132506789388457) (lf 8117306070738196004896) (lf 132506789388457) (lf 132506789388457)) (lf 3473723)))) (node (node (node (node (lf 548871) (lf 3342663) (lf 548871) (lf 548871)) (node (lf 1035920284480454790) (lf 8855355984270085161004) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638143177) (lf 8117243010447808053262) (lf 15638143177) (lf 15638143177)) (node (lf 1958115) (lf 972880884343177248) (lf 1958115) (lf 1958115))) (node (node (lf 2885804043) (lf 3375485) (lf 2885804043) (lf 2885804043)) (node (lf 6936768500368374268044) (lf 9298239979323086733370) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 936862535504150670) (lf 720657306387431444) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 141303419117745) (lf 1153022671488221232) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12013723795) (lf 13690830855) (lf 12013723795) (lf 12013723795)) (node (lf 11363716796102272647188) (lf 12617277466) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1108004270019068102) (lf 990874387567820822) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 139104664527037) (lf 108864402604102) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10478164982626875818004) (lf 1135019264605519900) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1144019321196232862) (lf 6493974566855176880140) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 130307766132901) (lf 990882084149297178) (lf 130307766132901) (lf 130307766132901)) (lf 3277083))) (node (node (node (lf 1597587) (lf 3178841) (lf 1597587) (lf 1597587)) (node (lf 12416524455) (lf 7896017207143898185774) (lf 12416524455) (lf 12416524455)) (node (lf 42336231399437) (lf 7674566188674247294990) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 936836689732173856) (lf 7315497005) (lf 7315497005))) (node (node (lf 918813498284261508) (lf 112159112134684) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318524477583) (lf 139651667968076) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178595533) (lf 720657310548230164) (lf 132505178595533) (lf 132505178595533)) (node (lf 111830139851395718072385586) (lf 1153030368069730352) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 118207768879251) (lf 15301910628) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759972) (lf 108864268427334) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1720522) (lf 747680007824130070) (lf 1720522) (lf 1720522)) (node (lf 1153061708850118846) (lf 140750642462788) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 88521357582479) (lf 1135033558256893980) (lf 88521357582479) (lf 88521357582479)) (node (lf 5167947843) (lf 7231916387398939181068) (lf 5167947843) (lf 5167947843)) (node (lf 131407277777095) (lf 972878680487821338) (lf 131407277777095) (lf 131407277777095)) (lf 3211559))) (node (node (node (lf 1171591) (lf 3408231) (lf 1171591) (lf 1171591)) (node (lf 11745468587) (lf 125356003328046) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849485) (lf 7305739393590442262542) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927759) (lf 8117396144929766834212) (lf 7449927759) (lf 7449927759))) (node (node (lf 7600842263877932630150) (lf 1080950781048127518) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3288703017) (lf 131955757547606) (lf 3288703017) (lf 3288703017)) (node (lf 14430134467) (lf 7969822183543728963604) (lf 14430134467) (lf 14430134467)) (node (lf 958565) (lf 140750240546872) (lf 958565) (lf 958565))) (node (node (lf 3825475609) (lf 17046741118) (lf 3825475609) (lf 3825475609)) (node (lf 12416614552) (lf 8117206980551277395980) (lf 12416614552) (lf 12416614552)) (node (lf 1576329145188204574) (lf 972880883672088598) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3178761) (lf 1153042464845299792) (lf 3178761) (lf 3178761))) (node (node (lf 88521290481808) (lf 102265185058846) (lf 88521290481808) (lf 88521290481808)) (node (lf 98530627489893313900199942) (lf 140750240186380) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243881) (lf 990906273405468698) (lf 62129454243881) (lf 62129454243881)) (lf 3375413))) (node (node (node (lf 1646727) (lf 3375473) (lf 1646727) (lf 1646727)) (node (lf 11068532857727317475340) (lf 125356405981236) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232238784587) (lf 1153035863346249742) (lf 52232238784587) (lf 52232238784587)) (node (lf 62129454063665) (lf 1153022670817132582) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456911) (lf 1080959575597105159) (lf 11879456911) (lf 11879456911)) (node (lf 1080961229026295952) (lf 139654889193596) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1761367) (lf 1153035863748902932) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 120959031279708) (lf 16577781975) (lf 16577781975))) (node (node (lf 32437539397651) (lf 918829986595848220) (lf 32437539397651) (lf 32437539397651)) (node (lf 103916399665325) (lf 846759202713157644) (lf 103916399665325) (lf 103916399665325)) (node (lf 140751985574048) (lf 990874387702579222) (lf 140751985574048) (lf 140751985574048)) (lf 3326223)) (node (node (lf 99517413499043) (lf 131951999451166) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047028807) (lf 1153049057351761932) (lf 7047028807) (lf 7047028807)) (node (lf 1049465172316979368) (lf 1153012774809681952) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3375425)))) (node (node (node (node (lf 286739) (lf 3490125) (lf 286739) (lf 286739)) (node (lf 2751782949) (lf 9298086849239174463532) (lf 2751782949) (lf 2751782949)) (node (lf 5167996995) (lf 720654007852548110) (lf 5167996995) (lf 5167996995)) (node (lf 1663147) (lf 140750106132512) (lf 1663147) (lf 1663147))) (node (node (lf 11476787339) (lf 3473789) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 7896134317226884448332) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 936830091722440724) (lf 1712209) (lf 1712209)) (node (lf 9445818464107209818288) (lf 936852088397889584) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1946329107) (lf 13825531982) (lf 1946329107) (lf 1946329107)) (node (lf 103915996995733) (lf 1044959919260631078) (lf 103915996995733) (lf 103915996995733)) (node (lf 1108004270018969750) (lf 6493974572352735019030) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1153060608667254972) (lf 7674737355146901635140) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 18144022454295) (lf 13825064988) (lf 18144022454295) (lf 18144022454295)) (node (lf 21475295264) (lf 7674566187574735667212) (lf 21475295264) (lf 21475295264)) (node (lf 130307497435301) (lf 140748628738074) (lf 130307497435301) (lf 130307497435301)) (lf 3408159))) (node (node (node (lf 172037) (lf 3162463) (lf 172037) (lf 172037)) (node (lf 15637749925) (lf 7600977388355065577518) (lf 15637749925) (lf 15637749925)) (node (lf 59929625501773) (lf 1153009475066789902) (lf 59929625501773) (lf 59929625501773)) (node (lf 16175177901) (lf 990879885260718112) (lf 16175177901) (lf 16175177901))) (node (node (lf 1171471) (lf 229383) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 125358150811726) (lf 131403519221903) (lf 131403519221903)) (node (lf 132505178595473) (lf 7231862348601457147924) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007219) (lf 990888681353740336) (lf 2007219) (lf 2007219))) (node (node (lf 7895918115861830975622) (lf 15436128358) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424645268) (lf 12617277534) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8389369885) (lf 7674638250666331865110) (lf 8389369885) (lf 8389369885)) (node (lf 17249067261) (lf 936857580453101638) (lf 17249067261) (lf 17249067261))) (node (node (lf 87971601760398) (lf 16912449564) (lf 87971601760398) (lf 87971601760398)) (node (lf 6778626117) (lf 855785093665849356) (lf 6778626117) (lf 6778626117)) (node (lf 128108608413863) (lf 140749836845082) (lf 128108608413863) (lf 128108608413863)) (lf 3326247))) (node (node (node (lf 204807) (lf 3178857) (lf 204807) (lf 204807)) (node (lf 11745452195) (lf 9298239972726016966702) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301325) (lf 828740403070435342) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449731119) (lf 990882084283973668) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973581) (lf 1134993976576671774) (lf 1140973581) (lf 1140973581)) (node (lf 7583703057) (lf 9298194966416557129828) (lf 7583703057) (lf 7583703057)) (node (lf 5973368853) (lf 104466222317588) (lf 5973368853) (lf 5973368853)) (node (lf 16980549813) (lf 7969930289725995352120) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805780631) (lf 927828389891653660) (lf 10805780631) (lf 10805780631)) (node (lf 1531963) (lf 666609712409772044) (lf 1531963) (lf 1531963)) (node (lf 14832836769) (lf 990896381693231126) (lf 14832836769) (lf 14832836769)) (node (lf 3293449) (lf 990910671586295896) (lf 3293449) (lf 3293449))) (node (node (lf 3422855203) (lf 8486430102297896402974) (lf 3422855203) (lf 3422855203)) (node (lf 98531217821735768159698950) (lf 8560172032700990390284) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282128667113555558440) (lf 118753564753946) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3522869))) (node (node (node (lf 1646725) (lf 3482023) (lf 1646725) (lf 1646725)) (node (lf 97318390292621) (lf 9372026952319524274228) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232238784527) (lf 1153042460416114702) (lf 52232238784527) (lf 52232238784527)) (node (lf 141303419363561) (lf 990896382766972966) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14026940557) (lf 12080021509) (lf 14026940557) (lf 14026940557)) (node (lf 483379) (lf 103363489062924) (lf 483379) (lf 483379)) (node (lf 52232641470487) (lf 990873288190951444) (lf 52232641470487) (lf 52232641470487)) (node (lf 1007675) (lf 140750643232836) (lf 1007675) (lf 1007675))) (node (node (lf 10404224882845128286226) (lf 1144009971319816220) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916332548268) (lf 675616916227932172) (lf 103916332548268) (lf 103916332548268)) (node (lf 811075) (lf 1153049058022850582) (lf 811075) (lf 811075)) (lf 3227925)) (node (node (lf 125906229469349) (lf 139648580960286) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973352521) (lf 846758103335731214) (lf 5973352521) (lf 5973352521)) (node (lf 893027) (lf 7674638256163890004000) (lf 893027) (lf 893027)) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 125355869110316) (lf 3288670245) (lf 3288670245)) (node (lf 13758980235) (lf 882783596853805070) (lf 13758980235) (lf 13758980235)) (node (lf 8389533805) (lf 7674728328156437577760) (lf 8389533805) (lf 8389533805))) (node (node (lf 42333143932939) (lf 3383707) (lf 42333143932939) (lf 42333143932939)) (node (lf 11142328842871013457958) (lf 9298122895628379537484) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 62127843418129) (lf 1044916484389945364) (lf 62127843418129) (lf 62127843418129)) (node (lf 958563) (lf 1044938479454978096) (lf 958563) (lf 958563))) (node (node (lf 83572884127876) (lf 1080981565829988359) (lf 83572884127876) (lf 83572884127876)) (node (lf 101716973625493) (lf 140749300326448) (lf 101716973625493) (lf 101716973625493)) (node (lf 1549287205854838808) (lf 7231844335302459260950) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1720444884832141422) (lf 8117504248913009967172) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 52229017165847) (lf 1080981565829988380) (lf 52229017165847) (lf 52229017165847)) (node (lf 97322144410151951708749891) (lf 8560009903114404757516) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 8707908163813707907236) (lf 936845484885409818) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3277089))) (node (node (node (lf 1220741) (lf 3342687) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 8412643134799017001006) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 1153012773601722382) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484301) (lf 1153049058693939232) (lf 16980484301) (lf 16980484301))) (node (node (lf 81605370723245044590043142) (lf 774706006386376734) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8781505959783715651750) (lf 9371981930616901648462) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432081) (lf 6789194534027151147028) (lf 14027432081) (lf 14027432081)) (node (lf 1859795) (lf 104466222612536) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 16107217008) (lf 1253401) (lf 1253401)) (node (lf 1396180759026647062) (lf 140752723771472) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 16980353229) (lf 855785094336938006) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 990900775981645894) (lf 3162371) (lf 3162371))) (node (node (lf 104464276177038) (lf 94568603549726) (lf 104464276177038) (lf 104464276177038)) (node (lf 918844288368394372) (lf 1153022669072302092) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394278) (lf 17181409306) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457325))) (node (node (node (lf 598033) (lf 3309929) (lf 598033) (lf 598033)) (node (lf 12550758539) (lf 9372080992216517935150) (lf 12550758539) (lf 12550758539)) (node (lf 130306960629901) (lf 104463134867470) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194287) (lf 855780697364103206) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214731789) (lf 963864884028997637) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849705) (lf 9372081021903331885156) (lf 132503030849705) (lf 132503030849705)) (node (lf 6241853461) (lf 990896381559013396) (lf 6241853461) (lf 6241853461)) (node (lf 8523800679) (lf 1153040264211398712) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416393365) (lf 10603446300) (lf 12416393365) (lf 12416393365)) (node (lf 11585104749883086422042) (lf 6789068428839538032652) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17248755921) (lf 1153029266813255702) (lf 17248755921) (lf 17248755921)) (node (lf 3244301) (lf 1044956066809102428) (lf 3244301) (lf 3244301))) (node (node (lf 12013854883) (lf 8855401012569777553438) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 936825694615896076) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608659625) (lf 140752253059098) (lf 128108608659625) (lf 128108608659625)) (lf 3522871))) (node (node (node (lf 1384601) (lf 3391859) (lf 1384601) (lf 1384601)) (node (lf 97318390243469) (lf 8855355991966666555450) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300615) (lf 675621309711040532) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303419347177) (lf 1153049059096592422) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1204243) (lf 1080966172666970119) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 124804502077460) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038389123694614) (lf 720658405899059222) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1711436586065756252) (lf 140751448539216) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 51129505521691) (lf 1080966172666970140) (lf 51129505521691) (lf 51129505521691)) (node (lf 138551150149804) (lf 828739301008424972) (lf 138551150149804) (lf 138551150149804)) (node (lf 1859779) (lf 104464342319130) (lf 1859779) (lf 1859779)) (lf 3162391)) (node (node (lf 8412526037914533249156) (lf 95669054717996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399367) (lf 675618011176157198) (lf 14027399367) (lf 14027399367)) (node (lf 909387) (lf 846777895753285664) (lf 909387) (lf 909387)) (lf 3227973))))) (node (node (node (node (node (lf 90119) (lf 3227975) (lf 90119) (lf 90119)) (node (lf 127005338427555) (lf 8855274919476792344620) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012101) (lf 855766402102116366) (lf 15638012101) (lf 15638012101)) (node (lf 1958125) (lf 828750298675085344) (lf 1958125) (lf 1958125))) (node (node (lf 1006739467) (lf 3449251) (lf 1006739467) (lf 1006739467)) (node (lf 103915460010125) (lf 125356808634426) (lf 103915460010125) (lf 103915460010125)) (node (lf 113813078204559) (lf 8117243013746342936596) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057660081) (lf 8117396151526836600880) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10134659219) (lf 1080976068271767559) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 124805307432986) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 882787994900316182) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224653533) (lf 140752253845596) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51129505521685) (lf 963882476215304220) (lf 51129505521685) (lf 51129505521685)) (node (lf 105015844126878) (lf 76972122390540) (lf 105015844126878) (lf 105015844126878)) (node (lf 107598382910851810972958756) (lf 87967238717466) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3162395))) (node (node (node (lf 1335435) (lf 3424597) (lf 1335435) (lf 1335435)) (node (lf 7046897705) (lf 138550008840236) (lf 7046897705) (lf 7046897705)) (node (lf 1663115) (lf 6789122473134578204686) (lf 1663115) (lf 1663115)) (node (lf 7315693613) (lf 1153030366995988512) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015240155307) (lf 9298239989218691383372) (lf 105015240155307) (lf 105015240155307)) (node (lf 12396716465226540187664) (lf 7674566191972782178324) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 811091) (lf 882802290296651824) (lf 811091) (lf 811091))) (node (node (lf 47830433718291) (lf 14362402902) (lf 47830433718291) (lf 47830433718291)) (node (lf 134702859460757) (lf 140749837197368) (lf 134702859460757) (lf 134702859460757)) (node (lf 1802450) (lf 1153009475603660822) (lf 1802450) (lf 1802450)) (node (lf 141304358887615) (lf 8560262135479863541828) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 52228882882575) (lf 15301640220) (lf 52228882882575) (lf 52228882882575)) (node (lf 14161600707) (lf 8117315066942334484492) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 103366441500698) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260709))) (node (node (node (lf 188423) (lf 3457381) (lf 188423) (lf 188423)) (node (lf 3154468875) (lf 8855401021365870575662) (lf 3154468875) (lf 3154468875)) (node (lf 114912724082885) (lf 1153018271159943182) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211023) (lf 8117360116132747804708) (lf 7584211023) (lf 7584211023))) (node (node (lf 113811198828687) (lf 927828393717252126) (lf 113811198828687) (lf 113811198828687)) (node (lf 3288719405) (lf 9372081009808703979598) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 846777894947979284) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 972881985465417784) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797333) (lf 16912523388) (lf 2214797333) (lf 2214797333)) (node (lf 466969) (lf 6493893502061884063756) (lf 466969) (lf 466969)) (node (lf 69825364353055) (lf 1153022669743390742) (lf 69825364353055) (lf 69825364353055)) (node (lf 3514795) (lf 1153040265822011472) (lf 3514795) (lf 3514795))) (node (node (lf 10625473221738958618640) (lf 9297942726354516951070) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 47834058006599) (lf 140750105968652) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243941) (lf 107758448312346) (lf 62129454243941) (lf 62129454243941)) (lf 3457327))) (node (node (node (lf 1187975) (lf 3457387) (lf 1187975) (lf 1187975)) (node (lf 11068262641749675245580) (lf 117659824472116) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854107422429315212) (lf 1153030365788028942) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718383) (lf 7231952430489609371686) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436219409) (lf 11543814188) (lf 5436219409) (lf 5436219409)) (node (lf 1080961229026328744) (lf 138554572243056) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12544200349672228290580) (lf 8117459186528457113620) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 974935) (lf 108864403374150) (lf 974935) (lf 974935))) (node (node (lf 17044376608787) (lf 1080958476085461020) (lf 17044376608787) (lf 17044376608787)) (node (lf 104466222637226) (lf 666609716973174796) (lf 104466222637226) (lf 104466222637226)) (node (lf 120960776274080) (lf 1153035863883120662) (lf 120960776274080) (lf 120960776274080)) (lf 3244303)) (node (node (lf 88255274378863047984037892) (lf 125354929586206) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899528773) (lf 990868890144440332) (lf 4899528773) (lf 4899528773)) (node (lf 1080992019110461640) (lf 855775199403229216) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3506491)))) (node (node (node (node (lf 155659) (lf 3375437) (lf 155659) (lf 155659)) (node (lf 1035923583082487942) (lf 112161729380396) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8560262142083443769540) (lf 675618015739559950) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958091) (lf 990895282852692000) (lf 1958091) (lf 1958091))) (node (node (lf 9597722763) (lf 3391869) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 138550948364346) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071971074416656526) (lf 792714901499101204) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 9445818464107210014928) (lf 104466222546992) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14161207443) (lf 963883579015348302) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447603) (lf 103364831240224) (lf 103916265447603) (lf 103916265447603)) (node (lf 972895731106496662) (lf 82469680529430) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1153060609204256988) (lf 120959030509660) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10478164982626875817996) (lf 1144026463994478620) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 139650795946142) (lf 6789122472035066576908) (lf 139650795946142) (lf 139650795946142)) (node (lf 134705812644037) (lf 792724797103849498) (lf 134705812644037) (lf 134705812644037)) (lf 3391773))) (node (node (node (lf 1597603) (lf 3227993) (lf 1597603) (lf 1597603)) (node (lf 15637749927) (lf 98967723868206) (lf 15637749927) (lf 15637749927)) (node (lf 51132458688525) (lf 8117288046444081840142) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175177957) (lf 1153035864554209312) (lf 16175177957) (lf 16175177957))) (node (node (lf 7527046280383705464964) (lf 131948911755271) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403519221927) (lf 9372081008709192351820) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448521) (lf 8560009907512451268628) (lf 14027448521) (lf 14027448521)) (node (lf 2023669) (lf 936845485825196080) (lf 2023669) (lf 2023669))) (node (node (lf 118208171548823) (lf 15301640199) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424759956) (lf 114361826566224) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810525) (lf 1153012774138593302) (lf 1810525) (lf 1810525)) (node (lf 140754603131070) (lf 1153049061109858372) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 105014166282391) (lf 16107044892) (lf 105014166282391) (lf 105014166282391)) (node (lf 55530505150531) (lf 7674638245168773726220) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407277777063) (lf 990893079265738778) (lf 131407277777063) (lf 131407277777063)) (lf 3227943))) (node (node (node (lf 1237127) (lf 3424615) (lf 1237127) (lf 1237127)) (node (lf 11611234467) (lf 126455514972206) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301381) (lf 7674674275065304383502) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927727) (lf 104466222448676) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600842271574581174406) (lf 10603446277) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3288702993) (lf 138552827412566) (lf 3288702993) (lf 3288702993)) (node (lf 14430134419) (lf 8117396136133673811988) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 7674737348549831868472) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972959257) (lf 17046683655) (lf 5972959257) (lf 5972959257)) (node (lf 101716906541208) (lf 639588119208902668) (lf 101716906541208) (lf 101716906541208)) (node (lf 12913288357382309134366) (lf 990895282181603350) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3211529) (lf 1044949469739335760) (lf 3211529) (lf 3211529))) (node (node (lf 1335331) (lf 8855355976573503766558) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 7674728317161321299980) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227529) (lf 114355518177306) (lf 62129454227529) (lf 62129454227529)) (lf 3391797))) (node (node (node (lf 1187973) (lf 3408241) (lf 1187973) (lf 1187973)) (node (lf 11068532859376786243596) (lf 126455917625396) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 44535523139599) (lf 972855591146553358) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577312605488510992464) (lf 104466222465062) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026940559) (lf 11678031918) (lf 14026940559) (lf 14026940559)) (node (lf 1080961228892078224) (lf 1022398488668962828) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232775721031) (lf 8117540251321749930004) (lf 52232775721031) (lf 52232775721031)) (node (lf 139654554501334) (lf 127556101046376) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 32437539397643) (lf 963865983540641820) (lf 32437539397643) (lf 32437539397643)) (node (lf 139100906021045) (lf 855766401967898636) (lf 139100906021045) (lf 139100906021045)) (node (lf 1153042465383121056) (lf 1153042460952985622) (lf 1153042465383121056) (lf 1153042465383121056)) (lf 3424531)) (node (node (lf 125906229436579) (lf 9298239963929923944478) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416069) (lf 666610811921399822) (lf 5436416069) (lf 5436416069)) (node (lf 1080992019110232232) (lf 6789194540624220913696) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3408193)))) (node (node (node (node (lf 548899) (lf 3457359) (lf 548899) (lf 548899)) (node (lf 3288670247) (lf 8486466138791496826924) (lf 3288670247) (lf 3288670247)) (node (lf 13893214411) (lf 828740400520052750) (lf 13893214411) (lf 13893214411)) (node (lf 1071986468854513834) (lf 990896382364319776) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 113263388508236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434573) (lf 972858889278275604) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445818464106941382832) (lf 972880885416919088) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1946361877) (lf 1135020364117164037) (lf 1946361877) (lf 1946361877)) (node (lf 99517816152213) (lf 103365904982064) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108003719927611542) (lf 6789122477532624715798) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1139544861982818492) (lf 8117459212916736180292) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 18144022454287) (lf 1135020364117164060) (lf 18144022454287) (lf 18144022454287)) (node (lf 21475229728) (lf 7969714092754625363980) (lf 21475229728) (lf 21475229728)) (node (lf 134705543946405) (lf 828759092217905178) (lf 134705543946405) (lf 134705543946405)) (lf 3178785))) (node (node (node (lf 303109) (lf 3244383) (lf 303109) (lf 303109)) (node (lf 12416589993) (lf 8855355985369596788782) (lf 12416589993) (lf 12416589993)) (node (lf 51132727140365) (lf 846766899428884494) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484325) (lf 1153042461624074272) (lf 16980484325) (lf 16980484325))) (node (node (lf 43433863667727) (lf 1105948) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015105904783) (lf 9298185947122674466894) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432137) (lf 8117306064141126238228) (lf 14027432137) (lf 14027432137)) (node (lf 2023651) (lf 1153042462697816112) (lf 2023651) (lf 2023651))) (node (node (lf 963853893275631750) (lf 15435874311) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825524759) (lf 127555966140515) (lf 3825524759) (lf 3825524759)) (node (lf 68725718491165) (lf 792716004097916950) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249067249) (lf 8560226107782356140102) (lf 17249067249) (lf 17249067249))) (node (node (lf 104464343359638) (lf 17046683676) (lf 104464343359638) (lf 104464343359638)) (node (lf 97926681079912863791333380) (lf 7231952416195958210572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 118759872987162) (lf 131407143297191) (lf 131407143297191)) (lf 3375405))) (node (node (node (lf 139269) (lf 3211625) (lf 139269) (lf 139269)) (node (lf 12550791339) (lf 9372026949020989390894) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323533) (lf 1153022669206519822) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194343) (lf 140748494979108) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214731791) (lf 1144001175697211422) (lf 2214731791) (lf 2214731791)) (node (lf 91882494582086001678942224) (lf 131956697071716) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6241804309) (lf 990895282047385620) (lf 6241804309) (lf 6241804309)) (node (lf 16443547829) (lf 8117504242315940200504) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393367) (lf 963857187447488540) (lf 12416393367) (lf 12416393367)) (node (lf 1414197357163462698) (lf 5903624713299868942348) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 17248788689) (lf 104463671738390) (lf 17248788689) (lf 17248788689)) (node (lf 3326217) (lf 1044953867785846872) (lf 3326217) (lf 3326217))) (node (node (lf 11208532131) (lf 8855364983772758523934) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 1153029266142167052) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282160193960348811304) (lf 140751984590874) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3408183))) (node (node (node (lf 1253521) (lf 3506545) (lf 1253521) (lf 1253521)) (node (lf 95119232770189) (lf 138550545711156) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232104501263) (lf 1044913185855619086) (lf 52232104501263) (lf 52232104501263)) (node (lf 141303419363537) (lf 104464745480230) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11879587985) (lf 12080685108) (lf 11879587985) (lf 11879587985)) (node (lf 3959840803) (lf 1022438071088152588) (lf 3959840803) (lf 3959840803)) (node (lf 52232641372183) (lf 1153042460818767892) (lf 52232641372183) (lf 52232641372183)) (node (lf 2072701) (lf 972886383780364358) (lf 2072701) (lf 2072701))) (node (node (lf 10404224882845128286218) (lf 12080021532) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1135011022429913260) (lf 1153003977374351372) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 811043) (lf 792721498568917018) (lf 811043) (lf 811043)) (lf 3277077)) (node (node (lf 125906229502117) (lf 9372080983420424912926) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047094345) (lf 8117234003248553295886) (lf 7047094345) (lf 7047094345)) (node (lf 1007725) (lf 8117360113933724549152) (lf 1007725) (lf 1007725)) (lf 3424579)))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 1138823) (lf 1138823)) (node (lf 3825541157) (lf 126455380754476) (lf 3825541157) (lf 3825541157)) (node (lf 13893198019) (lf 990869989521309710) (lf 13893198019) (lf 13893198019)) (node (lf 7584194637) (lf 7969876233336327274528) (lf 7584194637) (lf 7584194637))) (node (node (lf 42333143965709) (lf 3408255) (lf 42333143965709) (lf 42333143965709)) (node (lf 11142328842871013457934) (lf 8855464088253328293964) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 12396716465226540220488) (lf 140747420680212) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 958547) (lf 140750106263600) (lf 958547) (lf 958547))) (node (node (lf 810731505810817156) (lf 1080981567373705302) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025317) (lf 140752723509296) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384969) (lf 7305631311597431685142) (lf 14564384969) (lf 14564384969)) (node (lf 1720444884832141406) (lf 936856480941473860) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 52229017165839) (lf 14362001436) (lf 52229017165839) (lf 52229017165839)) (node (lf 13356277955) (lf 1153009474932572172) (lf 13356277955) (lf 13356277955)) (node (lf 9003056068993060733092) (lf 972874282441244698) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3326241))) (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (node (lf 3154485291) (lf 8486430111093989425198) (lf 3154485291) (lf 3154485291)) (node (lf 100344827885064449117683724) (lf 846773496498749454) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980484269) (lf 6789149506826970382372) (lf 16980484269) (lf 16980484269))) (node (node (lf 113810124972175) (lf 783713205641134110) (lf 113810124972175) (lf 113810124972175)) (node (lf 8781442908838841073806) (lf 131955220676686) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132505178579089) (lf 846773496901402644) (lf 132505178579089) (lf 132505178579089)) (node (lf 1859763) (lf 990895284463304760) (lf 1859763) (lf 1859763))) (node (node (lf 1677910037) (lf 16107044871) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 140753059471464) (lf 1515577) (lf 1515577)) (node (lf 16980353229) (lf 7674674279463350894614) (lf 16980353229) (lf 16980353229)) (node (lf 3195139) (lf 140750776680518) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 9297933719155262193694) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 104466222252044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8781695141208057757862) (lf 120959030493210) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3506477))) (node (node (node (lf 335897) (lf 3342697) (lf 335897) (lf 335897)) (node (lf 1417261) (lf 102266661453876) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 140750240202766) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718439) (lf 792724800190939174) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473613) (lf 963864884028997639) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849681) (lf 131956831289446) (lf 132503030849681) (lf 132503030849681)) (node (lf 5973254165) (lf 104463537520660) (lf 5973254165) (lf 5973254165)) (node (lf 8523800663) (lf 990893079400251448) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563877013) (lf 1134993975837704220) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559987) (lf 846758103201513484) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564335777) (lf 7674737329858134196246) (lf 14564335777) (lf 14564335777)) (node (lf 3260685) (lf 140752253075548) (lf 3260685) (lf 3260685))) (node (node (lf 8338730055520019054755) (lf 117658348077086) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466154191170060422) (lf 1153035863212032012) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 127550328913946) (lf 132506789404873) (lf 132506789404873)) (lf 3359035))) (node (node (node (lf 1646745) (lf 3424627) (lf 1646745) (lf 1646745)) (node (lf 130304007577765) (lf 112162668904506) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858300559) (lf 5903633724897170210836) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057856721) (lf 846777896827027504) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1543675923) (lf 12482723845) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 1022405086275698708) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 792716001010728982) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711436586065690716) (lf 990910677894529112) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 15944730714125) (lf 12482723868) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911243935) (lf 103363488464908) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859747) (lf 882793492458504218) (lf 1859747) (lf 1859747)) (lf 3211543)) (node (node (lf 1368103) (lf 9297942734051098345516) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 5903633721598635327502) (lf 14564270279) (lf 14564270279)) (node (lf 909355) (lf 855785095008026656) (lf 909355) (lf 909355)) (lf 3293509))))) (node (node (node (node (node (lf 155655) (lf 3260743) (lf 155655) (lf 155655)) (node (lf 783718705347707014) (lf 102266124582956) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564335817) (lf 7231799294908138962958) (lf 14564335817) (lf 14564335817)) (node (lf 1941707) (lf 1153022670414479392) (lf 1941707) (lf 1941707))) (node (node (lf 1812045835) (lf 3187075) (lf 1812045835) (lf 1812045835)) (node (lf 130303739076749) (lf 126456320278586) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532684431) (lf 675621314274443284) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419314385) (lf 828759094768107568) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12013707411) (lf 13690830853) (lf 12013707411) (lf 12013707411)) (node (lf 11363716797751741530148) (lf 101161713991706) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 118211661586583) (lf 891795194289274902) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224653501) (lf 17181409374) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 51129505521677) (lf 1080976068271767580) (lf 51129505521677) (lf 51129505521677)) (node (lf 139650796044462) (lf 1044912086343434252) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678076771388835266596) (lf 1044923081459761178) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195163))) (node (node (node (lf 1597579) (lf 3424599) (lf 1597579) (lf 1597579)) (node (lf 11342766245) (lf 139649520484396) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 846764700405596174) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 7969930276531855818784) (lf 8389501005) (lf 8389501005))) (node (node (lf 81000834017453136398098436) (lf 86863432089607) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 97318524510351) (lf 9372026965513663807564) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396716465226405969936) (lf 7969714097152671875092) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 811059) (lf 1153029268558086192) (lf 811059) (lf 811059))) (node (node (lf 5838725143) (lf 1080989262411497479) (lf 5838725143) (lf 5838725143)) (node (lf 134702322458773) (lf 12752224355) (lf 134702322458773) (lf 134702322458773)) (node (lf 1802442) (lf 738672808569372694) (lf 1802442) (lf 1802442)) (node (lf 140204310388927) (lf 990899676470018116) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10551960966121102983182) (lf 1080990361923141660) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 8338874188302428700867) (lf 6789194529629104635916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 104465953128474) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309861))) (node (node (node (lf 319495) (lf 3506533) (lf 319495) (lf 319495)) (node (lf 3959775267) (lf 117659421818926) (lf 3959775267) (lf 3959775267)) (node (lf 114912724082829) (lf 846777894545326094) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584210991) (lf 1153018272636338212) (lf 7584210991) (lf 7584210991))) (node (node (lf 6420178585566483398790) (lf 963857190736281630) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 62125695688749) (lf 125358687682646) (lf 62125695688749) (lf 62125695688749)) (node (lf 712787) (lf 855785094202720276) (lf 712787) (lf 712787)) (node (lf 1024117) (lf 990896383974932536) (lf 1024117) (lf 1024117))) (node (node (lf 3825410069) (lf 16912449543) (lf 3825410069) (lf 3825410069)) (node (lf 101716906541208) (lf 6789041407241773760524) (lf 101716906541208) (lf 101716906541208)) (node (lf 1576329145188270158) (lf 104466222333974) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3547567) (lf 990906273539784784) (lf 3547567) (lf 3547567))) (node (node (lf 10805829785) (lf 98966650126366) (lf 10805829785) (lf 10805829785)) (node (lf 47834057990211) (lf 990896381022142476) (lf 47834057990211) (lf 47834057990211)) (node (lf 57731273498697) (lf 140750642249754) (lf 57731273498697) (lf 57731273498697)) (lf 3244337))) (node (node (node (lf 1253511) (lf 3506539) (lf 1253511) (lf 1253511)) (node (lf 11068532859376786292772) (lf 9298122882434240004148) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707854109071898083468) (lf 8117504219226196017166) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040714415) (lf 828753597209968678) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956877) (lf 11543085063) (lf 9731956877) (lf 9731956877)) (node (lf 8855234388183685070992) (lf 139654083887216) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12544308438262308438036) (lf 8117504222524730900500) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 17114783975) (lf 114361961513040) (lf 17114783975) (lf 17114783975))) (node (node (lf 17044376608779) (lf 11543085084) (lf 17044376608779) (lf 17044376608779)) (node (lf 103366643826858) (lf 8559955859918876213260) (lf 103366643826858) (lf 103366643826858)) (node (lf 140752254075040) (lf 972859989193064470) (lf 140752254075040) (lf 140752254075040)) (lf 3260687)) (node (node (lf 88255274414891845003001860) (lf 126454441230366) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416071) (lf 1153042460281896972) (lf 5436416071) (lf 5436416071)) (node (lf 1080992019110461608) (lf 8117315077937450762272) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3522875)))) (node (node (node (node (lf 286731) (lf 3440973) (lf 286731) (lf 286731)) (node (lf 1035923583015338118) (lf 7896134299634698403884) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 8559964868217642598414) (lf 1663051) (lf 1663051)) (node (lf 1958059) (lf 103364831199264) (lf 1958059) (lf 1958059))) (node (node (lf 11476770955) (lf 3416479) (lf 11476770955) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 139650460008506) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071971074416623758) (lf 828743699054936084) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9445818464107210014896) (lf 882808892869345328) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 945853788350218387) (lf 13825064965) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101716973740197) (lf 103365099675684) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108004270019068054) (lf 1044917583901573142) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153060609204256956) (lf 140752253861980) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 10478164982626875768844) (lf 963883575726948380) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 3825606689) (lf 846764700271378444) (lf 3825606689) (lf 3825606689)) (node (lf 134705812644005) (lf 104464745021466) (lf 134705812644005) (lf 134705812644005)) (lf 3490077))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 9297969756748374245422) (lf 11879653541) (lf 11879653541)) (node (lf 51132727140421) (lf 720654012013346830) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980517101) (lf 972865486751203360) (lf 16980517101) (lf 16980517101))) (node (node (lf 918828891447050372) (lf 229381) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015240155279) (lf 117661569302606) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174948559) (lf 1153009475469443092) (lf 16174948559) (lf 16174948559)) (node (lf 2007267) (lf 1153035865627951152) (lf 2007267) (lf 2007267))) (node (node (lf 118208171532435) (lf 1135032459349426276) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002839869819446395028) (lf 118759873077336) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389369933) (lf 6789194535126662774806) (lf 8389369933) (lf 8389369933)) (node (lf 140754603065534) (lf 7969930297422576746566) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 105014166282383) (lf 1135039055815114780) (lf 105014166282383) (lf 105014166282383)) (node (lf 5167980613) (lf 8117360102938608271372) (lf 5167980613) (lf 5167980613)) (node (lf 135805324288199) (lf 101161378447386) (lf 135805324288199) (lf 135805324288199)) (lf 3260711))) (node (node (node (lf 1368199) (lf 3457383) (lf 1368199) (lf 1368199)) (node (lf 12550774955) (lf 9298194936729743179822) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323589) (lf 7969822180245194080270) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735119) (lf 140750106165284) (lf 8523735119) (lf 8523735119))) (node (node (lf 7600842271574514024582) (lf 10603446279) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7583703085) (lf 139652339056726) (lf 7583703085) (lf 7583703085)) (node (lf 1728707) (lf 828743701605318676) (lf 1728707) (lf 1728707)) (node (lf 958517) (lf 891813887597920312) (lf 958517) (lf 958517))) (node (node (lf 5973155865) (lf 17046757502) (lf 5973155865) (lf 5973155865)) (node (lf 12416516248) (lf 1152999579327774732) (lf 12416516248) (lf 12416516248)) (node (lf 14832836817) (lf 103364160110614) (lf 14832836817) (lf 14832836817)) (node (lf 3227913) (lf 140751447769168) (lf 3227913) (lf 3227913))) (node (node (lf 2617548835) (lf 112160789856286) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 8117450174931155845132) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227497) (lf 140751447654426) (lf 62129454227497) (lf 62129454227497)) (lf 3424565))) (node (node (node (lf 1253509) (lf 3441009) (lf 1253509) (lf 1253509)) (node (lf 97318390292645) (lf 131953475846196) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232238784583) (lf 1153040261392826382) (lf 52232238784583) (lf 52232238784583)) (node (lf 13577312605488510992432) (lf 1044938478783889446) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805715085) (lf 11678048302) (lf 10805715085) (lf 10805715085)) (node (lf 434227) (lf 124803965206540) (lf 434227) (lf 434227)) (node (lf 52232775720983) (lf 972858889681436692) (lf 52232775720983) (lf 52232775720983)) (node (lf 1024123) (lf 17181425852) (lf 1024123) (lf 1024123))) (node (node (lf 85231410240267290920763402) (lf 11677319196) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 139100906021037) (lf 7969669056758351577100) (lf 139100906021037) (lf 139100906021037)) (node (lf 827491) (lf 1044917583902130198) (lf 827491) (lf 827491)) (lf 3178773)) (node (node (lf 99517413531813) (lf 9372026940224896368670) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973286981) (lf 5903624714399380570126) (lf 5973286981) (lf 5973286981)) (node (lf 1080992018976014504) (lf 846773497706709024) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3440961)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 8855401020266358947884) (lf 3825541159) (lf 3825541159)) (node (lf 13758980291) (lf 103363622682638) (lf 13758980291) (lf 13758980291)) (node (lf 1941613) (lf 104464342827040) (lf 1941613) (lf 1941613))) (node (node (lf 909820592747806859) (lf 3539325) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1433647) (lf 9298086866831360507980) (lf 1433647) (lf 1433647)) (node (lf 44535523155985) (lf 990873288056193044) (lf 44535523155985) (lf 44535523155985)) (node (lf 9445818463007429755056) (lf 990895283926433840) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 3557007381) (lf 1135020364117164039) (lf 3557007381) (lf 3557007381)) (node (lf 103916265447589) (lf 124807187660848) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 846764700942467094) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 8560181070686570725444) (lf 2089087) (lf 2089087))) (node (node (lf 52229017165851) (lf 1144027563506122780) (lf 52229017165851) (lf 52229017165851)) (node (lf 1597507) (lf 8117288045344570212364) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229124) (lf 103365904564250) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211553))) (node (node (node (lf 565253) (lf 3277151) (lf 565253) (lf 565253)) (node (lf 15637815465) (lf 112161863598126) (lf 15637815465) (lf 15637815465)) (node (lf 59928820162573) (lf 1153011674090078222) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906676941) (lf 1044923081460269088) (lf 15906676941) (lf 15906676941))) (node (node (lf 81604190059559036492267526) (lf 138547391594524) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015105872015) (lf 126457662455886) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178579145) (lf 6494001592850987663380) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023635) (lf 140749300285488) (lf 2023635) (lf 2023635))) (node (node (lf 963857191877664902) (lf 1135033558861054054) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1396180759429398566) (lf 17181409379) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 1810637) (lf 1153018271696814102) (lf 1810637) (lf 1810637)) (node (lf 17249050865) (lf 1153035867104346182) (lf 17249050865) (lf 17249050865))) (node (node (lf 104464343359630) (lf 1144052852273938460) (lf 104464343359630) (lf 104464343359630)) (node (lf 125907840311491) (lf 8117396131735627300876) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 120958896275482) (lf 135805189808295) (lf 135805189808295)) (lf 3391789))) (node (node (node (lf 204817) (lf 3228009) (lf 204817) (lf 204817)) (node (lf 11745452171) (lf 138550143057966) (lf 11745452171) (lf 11745452171)) (node (lf 121509793800333) (lf 103363623239694) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114734831) (lf 6789194543922755797030) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288473615) (lf 1144001175831429150) (lf 3288473615) (lf 3288473615)) (node (lf 97318524526761) (lf 138553766936676) (lf 97318524526761) (lf 97318524526761)) (node (lf 5570600981) (lf 103364025892884) (lf 5570600981) (lf 5570600981)) (node (lf 138554908639412) (lf 936849883871707192) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 14563877015) (lf 1035914782559158300) (lf 14563877015) (lf 14563877015)) (node (lf 1414197357163462682) (lf 6051198665889813790732) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 14832771233) (lf 140750240268310) (lf 14832771233) (lf 14832771233)) (node (lf 3178765) (lf 140751984640088) (lf 3178765) (lf 3178765))) (node (node (lf 12013838499) (lf 113260301500446) (lf 12013838499) (lf 12013838499)) (node (lf 127008023109831) (lf 8117459182130410602508) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282160193960214593576) (lf 120952588042266) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3424567))) (node (node (node (lf 1384593) (lf 3539313) (lf 1384593) (lf 1384593)) (node (lf 103915460059277) (lf 139650057355316) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644900102929465414) (lf 140747018584078) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 141303419363505) (lf 140750240399398) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14027071633) (lf 12080021511) (lf 14027071633) (lf 14027071633)) (node (lf 3959840787) (lf 103363623280654) (lf 3959840787) (lf 3959840787)) (node (lf 65427317907479) (lf 140747421237268) (lf 65427317907479) (lf 65427317907479)) (node (lf 14020088513050675347548) (lf 108864268386374) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 18143888236565) (lf 918836583665713180) (lf 18143888236565) (lf 18143888236565)) (node (lf 138551150198964) (lf 720652908340920332) (lf 138551150198964) (lf 138551150198964)) (node (lf 1876195) (lf 828750296124751898) (lf 1876195) (lf 1876195)) (lf 3293461)) (node (node (lf 6641602578041397330052) (lf 7600842279266732589100) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047159881) (lf 666610816484802574) (lf 7047159881) (lf 7047159881)) (node (lf 892971) (lf 792721501656055840) (lf 892971) (lf 892971)) (lf 3178821)))) (node (node (node (node (lf 1204359) (lf 3260753) (lf 1204359) (lf 1204359)) (node (lf 7046766629) (lf 131952938975276) (lf 7046766629) (lf 7046766629)) (node (lf 1695947) (lf 78071634018318) (lf 1695947) (lf 1695947)) (node (lf 7584194605) (lf 8117450185926272122912) (lf 7584194605) (lf 7584194605))) (node (node (lf 42334217805837) (lf 3441023) (lf 42334217805837) (lf 42334217805837)) (node (lf 11142328842871013425166) (lf 125358016593996) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 12396576851988690042896) (lf 6493974571253223391252) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958515) (lf 104465416568880) (lf 958515) (lf 958515))) (node (node (lf 98966046916740) (lf 14362001413) (lf 98966046916740) (lf 98966046916740)) (node (lf 134702591025301) (lf 140749300523056) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564384921) (lf 8117288050842128351254) (lf 14564384921) (lf 14564384921)) (node (lf 1720444884832075870) (lf 8560226106682844512324) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 17044242358287) (lf 1135024762163740700) (lf 17044242358287) (lf 17044242358287)) (node (lf 13624713411) (lf 7231862344203410636812) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 990888681219162138) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178789))) (node (node (node (lf 1613957) (lf 3375461) (lf 1613957) (lf 1613957)) (node (lf 3020251171) (lf 113261375242286) (lf 3020251171) (lf 3020251171)) (node (lf 100344827939109294114947084) (lf 7231916388498450808846) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906480301) (lf 6789194542823244169252) (lf 15906480301) (lf 15906480301))) (node (node (lf 113811198713999) (lf 810734803405406238) (lf 113811198713999) (lf 113811198713999)) (node (lf 8781505959783715651726) (lf 9298239990318203011150) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174948553) (lf 8117360107336654782484) (lf 16174948553) (lf 16174948553)) (node (lf 1728691) (lf 103366441812024) (lf 1728691) (lf 1728691))) (node (node (lf 2214797335) (lf 16107233392) (lf 2214797335) (lf 2214797335)) (node (lf 466997) (lf 5460875833932270125068) (lf 466997) (lf 466997)) (node (lf 69825364418639) (lf 8117396137233185439766) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227907) (lf 1153049061244076102) (lf 3227907) (lf 3227907))) (node (node (lf 2214846493) (lf 9371720695450234617886) (lf 2214846493) (lf 2214846493)) (node (lf 1026930679425286276) (lf 972880883000999948) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076843046387410583718) (lf 12751454234) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359023))) (node (node (node (lf 598041) (lf 3359083) (lf 598041) (lf 598041)) (node (lf 26941055131685) (lf 112162266251316) (lf 26941055131685) (lf 26941055131685)) (node (lf 8117504253868195217548) (lf 1153029266276384782) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911055) (lf 8560081975002093977638) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957261) (lf 1026915279751708679) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833321) (lf 138553901154406) (lf 132503030833321) (lf 132503030833321)) (node (lf 7852466197) (lf 140750240251924) (lf 7852466197) (lf 7852466197)) (node (lf 1040503) (lf 140749837156408) (lf 1040503) (lf 1040503))) (node (node (lf 12416458905) (lf 1144001175226662940) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559979) (lf 7674512144379207122956) (lf 105016045559979) (lf 105016045559979)) (node (lf 17248755873) (lf 891795195900248086) (lf 17248755873) (lf 17248755873)) (node (lf 3326221) (lf 1153049062720471132) (lf 3326221) (lf 3326221))) (node (node (lf 1351717) (lf 9298122870339612098590) (lf 1351717) (lf 1351717)) (node (lf 8486466157489772093574) (lf 8117540246923703418892) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132506789404841) (lf 17180639258) (lf 132506789404841) (lf 132506789404841)) (lf 3391803))) (node (node (node (lf 1646761) (lf 3473779) (lf 1646761) (lf 1646761)) (node (lf 103915728511117) (lf 113262180548666) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405666967751) (lf 6789077440436839301140) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057856689) (lf 855785096081768496) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1812111379) (lf 12483338298) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 103364025933844) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 828744798566563862) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020088513050675347548) (lf 118759873036376) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 51129237069845) (lf 1135009369000722460) (lf 51129237069845) (lf 51129237069845)) (node (lf 140200551866543) (lf 936825693675929612) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876069) (lf 936836688792256538) (lf 1876069) (lf 1876069)) (lf 3227927)) (node (node (lf 6912598055) (lf 9371729710346070769708) (lf 6912598055) (lf 6912598055)) (node (lf 15638012103) (lf 6493929531958414721038) (lf 15638012103) (lf 15638012103)) (node (lf 811051) (lf 7674674284960909033504) (lf 811051) (lf 811051)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p31837 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x297c36386270dee222c3a488990e3e1c7453086dd20a12236378907b14ea144c293841f0832298452f871f0c4e14bc82647438e86223283dc51311ea14e429385250c0e109420c86b114be1c541b78975140202bc298809f17c941de289838106fa29dc51686f10ca23dfc44c874910d6222c83b8a750a721cdc2938a6f083e10641648a6114be187483cc4950ce141de4ba90530a4e106452f85310c4e1bf283ac2550c2941ce12a837f0cca1cc435c8368a0e30314246506f84aa0dfc332836120db1ae43984f9f884a3e7c12d83668e3f193c38f506b8cae1cba834c39520cf223444787eca0ab19647ee504b8cca1cc281cc3690d7e1492805c3810e610ba611b82e285cb0ba403b82e48a27144c589c25b04b2184c47c88f51ecd144e2898a771626299481c904b083e0bfc53085412016271a81cc52b20722c4c532851314ee1adc35d87310e520dfc1c08a2d138e150453087350e6629bc53a82c90dde191c30a86170a4e14b42aa9055091a02cc8345039962629942898a770c1a198c5308541138e0e047cf83689627132480084c920ce271c2898a770dd21cc4394837f145a3ddc53080b50ca61cd43998a6f162629d4164861b20d21c042968523083240e452f5069911622343a487430f7e21b414f866f03fa07fc2e185bb14d92c4e5378a2d11f215dc2bc857d14d629b410785e503fe171458950678a2629dc37483810e62418e306834aa0170e041b44513a016418c1b4450d8a261adc28650658ca2409e3789026a0c70bfc8258f9ea0c3196430a505f88421074017505d8de21bdc82dd00720b31bc436d86490e3516a62b885a8a0af0b24338500ba0ae402c4e350578a8a150c53090519eee2992805c37d145a194436f900b14c21bc438d88990e92222c82850558df61bf436286290c36189c5358a0114de297c2bb8659082a4072829c52d0d8e1bea828c41f0a4e14b429c853714ea297c827c6270e031b1c380500b8de2402c29f8a5f14ca05d4296853914ea189c38d904da00e1bf2825c41914be107c5308423084a184c30688f911ea00bc18084d106d21494296853914ea25d437786270d8e1bfc445888d0e921d0c44c87ed209629dc3279026a0970dfc1c08a2d138e15040df8a650dd21ca439a8395059229ba824c37f0e55411e11682270b3141162bc857d0411217e3a4885f0c052186301829b10c2223c3e050438dfe180c445889b10bd4106409883d0f7940fe212903d884600ba20bc41b082e00ba81dc36f0c7a0a3281cc53512e940de15482eaa06b0b3c33750338b8a169a818c84d113d40be3a488991f71402e20c900aa05b1b7429f8718a057224c408c873102140a630f84950822027c21f50278dbe1c6a812c39512ea06fc4e350238cde4086446888f10d9407e7b8886aa03b18fc7ee501b8926123280cc643201d405e1678670a02b1bf4809c53312e940462bb86d10c6a1662807c6f10e354036062825506fa0afa805c53f20130d2c53250079ff62262802c7c3109b221442642c7847a0b1c14d5003879216a2800c60d0a550d6e121835a9fff186c7fec6ef0df113e626384f88e331bc438c4ffb9136222a3e2c8730f893fe63e2887311413fde06780cd004601d40994ff5840e1984105475190d21d427f9c39d07b516b602785ad055a0822199c03d044e07540fd432986521acc1994ff1809e08a41548206815300e413f80a89fdf22243cb4175899214920b9c175001a05ca7f6c109020e1b027f5c2f906c13fa601d815b01013f462d983ff1fa13f9e2bc85b50c293f960ea81f903ee3f8e36a832c9fc307540fc4fdf865a0ca436a82330bd53f7612786149fb7058c2058fd89fa3013c7e84fd9809e08ac0404fd7870a19941c44fd5849618fc7e9c4190c293f46105802d07b93f3e0af81ca9f9b01441ff80809f9738ec3358e2c9f930a147e14fc7862e0d1a7e2c0ef03953f0e01c80a88f4322243d04fc1844e013c0ea820a9f7f0aa47dec04f04520832400c011000a000403183cb0e961f7e44388008f271f7c4478792834f02d40d34fbb8c6a1b443874fb98de21b7c3904fb7881202027dacfb10dfe3ece44587490fba21e41aa85ff0d553ec62f985f71f5f1aac1aa887d110a1f827d6c105023d3eae3788f8f1f061c823dcc7b9101e3ea67be88678c0211023a2c8130c061d144334fa78cce12427d2c4c91eee14ac7d1c42307b53e8644d87dc9f3f1afc2954f9d84b2096c7b3cf670a553e6e7718bbd08623b9a7bec62b1ef93e66378865104861c7c7c183589f2f0cfc1c94f95836a0abc0d945978aee165a7c9c6090e293e4635885289f1f1bc40b48f8d84820d623f8c8a5072a1d1e3a387f09f171bf42fb83549f1313247c3c41f0a453e1620f852a9eff1b7c38e4f798de23dfc3a4888b1ef21f7c3a1889d0e3a1c7c34c85f10df13de61ab869f1ef13e0e44e8f81911e1f7a7bfc6f10fba22641ab86a30e393df604f826a9ef70bc41aa4f7986b217dc37c48198ec2221c40c4f77883e0d2e264852a86930d2c03d83489eeb13ac0938c0d026e01d403d815302aa0bac6178c53071e310a1adc2f306b53dce3f58f7191362262451c74511453dbe29486bf06cd3db604f818c9ed713242914f6985e60d527b3c4cf09a200ba7b2c3a307c13d8e03a807b05d9179e121824113f517962f2807f0bcd) (ReplayFast.packedGroup 6 0x15dc2cc459d8aee16722dfc5790b7d16f62bc85bc8b7715e42dd45b98af216e20fbc03d03ed07ee01e81fa877b00fc1de43bb807e0eea1e0c03f07810efe01f83be878700fc1e1459b8aee166a2cfc5770b3d43ee02590faa1af18cc86b5045809e4112885c5370a451cee39d8016a20f0394883510981c203946ff510787ce432a882c0c70126440e04a8614a203018c08c87710e9943fe6b98f5909de3d824fed0ff05920b3c4fe50ff94a60b1451050fd94ae0b2457244cb8996133401748a39cb239f419a8d30902f384c761838f1d391c8632485a688f31bc432784790e42228c40b50fb81da11f487c447b88f63e8a87cc095019143de87b853f0a8a277a87bc9d90a862ac287ac62503c2099a879c0510a193d6e0d7856a9ca73d6c72985811e4d43c66d18179176143be66881771b65293e3288649149d43060138421218143b60bb8183170535f60b183469a37196420a848c97df304c5a1817d17dd30a66148d1b033e35f2616cd831a3e067c6164dc399c2370c0be8bcea1d715c432686e321d51f7612187dca1d707fc2d347dd8ca21be637786f88e931d243ee5005a00a0a6a874c6c50c423ff23ddc8730f75439e7278cd9060a3b0a582c17d16093dce6ba8c9f02fa2e2a71ec659095e123a428cf7307251f6e177833f0ade193437181ff1c7a0cdc2e187db0b4e1fcc42850e584863da237dc6ef0df53dee1218f7aa1c709c430a50e1995e2e740be8d88a1bf196425786929ff7195434746f98df21c6e7fd871a902b21cc40a50dda1ba2e3c0be8d78a1bb05dc0c18b7ca1b7225c3a38390a0b71bbc82d86f8a1b313f436047d98fb2435286bc039007a0b64125828ea19b0b1486650d585de0cfc19b50d38f8a1f8a3dfc89b0f7d399632c84af0d1938f601e803f1c7a39a42c08e64a1a319542dd50cf9f421faa866c23d0535211643988448e9f220c3a780628f3b20840e287e90f39432e25290a5a14a018a854c0632152078a864c843110a2242863c155010120ae415877b910e1dea858c15f216121ee447887b0d5542e60e290b90efd1dc64448770a18b018c05090b50e99430e07e81289fdf055c09847599fde1d62860c3dd092142fe2608080a17b0ce444f87d7910a1f5a43ec88510fa1aaa3e6c88f0f9920b6441882ca1771e543b0c8870ec142e64418798a16f206c85ac8890eb142ce0b090b181ea0202857c0f7010142b63ac88890ef942ae03181e521531e843a650a79f021f52852c74f110620723d1c8830f45428e0768080a1433dcc1c8509f82c6020284ec2d90cb60afa84dc4c9074a0f6284cc21b03c5425e35b8522a117149c292860d21151bf631486fca0931994824472b8dce197439550838dca420a84ac241048e078a413c885104d1c1638281a914b91c163829095211314e453a4705a12a29d431a8a6b0c76297c30383b30e0a23d429184cf07823ca42988974a02714e42914ef181f202023f3c7f30fcd1f663ec884f90e6213a44cc2411ed1219630386050912156c2864705913218d431d87070e0a2194778500989922992778ca6b14be0ecc30388f51de20f04500c4cf0a452266432909714ee06a452e8a7521122264500863314de190c8044899a12e29dc0d48a5d10ca4224445889b0482404c38dc8990fba0d56378871b0d460d52809c7dd212e29dc0d48a5d0c0e181432886430c9e28b45378a610d02123406289751f1e271a804c6072012222c44d8899212e29dc37886dd0e35219684b8a772132132453286dd10ca404c53a4865a12e29dc0d48a5d0de2185c31a862f0c7618f45358a6f14be28042b7864304820b3c38d88991142226c43987b510ca09a42168602a13314b43038522a12f425c3998a74a12f06a452e90958de6181c1799095098a132453286e50d8e3ed42968526a12b181c29550939f42222a848c2c30575423e3798354a11b14ac845c6b70e613da63798f68a1131bcc30b86fca02f187c80b50038ae2400a843c6db0c921c627bfc6f11efd421630886bb0a51420e093833a8b4b0f242d25081846a0d4283fc09f20fb0ecc220507b858a0e5283bc405010141a63ca8785910e1e123a8c75100c5414e1bf872ea0a316cc2f547498e921ed280ac17904d12c4e43286028f23195c39446f78c66107c83045138a723e4438841a98dee144c83d8a750dde2c4c12d84250a4e14ac29685370d6e1afc264897514be0da453286c70c4e1bfc44587490f2222648268a7720e60e043948a2d138e198c0d48a60962741ec53a90510832297c3138b130e92222c37790149627414420f8a610c1a41ec53a86ef0dee144c44c8b1314ca40f438f8a76a07b1ba43944b1391321e44828841f14c223d447c8b13207a0da483d8a750a26413453b9073070228b44e381a912e9414647c907b14ea1bbc37b85130a4e14ac29685370d6e13242678a5f14ca1b1c31386ff11161d2444c904d14ee1ca4331865d14c229b41f083c91e7906a60df8127016a06a2826c6ef0dba1c7281ec61304b23d9a589c6bf05fe0c0481e852a8def23e447a86f716260da481fc6bf05fe0c047ced03f0a553dd63098f9c911b184c29346f7a0ee271c28988f920f629d437b8a770e6a41cc5378a2d059222342938175083e10945328a61019e02d47ba488d8dde25d40df906920a51bde83d8a750a261bc4446852d0a6e)) (q (ReplayFast.packedGroup 6 0xcfc18351eb833204fc8f181010eca1dfc0945077807e41da8f4c387018a0e228f3c6a3211d479606b80d51be5478e04480b8a3c3038c06c8c22894700cc01b80351965127624e805b0945477e32c848ca3bb056c19851db8f4e1d328ecc0d90e9a1fe42eb51d780fa01fc1a751c980ee47228eac155069d474e3638ffca3a31b3c53b51cf8fd21e0a8e6c4cb0a1d472e35c86bf0a1d472603a834ea38f090c14e4f7b87f23dea8e2c24d0c29470e0e781e28f270abc07582e2834f090c0d3879306b1466612791bf233147060ae910ca37f1acc1b351bda00e1c028ddc30106cd46e680386faa36f03bc05851b582a604da8d9c0e9019946c63b8877ca35f1f3c184470f8da60db417c870f0c120d9a8d6c7b70fd946ae36791a9867e469e17791a5822e0c228d1c21f0ea14686311917ca33f1d743ba519d80ea0baa8cdc25506d1466631e836f0e1d465e0fe829ea32b42dc0524339867e0bbc19c51938c1e0da28c8c0750235463e32f86eb07ae16e28c6c1171361462e3518718a31319447dc51878d8e1bea8c2c6d30e1d460e2fb86fea303092c148517f849618528b4c62722d145f61d98586a0bf417c30a517b8dfe401c38e51798dd61b028bbc415226b197c89a51758b8643aa8b9c08d005d45c63718adca2df0544098516d83ea16628b5c1ff053545a63148a0aa2cf15c4371887ca2cb0be41b14f8b8ca63e2a8b1c5c30b75458636486faa2bf1d3c3b2515d85e6420a8adc2f306ad45660ab81368fa71f4c3555157845608328aac5c30b31454e2618564a2a3057c1a7471f8a8a1c7a8a7c153026145363b8874aa29707d431c859ea2930db438a51478cce18528a2c2f90d81429685284a0a28722743a186fea283188436286fea27f024c067513d849e3faa89dc08f1f85442e20c910aa273225489bc78f031944d61eb8488a2670e841dd51318dce1974394512f8c523ff2896d0070e3144a67c1871ca08f02d462e45bf8b7216fc3028661208e44a4103512ba00e3ff2894c1d50b31449e1ce83d8a24b3ff4891d09306ad14f629e90c2a24308b4103511f89ba33da88ec6350da21c32712ce311c4a13c469243b98c6e0ee42cb511b90f6227288cc2550581441631a91049f6b10447da511782aa04c288ac4b10ad50d8612a83609f63188c7d8511387663ca2888c73d0ec5441e3bd8740a20b1b442cb50ed8da218d429c870ca18718ec38650c18c0e1c32858c66520794266332872ea12b189c37f5013883e404a821d09306b13fde07680cc9fcb198c81e4fc78c1a1ca27dac6ef0486410a7d8c3b30b053e9611b85ec9f1b03ac0664f8b847a210a245c60d09153dee1ce83dc9627198c394489b8e761d02447c049220d22263778fb4910f1bbc7c5488580964412441c01d2181220601e8fe48beb17d47d845a58dc2169243fc0511f491c862b8872090f3061487648738de63dea438c045218521a611a90b090c700d484a485d8de63e3242dc03521311bf637786fc868f05541a342c78c8e0b1a42cc04d1fed048601c812090af08c47e343598de60d622c1c56f0b050466019811883cb00d40f241e7806a079a0f1c03503c50ed601b83b4814b00c405240a180620282051c0310145029e01880a68253011409440b7808602da05cc043017102ee02180ba8403011c10043cd80920f321e7c049079d0f2e02483ca87a701241e943d180920f4238ec6f10e39169e2b885a68f6f223c3db478d911e1e32420c88f10811d4e44d87529093226c424401790d2005a3d7c8690f5d1e9643487a48ebb21a43ae483d90d221623b3c8690ecd207e434881e900f21a4403473f91061cfa402c88310ad1fee44187fa8f5b220c3d6477f91061dfa3b9c8830ee51fce44188048fa71fcc3e94813907a204a3c7c83d0f1d210e4398b12907721cc438439b910a0e6a081c88502051f3e44287ce904b22144124839910a210a3f4c7e910751ffe3f487fe90671fa442e48318fd220c2410c7e91041202e3f4880a8ff320e442d47c990721f223d8c8390f611e9e41c87a68e7b222439e47f591121fe23c3c8890f0d1cee443873a8f53221c419476d910e1ea2355c8810d551d5643f86aa8ea721e4355460390c6180a1cdc7f50735040e3b6810280c71d54031474d8ea6018a3a5c74d00c51d063a58062802f1d0400b473f8e7e005a39ec73d002d443e1d986230d96110404c829303be161a819c6410ae240ca38fc6f10e3d0d5e37983568dff1bbc37f45858ade16122c3c56f0b0d3e8e0288fa288f7014423d50f9809643e27f7c04d1fdd43462bc90d09a3712ac68d509b80a2426a84ec24b2139414e33290528b5b08a42d64ff5809e3fd2054c0f10151411e2bb90469fe701447f9503b849e40ea806c667201940b6327902c9fc3089c7f04fd1845a3f42103c04f040d082602782088417013c105420f809e083a1eec05107b90f8602883e087b701441ed43d980a20f621efc05107bd3d960288f64841b013c10641f9807a07e2057c039015d02ae01c80aa83bb15f40ee43a78af60e9a08fc03b023d046e01d811a8197012c06540cf8096033a2e0c5790b813eb601d8fac826701340994135809a04d209cc04d027104de0268136819b012c06640c78096031a064c04b019102b601c80ac816300e4058411d80760472098c04d0261443601d81208b33) (ReplayFast.packedGroup 6 0xc1e5531b81260a9c0654fb781f23eda98cc2ab04124c5e01280caa62b00dc1f78750a62710049055311811202da987c6bb1f0947ae06a91eaa61b1f7c1e6530b8862037c05353098b8a2a82149c03d00720a4a983c0db260b021c050523582a248d2981c3830e614c0603d81ef22194bfe22980aaa3bb0d248ee834ea153073c85452fd8e9e1d2c3ad92118ee2484297dc0eb055e0baa97cc01d00ca02aa97bc235069d4bd6970811aa5e7023406552f18a721c52977c78102514b8e06d808725c54bb603b807506a14bae0a981ad03954ba60ac910ca5cf034c3a852e582f2036c043819325c702843acc75903894b8601180aaa5bf04fc09452dd8156008c08e52db85c21a4a96cc7f90e991f6637190eb03fe1f6296bc40107794b564d289ad0b8a26a2967c15b22190d5e44e8f8106ad4b2616c8386a41f0b6434743ad8c460eb42098440a2db184435d852aa19f1f8c3e2916aa0a31b4438a4c739132433c1ca4c6f8daa45b262fc3ff20a10c9e0228327182130de31c8596925b055c90743a582ae140c57c4327874a01246328c730a0631bc964832717f224b462f839d25a61b54967492d864e2fe40248c6518e6140c26e8c6e864f4b240248c65074a011c61d8fad064e1b5461b92d318be24b463c9051845a4142969c39d077d4b260248c6518e6140c6378047187601fc1ea83fb07f2082c62f802909ba2fe492d856a98e7012463292c918de31cc03e83f9026a317c08284dd17f131ce9648c6f00923194969813502a605445fc84dd09b6317c639839d077611342b552d3874a00ac0828bf9259e1b541df84dd18bd4b3e1d280471876495462a88f709ba0c1462f8c370b2a0efa964c04918ca055c57cc3fd0a410e960238c3b0092319457c83a502ae140c1fe8135005649a42db83dca58f16dc1054ff1883e12321d2c3a51866054c0238c3b0092319457c92c70b6e49a47f852c7808e30ec0248c6515f24b1c01580290216082c968807f07b94b1e0a98ff1826206b462e43a58092319457c92cf25a24b1c0248c6515f24b3c0238c3b0b6e1b041d2926925a206f4964813518aa01f41c78ff107b215ac6228205095e4672968c5070a121b02967c04718764b3c0ed8ff123aa31527f8c38f188a3fc462e52cf845208ac622838f18a94b363cb92cb8ee20462964c15524aa04d417e810d0d814b1e0238c3b009231947bd8c5f1f823f4461b859d18f224b62c0892ca58b08ac10552c3820a054409a52c183aa07da95fc0f11f8544862e091210b714af62cf82330b2d4aee31f8292a57303c407c84608cf31a1433c86148377013402581baa56b40fc95a52b7883214dc29352b59eea0da2959c3b325114a3e39a928ea25b193c89651858ece1e2a34bc62f06da461234ac6970c0a1a52958c63109721a322d2c5710b494abe3a1922ca55b0bbc3728752a157087c8554ebf9b4a065c75f48499092222a955d12b201d4aa6937888a8a170f5c375850aa54f0d2c3098368a54b44ac38c52a38e863ff288fcf2b223e3d5a950c7e7114a403a94fc41906954a7620f8488a53717143209034a5331d6c0505297a01e17f48475295859e099a81ac61f20694a4e2ec86550d194a460e3851f0ad54a3e32b903ca51b217c3da528b90861d5288ac1c922294a262c1843b1026211a943c64323e54a161e4902d0a7e228440a8476a507433c1c85281859e0e4293fc241211d49f611c834ea4f7108c1de52798d720caa93bc5330e0149d60df87f1201d49ce29992718c361c02420c84110d949be7b8900ea2db18e48b6521fa43e0eea8e6c181033e480a095c029004604ac8e6526d9fda496a935c13524d3043408586c0a4cf02340738fc3015647dc0639265882a199c8bf526387961dae405876aa4c3198415d44678c0a1834230445f88ce181c22f525f88b6112c30a479d81c61e7424f525d85fe09641b3525b82b2046a92cc5a30401495e31c8598a4ab0554115834c8f67168c10083d110161eca929c03101be1d02928c589089e0ef22d7c5af0a020f72927c6090c26118a926c62d0bd5492e2a8854f0d25492636a859e891f202c3c1448b8916123a6afc049008a357a923c65d0e6149163a687c905a942ae0238035039e42ac100876d0f3e1d042e681e4a44348843cf4deb9c0e37ac692519d80f646726f5c3351bd5490e33283830e5d4906302860d08c545fe31f917ea47f057c42b51fb81fe47ea91ec7eb072548ee3358f60a15700d42e485c5215548e60b1834ea46f13242855235820a046a811c61b204548ce1f5874ea46301fc175522f9f2e419c916c61b0d923ff2915c6070c260a32914c63d0da61c52913c44708aa1852912c41908c5488e17e834ca4431db4100521f89520f6290ec4b107b1486e0eb81faa433163c0fd52178a02148290ac227040d484e2c885eea423046400680a0a41f140c09a520d8b220efa905c44d077548263b38836a40f0f6c902c6eb0a1d1dde3d38776a407021405c80a3240342d43b1519fa33e028a8d8c119236204a28ffc30502321dd43ae87a50146003c0f351fd820205c4094877f0f1116362c683bea3f7021c05091f982e21e143ab51f7811a039c06443559ee23e841aa51f58fda1fac7c08f7106a947ce37991f110861f8c4508354a3e31a8435391efa01e3e0e7c1908ea047408c37f51ed85de))) (q (q (ReplayFast.packedGroup 6 0x32f403c807501a23f8c7498fcd11013f7e0cb8e989f9b32f40a2831d1a622c5c7e6810b197a00cc18f8029074a148474884eb0a0a012493493891d321d0490c8fdf08de1f7c2d083d09fc713742708e950a9e3a5a7e6c31d1a6200ac1f193ad1d224e9c74783ef07da3a5474981570a0648749aa431d997a00640158123063a3a441ff93a71d1e3f8c1f783ed1d2a3a4c74c93351bde4ecc7e68163276e30f424093a507b54ede1f78e9500320fb47498e9907fe4cd46f793b31f9a4ef43c0876700b64edc234933b1b2d4ede00c8fcd07fe00ac9db53b383360fb4749805b027a03b40798c3d1752060c04293b327731e5c0e253b38306016c85a83af01454cd60b080f726a93f8e18e8e91274e3a3c1ff8cbd027a0114019831f003e00a401593b30b5e4ee403a80d10e821d3c3bd875b277e4eec6f7919501ee03a45d48e93187a4cd412e81f703f20bf47f153bf8046007c00c8029162e4e3c265935106994ee609e804500660c7c00c802b1f9a4ef43c093b90ea14ef60b08def02c64eee07d8e9902464d242758fd111454ee60b08def07fe038c06a8e93187a12049dbc51f07b14ece9d38e8f110232f29d2c5b311450c7665e802b063a4e9474a53af81be3a4a925c19127190c769d68cbd024600a458b840b274e3a3c9b793af03f607e418e88a31fea17bc319924aa6df048c00f801900520344040816302c2228c6f7820701aa4dba9d7c57f073204f4022812300660c7c014874100c61f7c3ff83b5084e4ebc9d9820b276b0d3c45153b3881616841e793b189d614829d7c40b024601d40b188a30416081c74685a10bb20adc1e68c3d08d211c42618e92a75b0f949d38e8ea75713d474c53a9891e0f3a18ec2fd0816008c00f801900524e3c18e85eb099645e29d3c02b24194e7e9068e8e863f0c7c1a18e7ca6b305848ca524ba496138474b535784ea497c0554c5f86060d22250c5910bd50c7e108802b06920bf4250831f197a4d5c198920d18bd4d5e18f8cbd09420d24108802b0daa4e6462f431f89420d2417e821100522c5c084831f26ae1b0472c85b1041512861a48211005200ac74d821f1c820c6c65e84a103f24e7c74a93a70c7e4d629d3c34900523a6c10f8e410422086472c82071fea0c6c65e84a103f24e7c74a824b052200ac58b84db1d2e497c9acc4dd07823a3a250c2111d360d2410f8e41063632f42508c5f9d1e137491c8e9489433a6c10f8e41069207d4108834f0052317c1088e9b0432396410585a10692128410f8e41063632f41818e911a62018402e805901f600ac03e807502c6057c1dd8e951bde109c27893a71752060c08c876f0eea1f7c3ae9359079d4e9e0118fc2a58f16cc1054c5f894234c402e8059042203ec62f92c7197a45441a48def0606365c0c98177259b4b340e253a5a41a4e8e26e8e8ea74313bc74c52c7842200a458b815b1fda0d349ab92c71cb1317e1a486b10d5a2c5c9a886d51c82084c10f8e5918be3a6a9cfc21124714e7622b8ba9273705f49be5399880a0efa9cbc3ff07b94e560be8ba9272703bc9c8c45701554e3e0b1932588161482250c4a126494b2e00f8019080242ba2c7c0ef015512860828cbd1b2e0844014802b042e08741128e591c823a6c10585b31d22483474784a102ae054c74a8def02ee163c96544a1844a3a6c015821d1c8248347478105197a1284440c4dd1d29163e2768e98894300ac10e8e41044a3a6c58b82110052085c72c820b0b6249a49068e8f0b1e0cf4082810b110209742d98e91197a365c205852109424e3c0bb8deea71f13ac9659325a71e39f2965c105197a018402e821101f600a458b8217043a089472c8e411d36082c2d985b10b423a449348399264a0f3c18192cb1005128600f8019010217bc8ca80e901ee19a45d48c3d1d2611c4250538f82aa08441a7536fa6de30f29c6c0c918794e2e213843101562ea29c4c10d005249a49a89218a70f082c72c5385832a365a9c1c4dd07763a3a9c0c39d07f20eea904c0d908e602e4904854aa6ff037c21880a2a6fb021c051532f8dd24cba9bdc3e707954de609f8193217204a29bbc23901014dd6069843108e6480a9b9c40301014dc604280d301714dbe15b8e8ca6db0ff41ec536b962e06440cc926718794da604680e701554d9e27a83caa6cb156c74e5363a3ee0df4979536184663f3246bc1971b2d235646b88d501014d7e331872ea6bb157c74e535b84720d429acc01101454d5e10b82131cfa0c6c7205233809248ca9aac019003e02029a9cfed02354d4618e830f0d81484685a9210a69f115c1dd534d861e07ea9a5c11d06220c7c360534983364b7a9a3c65f0b75023e04780910c294d162c883bca68711cc0ce80b8a41b101490652c1844e4b029a0c47101714cfe0cf8299016d4cf603b807f015a009c1dd533b833e478a99cc1ab24cd4cde1cc85a307994cd6042843101494b6e31992daa667039c7e15195807203bc04044a187da03642188085232a1282998c47d09061852997c6630e614cb61208354a1431b7c19f90a1201d48a61b89228a6570e841e042b3890a121c30a42a7854e0acc30a532989e204a2993c0ff060a0462136c2630149099613285f704d9484e2029212a64b163c19951a3806a050c02283f723454c8e01380caa643057408d531f804a031a98ec8070ea2) (ReplayFast.packedGroup 6 0xcc18f802b0e9642d41a3807901de4e0c5d4842726f90d1e65e80fb004622046cb8fdf01763a5426e8e8f09b63a5c9ca83c5063a3a6c1fb831f270e00cc3a8877502320c0c3a590b500524e445d48087014209740fb8e41060a0d1c73e4fdfa70e0c7474d80bb1d2a0f1465e8def2746365c0bb8033063e4e7c1fc8e9124661e647ef539f89b63a5c6cb817700564e0c9c484271752021c05190b50f2e3f7a9c3c88101763a5465e802b09ba136c7478e97270e37bc07180db1d262ea42009388a70f0344011815325964e449c3538b89ba136c7478e9707f24e049c4844d270f4ebc5d4538587f612041ec536f8ea220be417851aa6d7109c24f5365889a3a5a405c80b00c54d5e2d085a3270d492e26e8cbca33f155c74b48d788a202aa453c1910395220669888a711023a640d08d96914f0c7474d80bb1d2a0f143c188311d3213bc1fb851a910334c405d8e95078a03ec05ed3a1025102ee1e2831d1d3632f4019831f01f600a40158b17233e37bc4408e9107fa4d9474980e307ea02f492581831a622ea4022936b0e821d843bd812909d60f6423488a7040e0a5c05d8c3d018a499a453c8a302c6148205ec31d1d364d9474983f5233e37bc07188811d220ff41e28cbd00660c7c01588a707b211a446b8d3102ae365c9aa80bd187a010c9c2915f23c5235e019831f1d32038c9ab48a781c6140c69893571d3102f66f780e3197a00cc18f80bd1d32235c4539336a6af01140cd93378ea235f63cd81c49103467c6f783c5063a3a6c65e8033063e220474984071afa34c40ab8d9726aa03440769233187a1d949c291e3244711d474c4d7d91023a4c203936f233e37bc4408e93004632f46be8183030a2ea474b8ff581e64bfa440c881063e0c7474d83c5197a00cc8cf8def01c648cc3cc81911b2e05dc0e24d7d80920c7c18e8e9b07d60f1465e80330ea21dd407d811906060cfc6be8e7c9103012418f831d1d360fac1e28cbd0066467c6f780e30ea21dd4919875b0f3200ac911807d00ea055c0b18d311cfa3fd4747935711024cda9abc183030a2ea49a78e96a66f467c6f780e3078a32f407d802902320c0c1828e4103ee09740538ba926d607127faccbd0066012418e8e9b07d60c7c1e280e30e961fd40118ff4a44732f40198049063a3a6c1f5831f078a467c6f780e30e961fd4011922326aa100c7478ff587324e2c1da8049063e0c7474d83eb078a32f401980e30ea21dd43a087df01f6008c0148b170afe160472081fb03f20c0c08c8183030a2ea474b926726ae30f42388ff5266e3962911c049063e0c7474d83eb078a32f4019919f1bde038c3a0877b24661e6403c92231a624e7c0df93ab10e14e7e6f781c503363a6299ac17703260712911d19f1bde0f1465e924b1b2e3f7e7ef81c4a33f3a649118e91233e34c4022831d1d3642e474983f502c20f1465e8033063e2c5c27a846f266a100c747839907961f7c405874124a61e0c06c8ba910e230f40c89266a66b11bc27a8045063e007c00c919501022ea406880e924a6200461e8761034a4d02911d19f1a62011418e8e9b21723a4c1fa8161078a0c7c00f801907fa46540408ba901a203a49298c3d0ec2021474c81a508e602e28ffc19f02e1467e08685530a49220621383ba878b32f409d8145027a05240a38def1a623a5473e8881078a3a3a85cc407266922060158b1708064e9c93483bf0daa0d321e2c4e11f990c7665e801f233e0c740a281491bde4e9474a431da33e22049cf831d1c8232f4019831f003e00648ff8e9508164e946f783c50102148406880e701e613ac61e8e93270a42e44388d310a06365c748808907ce457c9a0520b8f2a07121e2c01f274a37bc205888100660c7c07d802902ae058c6988e7d060a04643b787750ec21dec9dd8e911d1a228c9b782070ea20a5c15b8c3d270a02ec1e28870a3ff467c65e802b09ba136c7478e97080a4d3a8cfcba911024e7c65e8033063e00ac8cf8e950292137426d8e8f1d2e10141dd8427089a3a4c06f83f30e9642d405180871b2d467e9cf831d1c8232f4015840b24163a5c2708e8f0b1a0efc1dd857f084e102c9cf831d1c8232f418f80fb162e4ecc698813d233e05840b18def1cfa036c8ff519f997a2c5c20593b31a6204f4213939f063a3904011801f003200a49aa852101a2132c9db86c12446365c73e8087233e4c9a9dbc31d00521ae43758331041635f445153b382ae4eb693493a78a0a1482905c40b00562c5c9058d3102ae365c2908553074a14142a78def1d2249a474c8e93028a1634237819707ce3a3c218879ca41704f401980fb0aa637bc06d920b02320c0c1828e7d2693058c9ad520b808a102c18f80fb00561dbc3ba877b0ea24d249de8e9107ca0f9c747920b1d254d262a98def0a4213ac9a48e98a73f32f49cf93a7175205f46cb53a78046007c07780ab274a3a5426e84db1d1e115c74b53a588164d629cfcdef02ee365a9c4c4dd2706115c74742958aa63a52145c28b0c120a52925c01f1b2e05dc0be8def1752054c8ca521da65211a4238924a863b32f418e8def005648347f1ce8f09ba138474a8fcd8aa63a5a440c02924390c76015939f197a0c74698801f00323f8c7e68e93081202040ab8880a43b01240238e91258e39627e6c31d1a6232f407184dd1d2a055c2058fcc9fc7)) (q (ReplayFast.packedGroup 6 0x137426d938326ca3a3a1e2d2ff17510d1e06980a2820f02ec6f78e93020e050c44042758c6e1662083c045000601dc18f80fb004600ac2d78cbd020e04246cb831d243a09d41a381290f021dec3a89253006a2ea47e193011c810d1e0018077004606440cf938c84eb487401585af197a041c084831d1b2e01140018077063e03ec0118b1708d20f14747834702521e043bd87670ea24c74929933b006a3a445d48fc3015630f47208487090a116413a8614878b48746cb8045063e03ec14a8781078a04a290ec0d9187a037c5d48b17017637bc90e9266a33f0e649bd45af817637bc8cf85af01be03645d48c3d23ee48760d78e8ca39b11bc9bd45afa33e01142d7878100660c7c14a87511d1e000c03f802b07ea0f9c74d8e9107b6176c9cc519f9b2e11a407d83c502521e0c3f485491d313f3618291c304ba3f0a2d7c871068f064405d8def000602f603d8077039502ee6cb813f008a03ec0c992df0f02201c05e8c3d01760d1c74985af00b63f3423484811d220f2c00891fc9f9b036c5d481bd0246000c03b8b170046032c06481b505720ad43acd227015516be022813f01f6064c96f878101764de21a3c045027e03ec0c992df0f0202ec0719378852b00dc1f687508177000c03b831f004600ac0bb817902f632f45d48e97020e04247e680ab1d1e114c01b8e9301c602ea05ec0fb03264b7c3c0813f008a000c03b831f004600ac06a875902ee05e40bd8cbd17523a5c08381091f9a02ac7478453006e3a4c05dc31d0ea1000e14a8def0176365c0018e93017a3a5400c80f3175205e40ae85af068e30f40828d3127621d66044813f032647f205ec5af052a37bc1a38c3d01aa000c74980bb020a34c409f8d970326011418f80fb005602f474887591d2e4c4c747803707de4c543a087810ec247327efc46907b11d6606a813f032603ec015817b038a4de43ca84eb0ec20f6423491e2817b0a546f78347187a03540018e9301760414698813f1b2e064c022831f01f64ca41f487810ea24c540188e8f175203cc05e45af852a37bc1a38c3d01aa000c74980bb020a34c409f8d970326011418f80fb07f6101c2008e911d2a3a3c99493150f010d1e0018e93017603b405e8e8f00323a541a38ba926d2114c7ef43478176041469882951bde04fc6cb819301b605e41a381c48033007c00c815d080e02021a3c0bd1d1e00dc05d81051a620a546f7813f008a0c7c3cc879b0e9e4c541f18e9502ba4d5205ec0031d2602ec0828d31052a37bc09f8d970326008c015931308023a5c0bd83bb11ae109c5d480db010e1d640514003852a37bc05d81051a62365c0848107063e03ec011802b01c60c741a38ba9017a00dc747800301ce16bc74a8fcd27424de27e6c17b27223a5a2d7c01f003205749b94003817a000c2d78e9b005602ec0838109063a0a546f780e3020a34c46cb8193005230f47e68e91114611c43b287f326ae0f327e6c0bd006e3a3c01583f9077602f401b8e8f07f203ec18f80bb1b2e041469882951bde00ac0838109063a0d1c5d480e3027e064c21384571d2e05ec3ce919f26f102f601580bb020e042418e82951bde038c0828d31027e365c0c98045063e03ec01487410ec21dec09484eb1f9a3a4405e8c3d23c64c44234829707b2081c03e93b4817b02ec0828d31052a37bc09f80450056041c084831d01c60c7c3a08fcd1d2203ec6cb83471752007c00c80e7017a3a540ae90b987fa020205ec0fb063e02ec6cb81051a620a546f7802b020e042418e813f008a038c3a081930ef602f27e6c0bb020a34c407d82951bde04fc6cb81930ef64eac09448a381124d022d7c02b0176041c084831d052a37bc07181051a6204fc6cb8193008a0c7c07d88a30e821dec2d781291d2213ac9948e9502ba4c92451c02b006e00d4747920d1c8116be1ff80fb063e02ec6cb81051a620a546f7802b020e042418e83471752038c09f8193003e00a43b0877b025213ac96383d9114611a47f4933b01ce30f218ec3e307ea0f9c74d831d1d210d1e0bc80870062038c09f8193008a1d043c28170863b2c5c1f683f31d1e16bc74a429581760424083801f00562c5c0ac831d1d260d1c9aa919517520a541fa83ed07e60f9c74d8e8f1d2a3a442d7c58d0b5e1b0214acd97020a34c40748c3d033e021c01880d1008a0c7c7e68e9108e24d0485c87651d2e1d3c0a182949f9b365c0828d31033e00c4022831f01f600ac7e68e9502861d043b0877b239b478c094919f88d213ac1ec4fcd820a34c46cb8e9908e63f3485cc43523990d1e1a38881a6ba3a521a3c3471d220fe44408e8e9fbf136474b488189b23a5c2ac8e9c878b068474c434781760414698814307c601e418e8e931b2e03ec011802909e20d1c74784051d360f143ef877b265206440cf8c3d26ae032423483d0878b0d1c74781051a62050c1f18079008a042418f802324a62ea49c88524868f041469884f102860f8c03c80fb00460e641a387df0ef648741e54347873200dc0828d3109e2050c022831f01f62c5c3a0925301b22ea461e92671d3206442379329091e4dea18ec0bb02b242e49658e951d1e13648cf40bb91023f7c0a980bb1d2a32f426e8e8f063a01240218e91187a0fe40749354863b008c65e8d971fbe02ec74a84dd1d1e136c74b9395270e0c7474d83f7078a) (q (ReplayFast.packedGroup 6 0x9d27d2c4051f494f161a7832ea787167c95e81f6a783213c2d4504d8a864132230c6310cb2105468d848926664b4c23050718cce41c29dfc25506fa0da29dec6330d2549e635692789fd709547f550058c9a0b2480253bb820a04ca9dbc6df1ee23e8480785fd1ed14ed6874888b1f423dc43628621224a0d6435185fd201d4ece1618694a75f106429350158c4a40529d6c17907293e7635f82fd1f394056162901520f522063238880a757149429384d1084a00ba9d3c03d00e200ec037834f06514e960f581dca00b07fc80290eaa747190c16790a0a7430b1411e90f4a73f0cfc75d539d848643a48498f68a72b3ff44458fa10dbe3da42fe92aaa71b092c3198614a0ab18cc20f90548a2714e438986070a2542fe25f90bea1d71714875527f85e249fa8a1c61b228544ae30d912aa697056c9a5521f87f6487a950c6df254142be1f990aea14f0fdc8534d318c3634c2440c61b11014de60809378a4130224904533f81124cfa99ac13f26694b8e0bc92e2825701bc095516f820a45ba942c64f250947c62fc91f0a717190c81352d987d24b6274cc04d1d31148e29d8522a64f051c99348a381b2228a136c0dd04d94d0606c9340a68703649a1532982864ca2500c42314014b9609f92e4a63303ac98c520381a6480a92cc21924b1485e2059216873715cc1cd535782ae4d5a250c233094148561ff921483f708cc0fd52518812494223fc3ff08fd0f161b683c4a43308cc90c536381ce4d8a9a6c2312699484e1199212a68b10149a252c7845a4b1a9a7c403269d470e10991c2a60f05e498345a58c961692949c62d252546661b79198a71314cc37e51e581b247928f0c0e523c145a630d91688e431b6c3904871827a21c21adc6f306b504860ac8120a6670234999531b81d64c6a193c043064d4b4e1fc92d2a5e7039c97952478dce491a8a5c6d52295449e1fc912688f70fec23d4ff387f23fca7f0c03d1fc14a869508f68a70f0b249c1517f8332066c62950db8592436c9165143a286409a7f1c2fd1fc544ae8959026889345fc224828ea7074a0c439537385b246029b3c1bf07254d962f885f723dd427e11a909ea6bb08bc0fb53578a0a04d219bc87b0faa0cda13ac3bb04ea0efa98ec3f301ca1d02980c0f301614bfe20385208943101425052d989da11bc1e552cb805204d2925c04502861d3a911c1cf03c9487632c82eaa20703ac065931b220548562d983da83f716440fd50af88e6127a853c225029e1d3a828c6330d2107be08d910d00464d540f78fc29033206424f401982ba006408d4fb781da032a2d5c2371f6d11fe2d5847f07b5235e07988d69fc70bec0174fdf805a07e27e6c1d524293a660a990ae86770bcc19d90a7211d39f61538e5981d622126cbc411087534c6167912f175340843384881859219ba3d9c6650e521ad430a476f82b2072a2d7c6470539148e20c863b0a461636358871488b318d482843c59fd61b4c7c9431f913a0c767c0915a844f117431f8fc308bd02ee0b887850edd00561f6839908de4d9a001c00300fe01ec00a84eb0b5e005427587b3017634c40828cbd0066365c001807f063e00ac11384592706136c74984271d2e4e245d480df27361d6c3af874f1042012424f8fdf1d21089e1f4831d1d21005600a8e91063a1ecc05d8d31020a32f40198d97000601fc18f802b078a3a542c68e8f1102089c72c804727164e0c26d874b084e3a5c85a939c910316347478881078a3a5400a8e91063a1ecc05d8d31020a32f40198d97000601fc18f802b1c824e2c9c184db084e3a5c22b8ba927361d6c3b9874f264e011c73e822b1cb12c5e3168598910302ec6988105197a365c0018077004605fc0be8e9727222ea22c6c3c51d2a02ec698810524950f1600a83c51d210c7601580bb1a620434085831d1d26041465e83c508b23a521e2c0bb074a34c200ac0bb1a62000c03d807f00562c5c00a83e907ca0fac74a8e8f1d3616349d64015817634c40828cbd1b2e008c00a817702fe37bc74b93951fc5005605d8d31020a32f400188811cb208ac73e82271c820c143d98d9700fe0c7c01593270ede1dd43ef87a51d320f141e580150732079c747857f077d0f16024800300ee008c2348475187a0f140644881910230f40018077004601241e280c9017634c403d8f77026d0f163d980bb1a62041465e80331b2e0c7c0c881ab1bde05dc7e693371bde000c03b802301c6036c1e28e929f9b02ec698810d0a49220691180bb1a6201243d98105197a00cc18f8881002a0f2c3ef874101aa03646f78e9308b2157474a488180921ecc05d8d31020a32f40198d97000601dc18f8023243a0f441e585a307323a6c74782330472390473e88810ea21d343ba87a7264e3f340be8ba89103000c03b802301b2034c440521d817634c46cb808900921ecc0828cbd0066000c03b831f01f6008c40187df0e7a1d041cc80d901a63a3c440ce9311ae2ea23d9c0bb1a62041465e8d97000601ec03b807f063e008c02f80570292051c74a8e7d04560e9411882391cb23a447208e9b0b46073c29084eb025e3a641a38c3d0346022423a80b90ed60f421a3c0c9018e11a414b87b2817702ec001807f09d601ec1a385af8a423a52242d2d90ba50d1e9d080ba820f02141a340bb820e02ec6f785611d391166001807f0056) (ReplayFast.packedGroup 6 0x1f1416381ff15be197437387c38c8e1f1441d82c7109a40d219bc0030e6a1ccc15887c3151a0cdc572486f8dc221f219bca7505e21b3c379834915364e1c52b866504960e0c923873116462b7c36c86e9159a131c8b383370fde07f484883908f871cd43998e8715ca1bcc17987c30cca092c1c192470e622b7c61886d90dd215c43208ad7159a1b2c30c85c5098e459c43d886f109619bc9e885a68f872b9452b90fd0486191c3e18adf0cba1b9c72d8c6f0b863da43f1883b0cde187495b8aa89cb7191c1218ad70c323da43f187c510760a6c337884d83fa458a3e1c64703fe401414d8ad70f8631bc42691749863452c6378fa503e92a2e12182c92506423a224c2fb0891288632e86e70b75282611d8842882b198c20a40038562000c3998a8d14ea0bc453a89f115361f344d9497f8bfe3da218ec4030775000e00182c30e660ac474389f1136605a40df8395063a1fb22c1ce37186206946914449849a4e9220ac4151441000e399800313e107d612581f5073d000e39a8733056211240018ae5136628940df82cf18e5000e39983790e6a2824545897f059e000a224c2b11cb61cd43998a8d15ca26cc0df816904960974332829705e6456c3f187e11f42211440887d70fd60e541c982d3068a4adc554839f0a62187456b86cb0766161c2c190ab0b8619ac2e290831b2e2b7c566918f158107d631f824b0aee452c0fa84489d0f1ccc546439f8aee18e48a5839f1bed0a2e01e80390515396e158873314ae1ccc39a8a8d136627c487e824302d2396a010d14b1bee00fc0108027005a108c7b34e5b9cb627f2741c48d081e210a731c4290ce137b69248ded0b31396e3f68f8106b112d625a83be9bef452c6378ded880a0eea689c4a9082a118a613c6311fa52ece0ce8dfc85630ac439a8a718e6e2baa52ad2ed1f9d27f60df839493bf027c315826892e301ec03a82e2815b03c405648b79bee35d40d08d1285630ac439989fd116e277c1bf8381154a25c2517cc271a2e0694707497194aa28bc54d82ef12e21f3636787cc93bf41cc4ef4a5593da0b244e249df8e6627f445c8a9b0692093c4ef4a2f94e20b245174971935e0b244b849df8e660da46d382ff0602047c6639247041e398c72d8a5502ee2eca45bc73313fa277c1bf88b698af315c6a7819d1805315e0cd819918ad30066008e051a2a06946124c01a2fe35040ce8c00997735dc70281a11a29277e83683810e4627f43998aa513be2a948ce93cd221a2a6c1a489b313e206fc53a811719412a9612782f906d60d9a4efc73306922a6c6ca8e8719764ba4886811f238248d4552806702563a0c4ef8d2e997732ec8378ded0abe15649f1506f82ee065c4ae506d93fa1ccc45b4e5b92e207fc4d54bb38ab237f245cc36b227922de127836906ca0be41808e5b06922a6c08f827f1766331c6d3817d117222dc81f4e5b86922a6c73f4def8c8a41e26cccdf71a2606946114aa5954a37b254dc33f14e92886254848c93fb28843998a9b20de27f254dca210e662a6c1bf8381193e15646cc88b9116e36767ba93e89b330b944f881bf1bdd327e29285270d7e184c1b34aa59b2a065c7434a9b86ca0d8c307906c93bf13bc4ef4a5383fe396a510c73306f60be48cd82e513fa2a6c2a885590aaa14dc8468381193e288452989af154a27b411e862b013e06fc13491ad0729327e1bd82f9211a0e044d989f1037e37dc64f8d75034248d46894c9f837e366464f81a302fa308c9998b8a9b3332346cd8d9d1aea13740df81831b3227445bc9381092a4da424589d8a11b0da430786132119454e35b852a95371ccc1bd82f9233627f4172908502ea4adc44685250a4e1c8c1c086b109a2107c2128139015e4bc48a98a9b24da14c465fccbf1b3e05f45d74a9b9536274454b81270a8234d28a9c9bf26a601f403a815d22a54bc639989b2a3370dfc8cd42b185624bc439c53eb8ae21b8c0ff8336a7d340fc1b34bb79b5a380c0bc8bb6a7cf46749e653e58a7248a29f1ce851d06136c65d52f186de093c31e83670d664bc29f0c08f01554f663b0931c85630ac439c51d1882a41c21cfc39f0c29420607880b09edf1814306845c856314e41584a03873e0f02158ca0305620b9412a83670d661c543038f6e940714e41588a0305f21b4c7c9cf9306cd0ac6383870906da0ac45014a559d8e331c0c284db1bfa157c76242b1936a0b949ea8f63221a095484093d9210a0ac47638da702fe331a4dfc9bf14aa06148e84e958c8e19ba501ca2715ce0b3c1a493d5140626d265ec1ed005d000e0df80031bde157c2ac925b1d2a3a5c26d8cbca7bf0e7c1dd4feb86fa3faa9eec0631042127a2cec5990b3a0fe41ce863707754f6e03c92bf80fa072a8e8ca5502fe35d252acc8d02f6327a4dfcdf5197e05dc6cf42b1a7aa0d248e882b10c2a106421292bf155626d44df809f0a622eda501ca551d0926fe50189bf05de1f3608b81bf06120e4c3e687ec94ab36540c0817b02fe2e9c6f68121197527fe52a89ff144512161fa8484a7b30df444653d7999a36b40be8bb6a7ab0cfc53b53d380fe14829e8c1fd21214f3e35c86bf20021cc29e6c0f50395295616782c514a94f2e03f820aa0734e042cb83ff257922364469038a31b463453949ff859227fa9e4c3bb257b4af42f68596a78f187c13442758056))))) (q (q (q (ReplayFast.packedGroup 6 0x131c3e846e3898e1b8a61fd1ed0722077c161828e9863383c2ac8f0286cb0da41b282f906f5294e1fa874e93eb05f45cb48f78766365a3e1c66709191cc625491d08387000c0e187258dea1ce20e1c00303861c9436388ef0df622444458fa121ca2944332915b135a05a44f583830e621f0c37484c7159523be29989ac91031044421486f833e31c2431c6270ca63ed2392c0030e4a070a3d7d1e3029621ba392c6c70c363ff44458fa121ca1ebc39292470d8e186c7fe888b0a66224c3dd8fa1112e1d1c2a388910f9e204442282f322b63da43e188810476180426284c711de199439886e91432299461892b7158e218c54c48efa00223ba392c6c70c363ff4445853311261eec7d088970e8e151c87288910f9e2044422872505e6456c7b481690476180444088ef070626ec4e392b7073e273c43189e491df27ec51692b7073e28dc4318a4a91030cfc8d248639f620ecc220843b02f219ac1ca47af8d8e186c7fe888b1f42439444886ef12de199417987af12b60e0c923873113521ba48b384c713391ebe363861b1ffa222c7d0915b1ed2226444990e512de1994408884506a61bd495b89890a5e1ebc181922f067e0ddc1a48ebe8f5f2624300823b12ce25d41cf87af13491f0e92386ef05e6459c4448a4d0db2412a3d7cfb10766173c220843b0b0e218c24d87a30eb64c12371c6e5111117363d7879a8a8f0904167885d275a4f1a1d5c3ab11350b1e02780510b810ac6309828e848b0b24323835b238e06541ca41c38006070c544893f12761b1c1588a1f225e225c3a389ad256a0dfc1c08a51048a27aa158c6c7135a14cc37d88910f9e0ac445c91a914dd0ac636385330df6225c3a3838113d606fc7cb829f954a29ba122c1bf20f5074e03f82088387000c36381c303a6491c5438641053e281c8978d3111261f145039247150e091451886650e621adc8858a7d092a3e1453f429f8386491c30d86c70f861bfc449883b0dc6491c5438641098a131c8858a8114fa1ba4997873114fe199424a90571461074e39287230006070c36381d3140e0b3c8978893112e0ac43a38a31072a0e0c4e581bf12f9074e39287230006070c30d86c70f861bfc4498845058e28c4125838313960a7c19f8a5d256e29f40e9839f150a0ecc7d885c30b8a2a1c2dd85b9056e0aa49698c3f1d463a942ac819d1be1074e19f8a5d068a0d0c51883831396000c363861b0dfe22443eb88931022211412e872511fa240416182d3071e07d454283b31f62161c33590ab0b9a41b46cb874d0e9e1e9c41a885b0a8e074c841429f83861c8c39287c30d8e186c37f82c714620e0c4e588970e8e0a7a163c89310761f1430d82970592191c44086710b86124c83c833f14ba0b1c6378a87150a27d42dd85b901663f349698ff114fe12542398a7d0a6e394a3e1c53312f91b8e30d86ff1126213c44886ef150e1904371916705de29741638a310cca092c6188a850b8a40cc9e89022858f20ec427888121d6170c6378a8485631f1416387c303fe2a1a14fd36712f9070e15888f70c36294c8e988970e8e224c41d884f0f8a0cfc1a18345038641cc47688ef2569070e923829f03860be48464a5391720cfc47c88f5256923de391872511ee186c8e988970e8e224c1c0837f14a627ec4e182cf072a06fc4b74a538f760e0416492b714a627f44dd89cf047a277a529c7c5053e1f0c4b348f786fe0ac4363833f11ee294c5528a2c94a7186c37f88970e8e0e041648aa5204923de29792b7154a297a14fc9a912ce09160ff82c6838723cc47b861b0592191c440867107ea27f41ca81c30e82491c3b08a6d0dc607fc14d85a9053e09149a042b1856239fc92386c714a641cc84889fa9cff186c3638381212226ec8e988970e8e4d9c4b342b19cfe22e430d91d31122225c3e78747056241cc3638a2d234e25ba73fc37f0702186c8e988970e8e0ac489e4a53852e0b2417290911cfe28748ab8a52a27b270c9b3896ea1fb0b244fe5091a25e419c9405079912e1d1c158506da0da15642aa8e2aa0db3d1c2b08e3295eb18dc2cb4a8b81fe046253cc0ff028a4b32538c033006e139a4fac65d0dce465c2dd42b185920e42001c00314e20ac2437c3f522bd1fbe322866e8fa315c443742b180062b9c95b82b10a72000c57a8a77136a045c555853127aa0d2466692e9221a047c5db87cd80ea4b82158caf505610dd67f6811e8563000c53c89b7022e2ab429882b106ee2a3c17886cf0c3a0cfc3e68a8b06120dd44fa8a590fa21f2c3e785551fa620447d087ef158a456c1c98495082205e421f4e87883e149a57ad06d0a72000c8368aab136a14c41588a8f1296253c9148a2704820b3c4ef809f0f7a2c8c74388130e0e0b94840902915ea2b0c50090131d7a1344837c25704a600ba836c0030e71401624a8d969fa7107c8384e879d0e2eba7d2d23526d206ca1dbc02d076e4f0a426c64510993af6333841f0c293a1e05891b7015e01d4011811b137d38461c78e109cb7199c2444b239d2e42045e0484d892a19b21bacebd259e335219bcf8112fe21ea133c1771b590426084852480070ac4399873500060cdc1338375151a2b9453a834915364e1c9cf838314ad099e5728a25059e2a34120861f11321f8c7d087bb0fd6099c1c881df067a213452b866507061cc41bc9278909b) (ReplayFast.packedGroup 6 0x10249bb5415883e5052a1dc3c1222714c488954398f221adc8854fa7818a41c47d384ad07b950de1298ebca86b0bbc367887aa867189c9555431a37a4e2aa17c88b1ee2419229ec7330a794e5e246841d272d42a610990a8a43b021405b4e5981d6396490e80cca85b109c9c0542b9d62330c26e8ea6a853068469f542786020da28a3c63109721a42812d02521d13ea6001939e8f73027c31587b88b2f09548a343a9813e18b436a85d90b2e16641d481df1f514fa632d824b05b24fa4148541f8c62507a910c213244150961c092b4a69b1b1c8b1517d8d9645f21dbc637076d477e25791dea15f036485752098346482299fc0d7267d04ae033812a9f6b18b47da51a18d9646822d4c6db0b5147b636391ec9f631b2c7d84fc78e663f1a0ebc1d726990d1e10c83468bdf01dc2f74fc78a72508c3868f910d5a3f1aa11c6050c0e425e84b872883eb196c16c81f4a84314bc11f539f883218ec9cf541f89721a4aa0ec4030a41118e2498462a1871b4c861541b8e523f5c396541380fa504aa0cc1d9041d0aa61549082838718d40e151358bb2166a285c4c9083e3e24285854f2269505e0578425069550560628fa68e8b10443a2541380ea130aa02c089280950461d485c3220946c607e91b0a81f090c8474def8c3a37baa06c003281714e48605123a2461beaa04c2d920a1501e1ce83bca41f18cc32d920ea80b067c8fe540389261a42a00c6430cd93ed632a8fb4a0bf196482f48818c4e22029ffc56f0c464fea9fec63321bd4fee37986510486210a388c6d30e214fe61c381b6875f19541d74ab9a01e41643278ab88577092c32d82d905754fde32d82bca443073c91081e6a7eb18bc39b90dea7e718bc39b870ca183149429386b121814fc62578568a7a319449e853ef85e645d29f6c24b057944de13e81630acd1a3e303860d0d1d1f9689b87e4a7d34da415e427d8ace4bfc2b4426f84de09f430a53e3884a02aa9e8c64f14810f562ee86eb0caa0f542dc53c38a6614bc4c353c19cfe45e2821d16302d2410a9ddd0632079059636a8164a7671e840f153a582d244928bcc57922f116fe37585bea73f14ec7c8cf910e194e3632a86eb0bb216e29a0c01f2681454e20f91531625424e84790930dfd44ae321912aa70f186c37f534180ce0472997c2351fd14cae08b8cf2875f18b42ec83aea35f46bc44845bf8b2e4e042df5179899245e22dec24125410ebe1d785bca63349a409c4829a78220a2803d00720594c0e2999142a3073e043a19183211d4bc6299823ea59b055409a51438c86450a953c24325014a5e116820c895740fc9534461895611828f7c09f0766189442288110f763ec422189df0b86124c9d951298ca2090c8f74f8f9f1e150c894528b82d20d5c80752838de215c4324928aa503194c208885ea37346e437e51618a664582936c633051d16a632485a8a4931864421524784524c62918c1c30101489607480c8a3e308a417351ed8a5e42528e9ca03265614aa8e7d1cf0a9147468378fd72079471699687b4a373424c42e51ad848218ac8cd4165838605928d4c401091145ae11e82c522d5469e264834386860d2a8d2d3011fe1466e327841123e5465e3038f6aa2ff05449dd510f901a1102430c5710c9a07fc4304a09902221142b786231412443a3cfc2f705ea1cec3cf81e28d571bc43555175a6ca4e5219bc6f3066d3ece328900e8a5342147d98528a2cf190c30d92aaa2c714cc37d515f8cb63f523f0c7e122bd1aae89e86ab10fa1f9c8afc89f252d44f62ff91f0a20f19448dc900ea0eb196c83a50eb9e023bcc26e8cd8a12318a495540a5810a034c052508d8cb64e32841c22905c541f63329074a0f31d1c4fe506f8dd21cb282bc0792461412e3328fd4a06738d467a818317cd069e0b481a6a04b419c1c94ea59d4a0da2811c38121193ed62ec86909f67133c268906f0c293e76883812886c30dfc1b04e9585923a523a2c7451b2d32f63748020851b0b243238670838700fc01e859e82cb32f46f640218cca4c0a001d2b703861cd400186c7155614bc31386ff11163e840b28a8f00422264513402183861cd40018aab02ca2a3c4da86c70c4e14bc37f88910f9e224c42286f50c663e7452c865b04960b647d985550d22170c7d88ad9004229dc1bb82f1022e0a340ef830a9f671b1c0ba8acf098e0d127cec6330c4e1bfc4458fa111261cd44a5894f0dde0d6c7ce897f02d2155443189f31586196420f8ff101823e147b386bb23893e76121897f1d0e3e74561416580061b1c0e187351556189c29786ff11221f3c44987bb102225344a486f51f66289c4da85f5013e296412a836506fa46a44f98a7705f2059435886d50a562b64207907c9f671b1c55586270a5e1bfc44887cf136a2a948d48a7694f305dc53c4f9d8ca622027bec53724493da6297853313193afe16182908dc7196c1c644cb80a2132c968810e8beb08f416289de896b023c05743afa702165a1d5c463096a11921a2c6ef05e61b942fa8fb31ff90d0e73f833d8c221b0211fc2f30d8e1b8a0b3c3f726dd059604f86270d8e14cc37d88970e8e22543c788930f7620440df9367031a0e540c7833d068a0d0c0b38165059a044419781df1efa180411f8441075e0eaa752c24f06f539fe17d8f9c9ca73f8c3604df182d2456a3e8c6c70dde)) (q (ReplayFast.packedGroup 6 0x4e5412f865b0b0e1b5435786ad00060d6455586310972106429b92b1283e309c22e823705464b4c20285c10bd50d662c3825f0cb6026c4fe86210d8614bc1d98ad10dfe170c449881106b21804120843b144e124ca0443598d8627f42c3809b0c422b4429786ff112621148d0821f11163e8444888250766000c4a6894904be0c0c84983590d52139c4da8845234220448f7816d02fa0eb43cf46d38136161c4fe874514b24ed44fe86b1221628dc1d9809b0a5e097c31086c30b0e296482d8a4d0caa43a444b874711262044295896f081e1b4c22082c327591d1604d89fd21d2222c2c386210dde15bc36186b104861f748858aab25022b52369c40f0c0e18841d98ad10876170ca01458784be1ab4191409b84be1b4c356809b15d60c8e39a879081371b4c2c38a8d0136295c19186f113fa15bc358945f15520ecc3118aa51f0a289456089b3013e10449408531221d180e35886ad0a29161e369858711de2b022c3c2f30dbe1bc436989fd0ade1b0c2c38acd098e446c81645878da6026c52b89fd20ca22841a5840f08324ffc554409b8d62442c04d439b8a6e117204dc6d3064627f4554809b13e20e6c56085870a8624e22c3c6d313fa0c8c554809b13e20e6c5608875151a097c357841f211a28942c38adf0db619247d589b28b0f1b4c4fe83231552026c4f8839b158221d454686f104be15bc36186ad0c0621147d885c3231e161c566944d0fa9180e36989fd06462aa404d89f107362b0443a8a8d0ade1b0c3788f770dbe0bcc56684c70ea9161e8c790d1159a07f48ae439b8c461bc42b7893c81371b4c55489fd0c460ecc43a8a8d06461bc44a389430ade0c0c3618ce31f5e2b04327841110be180c421883f101a1f8c2c38fb11366087c29887450882423c237809f01361aa41cd879e9f5f2f4412f4ce38da62aa44fe862310ea2a34191825f0ade28245608bd1895e3f4a504c6f10c9e104442187e31142462c84748758da60c8c37889fd0ade1acc43a8aa90c464efc4f888ef158224f632784111086228438f49399eee2b3243ac25504be196c3578c2686471b4c1918a8d0c0217dc11d825f13fa1acc35886af10ea0dac4d98a25047a295c32d93bf184e27c455483b30a62027c220880d1ee21c7c7c28ac090eb1b4c1918a8d047646fa191c5fd0bee1b4c12f89fd0d5e090c1208a57144a457c84682d915521b7c191922b03be45f4937883e86471b4c4fe8aa90766090c52b825f0482289416c86330c0217dc11d8323051e26cc04c853108824edc4064829905213ea351c6f105e63eba24bc16925561a8c892425f8d62442c12f43258b8a279a12fc3250d62097c7c28abc84bf125c800825f107347b4407c88b0b733dc49c54497864a1ac47c28a94864b097c2dc900113fa1ac429f83251596442c8158a98864b0d2c800825f0d861ac420c832515464c0c5e8432588321b54501840f0c0e400432789fd04be188438b86f10ade1b4c181852f076647b48158893127224f4422881111023ec48d08d97088226b410f83f503a2125c04f8a1f03c628243d083250e961ce408a8ce284bf400438b86f113fa15bc36a86d30d622b9430c864322162aa41d988ef158212544d98531200a1d144078813047620e443a91a11bde077c161825f144a14ac303842514060a3c055873901e63c82477c6b11f0916e680088ef0c8627f430c86c30b721b7c952502b8c3214bc1d9902b23d92f4688589888b731b4c35885b928a6442c55445b9a00223bc2dc86d313fa2f44a2f8aa897a3190c30c83b3200a40bc40645b98c8627f436a86d30d861ac43568fb91142227c44e8845104a1d0c8438f87221614b48a08aa913660ecc7d885c30b8a518456f8acd0cbe131c2dc84e725a63cac2ac85551c423fc40c1936917a1421e4fe86d315824504299899291df421c4778abca10f1b4c572900113fa0c0c35893b291df23bc4458f712002421c56e850b15961b7438e48ef8da62b944fe88ef22814ece32786210de215bc8858aa3135a4f0c1d9841123da224c4458845102222047b891a11f62365c220908703a2087c1fa85d5013e4ecc42a54618b8617148c78adea8a714c44d9543fa87e4252431c53510c5448e07c84c2a05740ac802500180064002824c52f0a662622800d0490d5a1ac48008728a0931ac488589fd15560ecc3698aeb0a5e2b9c30c86b123da224c408900515ab3e145614ad18a5e3ec486486fe9567442c55549fd8daa1ab48918ab328c2225c3a3871700064124a278a4b13ca1ca44d2865713fa0b2456a4ab38daa514c3618ad91566222c37d853313492ace36f91230daa514c3598f7120ca403c82c8a4b0c9e2b4455993bf0a1627948268ac6a247514c36a86c3150a448c56c93ef8dbe4fba891c6d528a61b0c54291231349518636a94530d6247b48858a9ea2470bcc299934d224608fc4458169158e3e844f290e5197a292aa2fc6b122155176327900ea8b73f4c2aa8f86a8b3000c898471b8ca2090c38d934c8b53012402385a8a8af18c483a545580061ca2a29c6d50da62b5aa28c55917d1513e1c0872ca89b131c36e82f310f5290e32286471485512e38b8002a893171456b426184c21102a23c663091151161fe83dca8870b246f751bda37a4132a20c0f505d950fe810828ca4eb190c1679274a87b189c29a8700a6ef) (ReplayFast.packedGroup 6 0x34ac7f385b31ade010c60692b103a60f5c2db8b03056608ec24388850902358c1148d350d2219ac475891b0dca0a844a0900b067623ea150c043008e19441508ff90e313f9e6af80471a564ac40218c0d03a62c0ca0c82b283a7032c0138025012602547f381d307b54ac60218c0d008e34ac953c2b71aa94a9618093be8d4b19a40238d2b0086303415582290d494a8e1fd92898902130a940c0ed07f6120499183daa48f0aac15992470b6a440a937c03100864b9a924d1c101364d4a13ac07b00fe443408d809b04e944ee139913aa2e7188c959457d84fe0dea2bdc0390afa15ec8b9522fa75221c202dc05b00b21fe42e9520180ae016c9008128a4070e641e552018f02201c1e551fd87ce1d428f3c3eb0ea1477e0bc9378a37f1d2c85a91bb82f24df28d8c23920ed3fa611c8fe8a35f04f48d8505b8eba028259ec0f703951ec63d88768967713d48fe44e7898e139a3b7c0ef0edd1b1631086c520b52c7659e8b1d1675462e90080a0a2e7012c8b9517d950e2a041e48a7ea2e3061c09f81c499c715e42bd8ce2a08b08a41559044a2bf188c944515d81d23f3a88dc0ff2235455611a91d4a283037c3a5512581c60712890c04704321d2a880c0fd2201446e0a28118a21f171414f51078096013c16050d5835e072a867c6bd277d4326074876ea17309048494b0586324b3a57ecafd15f7060c0bc8afa95fb2c1457e50a980e201b417150a382a6072a55dc6410c8a2aea58ec66b163907e611781f8a10f26d408b8a76973b421c6c481811739421e0bd818717113a967528caf030e2da2752c1851d49420e20390a29d4b06245ce47c18f6e1f021b1cea506c541ee8d786fe9e7705e46ed4c719e8e31c42388f3aa0f3019c0358520a0e331ac23a8f36a0c73d3c79e847118ed400637484c9200119765ee8dcf02fa33aa163c65d0dce0b1a817c3fd080e1222811ca012755401601e936087b30ff4496850300560f62801c6df21a9400602680510a293ebe36391069b2f444405c4ce1913a1d0c8c34ae78a620ecc6704ae58e2e000c8a947eda5461fb2402c6e910092b7638b866300061cba565c849128d2af69e79022956713b42788d70954702ac0588633011d2a26239920294df014485c4a5183fe251c4258a1f9f0243924f5c63d0e291f9604f87e510b91d264398749274126b632886f8927f0d24765493b8c7a0dbc12791bf0e290a7e49f893b14de14b429c8ae50d8e0a7c4f589ad284a4ad4573837d14a21b7c88349ad94de14e457286c715124fbc537853915ca14dc55186270d8e14b437f888b1f420a7c4f58ae70006365a14fca6f0a722b9429b8aa30c4e1b1c4d6852d053e2a2455986fe853f29bc29c8ae50a6e2a8c31386c70a5a1bfc4458f71053e413482d871f15962b742858abc853f29bc29c8ae50a6e2a8c31386c70a5a26b437f88910fae224c3dd8ae70006414c8988a5115ba17d450f917103fe435414f4a6f9f562b9c29381750a4a4adc7438607084a2b2c35884d115462af429f902d113a1d0c8f68ae50e2a29bc50f89ad0a62027c0578be494df0dc44d68a6f023e14c49954fab8e2e000c7c1c5270c1a1ca4729c6b70a49365e49f893b284a2a2492190e514a11f8618587cf0fc1338e1fd83dc929b19344a64c278d3e3ff24a3c6e1128d2b5604d8611084a394a19ec33d0a550d0e04d84c90dd20d0a568c4c70dba1aaa444c42502c91a9e2b792488d4b03ac17546a18d4a1a6c35086a711112ace4458fa11be12a868f690c9234127f67b890268df31be44fe869f1f0527f680786990df1253686790e484b30bfc12c83688f3f194483d879f0fd61a649374861847a0b1443049478c96400a49ec70722aa19ba49cd1bb023d24061649079112d23be0df922e90eb3dc480c4867813601c401e803b00de4f1241fc7730e7e014c08c4805a0c651523eec04721511f560c983928f3f44bc833907a8e8b195489046d38c664dca359c6f3254d0e6e20c839a8b0f161c7d846af9d4e160472345d581d60aac8414587a19247b2221c22b23a90d6620f91de859b3dc47bf42618a5e4e248f7889284bf180413041d1a0b22a1a04dc09b0b0e0d644fe862104be15bc18186c30d620b344be853322c6224c4458897108a3dc43a38443076646847d885d51396074453f841f095e1abc8388a8114621b747d941d1843e077c408890111fa1bbc32784111102365c220823b03a20fd406f8099013e078c50387a10c660a3c3a582c303820e52357c50b20ba2a1a2eac71f209a416453f8a810a162a1a221d10b14f90b362c386af059a026c297809b13fa45044458f710c421b0c359844312b61c7c826905d1326267428589a888874efc832896e859b097c357809b13fa161c8748893108a468455286c30c422b4410f83b311163dc43dd88110a6a19a43698745013e1104221860108220fd44ef82cd094a2074402905d0ba91d164dd871f209a41745088a190a162872369c6b30d624efc295840f0882027c83289fa8d5f026c2c389fd0c421b0c359945f131214cc8b1888b1ee21abc4e793bf20ca28da357c71f209a417454a8a990b83142c550458786b2161c3588003151e26d455989fd013618842c385330d861bfc449881104be0ecc5528a2723de027c433445d9f721c742fe91e6875b137466943598da6026c4fe86210d86))) (q (q (ReplayFast.packedGroup 6 0x1162197c09b065d22ae0bb932690cf177c7fd47db80364dda3a4c4f526f10796131826d001e0792357c031237d1a760c9812887971d9c40380b900220f2a342c0fd2651189601880df0e99166e1f6803701c6052c3a54579833a071228ac03101a61d02274c4810191139698080ab0506023a23bc07900ee17b2232c0c50cce0df488c442da56e4da219dc0db23750bf61f683f51e2d09a60ae924884af1044322847683c333640c18bc480e738641c78eca80e3026c17e833080df050c094406d84ae030c04b403f89d21a74272403d80360134863403b82fa4c9a00dc91b003600f447f401b80da00fc00d914b12564e7401d406d807a006c13488ac807b219c00d403b84d2251201cc3811579006e134894500360a7c01d88ed11ea1a1486d401b91ea01b44a5803d007e00e419d807100de0d4401c84651266006c01d820911da1f6c495403980e201bc1a8842d0b8601cc4958685007101ce01d88ed12061f644994039807623b401c803d00e201cc2bf81e10bd6239431990e911163e8443988ff049e0a3c3449130885b09a401d803d007e23c4216892f0c5a240c2cd89370b861f62216c07100de0d4421644658dce00ec00d8071040e4342216c73504d200ec478801b00e2081c3ed9131126d078601d803d04ba0b140f090a91c7d0dc60c1817716f10a4e121894c851707fc4a3426980da3f1c4a541c38cb212bc94e406d9236419421681c3125600ec036807105160bac48d803d11421eec13488ff207623949d088f506da4e9a134c28b053e246c164842d038624ac01d806d00e20bac01e803f0c32228441d8e950d5e22943a3889d1f021eec2b7824310e64fec47a8371274e239438382690a8e0a4a227c17d1b4510b647d894488570d543da4293881e00e401f870908ca22ac216842b0a290a2e149891b051608f447d86df1f66228444e88a50f763e043a38945038624ac47a93a706da22c447f901510b90a4e145825d007642a448d82c5047a194447d86f1007a0a4c36d8945038618bc49589330c4a1d240f085790caa113c47f8e411c86103c1af86148527246c14588fb1f6622843dd93a111b22512145c8fb124e2514317828b11ca0a4c12788fe85172394493828b274e23d4161891b124e4e9c3429382924f23ec4a288e506de23fc48d89218ca2090c9504371807601b4038837105d60a2a48dc03b11d924263639302920b090c4d649038c5a240a47dc03b11f623b2481c03d007e44d247dd065113a1d0c3639163116123ae0ff900291c3045c66848df8c8619ba28ac03f1d461c2474744d78c5641fa19dc62d0b3500ee28a803b0d8e0cec472912f112e1d1c44887cf0c521bc40378071069e1b7c9ca88ff2122219c2fc88f50d0a0bbc184839110fa0b0c26b88de867700ec36390d7053e186c7fe90d7053e203c28a403b928a00ec19d89088d471b7c351433b8c7600e401f833a91b3070c495433b883214ec232403b928a070c4958515007200f401d88e50496435c14f833b0c7a0a3c1b886430586428447a403b876601c4037834f007a00fc46c803b0d0a23d40f08e4880770ecc365803b007200f401f8867065223fc44c824111621f8c298809f23de1c245e748d984ba01b401c803f00e20a7c17682cf11b22eaa46fc039007a00fc7248bb504c63a02433c2f910cd236604f88b0915b0de49d3485f994e2e540be8d808e33068c0cf8d208d4b30bc0d08bfc8d0b0cfc47a467f995227d46c1467d87662f5228ac515129516d65ae8ca302f232422c5c14b1995145628a800311fe42c44908fc7128a4adca10890889f30f2427c451592960dfc0019098890f18a485c444f8ade217c3da90f487af0f6c28a41c38da2070a19dc24b0c7a0a4a160c04f0096184c30682c085cf0b9c463853f11890b9e2a1854512190a1e04d907722960bb431685e12461074e02380431abe34ac60681d325620a1c5b9848705ce18c431b8fe10e32349c6b783d71a6a098c47088df067616046b1844f1ab10f5e07591f085cf074c6af82e70c5a0f5c2c58d63008e34ac24381d305ce18b47f08d27050e2dcc21888d91206098c2c08d350cfe35ba2c5c0471a56121c0e982e70c5a3f84693828716e6357c1fd86850cfa501c69a8d6f1ab2098c2c088de85cf010c6068d5f05ce358c2c4c0ed25450b9e1738d6f06761a92173c5b5090e0a1c5b992b103a6010c60680471a5608b42c4858b1ab2349c21888d904c634d407582e68d4b121c1438b7311c2241404f88ac8b6b121c1438b73008e34ac6af8fe10e32349c6b7833b124e24142c085b5280e3562243c28716e6074c0238d2b1abe18fc31986390e3235bc24383fb0b6a358c19d8904890f074c31c86330c7e010c6068d5f280e35642438d6301da4a22243cd5f008e34ac0e986330c721c646b7863f050e2dcc19d843112090a1e95881d3008630340238d2b1abe4bcc2408d630d4a18fc14386330c72349c38c8d6f0676121c4934719845a0ffc2d985e88d4b010c9998c0c8b6b0fec1fc8d6308623562243c58107af3564150c3f9280d074e0218c0d008e34ac9538043181a074c0768d6301ce2dcc0758d3500ee011c6958d5f040e08347e681d90b6a16cc693828f1ade1a44131833b11c1074e0218c0d008e34ac6af8b032562074c15981d90542081a19dc6a50cd634d2150cd5f008e) (ReplayFast.packedGroup 6 0x310284bc22f046a0cba84ac0db01aa2d12841c2c913f541fe16782c913ed417e5068495142141166a28db3033e3152821cdcf1c5a064c6b24c7b97da322c0cc8c7aa07f035c615503b88a24d12818c05107f202022e2c5c51439408e0218c089e53035c06e8b429d13462c9b84e69833a06646b74e5f8092479a4a5cb6916be156c5b048a389d611c4451876b1295392e0d8916e8d8306b48b7459581360c5436043c38b2a0f0a056c27b015939167228e850436392a722c21d0442391272bce5f1cae088c10a8e689caf397c72b82191d11397e10b82250442397a67dce6b042a3a2a529c22514a5304e1558c0d8452081a5eac95b013e26ea288c6eb0a2116d686e85b491e305e40bb8b688e331a9438c8193032e3032352c8f10e321a92478cc1319f606946c2443988ea23c2217c4391e522f9c2178bd49e5310c421a8f2888733c845ee84391e954076831847308de3192723c21d0442391a227c44f1761405645a8e40a02717941ff8ff3257932be71a817f195d309e1208629184e423a2c6d0130a72163243dc87b113910ee30e883b102210eca08866c8fb7057c07b87daa017092c2bbc5770c7218527ffc6130c1e425a00dc04b003523c606988f09ff705240a6814f19413fe6138828105653f9e01992fc9fc716447ef934483e31144079840102b2235c98092f90102009c0f892d683af16440eb80090d8116b6076804b02c61f6a137c1d50b5a013c20285911fc209bc20b927a91b30bc436488d89fb7026c8a44fd9a50a19ac2d24719832a1c620edc1db04153e4e0918c2d0326066460e4f8f81d602027bacf7517ca2d940bf8b849eeb3dd46eb818919313dd60be818119e53d9e027822d01013c5e67b81771c710a8615091a907853bc627787d29d47368c6e7866b1bc13a663048605220d2e7e01b803500622e7a731d31f040d32d66868199183d32ce15a90fb0c292d5e04d82f906da3e4a487c90f113d28d644e8743269925262118425005d250e06780cd004a01dc103492985e2423a487c7cf23550c7e18f938a920f4aa49a646978e6e1a5a47ec64304820b3c996858523e621ac73148f38dbe0bcc9db936511161c02443c6cf05e22b4237cc2410df1211e6b2843116e920fe5b4843119d5002e1198239065d002620283a1077d001e0058009000e00140c1883f2531210622883ba8eb3023c3ac482b81a64c123f0c03101ba1d423e9c1430a3620ac03747b990a23dfa3d7c6070c1a112c047858e8e2b04048ff4713859e0b1451a46a98066051407087408c6f0404277869c8c6b259c4ba927f12f916161208643059e47149e3429b8b623f02122c6a104861bbc30d864705921c04449888b112e1f1441d88431f421d1c2d7829b051a3a541ad8245072a0e4406c846d04321eba291c0af0162008c8c843b78c6e185480e825b076e00ba273c031006a00dc0198cb516ae115c659444181e6130a185d00f113a3e043a186fb0d3e221a135c26b115e0c2c95b890688570e04835430b8a6a189c01880370d8e1bfc44988911022209422084e7081e0d2c48f426b9262250c135863d0c5e18d4471829f0b0a24a2135cfc71292192429c830b11c64adc483826b08b21c4c49487370b0a0a7a135c62b006200d429188fd048210ac1354523806a00dc019836d11e622bc36785310d521ee2185cfc712921b6c37885390ae200d4019922911e61b3c38a8907253e247c263852306de23f417887d306151c567e389490a7200d43f084590e261c5449487370d62468414f8f87108e243c4098bb48fc348a447986cf006a00cc1b788fd05e21f822c2c58510824a6a2c2c6190b092ed601880370822187424a843c94e3071c0e480808b4b2ed42d244e7806e00cc29784e68b0b00d401b85c50b091aa641287cf14e21aa41854e938d8e3ffa748c20d041e01fc01683da8037006c841434380360d0a56ac01b15a929be00d8a6e9d1f006c8114e8180364f026cec01b1b3912ae00d84aa9cff006c8d34e4980365092294c01b0a51132e00d84ca9c87006c95a4e41803639fa71fc01b217d37b600d8e989b03006c7f14d5f8036427a6acc01b1ee916ae00d85aa9a57006c81f4d27803642ca434c01b10d1105e00d84169a43006c7b34ccb80363f62654c01b1fb500be00d802e8103006c0404c3d83fe2ff2617ce931d2211c461e46e38cae1b8a17fc01b06020bfc127905e97fb251c5dad031205921ee2b786cd05de21ea5cac6bb0d6e1ac498c44cf899e13241f04b038036101c778427580fe114499e81f1078507ce13a807b00fe046c886802b03e60efa41fc033107d2af6313943e94871b1c82148f5809223d20f2c21b03c927d6822924691ef036c8b847dd806a1f72311c62311ed097e2fb825e935b18cc9f44257892a095a4a6c71728b123ee09e88fa89d303b4274494b87ca480a210c177223501b6210806c928b190c521494181a6487249bc09b22890cae04d832a8663026c198432d81360cb236bc09b0dad074e02281d29267026c90c434787d60d1a497c6db25052206377888092571b747c749278c3e4a5236ac6d51bd9246e1ce921e9207006c2058237216523fe9a190bb0af123ee07e811891eb038c8fe433b88620cea478c1a5027a03f427a83cb25dd23b670c8f11033a3172472d42f2129236636e91749163065460548ad86da)) (q (ReplayFast.packedGroup 6 0x4564334944b22620a4485c842f26be438424682af05ca415c8ce82d68aef101c891442f9f8e19a4a259131213e42e484a90b305da33f43329099054a414c148941b0d5a15dc21786b91a46438c51783251e1115de2bb8c369a47435c84c8f8c8b8b171450d4d099a12348a85cd0b921ba512c870c54f1c91437633490b9080e42cc26150b985224564a2591310cd2427ca258291085e350c7ffcafd12b53cb685981ca985703746154c5781ba037c757442f8aa610ba396cc570e5910be2ae81610522512c898866903964f3407484771ebe33e46038189289644c42468ddd052210bc8ac8438885f407421a8982852310bca259243212a19a467e92390522205a217d44b0cd242cc21784070a9e130c724cb130d6e3e1a217d44b2262490c334909f19fa0a4483c81911ebe33e45d68e691a8605140e287971f8e10ba389c191028a07143cb90b518d63a8c9838a79060609741b9442f9c920ddc1bc830304ba4842148c6692896490c67e9131213e42cc84a907902c215742a9915101023d7c67c8c07080606242708f2d195a447485c94231ffe10bc75382910e26258285cd0b91c920de20f0c1e11c25211e4238d5a9e53153c2464d65835e12326a1cd431cd123c687088f121ea3272635c381289e315e39786b9232510e66118d6517ba33ac79b8f4f087231aa5a4cf29169128be62b8a2e9be708346f950d3828a052c6684c6788ea319a71bd01d093d35fe688819b1bbd2bc6578817902ee2d6a652cddb19ea05f45f34b939726324c71b8d7e97272e4c71b817916bd2e4e5c98ca496cf434c8e348b796ce22da73ccd651cf20cd476c4315862a08cc90d4df39cd23d7c72b80311be5350e7af818319f12d1606f80e501b22d12697c18317610bf617e93371a8634ba6f9cd15184643746f99336a23331d40bf8d78a05f256c657d119195e33d40bd8c9c9ee718fc13b861486e30dc47b94dcf9cd23a8c81781771b9d27063208647138121e643c867f02f6061c5a94f2981c23ca288cccaf02ee06146ed4caf995e36225bec18916f9441e0be8bc4a1eb060c5c450e386f20ddc13c9239065d437609f814b1a8931066b98d370cd635925e9cc4117a539be10b8e6ea1af0abc7c650d195f63832821c0b10b692bf67348ea30326410c57e866b1ae541a601180c89ebf2ec45f5866b17b93d2e0ab92ca99f3330c67c866b19d530a60558289011d301e7a58eb50cd63d7a5fdcc2917f606540c98c069f273ad466184e11d4d3ab613f90809c5b30cc7168c2103323442731c2b71cc53a6e83481709c5b06540c98c109b9f330c3358cf895fb3ab46d1467f95fa19fa616ce2d19d605dc6e748b19d363e4c4588c2ca05f3a8c734817719d5408e1b283789f97330c0bb8da299cf339c5ec817d1b9539a67e58df89937375c0c98d6a98eb06140bd8c90981f107c8174b879cd231d46074afba0462f040bc8db683b73f040ed832e95df2bbc5c38c9a86e32bec1b8817916b12e1e0c18b869c6f05dc0c18b7e84b7096c0654d879b020cb2691cd231c6e06846c34577a18e15da682c663205e341268ac0451a29350e17e8d43266d431e20193de98eb066c63a509580fe425285cc0391d1e42e41bb90bf85f60cba85cc0391d1e07ac1bb50b380f201d42904bab806e00c45d5509f881617b484ac07b0a41420e0b193d324713a6e7c98d0a99fb415c8ce8520991b023c74d424d849a34825b3ccfd0336064c6d04b638502438a57ec879192e05e45b14afb86e23232578cb7b0306323a577c17702f22d9a576cafd15e22bec576817715dd408e0c3817b16f93cd631c92bc9e2708dc6cd4ec186420a3a708ce111d8106e61c081b89d3710640554cad8cd24b5263ece9b18f92e6e6568b9b02fa361a6eec3fd07bd2e4e0be8b929b333a7c1c78e169afb0b3c8414abb8c862aea6b7c66505790ac630382b09a870fc41f58f129a7b05140a58cc89a1f512456f4c398092011c0218c38975b2eb46874d2f9e6a0f9478f4d158092408a63ecd1518fa050465042d781d6366c16b80c7019a009c04a8d0587ba511a5e6cd05027e052c697866b1a852eae5e68baa975b03845d64d0f975a039406e8b929a1334240c981971add3426687819b1bb9123624583fd09192ffe5ff8d98864b0c944f24d05827e052c69e429581c6011409f82951af9306e6848193032e358a5fdcc1b033234123ccc19d17f51236331848d091610741ee42fd81c607143cc879b0e9e23d417e4d099b9a066c6844d29808a34a2766c4751d9931060708c4097a72f4c6204cfd99fa065c69a503f8326066c6df4f8f9a82065c67f4e9b828a42ca5ffcbff2172067469a4bd381ca40fa47bc19b11ed2f365e9866b179938467088e9a9a5301240238d289e7f013c11480809d5b37e40c98d3697ff42e45ff458b9ff6162a754c085268537ce071909e9a2b051c0a2813d1a29366e0258f8e9a67368c5d8833b1d4d30ae06f8d9b010e015c06f8d331d522cec7564c2398463d441f58f3698470fd41f38f3e9677068459d4bad9846036c0718bac98472e2c06f8df29693425461180d317152d0e5a48c2b01be03645a14c2b9726034c6154b4981b6038c06a8b4883d307a41974c339b1230cc0cf8d2498f71c6463d50b98332066c62150b3829604fc63f50a98096039c040509f81aa31aa620d1e523c2) (q (ReplayFast.packedGroup 6 0x12c028848a85bb0b7c1bd42db85b60b7404042df85be0b840404c398a663eba61bc6df120d30ce19f8ccc8f730cfc3dc492f848224ba615d0f9054d0f5e2dd83d6981f0aac1754ba98c362ea49384c0787ce48ba5ffccdf179605f46e0444f889e330a5fdcc5d1aae067c6e04b9da53e2e725fac34b1eee10940654bd7811223fa5e6c39907ca0f3a3cccd2f19851c663ef83ce8d4b1c643528cb503361e625d5c17d1d452e76055809181220d2a2e7c5cf07691a76080869c85ff1af417f457981aa15e247fc0e311fd135e29884d690f306f443c4b87845240da2c5c1450b152df606d91de800f036c0034637829a18da47ec61d11f91a7609f869c8a2b010c28a42fd81de0bf25bbc2331fc5210620088408427084c9114b558d6e09a25a5d00106850ea631583a8927b1b4449e44cb8052132a130c6cb04c11abe06d86ae850f08dc1434b498d9241ea5a1c09b1cfd2c7604d8e8095fb354c6de81a11e191c4e0408d810015023e047871295eb33946e4817d17ad2b56673847308bd2a7e028850115a91ece67b87b31dbd01ce0398ea0929716cc748471581121c52458ce8721f2149a3d9c3051ca91c4e7b98fc28cff3d3c91d8eb68c3314cc29889d08b9336647644583a032407c46f44a98952160c0bd81871709160e6c28181173115de16482cf13f112ee25d8ca318ea335225dd1191c1a05dc6db44a997ca375c0bc8e32891b19fc43c848d16ee0624645448d830205fc5aa44678c32187c50d445f97ea2d2c0be8c1c856b05fc5be41b98372057415a8663181e1482225c44b1936065c0cd8d0a8897360c68f81a11c6510e621c8d891a4a068471c44399afe064c0cb8d70882b2e7471a8f3b17cd0eae9848a9e856b512c0dc815d082a4bfc961866922620ad41d58d231c5a377429e4415a8960ad433483ab0372057479643aba48633f215ad2b7216606e40ae92f505690bf6970925a856b06e40ae852108064bfc334944b2262427c84a8ddd1ebe2eac15a8e69175a3a8c0bc82fd22fe3ffa17ece6922620644921820d258634a41a78bcd1cae0bf215ac1b902ba512c3349131213e4bfc58e85531ca609a2152d2bd0bc909f66338f308373512c89881b9054a09f49af915903623ca213ed44b03720ad43348cfd03724564a2586692262427ca25827d03720eac0c882a50a9e0ad49798bd31d4633e4734841518be29e220ad44b03720ad413e92f3226237740ab83ab026a00a41078c39032210e4152854f17a600ac9a78cf9082a39a221cd44b075619a4152854f2262427c6e744159cae00cc0a282fc8757154c15242b5a4864562152c1b902ae4bfc0dc82a522b2512c0d68568854b0a94a2581b902ae1cbca0e8f6e854b06e40ab92ff289610542b441b984fa512c33483ab03720ad422d844b054a33f215ac27d075619a4a2580f1016202ac141827301221ecc67e41b9856a512c246858328961234233827d07560ad40dc8d230872117a246c27d075603c415a944b091a2c4c33186b509511236a25848c895313942b442a5a1320a943d9448d8cd215dc2b443ab856a12ec1d5854f289644c4334909f15f90eae22f85c909521724a258b130d6a198c22f840704fa0ad41d581b92262499c24645c988be101ca25827d056a0eac25d81b90cd247dc261843988a210e22c1c4a90ad114f614889d6897719a4233854f03720ad4a259131213e373c4ad448d910602aa233d44b056a06e4817445f856a512c2b44439916231ec2708bfa88373f2c6fc42b584fa03bc0b081b903950a4680e907120c506e6a2586692486420c67e944b0522205c13e841b056a512c14881b9273e0ee61bc8377050a0cba15ac6bf221506e69218381056a06e216bccd9030a384a148c553289609f416b80ef02c2106c92191310e2e19a484a909f0aba148417584031ede1ca435683b9052110be06c80e518890a461488ea3195a31e47a892091ec1106e13e9369036610562a9827d01de41e405580251d1d0eae079856885af490c0d782b5a6be4bca148ccf9180e05fc751427d84fa456413e81570cd2512c8988291213e490c84a90b325fe1484201845f08ce154c394872f0d5a47540d882eb15ea2d0c6e78e691ebe33e465687131c2109f61488537056a0eac13e8669289644c4148909f212a42cc67e856905da414c84c82a50c7e506c15787b30d5a111457a9131091a32b416b895a856b0a4429b944b052219a4898909f04fa0eac29e8569097612a489b841b1fee43ec064905321320ad43d980270c76105440b441b92b62ffc600838f18650eae14881610aba154ca0e845e84fb512c921866919fa09f421c944b0cd244c4148909f0a6e490c2b484a90976032c0da802708360e0489b8817082a18ec88e83aa882b0de41bb863f18de0eaa13ec4392896490c0c8866922620a4484f84151bba14f413e854f212a48e46f9427d8872512c2b484930cd244c4148909f0a7a10546ee8d151692490c0c88517212a09f489b820d0276395c6f58583266e10bc75c838f1dc1160e0198031129514f66a1854f091b3a9481944398aba512c921866922620a4484f84270aa6490422f924f0e521cbc7bd86ad0d720e040d7853d039210e417582e5212e08bc1bb92ba88733d7c67c8c07031230ac751939b0ebe308c21c88211c6d10be2e489a885af2e1c2c142918522) (ReplayFast.packedGroup 6 0x94e50885f51529040e12182c906aa21ac0368def0183297c4438a9880db29844438aae8033030454681030032008400c8103018201b2089ce13178a05e46dd406d8226253452b83df053d006606081030d663f4c00c85571d0d00667e984ad0cce031420f941500a200644418fa7005a348200cd41500a203147e9841f09222bac3988aa90a6212bc14f861d0c8612c424986670e7200642b393b710d619c416182531a4206cc0369235011e394a129c253057900662a790951d1e44dc782801903d51f4691a85b48e7f48d447846b381822bac4908a56849b401414740c182062b94060416d8ac635949f841138e6a454a010c02124861adca2d40c182da040c08984af1fa612bc16f8359256e03048b6904914b22aac36386270dfe224c3dd824d0bea289a0b6c103022612bc3598fd302d90a8650182a082db05b42998faf14611ace0818113095e3f4c97884cf8e36291a089c113151e044c9788ace866f055493541f58dba070680c889d0e863a4a0b6c6dd1501040e081816d0e6a490c89881c1151a2b3456f8a5714a22b020e0c73506461adc898924303ea2a04557910b148e2b2454c86530ae207020fac73506461adc898924325e229fc543910b146229f40ff86270a6a251c42587430e01070612181c111021a7c267416d820605b4546816d15d605b4566816d0d661b74560902d113a3e0419b8a750e7e07d444c473f85e62b5c3658ad08d6705b4546816d15d62b3452b8ac1205a287c44e46aba2661aaa0b6c16d151e4adc5408a7d0a6a3a9453f46a18d8e3ca20b6d2f1256e2b3c0b68a98899f1f8ca0741c18a6a1a82081c10303822a3414f8717099e000c92144cfa89644c452b83df85920a4c56f41c182060704540944b24860a7c491891f1d72291a0e0c10325e2512c9219131150e29fc51881ff15964d32081c1c1159e070456681c102060a7c55d861b15921b6c67c41c183822bac08181c1151e2b849a68891074f0bcc3e8435b9dee3bd42778d488383040c1ad8ac10a7e2b7c1e487391e7a37741f08f651ef60f7c26792b703823d5c013802b1e5601e41d38aa90156496c26e883e8d574f7c295435b82060a7c55d82f58dba241a0e0cddd07c23d941ef84cf074e15aa0b6c53511e5040e0818acf159a044e484829e8207040c0898aea824b3e844bf86b282274bc454741039e2e2a340c8816d256e2aa414f902d114220ec40a8811113e14fc89e86dd0822187424a8bb504ae37bc796919b280211e402483c705a20b4c1248247016e1d9439f9233098e0494089816b05ee040a0b6cabf0dba131c4438a63256e406445087bb114a1d1c44e8f810a8e284c54b816d0cc2092c1cf8ab50d960bcc355416d8c3a245448b9019114a1d1c44e8f81114220ec89e8f1514820bd417b82c9051a0d6c9fd8e95072a0e4424d849902da104c11281c111353cb641d87c504860b2414693fb08da16ba78bc29f0dba3c5a66bc17f19ad3ca629a88e49e2f406444e874324e52e4e2aa8b929e2b2b148948a40857719343e042b185b2427415d908d26d23f041584f0d867e436a75cc53304892d2619f8b4884a3107c66d825104993a96803904e9d13433c952837d211a09647444ea1a61e415240cc0d91032478a748c37d1d013a262128423058200ba740c1bb1c8539fe7808d5109de3c1a3e0c5f50f8245aa43bc90f27151ede43688771f021edc3a38546941314fc5044337898e0cda73bc5c30b49338e0fe93ec90eb21d44454af195e2338a431ce3711e11a863508862866f1b3c19b4e61867e0bbc9f54e298dca0bcc43e4dcb9c52372c0bc8bd89cab196c16c93bc9ca7336470981771b7538de24687090b6935e68788df893d7080c930435786de27aa17dc3571f7107ae1bb837905f607ac1974cf98d8e4aaa1dcd36307711af678b8dde8d771aec35a86bc99c732845c6817d1aed0b5e16b8f048d7b1af419e460ba76e0cfc91e44918c16338c2484c298c0e1834346445b9aae3b2c19a8e76811f023c61480b0811f116c0474bab99f22eac7af4c8d8c0e18346464d179af2068468b4d7f9afe385a68ec4ef09da34726bdc27b1af538d610b82211cc1178e2f185e10101384620091329c1b10049ef4d558c0e18343484c5b98b636fc0cf8d549be710147b34dc9828605240a78c7e9b330fdc1f98f489aff35fc6c4d03f1a0536160a4811884f7068468c40bb81fe02ec54540ad815a09ec012935c9aff064c6aa47158e2a461499d424d883e093466d4d43810a3a22697ce41065934b67818eff09b6335a694d0bb23c534563639142971f2e3c0c08d7899fb199c80545ef80f217ba1d3c40107f60e9a15ec2050579309e77581871c110cde17883368df318a437c44bd9f021d0c61344b7897a12dc0404ce587923bda340ccdd1d920c1472846758cea1a0266dc63320c112ae1be84aa9973181c3068692996b4ccc8d241e985f607a2655cddf17d205f467b433386664e347e04ca399b6322e6de817d178d21464288fb29733322c6558b9902fa36125edcbdb19d205f46e64c9b97f20a6465c4c8b991632640bc8b649917060c0bb8b8490df35ac4378dd68d031a0430a4c7b9c2a354c0c98dbc98f3304414c8d2c98eb0f9c1f68f1498cf319c6fa80dd172d319e07080db175d317e20584070d292266512889915190b86308834a85bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x162e2c58ffb0f791efe107820d004a01dc06546499c1619246da47bd9c02051c0a58ca68f6f0fb41fa8f248e6311cc630470387de0fdc78f46bb851e3efc0ee46b38dbe42f481346a1a5e64fe2329cc811a0205f45b5464982f22efa315cd47066a39b2311cda5198a05dc6fd412ba21a047c8e0812a8beb0fcc28d45478ab205d2289ceff09e2353a27cc2c9175112b6078913b24bd12a60be8cd4892331ac00c447999a236cc0be8bba85eb36ec8838cd8815f0bd405741fd8ece4dc2057c1fd015e502a235c17d19d911961be8e4287bf1b8427c437582fa37521b2c25506fa3a241b242f780320bdc1c0873326bd094e27684f51a9502be00c82f708ca02bc17b801904a60dd21e3cccf1772062476e43af875e0f1c0c3817b16f10f1e6cf8179175d0ebe6ba8df503022e2a133cbb704ce061c0bd8b7a84cf0ebc6bb4185878e099c0c2817b191d099e1338ccc878f35dc701817f19410ebe0c08b8c86eb1c2438387030e6e119495b8e810a4a4214293837d0d6e18341ba84b51eea21e414f83af0dbe40644528747078e0e541ef853f20fd11961b7851306de093c235425384a60bda231c2c5142d040e315823d02050f7e4fc8a45274628aa1e3cfb3114a1d1c1ca82c9053d0ebe172834913fe4f545d38e85030236521d4c039011d0bde04782f580720062047c01903fa023c7408aa515d60bd41be8a5685eb1b7c7d988a10f764adc2a38a24824b19649998d1b1969023e0fe809b0182006417a812505ee1aec04742f78dbe0064060849105ee30e41d74125803203041d4916d05ea023e25782df0cb2107c7408f8506b23a1c6ce8125011e1adc7ad81af04d223c21d4c2f503fa0ea406043af946a0f1c9c58a44875300641d78491256e3a1c29691690e02419c1d442f5803207f417c93bf003203040fe80030e722a9404d82f5095e0b7c32c86df083e4adc48386bb1ab24d3430a85fb112618b440889fb146e135c52542f786fa031480682f708c90f1e36e9019053d0ebe1be80c5201a119445c82f7845251040db41fd83fa030400c83c70dbe0bdc14f83af14e90f1e0fe8aea875f243c80c41fd818200640fe826105ef12bc16f8ea106f63672130c29f0dbe07020fec261018200640fe82f706924f547618ea106f507f653b922d11220d249ea8b251dbe0ebc74881fc875f1b2437787d70dca0bbc43e84f306710bde53992b70959098606080190e723a8423c41fd94d23c3452440c1803200e41e3801904c24adc740837d05ee026c5528623158a2ab452d8a29082217d432982c5047a1f043da87bd01822b8c3df881315d2433426b81fd075e2b6a17bcaeb27a20bdc53391ab13fa1f2a17bc4630a7e0d2454d8ede84c3006417b826105f24adc55293bf269a224c3dd8aab144e17d452c43a993fe0b941ca8da302f23f2c2918bb084c300641e382f707be098217ad42f2699098636f8aa505f24efc95b84a9269a1b1c299890711260bd42fe864910221eec51989f704c228f41d48a3a895b2a9c8c6853309590bde17b83c7256e29dc8b088970e8e0d249ea8db3072605dc0bc81bd19a23e945dd44ad8c4e0bbc5a442f780320f7c95b8e810d8e0df417b42f58ca20bd47948a92878f0f1c00c84ad0006188e17c8aa5256e4efc9e8902711421eec5128a570a8f17d455444ad800600641e383df095912c637e904f141912b617c84ad256e4efc54986a1147112b617c86dd277e14cc7d78a3e89531b1c8b3829e89232a9400c43c7878e006223cc37b015f4adc7cf8c9f1b3a02bc2ac93410b6911ae95b8c9f1b3a24e42ac92f90b690f1e1e392b71d02000c1be93d108c6409c44f88a50f9e1d1c1a48a9b072611ac29f91ab14cd11ae0de8daf02f205dc5dc8fa5199d118e5588a6314821b744878fb2878f4adc740837d078e000c1efc64f186d0f1e363800305ef0bdc5498f2914710bde36e82f70be2241a17bc6c705ee194451f42fb9726123217bc6dd25550afe33082be85d3037c9ee42578e66490c31793f51cca0494174401980da0064129c5391d0d0496859911480db00647e3806d04a60062036c06d151e4adc00c806d14fe0494540416b91424e2a092c53f205a2284408853914fa1254208861d0a6210fc7ae8f4701321584254406d80323f1c0364103a51a17d2036c019281a01b404d853927e60a7c03685392452040c321812502d6090430f82cf0b0a1edc94391f50ce20e5404c846b037a12a20b5c5392452286429c9229024a0a5c0c8816b04934adc5064125955e1b7480c88a1113a22943dd8f810e8e151c50840c18a6204944ef406d84a601b429c8a01129e421c747800300524e7c88e811f15562b641e08ae680db040c0368539256e0a5c0c880c102d629944928531022e3a3c014811f069230ca0b5c61d2336091c12484950822190c36e853f205a11e4450804310222ed412b816b05ee0bea15ed2870ce20264207846284af40b4450883b102a14fc36e849504ae37bc23c83c705a6444405b41038206094e29c90c10e6e0a7a092d0412051040e0818fa90206296429c8aab1586000c298861d024a125488e880d0c462b62081c945256e14e40818253245228dc47e89fa84a728b44438a468207090c334810324520b9416491f506aa0e543da886b057a3e64129853f1bde2a6215ec1bd02f605e44df8523175d) (ReplayFast.packedGroup 6 0x38ac38e889d0e861e3426e9187031e10c45544251a2da296c128868314b615ac001835926d214b445b83790b6a192455a92350fa122de8b68f850d6e298c32c841f1c86356430a862d0cf627c457189e5056e1b149a389e68fa3277412c84ef16d51a0e8b68a5b0ad614b4128835926d2000c34183790e071f4456d4683a2da3e142688659083e11a43348d591b3a18541bd86830c5a19ec38188b70a8628645638ae51532027c0cb8ae0916f2eb45cc92350642046c0e988b71a122e7c09d82232196306c7154ae594322b3454c934d013e06fc89c4ae393e230e44e146d38c66092c16c8ec10da52b4e7d88ad295c30ecc5c84a49a2fe292256dcabf15692b5e7c6916d01d630aa568c0030ad5032691a910d023e01d401184d11f0a03243524acb93ba40b44eb4a2f86f228ba3e1c41f0f852b166e78e531d5a23c255fcd17032e066c6804ab59b7230c40bc8bc295632aac24a8ac284f735fc13d8d891af52a7e212812f02c92a4e01c8738951f1ce42b54a73a0422132534c9cf092a275a533c545155d298e36e89dc949323c49b48a4894b728b42b54a598a8a150c4c7428385064202524ce2d0f9b04dc3e68138947f0fb451f4a41867e299235dcc0d0d75095e947825684f7065c13d482981a6350a1d1c4c9074511162228e0c8dc31b8441443a387462a7a51fc43101be4dfc85b84a68e331c643a04a3b81f2101c6af4a39835645ba519d2f7065528b6a258738945703ec09a4a2984660caa50fc0910395284e00f8067023527ee07884ad154526fe0a18f9c86eb2f8c1ba8cf0840f3f3485f82069293195c17a425b86f2408c17c93bf04b524b696188f0911f45bc478485f9b8238640bc8bca8cef19dc718483182f22e92235cbdf08d637423d7ce3519f5180e0be8c888af715ec19a8ba31bca05e46c7457d867e271a2bdcd1916da05e4681454d8dbe27ca138c32504e10c0670c8cdf02ee370217ac695249a1a4a15ac2b516ba060464842899f6a1eba140c07700f64b72138cbeb1c7605e46f0425997aa273a126c85f1e8904ae10c8e5e81230d240488259281502be7d691c1221a01f41704091815e04ac126809104e20dec13f825902563eb44784271825601346ce80af84b202bc0958271012203d41bb8fad173a0bd2138c25902563eb41bb8e52825702bc0ba854d06ee0244095828906f615f42a980af0a1a01444a2830105023a041a58d2b22f209c22a6c289025602bc12c84eb03223b0c6a88cd913f621c43c1883109ce13ac2a985571e0217d477d4289a5d204ae057809103663e540758bf4812302bc0ba809105120ddc095824d835a3a02095c12b0122155c2a9828906ee0dec12780af04b207240e3850d049a153428682e1053e0ffc5d5454da5d20242126c633049a1a52095c0af02560242287cf05178a062466c44e79b7633640bf8f04877311449c04289812202bc12c812b25d20bd2095c1c91739024605782590a9a0ddc095828911e232bc40b8091025e15ac4968f77102610b41484289815e09642a6837706f604ac12781b318fa0c040da835d1292106c4788caf050a0a241dc809101ce02349b4857b0a5a139c28782b308d245dc9488c2d2722109c28e86032152039479a82110bca373c611888f214a01146b0494986fa02bc12c834b17ea130465c412b82561ae49df8948902f43bc703454d84b2205a0fec54d03fa20da4a4cfad221a27dc8e0812b25222524286485f8cd63d620c1c18310bd26b65778b9a92931bac94046bb8d76081a433cc8302ee341a35dc867041d1ad6688817916e919de6ea817917c50f561128e6e85ff432c7134259815e05d42ac86b5137e09643418677015e26b42da8e3715da0dec1bb8b6305b21544509804d025e04b416e83d504e206dc1b182ff220509c6138827906ba1aec4a44a13836614347fc9102935b26fc12c86830cee21fe8b680f110fd1ad6057944b137e09647d68f95036a06cc8e0850d0d0619dc1c3812b0d6a440c159824f12e2443243fc4ad27c1096612c8175015d1ebe36b91788eb303cc3ac450f836606d428683010af60acc9b14333910636b217dc38f1d19096629c825885c3132428683330a1d0966057834b084a108c7bb82e1137e1a84026812f1f5a00bc2ac82fb069216d45cc837115e20ddc409825908e606c41c78bee8d430d2c26485510aaa14342878a1f1aa90cce375887e85c328a44df80af25f24da4170870906f60a1413b83770ab215442aa81b3036e04bc1ae837d06960d6421184251aaa00bc0ee894b252e1bac91b42e194524be44df944b015e28ac6ce8a1306960b847bb842324561ebc35089ad242a0cca515c9bf015e0d2c2128ff51aa928a694f80ae8c5718ac75d409181223fd24fdc14713f5287e37583ff10fd284e94f941693fb481c28649fb82823202308c611191927de7d681b2937f02bc0ba944b0a721ce24a7cd7d053d0c062668301021d251635686b10a1d248e06c890f88e6478a254cbc1095236da441cd0b066a3642440d3d7110206040bf8b5a91032dec0c48c8e90f33b1c6a983351ce520fe8688afb171d205670a8179178d1ede28090d884fb1edc13e4813867e29823dbc46f08e6318a381c7b70e063d0c1f88f188307060c5b081791929060e0c1817717011ef63de8e2707de386a3dec3f307da38723dbc3f30f6d)) (q (ReplayFast.packedGroup 6 0x6fc2a18e3886172bac102c09d0a5a0d1425784b9040a0c2c23289b5070e260c3278ce1204d19b633680908617081404e83450972119418589b488cb081404e834509721554264866d015e1192102c09d068a12e42578205011e030c4da4205813a0d1425c84af0a5a1a0c10289b48d0702741a284b9095e1554380852d11e61a0a39fc54314cd1c0604e83450972155447989f28b8348d423242b99fee0ae444a43458a6e14b41a285c10e02222c7b889b527160a7a336c09b0992390429591790c0e184c306847b0eb21cfc2864345868a14b44804345853e0d1404e85550a5a3ddc33680af06924f5440b466d8d8e4e1c449883b0c36124c58e8abb0cda34c42e18aab1586289c8158c6f15b11196478852b01e64f8a1a2c5370a5a1f341a2829f0b8250c21a2c9110f9a0274249852d131a26844d8895f0d8e131c55e897308ca0d144c049118f9a170429689b5286246f44cd47cd8a5a1f34480cd15053d23ce5248438911f14ac87d86a48f9b023c4f9809d011e15540df8e391c622b3c2778d250f9a223a472d16d13f51d668b687588f6f45b43db44ada2da12b219bd16d066d16568b685948ceb45b433a46f7a2da1bda45bd16d19b512d68b684b4913345b49354895a2da32ca137d16d04dd075e8b681d6876f45b41db44e5a2da13922cbd16d0b2d22268b69456910b45b45aa4269a2da09a243dd16d154521d68b68e7c908b45b472c482fa2da41d2265d16d09951f468b6907c8f7b45b47ea478fa2da412a3c6d16d24c91c868b68ebc8e3b45b4846471ba2da440a381d16d126d1b568b69330854f45b415346c5a2da4ce2350d16d26a50ace8b682b28d3345b49a84691a2da4d2a33cd16d0cf119ee8b692d08cb745b49344649a2da499a311d16d244d18568b688848baf45b47f642ffa2da3f72158d16d0c29027629b809c83a32404938418da4e20a7a064c399079d02760c680c90a5a027456881d11365040e43a92708187030c44e874323da2622061c6df056251744c7409d813a4e040648ad1018648dc2b586d90dd626cc29687390d8e175c32d91d3084618b41dd84050d220b6408182fe8baf3ebc4b740c395a2032429680c31c860df44b79065113a1d0c8c389b2818703244d980c915a215ac29680c30e71170630d8627130d0636a25856a83170de482140c9819215ac39a8a5a819302749c080c90122023c286812f0696474c21186071111032606489f10a5a17040c68091011e2c74568818b230d170604e93810ad60634048808f15260d2c28691d3084618b454f418d813a4e042b580c90a5a000c2eb92370dd61ce40e1818d0b81175e296809d019215ac00193810e72070c34145c1a09e273a1a8c091069215f431143179bee0f02099c57d102d03268b6809d0a5a064454786690ad6474c2bf862d08460eec03c807d00fe0f8c20283171bee03241a885c126d202ac64686a5004614ac2648132862f108c05887030afe0dec36a8321062e17064d68b990306162c57882250006175c2a185bb907a20ba211c027005a108c6904497a39241a488b4365883e396a144c4970d321a7c945409d94b6027439a856a813b14b404e82890ad6000c1b289b3000626241c3c1d10d8e2394255896e86cb26cc185cf77131247b44458f7112b61c7c4c942ffa0ba26a2144c09d14b614b456889b30ad6030c14489890dbe47b44458f7105fe263c7d9864f12da0c2c1b2897885ff47b44458f71056340b44c94289a2da1b1c36f8fd3051225ac32890910616258482a897685131b7c8f6888b1ee23ecc4b740c3818608161028289113a1d0c8f689510a8a260a144c28912aa1c7c4c742898a8640b44a942058dbe2624363862723da44b414440c386b20ac406189510a862612061d16d0cb2107c36386df0c4e47b44458f7105fe3ecc82e896d1332030c7c28d210d6e0814a1b867b0b750bfe2a1895a85631b7c4c486c70c4e45ea144c98f0dba45ea128c4c710f50746479897c820718a43138960813b0274047856b14b614b40488b1d0206000c0e8828922963ddc8b6800315521b7c1288ab914ae228432d82d90562211442790510b861a8456987210362338a144caa901222c74a0b83791f362d0c1c386d91fa62ae444e8f8111310746296828922960742144c52d0962062e4458f710315040e8b6808f099202446ce84ab06963e1449b836b081e1b641448003149e1bc451281030ae22b7a081caa90206295a144c4b111163dc400190591f66403c3278a3c84a3419444e8f8121ca2a320e8c8f3150e1b14542418b91e6074204ec09d13e20274128856b000614b40c5418d91163dc482c818d13a5062e4e7904f11163dc40c5818f93ae063632790268317273c827888b1ee2142c82c89e6813b09442968ad1013a06fc5548f771582151438f8e2f1c4238ac44e843109ba1e340c7409d95a2296c128852d037e1ef40df818b209e0274445889702d23dc43a38f770e3e41641ca8ab714fe0b0c695828883174d344458f710e3e41642e08a94813b06fc2758669209e222c44a88971ee21e3c3a3871f20b2062c0c68f6d07260e54019809d0442051c324891126de0bfa324d16d0cd2142c50e893520aa491438d8a8684a314b42b582510c92000c341c9f119c22b2a324c25115a214b43248aaf159a338438f4649837e150c36e8e2f1c42) (ReplayFast.packedGroup 6 0x28608380a1044e101c5098138820f041c62280a1044e37e40ae8eb71b4611cc8f584eb09ea2be475541078142089c6fc80e30faa101c0258107266619249b480e70272470422b815d154a3a9c75b8da30882006414a8749042229bc7554441844e101c08380a126d2115c7538037009604e48e0809b2642175c07d815d01ce37e409f87d509d61474280812926aa3aac3c0821111e9041e1138bb11af2089c6fc80e3027e1f540e28797216a041c9bf80a31d4e109c9c08eab1d6e1d246d14107810e368a050c2271bf2038c203852d027e1f5458f8b1b198603f42208bb10f3207143ca87970f361d843bd90b50ee21fd440f92df11f6131c37282ef286a1b3c3a9875510da208c0508c45009604e428b84e307da10c414a937f26161e7425380110c3e173c3f740a1820e25049b88085085210dc7c580a08883330c1138df901c6101c29687d5163e2c6c2228eb11d6e368c99a8a7902ee1e549bc87490ec213cc27b8eab05de1b3c1fe87531046138c14a821106823a2c0b190a90881111611384930a2e15aa220c90f1889089e11385531d62368c0808eb709de110475783f303421f4a113c4410ac6111466181591d6a368c08084411d5e3adc0d08805176203bc2c48eab07fa29bc113849f09d62be2113c0ef1d5e11a42398c45011a4da4324933325e606bc12589eb1fe63e8c113449f834204042a48835106e1dfc40f87670252017c02b933b093e311421393688b13068408083e708de13d42a48835106e1dfc40f83010252311402b936b26d111166d184411d5e3adc0d085891d5611bc27a84448b133ad46d184db1d623adc0d0816102223e4c0bf92d3223a2be42758871235e1df4181878702e60d4c1bb8e9c888b473c43844418aba155c7588eb50882136475344418aae111429344079bf21f542b385691b4604046fc87ed1d6a3adc2038bb111ee021c74d4407a56e37e43f68da3080e3adc22084af0b121d243718eaa8b1337e406a93691889110622084690b121d2438a8eab090231122c4c101027e035462285891d5613d459d80112401201662b8181010e10d48fc80a28f9b4d5c3e647ed9d6a05ec6d147d59d6e065c6d147cd89fe0cf218bc15f01de330c6d1817f1d6a154c0e5809128564e4422b8027062e02c23d8c7b118a63b5c2388ece8f631ec4625846f18991ec62398ecc8e03130496d46fb936e267c4ca8c3d1355027604e856c8dc7426c29246e1812215642a9850d00321244387808e8da712441a846b38cce19847f9465b8cb63fba357cfe5037212b609c8566850721fc25682828d070134879466d96ce503a2f8c8fd0be1192e1b680908a27187c16787bb1076144a18fc61d10990bc61788643067e4edc18f86b30fd61f522f9c2cf14190d461a8808e8be3190c30f82410b0a0b3c42e8927072219c41ca821d07ea052c35743098dbe1bbc36482ef067e192c7fe86fb0be217cc807889f0f9e21f426a83088c971b7c448888b112e1f5c7b8874706723dfc0cd8f968c830cfc36490a1072217c43f6462182721592102d13f040a033a2f1c5590aa204e22e0c717100915363d889408a27249c1e5c1df12790d460488b5700310cb6525910f14990c0606c84710795040e09c810303720a7c09c8103060244c484a92392166153c37a832309f21ae42e0895b0cae2394835832d20a60b8c552857d15e10cb61c28e5506f20cb41a8430183720a7c89890952166153c8ac86f520d613e418090530a261a92180c3851caa0abc5174103860204e429685e30a9a27cc081829e860318844ad8621027242cc2a785370b820c0472188f10dc621ea310c1390bc7456421c45c182ba22149928c290a550c061c4830112b5144e06680c7004e025468244f998be2522232cf111c32066c6ab43878c4e188454e42ff8c660bfa0fcc97103f228ca1adc62d0bc61a321a2c2f1125d081604a82b083170a7c4b38183a74625d209cc539013a155410291310272490c0c1818b251e12bc1a1c01912de09164d4897d132629444ce418b813a081409c81830aaa490c296818b013a081409c818300320d0c048418b916626cc457829f12fa09144b741838aaa31aa09cc2050272062c0c1928f0a5a26744d9823f12f9060e0c58139013a08142aa830b22a647440c1430b8872256a0c5c139013a1554102913120a625bc0c5928f095e3fdc185812312b626a44ce89930c9607fc1e484c70a821b82185c6a512b5062e09c8205013a1554829896f2262124c296818b0872454c9dd8183830604da0c5c95d12ae256432084f8830714dca094139813a155410291310a5a0d1429b93bb08460f84185835b0982195c191906b10f61adc1c2852b0c2643ec09c888f13ba094c2328182827345bc09b8139031601ec01482d9041635ba1adc5550a6e504c9dd941b026e1adc44789dd13e24bc44e5430ba2624eec829830b0982195c191887b0d6e0d6c28989dc8307060c1c38b988a27270c4f389d7139e27c4827884905150d6e9dd892d111d0c2e7fb93bb2262124ca0981370d4a0c2c4f8425386b6094c289446586ee1b4c1bc430b86160a7a1c3c4ef09da219c68e4345813a15548a982048617270c4e084f8840b0c2c10289b286170c2c047809d0aaa19b2185c205136608144f8830b013a155429b84c90b82223a185c30b040a02742aa89f1159a))) (q (q (ReplayFast.packedGroup 6 0x1a403588d3245a186c364889310760a3445e82c1225623521b8c4f305ce232c45a8065003a3f0c45d82cf06e11846025804d036613cc17388cb116a019400e8069154a3f0c45d82ed059e0ebc2aa80a08a772dcc0cf8b4c89e701340c8806700ca012c0e586a485cf1844033806509e6229c17344f38c2213cc29d86f5116a019c0328051009a072c2af850d011d0b9e30884f30a761bd445a806700ca0144026806900d618a42ae84af0a1a023c46388d505ce17c2314c61109e614ec37a88b500a2012c71e8291118a023c31481748c2313dc02586108c9f14cc45a44f389e622d49478051009638f439a906b0bea184602686a511a113ce45a928f00a2012c71e873520d613cc2fac38100d914ee2fa864f0a7622d4033806500a2012c0e580191c7a4a3c30889188c9f14ec033806500a2012c2fa81cb1c7a246430883810c9b1cd4835461180ca22d403381cb00a2012c026808f0a1a15742af82908beb14ec025804d0bea06cc46945f580960134352453b916a19340328067039618bc29d87370bea284c308848c8a77007445a80650a7602ac32680670396284c431464d8a7222d4048809b27e518a645a8051009a1b822fac5391f2117c6028804d1eae2acc79e45e39ace067c63642c186fe0b022e7ce710b5f0cd47614589866a39ea160c2c11d321f422c2c7311e5d142e16488e889ff0144025804d1aba11cc60444f7809601340d944f380ce01940e544df8c9e1be2258c629120a25ba13ec27d18e10e0e65d8f8f0336064c6d7429385ca27fc05042578bb228820dbc33f035105b612b816d251e00820b6c4b102da06dc1c1913105ee25bc14989a887071cd401041b7896200840b68383036e06f46398a0d144a13dc1ca9067209d06de06281b6896300e45038a7d096200644be44b1807232f42858a31150e19343e0897c82db12c40b6873526bd12c601c816d0706137c2798a0705e6179c84787e7112e12c427bc52d016513ce1c1816d058a13cc9478a4689e70b1426f8383007228c4a108a3689bf0e0c12b84df058a295a26fc257144902ce39a80b284af095c0b6c16d053d118e16289648717118c5224243859225ba0b6c669004205b43998e4882db19a429c8020816712bc7f2906b226205b2010c29f0042198c1c584df01661c5c12140b3859202ca121c0031fca0bdc4b740b38c361bcc323824309e63ff434d869f0cda503c05987e31076210c146840f203513ce12186470de6224c44587c510763e842d7828d12fe02cc2498e8289bf3ddc17b89b28883026c6c0833c87c3253c220438b80721c5c0018fe505ee25f2166c05108460f820d4c4df138e13dc0d48a751f8e29dc1c58a01059a25d42798a6b273e297c1e083b30a623c9a27bc1a9211113ce0d48a75059a43b20d4c4df03510e2e2a1854514ca3e2453041a991f206a421184f2835306a452e89c712ea05a437a8377059a1c1453b8f791dde15141c58a610e4208ec52144f3835229744e3897502d21bd41bb82cd0e0a13cc29991310fce29b444b818d251e138c53283e114c2150467244f38352456c52e44e3883e0d6432c887521bd11763f188a108b9137e0488974859b25d42718a75269a222c00184df0599138e27189750122271c7e38a77037e13cc26fc9750122271c2a1900909bd13ce29c8a011c66157c9748f5319e6137479392b727b60eea271c9750a624adc52f42bd8c86187c1678241265a161443582bc89bf25d404889c711f2151453085e31f0d0ba621882e889a736940d08d38893f381c6d981971dbd113e11082250cdd11164e393a31375110617280a0886f353c0c98e0e885f196c2829158885b190c2f89034801316440048594885305ec9bc4227820a089c09a441b87ce4cda204c8fb0eee216a203d26323c50f46247869c868b04040b843179d0e1b8a14ac14d07ee4cda142c10524b5089e28284ff0d21041e06a8d290af102e607688b0814302e40ba80a11a6e02e40838eb102ae013409a80291d1d041e0508d37020e330c96180b902e907f62048f66820f02e426d8eb4817302e475885530a9e3abc0508d37246a330c0838c45083637e407187d5028a07143cb90b50a9e3abc2a98df9014234dc0268423085a14dc18e8d32820f37e475b8da3028a05dc5eb40b9814234dc02685170272155c75b80b909d613b475592c3014234dc6d18eaf07e63adc0a98517198600cc0a48107176203bc3628327188a10bc23981a323c61d943a78211206250aa083c033014234dc6d18eb71d5e054c62b817d020e06440e481ab064e311423991e326ea1d94753874f042240c2083c0a1236a34da05cc227014234dc02685170272155c05c81071b462ec475783f31d6e028469b81530a2e330c0a484df2856134c0fe8c4501d206ac0e541fd81fe021c23981a3151220a49b881fd084e10a421b87650ec64e043f987730f0e3aac545816f068a0f4205ccda3014234dc02685170272155c7578eb70d8a311421784730112068c05c8765105a041c66181490be9089e0508d37009a145c09c85571d5e0fcc75b822701de1b141938c45085e11cc6d180890346206405c84270eca163c058802324b6330c18b803302923a2c74e82851c8e1d3a113c44f020f028491a8d368143048c1138df9080e1f540508eaf0a9e3adc75884ef0272012c34181b3118d) (ReplayFast.packedGroup 6 0xf762b8856f044a0fdc2e943ad845201921abc5031656012402b805f07d6202a0a6c0e301c22cb458a82290581017e2b9857109d6140c59583eb079d01762ae8b2c80af015c586813f1602051457f814b16420534597813b044d015e02b805f0ae62c2c02e8b21029e051c0a08b2f15fe2c048b792c3166606440d584eb0a062bdc595833988ea101a02ec05d15fe0d2409e8b0102922cbc04d842f065706b4593405d80be15cc2b8805d10060cac58092c31f5a13ac04d8311079e19ec595432b82862cbc2af8b3680bb01743d092cf05e315d42b783030636079c58742eda12e0bb2169cec9034a3122168cc5b059b0b340d181a118090b3660c81a51a0507061d68ee2830707044d98839030626d214ec5450a8226820c1c1c11366060c0e08fab0a5a12dc898899308220a744d286450d8e0b342e191ed157a34c4449896f12ce42641bf863918de0ddc21f42cd9326187453991ec853b15fc365850a83833f1c0e08993030614e422c89a50ade26d437884110c8a18741d9823d087a02640b5938b12ce228431e883b108619c411d8ebe848f05ac4b3423d8b7220320e0cfc703821c2c368809b0d86264c2088645030618740d489a5136a0ecc378816b2716259c450889f114a204435387cf0e8e10f411d809907b9070629c8993030607047e389b48383104430e816b2716259c45093e506ae20ec0d4897d288637bc94382d105a6091c0e089a9250a05d44ce41c1a716227c3eb85a10dbe400c19c82f10c16080409f85cd0389062e25b8174830712544c9416b82d616e43f5416b82d6267436e81c11366190c36f900f114220ec45987bb113a3e04216897d059a060a0b5c44104ba19a411e85a120b2228444e88a50f76213c41d8f810e8e16a4216816b136632b44be84f3031505ae11e9059113a1d0c0b586fd0a5a3e244c9423d82d611042e18993231e26a20b5c25d0c8619a4378832b12de0b940b5823d0c3e0b3c3e2883b053a405c236847316323e2a195c2cf0656256c38f88a1107637bc94f898886570cac32185bd12f9110630f82cf0882237a327d1db03cd18a60808ef08c431dd4007905a8c274e2c957889c8c23155c09c409da3824ba404e460f896e33521eec33f187d0d964b893cc859b1c3c25b8b56817f02fc7e38a8c817f183c05f8a7f09d61994921872913961b9c2a0917d059a3cf205fc4eb0cca1ca437392431c92040c20b855706ca1f0c1ee80bf257d183e8588a808be306ac25145b5a7ca16d41a4809127aa17c43078a7725d22382307c5b5000517c60018e07037e27ca2dad3e510ee06a2196c66905920cb221fc83b1022187421f867101320b0c8c045ab84aa1c822c2c8b9127d155636494328a5313240ba852b0a9e32e2285ccad22e513fe307860901da185227bc157058113ce1b688ad1f7612de2aa85590aa2128a220c5b910d5007600e8440895b0074256409d803a0272255c01d0d5d128e00e8620884700745a1435b803a0d6a081c01d020504e600e8138882f007421143b7803a34ba1b9c01d14750dc600e87da86c30074538432b803a12aa17cc01d265d0b6e00e82da85bb007416e42eb803a1c4a173c01d1b0d0b7e00e91b0858f00741db42c1803a2c0a148c01d26b10a3600e8902850f00747f44277803a0a1a12bc01d1c85094e00e8e8e83f300746ce4165803a05920ddc01d0a51030600e8e408153007471f4081803a4652036c01d1ab101ae00e85aa80d300746954067803a41da032c01d1a4d014600e8868809f007420b404d803a3482017c01d005d012e00e8080803f1cd40258419003d012e0258657283d012e00e82f906c2195c318925d154a0d9c35d897103f2184c97b8257065608bc17184b725721284346401f8cae18c4158835f20d5007600f88b509e6013c46380910096014400e848b121a0b9c48e806700ca01a4036836d1fd60bac2858c2e803f007c45a809100ce012c028801d0916013c026806d00d60db4129406b809e41e2033c04b00a20074245804f09e622d4033806500d201ac05480c1011e231c46288d311aa193c816889d0e8649c2060c04f0376030449241bb8096014400e848b12250306054804f03720b1c279801d00a2012c06088d31192193c1e4827d03763ccc24a8537118506ee00e8051009613fc2778584818322d4027804b00a20074245803900d902a60258051003a122c17388b509e6232c060804f80a2013428684f3009e02a4462801d116a0144025929f0522230c2a8853104f902a600e82de809f1a0c27b80418aa605d200ec01d003f13cc468401d837622d4033806500a2013400e855d0aae158428686d30395007627988b500a20074025804d003e3fd42aa854f0366143446386770be2389427786b4803f284c45a801d091a235c03282c11f92128c054828d003e0de413b84f305ce013c020804b06e213dc6b788cb1182234c75c88bc86e313dc1c4401f809601341b981b300ce007c2da811b06e116d627982e7119622d4032801d00d248a47e182ed11760b3c1d74373851a22d4033801f023a024416083730c7a0dc424682771fae1d621b8c2c1116a00747fa870911e10b0645a85b50976114c97c428d809601340d9849309e60b9c0338065003e01a4308811d117e0a341b882c105d90dc61b882c1a332155449d428d89e60b9c465806700ca)) (q (ReplayFast.packedGroup 6 0x75e2788bcc826f13bc59940c98ef6002458086371665006e01b801b1615016e3ff87fd00122c0402280570ae215bc1fe8a6f0422018c06c80e515ee2c54789805b166901ee0048b0107de0fb41f88b2f165a2cd40b080f703fa0dc4038cb1100cf0cd4590401b8fee002458080450aea15cc080873b0112021c57b8af30c9206bc5934009803613cc00d80091652137459784e10aa62cc200dcb0b00122ca40338b2f0036137457f401b80360d1c96184eb166600245948067165e0fbc00d8191161a00dc02b85750ae615bc02180d51f5a0c0c04d833916561424283867b0b2a0c445878b21043a193a033cb3300ce2c2c58692c315fe05dc00d819100122ca402b807116560f642348107068d01c602b85730ae20f942708b310a9e2cb4892846f261a1e52033c01b03220024594857109d6140c5998b2b07ca03243f988350a922cac237805f965a00ee2ad8b368037017c5864009803645bc0048b2d00ce2c542b8856f00f6054c8da914f007620f43d28071166a088c1fa866b0ba101c6011802900562bfc0388b2105ce08840f381fb161d00ee00d807b229e008c014802b236a054c585916f15fe1dd409b8b3500e22c8417381fb161e4c9c01d817f15e64e4c5984071899a4d6c03886990dd6128209bc01b00f646d48b78aff0066019c58a8009165a03941118357165e04b626d8b310ab22cda03dcb0b003645bc57f8067162a2c3403d877508420e3c1818349164101ee00d8009165a15cc403807b22b213ac2818b33239a2caa03dc01b22de0f5200dcb3316160024596801b165e0fcc0c8807b165604b40d58af708e650b440c412d8012006c251407b80122cb400d8b2f07e606440338b1501ca15cc23784ed080e17c457b401b9616110400d8089068d006e07f832b161a05dc019819100122cb402b85750ae644943ca873b00920e94595400980122cbc00d855d1619006e00d805fa2de2c2c5998aff032e10144ad401b8882064403d8b2b0092019c58a80e100122cbc0ab8057006610140e287950fbe1db4599801b026a08dc0158b0b1082021c579401b82ae15cc2b884eb00be0f3c1e98b3500c211d41158af7162208b400d407b80122cbc281891a801310040338b1507ba2c3403d812d001204dc0aa83c2832b065c4ad41518ae615c41f48718826f2c348b78aff080a012c0768b0b032a2bda096c03300622bfc579815101e6012a004c009166a0fdc0338b150446064403d83dd161a03842008057089a2cac1ce8137025a012c0768af700861d2c14a838f075a1e84178413780ae4b0c9c28aff15ee1014021933680130f745868067162a10f409b8b1103b22cac004844d0442086c5908b0f03aa24cc14d81d6801315c40198035126210fc57f8b0f0b6200b400481fa889b012407080570ae615c43a087df079e13b4599443f806a00c4587903b15e507661ce847f24a2076209bc215026d10f60c88067162a0f7458680e100ae01841f48b2b073a11fc92881d9162208ac3d5876d0f421e540e2838f080a0bc60488b2105e22bfa0ecd2c70b66076423d82b0845715d42b8843c80f7019c58a83dd161a01ec1158b3504720f0a21ec20105320d1a115c21107ee04dc588822b07870e3c59041378322038402b8137068f2bdc0d88b26826f011c2ba8571053208043b687ad0e821d9400080b680f7084403d807707ba2c342008067162a15d42b98131026e45bc585802301f6042c2758aff078600cc59082df19962cd458883f7008e0d1c3548af701121cea1eec40100ce2c5402b85750ae6054c6f680f704222c2c19591b5229e45bc275802301f6042c57f803307862c8416f8ccb166a2c441fb8047068e2bdc06b808911350d1e2ba84e9068e2caa1e1caff004608442b8856f07862cd411981fd161e2c441829221052e0a640638af687872bfc01184eb080215cc2b883f707ba214c42a87df0f420f3c26d81e716562cc458784cb089a0f0a033c067080210f4590843f161a054c6f6806b042208bc59a8b0f0aba2cbc1ee88550f42079c279caff0d822c9a21fc067087a2c8421f92c315fe10142798b2f09ee08441178b0b161e4c9c3bb81e689e710fc961850a887f019c279815709ee01ac108822f166a10fc587443d846a10f2285caff037a0eb628b83ac89e7019c20084f3037a0f52279c4eb01f2015c0a882f900d6012c5908b35042208bc587843f165e11b61fb85bb07b9110691a8afe880b05dc58543d595fe2cbc1d6c4db02722cc2033c3ad00ce128a0cac19512b508de2ba8573026a04dc07d81910e76482a033c3ad161a45545908b2d02ae100c1ea8b35046e3c4c0338af701e22bcc290857309d6140c5998b2b1d521dac8e643d582ae038c02b85750ae608941fa83d5161e08bc0258d9b01e22bdc57980430062494c042835714561cea1eac225006a0d5c9618b0b15fe079c3bb88aa875b45545908405165e100c1468065075a2cd41ea822f161e10fc1959158887f00d42b8856f00be0d5c02d8808880b03d40a9915516422cb402b85750ae20fcc2028f3f00962c441088237045e011c59a8b0f07ba00d442988330ff2018c3b6862501b208045798af7052e02340d580c6880b15cc20283f9166a2cac1ee88530fbe4b64599443d880203e401e41e58f4242d42b783b927022bcc21381e483cf15d42b7830503cd) (q (ReplayFast.packedGroup 6 0x2c0422883b905fa2cac5868b0b07d20f4402c4017802e2c3c0308017161e006c594800916022c8402b8b35241a164401683a1062a24cc19e829b00cd015e038805708d9018e906802b04dd018618d92ce802f006c59480010802005c10d821d162a2c8407c82f8802f01c400080091602015c0308b3507ee11b459080170f362cdc2b08b0d11ee2cca00bc01700362ca4000840100122c0402280570ea21f8406882f916290186000801b1652002458080611642018c58680f702b237cc033406380e2005c000801b16520024580804500ae036c0a88b2b066a0764588406180e2005c00d8b29000210040048b01008a015c0ad8371050e01ac58680d1162a08ac0c38151038a2cac0f28796802f006c594800100662bfc01a8b0f00622bcc00b8b2f08a215c4498800916020ee47088b2b0a2213c448f401781e610040ae82750095000600d8b290ae200045978403002e00cc4988aff02ba09a402fc6eb0a41005e02f8b0d165a00245808b0b0202064c00b8af70112018200bc05f161a00245808b0b03262cb4071801b1652015c2fc85ff002e020c0438af301ce018c03d8787015a10a489284eb0f2a1ea40648b2b224e2ccc234854b254205ca064cb2d00be2c3402b91250f2a1f7c071801b16520004597840300122c0402285730ae20f9c20d83cd042208b423490a9162a4bcc0b182af055618aa056c01b015a2ca203dc05f161a005c041808715e6039c03180091602064c59680570f2e4492031c01b01922ca200bc05f161a002458081930202006c59480450aea15cc00b878b00c62bcc073808d00f603260bd80ada7222cc203dc05f161a002458081930689018e0bc817080bf006c5948001165e100c59680091602011402b85750ae60584585810100be2bcc01880df010e1cf439d875700f62bdc074804b0422018c3a58aff07ce4e6ca168b2a80f700245808101033e0182031c5730aea00245808b0b0202017c5798031008a021c39e8b2d01be006c5948001165e100c02b807704221d2c05683f51669017e0008b2f02c2006c594840301de0a4402f8aff024207bc0f9826905be49e202fc01b1652000459785531662100c1488b0b00c605fc00d8b2900022cbc2018b2d00122c0402b8b33034221c402f94050f062cac57b87e9073a4b4c2a4846926da4bcc7f984fd0a021acc2ed820307ad018e0b0801b1652100c9d8405f8ae615c46034001800200245808b0b03422cca000c009160200040808b0a80032cb402f8b0d025a2bfc0ac83f300362ca40048b01008a015c0318af701d201c4037807b0f021dec000880700b22c2c595808720624b4c579821102424c740f98277162901ee0ac801b1652002458080450aea15cc037877d0f021cf4403803500620164587807b15e5018e596805f161a04b457f815907e6006c59480091602018c030803500622c3c57980ef00e201bc3c0830100f707bc1fc8b2a80e3002409b8b0080c3036400d8b2900122c0402280570aea15cc39e80610efa11a42388129165613ac893406381122c2a030c5750ae6365a02fc1bd0a2e128a02cc5730ae213c41e7401b8ae615bc00d8059165e0fbc26e83b515fe109c26c8b3100be2cb42188af305fa04e202fc059165e136402ec6111661016e994848f03ad016602c8aff09c22cc42a88b3680b3006c02b85730ade057402c8b3507e20ed4213805b161a0174590803b165a10c40718af30236470413485230052008c181831b04ba02ac8598b0f0fba01dc375820b1621017602c8b35044a016c586856f0ae6006c1f883b5084e057401b8009160201142ba811b110a2c2c07d805d165a10c42cd8af30e7a4da40448af680bb153c292405b8ade15cc00d8059166a0fc41da842705fa2bcc218805c80b3017c02d8b2b0ade15cc00d8059076a109c0ae8009160210c457982fd161a2c2c9b4819315ee228c992405b82ba485c134405980c20fb41f28b2d1656016403d8b0c80b3002458081fb02ba01ac58a805915ee16b41e1405982ba01ac58a840b00122c0403885750ae203cc579805916220a642a6820080b316cc02c84b308ed016690a802d258d006e0048b010fee1ffc3b0877900362c3402c83e307de0fb41f883e5165e2cb459a8b2b00b62c540318aff015a03b40798af715e606644a09371052e0a64234894b162102b60048b0102ba01c61438f6700e1019e19a8b1080c70024580840511f60c0c19f93491641016e02c83f1166a0fb459683ef165e01ac0ae8aff09c2153c598405980362c340048b0101922cbc02c8aff02ba016c07080e3029a2c545968b1106e6019a02dc05915fe00dc3ff80c9165e0024580804500ae018c02d8b1504420854111821b16422c4459a8b0f19520c6c976405b80122c0402280570ffe00dc031821101922cbc02c8aff02ba1fd41608b2d00b62bdc6cd840b166a448410f8b11161e0aac7e6405b81922cbc02c8aff02ba006c58687fb0eb61fdc3ef8037015a2cac02d80f115e60cec58540ad8ae615c4056405980362c340648b2f0fea1e5c02c8236815b11c41e6405980362c343ff87790ffa1e9c0048b0100b2038406d80e3162a2bcc596840506e623ec2708b2106062cc40f38453015a2c3a11bc00916024cd4585422d8442088c590938f166908ae0048b0103f7064c58540c98fee006c58680c91615) (ReplayFast.packedGroup 6 0x3f346c5821b234614546ec83e912962bd2020c17d10e200de2778dd6804f02140698111013212a4246817d01fa04f40198045042a0a6419a888102be009c4a087650ed21d8c3d1874f0f9242d442b8d8b04da098c0e7821300ba470c16a873d07621b3424c841322bd009e0be8015834a375a008c6d525e5002697681ca8003004400080711c250006008800118b2036400a4001802203440008f0100123364013808d09b63c149c890ea804f00445e280df002b3bec0008f01001202b2008cdbb00023c040088ef907d201040308d5080230004780800919b2004426d8f0521d601046a89381084e115c5e28f071b7603f40d0939b215a01ba008c001008239fa000c0411aa2002466c813d167200040088e1300e200540138037038a1e543cb877b0ee221c447d84eb098e1b3c1778341255a3b0c3e5938f060e087c78440378012004472940278022002472980150022384c03880411aa2002466c813d006601140e293370f2a009c3bd8efb10e2153c2758f071e0a13d42708ef912363bca013c0150022384c03880411aa2002466c813d07ce0fd41f68ef91e123bcc1ce8027038a1e543bd887109d6018a013c011001207849a782d6802b03bc008c0411aa23c1c00881a11b7500462a9800909ce00540b081c9001233642a98f0509c23bcc201804b04223c1c2ae8efb0082354407e813d1b76004418b8ef8802b00544ad401187ce2cec23784f50022480440040158aa605840048fc50a1d00266dd80411aa200240d08f06801301046a88101002a019c77d80090aba01046a8807b1e0100260048f01002a019c02c4009802a019c77d80570efa1e1c0138c590012136477940098082354408080671df600245e28087006e3c140c08170806f019c77d85570029009e0208d51020200540338efb01ee0564044803700aa034c06b8bc51d3a01ac0288ef30802114446b804b236e0a040138c6f077901460338efb002a05640358f090efa01046a880e71ce2016c77c83fb00a216ba02dc5a300b5039e00a80671df603dc0ac80411aa2011479f822907f63be41cc805b0e7a16840e68209055a0a8c31184e4806f02240208d5102861e043b3877d020200540338efb01ee05640229311052e039c74e806b1e12468c727822f009610041fd8ef31df200dc1cc805b02561cf42d08e71039a0822073c0411aa2050c3b3801500ce3bec07b8159008a4cfc73881fd1e120fdc11191a3262a49bc7278ef303e22f12033c01500ce154c03380db910a149203dce7f00dd019e78083f3008235446dd80619e0e017e0d08628802b12b40ae80411aa2384c783819b00e20054275811b04d200ac07d8dbb0a024b7c21493791df21e047828113100e153c9a78efb1de611bc8cf40159e0e12b4709807102ba01046a88e130336046c134802b004603ec6dd805f1df21d2427a806102264b7c7828ff50f024d3c77d8807002a3bca02fc3fd00be5112031c0411aa24e3c7e885ce8083036c78083a50082384c03880db1e0203cc07381570192018c7838ef9009201ec77d83e7258604d40338cd91b7600ac0e2879d0066041c3ca879b084e4cdc62c87df103e0c7410884a51de60e6421883cd178a172c854840b1e1101ee0208e1300e2036c78080f30a9e019c03d40f3808203be70980f91e0d01ee07380c90082384c0e287950f0a4b0c03d40db8082145c256407181b601c45e240c98082384c0778cd9028a03242b585031df23bec2758f0701ce03cc07cc1971b75039e02080e681e70f9c03180411c2644943ce8795084e1f7c8cf937b1de60e5c18e40ef819201042b5850504d1032602084ad0a9e05d2033c1570082384c0a581451d86089c66c4063a46a010472980631c263c1c0ca8dba80c706440208e13246a33640a284691ca6019c03181c50f2a1e14064807b99b236ec07f80411ca63c142708ef302e2020c04388d71789019e02084691e0e3bec2b5846f01e5018e07080db01aa3a745e28c5926d24bcc2238455054d0106142807b19b201046dd910701de2e72020cf071b7601045e286c518b2068c07c895a8083010403d84eb1e02048477d83f31e0e33646dd90eb029200cc06f813726fa109c9c08ef9009211bc07c812d103a1294078866900ce018c0b38e4f24263c2209bc75b025b010478081211df60fcc03d84eb19b20524416851a8243155c0ba807ba36a010478381ab035a4b0c780807b0aae048203dc07b19b104866dd8cd901fe3c0462c81911df60fcc06c847323c620643b284270ee60484048899321d64e0424541218606459400c8d848083010407cc1ad1ddd0106020915881e70f6477c40f1a3aa01dc7e740639d8608740318e4e81cf48d472940c98a9e04e2056ccd90aae01ee26d8f0480e3038c07080d51df63a7462c9369266618fc22382730daa0a9c97940639d86085c11082251ce23a740318f0880cf336401a81df1d86439c194821d264e22a48a6406182f636ea02ec1cf006a085402380d700ba42ac3e392450f461eb410985c70401017610f80d7053242ac16a40598aba3bea02bc5571e0900ee0a4803307e6450200dc42716ed005e11985911fbe4832004c45126d1000600b8b2f00122bfc00084db00b90026004801780760002004c00100362ca4597800915e6005c59893130056496c09c400980e2000400d8b290012))))) (q (q (q (ReplayFast.packedGroup 6 0x508c4d891ad13223e1c26286cb0d4501ee04d94230e1901c617280a100d725bc121846280cf033432c861480c71bcc71440618aee0e2a02fc2f70be9017607080a080b7186c1c340598a9e184202bc14f02cd013e02782c680ab0a340358562806b0ad4254402b83062622010c62d10ea3ed200ac015275e4da200ac015004200ac04880551b0620fc18c8dad00ae392c6858035071e367c07583351b220aa47df8b8706d61bac19192c8806b016c01a4057804236f202ac02b004206bc6de402b802a4324015403b85563e32015c03b0042005441f802b063236b46c1838f1b3e03ac15580c7004a304a01dc021002a20fc01583191b5a45bc441402b802a047c08480148043005402b883f160a015c133803b002a00840158e8700aa017c8b7805900c60e3202ac057007600548b7805900c63fda015c6090c0e00ac02a805b85ee0d4202ac6070c1200ac02b8015107e0244189809b0c0a01542b287b70911015602b803b0362181c304802b0902219420a402b80ae005441f80910642016c01d81b100b2050408080450322018401a80ed09d604a403180cb066a020c015402180ae099c41f803b002a008402a8191012206c4190805900b60114080814100c203b401a84eb0252018c0658083012a024c19a802b80ba019c1d78c67005500d62fa83508057087401a877d0f0242d43a883e300e2130c213826d005501c633a841480cf19e45c3406180ae00ec0d88059002a017c2b2835104d21bac03187bf00c1018e15b8061866a017202fc5650ad21c8c13440558076015c01082b9002a036c2b2402b871e2e5a010c03b00ae099c010805f107e00540308269005645bc02c8141008a372c6898469089615a42be8389071a0c845ab835f055e165c02d87390566319c722841d006a19a4865831d18e900ae39185688043344c02b883f0076005404881b10642016402d8141043a00ac0b680b324520082015c057002a20fc048832100b600d401d81b100b20404022831301360644689835109d604a43c0877b00c6372c2b2815d0f6e046c015831d18ea1d44929805480c71b541af91e880c3159402fc483112a13fc36a405780760054074815921a900ee00a923500be3bac787803b102901560718b968077005407481590396024404d83130076056407481cb0abe015419e86eb00c2031402b820e80c3056402a833d0dd6143492d802b00524f2c1ed405f9e1e005402f809b00c203a40ac806722ca28e46a680450202018c188831b1f9e15842af819100323bf4275850d028604a493e87810ef6366492d859d23ba4bdc8eb802b077e084474b8b9f263a1f845ec406380c60182033c01500c2017c18c8063806e21e2030c061002a018c91a805880c7048c0da4061802a017c41f831904ce45bc2bd405f802a017c7d6834918f602442be826680bf00540ac80e9143d01764188de680b7378c0bc8ba080b32dc40bc8d1e80af00a492d40558d6e1a8200ac48d002a06bc651403b812200ec8b28018802b3dd424680e9002a00dc02b805519ce15846524057990a05f45b84055891a072c0b0846b00a30fcc02f403b812200641a883c5154a0bdc12d4015992e00545c1402781d222c200ac111013205f400a8027194500de07481ab2145009e24681af00a9005600a8111013212340be845f00ae009c0208d0b00764dc401b846b0aba016a01bc17d02220264246802700ae0104685803702fa044404c848d004e015c0208d0b02be12a442b8d8b08be034c00a88710f02468c93e8dd8808306b4078403782fa00da01dc17d0222026401380150eca1dfc43884eb007600dc235403b8222026424691c900b23f3a013c1110132123402b845f002a05f4440803b25d6342c02880270eca1dfc020887108d613ac02cc55f0da5009e088809900ae12340288f75012205f4440803b25d6342c19a8d9108be02140698015016e4dc414b8ad5040e009c1148d9e80a305f404c81111102123402b803b25d6342c19a8d9108be02140698015017a072c0b0846b00821d9405b805d052e15841069131071901060be83351b22034c021801501320444019877f214e21c43428050807702640888881028e1234254845f010a034c021801502fa00cc07a80f7197e339c0e4804100b236441998299236a2504275876500761d3c23583e70a062bd202cc111013205f4254804119ce051c22f80d300860054019805d0eca1d843a78a5300b24c741f38dd91a1611ac57a85031fa1017604c845f26e2016e56a8dd680b3051c0698043002a05f404c811100661dfc3a78a5310e20f9c028c0511bb1015e04c8c8a802b0264088805708be034c00a40578322044404c817d00ab123407480bd03963f3c0a988811a160cd46c88e63194500560c8817d02220264246845f002a11ac2ae8f75034a2b5468580f1236a140c21788810916026c4094015822202640be845f010a010c2468055032200ec00a8d0a8077044404c848d017a4f6c0a4817d0066054c07881311bda4f34440802b19ce32fc11081670076376485a84dd1b860eec906842704da362a02ac4eb0322049c8da8d0a802b0264088817d002a117a028caf509d63f42020c48d0442086c440923f1b15009e0888099091a05f42ae846b002a05f40138d91010a034c04c813d022201043c0877b0ece02dc9b8829708d2) (ReplayFast.packedGroup 6 0x1a9413840ab8c921a9429e407f8a5a0214334807f11e2192425a80ab0d4a01dc2f78df7069a04ca03fd1c104d2026c37582a480fb1324295929f02ea19a40158139218e1474306860700b212dc7c2800909d606cc9b4804100f201f4048809b018245e4152407d82ea19a429c852d0b8213247c2929f016501e66208ea31ebe2df4734404183663e5438d402b899214ac21286070cd205d402c84b70a7217047c28009253e154c90289450a1a0b8481c901300fa01fc020826b00560b8403f807d069e01e4264852b0c0e19a44a292050a1a404c81c91cb02ea10942c7852d082e0244069802f24b62eac0ed844905d9034e03f807d069e06441f184c9240a13ac01480fb041604b416180d315760eac68792711752222c24a8f7127162b0a096cc411ebe028472b804518ae26fc12640418b1e016425b852d010a4f345d5867f18823a8c04e925b034200a4192800104160c6406940098cd24a7c264812d22de05d42968539096e01647c2852b0b8210940428041229e054c2c793cd02162eac004809b001645e49ed85ec801305d429c84c91f0a170494f852d010a01040a980088083010494f812d02ea14b429c84c9096e3e142e0805922de02145588c2c80834a7c09681750a5a14e426484b71f0a1704042805922de04c40208c2d092a24245604041a53e05d4296853909923e142e08085121204b40ba84b7253e132429584250b1e45bc29685391f0a17040428059026201044ec84950cb90106096916f02ea14e425b805909923e1494f852d0b820214098852b084a163c0a993cd0aa613ac09b8917122a197424c849b06ea02845ff804108f208840a7936e826f151424a8bda82634a7c09681750a5a14e426484b71f0a1704042852b084a45bc48489d1152e151435e858f19550216334818302620212096c1750a7214b4334929f09923e142e0812d0167060c05981319a2a2632096c417025e0d2c212802f0c0e48d43348059096e4a7c048842302ca1bac9ab85091406179409c840d0b1e0d845d5823503d1018603080a0825706840d18c0a825336b4a148edc823f1a9408f412387e6492a090c229181d047e0d9895a820b04143e692c282371d6c9be41138122006434b83a8822306e4256410980960a1c51440f7827a03da076d0fb01da20bc033410180560a7a07ec9b3204a269207cc379000103de0228033220103d6307800081df0e143974075882e0072028c07502a615645ba816100ea15645f180750ab22fa403a85570ab201445ee4075838e03d40ac816101ee03e403a8bd902a62dc40288be480eb03e407a815900ea256c0bf80ef11622cfa077c15902fe2d7c1f980f51eea11cc07740f981ea05640b080f701f215845f340f982b2136c2b08b6881ef2f7c5b0817f12b503d607a816102b203dc0d08b6517ca136c5f040f781ea054c0ac816116a22dbc26d8b7081eb054c07a855916e903d60d0945081e71e4c97d82af0c662112077c53110310296052940b00134434052809103964f6c05e808100124f34074847901de03cc07a81a3195503d65fc817d169d03ce050822101ee1974074832701a232746108b890066051c0c48001194a0ddc1bd8553049e32ac6ea847307e6432c17486691756371c2f792130c720a3a078c1a303423042073c19f18ed029688680e70122072c07b93db017a020405280f116be05fc5bf40f18302062464940a581e2039c04885590abe072c07480d127b602f40408009279a03cc07a8181031210d44408c95006211cc021814f07e642bc9ee881b0442085c10e90b5196e32c4052825d258103d60788091279a00249ed80bd0102072c06880e901ce03cc23980430abe03d45ac8b6116b608840a78b530346478c46693d881eb039c0bf809127b602f4040855f09b62e02079c0f3167e05fc5a040f3830206245f640f1812215649ed80bd010244347ba40ef812215f2073c0910ab2072c07b80e927b602f4040800901ce443444088130ab23a1a073c31704f9036e60e81a51a1503662ac800081af1564655400981220022069cd730b123b82063c67f053d02de85984a281673ddc94f8084815b0b4c69d409f9ed226da04cc61912b5024e3258018811b040c2b440859316060c4d740838e6a507a03dc07b01361c34317871106da02140418093139206fc9148a05218629ec04f911d150628041e083b30a62387c8db8bce810b020c03d809b0e1a18bc303871106da48a404280ad011a0262056cfc714450266042808300f6026c386862f2186508c553809913dd0216041807b01361c3431786070e220db48619229010a282c7b58019153224ac4e6408581361c343038f6b00f6430c914911d010a286c500943a810b1c441b6807b0032020c04d870d0c5e447404c89e30ade090403d809f0e220db400c808301361c3431786170c0a430c914911d0132276c5048084813306fc0b485310fc902164ea853107660a8465a8bce8107024c03d809b0e1a18bc86192290e22020c8618a01223a0f04042807b2452444c50d4083859e020a049c71106da01ec00c809b232e1c32042c07b01361c34303871106da0214046cf6b0031021686192290be601ec04d870d0c5e1c44041c0a11ec63ab49e6841480f701ec0419229048e26d2041c71106da026c386862f12f648a44b28241223a268c2b790c3130e)) (q (ReplayFast.packedGroup 6 0x270c09782c513ae4ff44dd4131801227c2097c6570106273c313928f13ba131c363944b0dde1044898905313ce270c4308e6113762a940d4412d9bbe12dc6eb411780120dea07ecff7236615b204ec009013a496c04d85d681f3512c00040f59c9a3a341318bbc81df002407c40e3895e1964a258e5501dd034e0048377000103266e98cef02fa2f82030c2e500c1030670482fb1d7502ce2cc859f0bc24f7a057d2d51dc102ae2578e65272e38f202ac5690ac632e4614816100a9024e0c18092813300b44ce40098012502a035c2e500d6018a049c98d02d62582042c66905ca090c03140098006026439b829f0126002439b829f010a091a049c0930e6e0a7c05782cf010a005438f88a50e8e0e540df82468133024c39b829f015e0b3c05580c102d600540df87f10e3d024e39b829f015e026405584b7016600540608a7f1f12024c0b540c186da02440b540b38e6e021414f82470e6e0a7c05786df24e902be04c80ab0e0e021439b829f0c86281c1b681a912ce024400a81bf015e28442d5894f214102be2a287b881331cdc14f864325421cdc04280b3129e12dc14f80ab013202bc383823b0c021c8450880c108324a7c1588a190cc23f6450e40c18e6e12dc14f80ab013202bc04280b3129e1c1c11d8721142218043218a0d20be03042a2845d087614c412340c1810a1cdc059894f01561c1c11d8721096e0a7c04c80af141a28441a980150dbe094c80c88a1113a20ec7c0831f0b8640440f680910c6902ce39b84b7053e02ac04c80af010a190c05992a1084e239c471857f0c8617dc9db87eb10d60e541c8866f0ce2052c22783f501c612149ee86db20b2227c413929f14320f245fe853f098e0cd427d40b38e6e12dc14f80ab013202bc3838085016608ec2f393b7141a1874321886b0ce21c8482f40b38e6e0a7c25b80ab013202bc0428a0d0c3a190c8fa8355072a21ac0de866f0ce2170c2498a010aca0c7488240af8e0e190c120932d11fa0af428991f50f6a21ac48587e30859026639b829f0c8616f404c80850e6e0a7c23380ab0e0e190c25b86df25424edc2c1823b0bce21ac2e287210ce2198482f8419037502660428737053e0b3c4a780ab0e0e190c25b802d2542286411d86010e4228447ec8a1d0cc20ac420c8a0d0132060a055c737053e021412380850e6e0a7c25b80990156005436f9275193e281a055c4b7005a327c00c40998c860d4c36f82f3251600540ba8018810b1cdc25b9229053e1b7c042836f0132024400a81bf203222943a381b70725026601681a9133a221c4be4085805a1b7c39b84b7245206a431e829f0de211642c68085133a4e2c12889a4810b1cdc25b922903520a7c0488015037e1cfc3dc40098012006203ec02d003101ee4c685431531018e25b80a0802b00544ad806313e601ec03e89f1096e021431d8fdb0b6a111200ac95b01320052042c95b002a272c04280998a62273a042c95b00f601f44f884b700c627cc31d85b5057a26ea00ac07d13e200544e7863b00f612dc03189f312b616d44dd82bd13963f6c9d181a8802b018c4f9938b12b6109c03d807d13e212dc03189f30c86228444e883b1f0202149f2863d013206a44e588731252270c11d86010e4200544eb8a69063e37bc21d832505860e2415f408590761eec30e842700f601f44f884b700c627cc32189bb04b2021416789e504ca0f2c591409992b64f941b7824f035224e408b80f4810b20ec3dd895b010a109c03189f30c8626ec12c82cf206a09944ef858104bd0216031823d13e501f6334807b00c61c9203dc07d0352018c4f9807b13e224244ad407b8a7201ea03ed40b13e2256c181807d253e02bc04c811719ea01646758f7714d101f603189f30d92186c3218a632555018e4ad944b1f8e27c430d927711262244427806322a6275a031cfc713e21b1c89889e70ae200b44ee84c70516018c4e19053139501ce004811080834f6c05e85ec805b00b402c8174805b062c004802d005f1ba4191829e805b01f4016802f09464a442b4853900821474264852b0a5230a416d8f1327f1010628e84c903f23e141a585290c0e183402082dd0a0a1c0a017c02f001213240ba852b00e6154c28683ff00eb30a414f402f805a07240de9291253e132409781ad04ae3e1420b852b28162e7491a860d084a00bc03a835b19724bdc0f583b7012206dc07e407597fe0402016c02d0a8e0214251402d805a0024264852b0c0e183403a8153279a01fe349829e80eb1324016852b084a502c25185051fde01d4085807f06c60ddc064407f801201fc14f407d80120a7a016c009053e00b403e84a300fe02162a8817480ff4a3c1c684a30a3a147c16d852880fb4f6c039c1750aa60b82016c009053e01cc03e802d1ed618343038a0109924f6c05e89fd00fe157c349407f80ca27f2016c4c90ab2154c9ed80bd240a27f48a8802d0416116a03ec4c91f0e01cc2a993db05c101ce03984a3247208e428f92f7001201f47b58d55053d01f625180090aa201e634a829e80e7128c94f81750aa201e44ad807300023ab442f4079894605d42a88464805734ec6fe819b1d9100260048669253e13242758f8502ea105c29585c10a5a14e425b80590c0e1834212802b0272147428f90c700fa021403f8ac5238209a404d83a30dd64af4055807915ae) (q (ReplayFast.packedGroup 6 0x3dc44dd871f20b241340168a0f142a107c32f880f142e00fc25783590042286c23082a115320ecc2978f21096e3c6a01fc88b1ee226ec826871f20b200b45078a150cbe124c7f8841f11b6237450b80211436118454c83b30a5e161c550821f12c60fd444b8747112220940df9367072a03948658057022a00fa036cd6d1eba06846ed406b83161c0c08b404f8156013c055801f28961ca4306860506460b940369131005a2c4c95b81f9082e14ac293811709a20164081806b24b602f49ed91b3236e025c0b285e917560a7a055d44b20e603ba04cc09100f90236437812b01b501f60be807d136a098404680af04961bdc046897d00fa26d44c9809911b240b40d4889d0e8643a44d28c6f0bb202aa03ec0af017e02bca2590b1133a490c4ad8127011a01f414f80b3129a12ac8da80411ae631bc65640b38f1e0402057c099015e512c4b784eb22a644c412240af936a25bc490897c815739dc4d4408d81de064c4b3808d01de25f400184df09622f444c9408d92ce256c077897d097a2274001904d013101f60c980d280c30184121404f870a013a030c2c90cd201f400a8061011a057c47780ab06d606a2055c15f1462186c17986c7274901f603e8060811b19a40c9800080fb0244552807c80ef026c21740618cd202ba02dc99d00b6018401c808e80c3006402dc06113ba05ec03b8acf0e7e023402d84cf150101de03b80ab053d01de03089dd02f619a430d80770e7e2b3c299927703a2222c5238fa120e637c45404061819a01dc5578061016a2b3a030c0cd053e05ec0599073148e018455281ba81672a04066829f2896000403b8aaf13ba05ec0c5813d037e069c52386650f7a092c1cf8a9920562b1a03bc29f00b6038c5678077289602cc58940e380b6291c323817b0c362774144808d1501033606681bf13b903360558acf019a016c07140cd81562b3c06680e3816a2aba066ca4701562b3c0bd879f143218cc27184b71d0d02d64ee817b146a1c7a055c0ab01060c8c059c01f070902ae05f817a811b016c52389dd02f61b1c29992b71d0e01b454c84b722a6189c08186ff159e06f444b87470f3e43f450c86f7053d016e02d825700b60dfc56786df02f6095420f8721269a241c48488930bf60a7c4088ea1033618b450c8a9909ae2b1a02dc17b13ba2a0402d8acf1be21f9c44b944b01de1e340718a990a6a063202dc1690cce05ec20f8533237228643de871d19fa016c14f86430511020ea259099009f512c837804f01f241ac3958add00ee00644ce899112f625bc52889a6809f1934a25906f00ee013c0ae908b0106040a027d08b289641bc56e804f0aa604bc4764077a89641bc3958add00ee03e41a14077811a01dc041d3e701050236a25906f022101dea25906f0372013ea258add0322013c83780b4809f03f48d98138803f01dc07c8727003e12e4260887b0702512c02784ad0a9e1ba48ac8415061501de374944b009e12b40dc829e803f1ba4a25804f095a06e414f944b22a603e41c0944b0dd2013c04684ad22b20dfc3738ddd00ee007c1a4819518021ec40c4401f81f20e04374944b009e12b48ac837f0dce007c0fc836b023e1a9405540779a46033403b84f88157059c0c3814d0576052a027c0ab01f20e04374837f0e4e512c37386b70d721ab402785571f05013e05e93db041a46d417a8365279a093c17f8633154a05641b38c29021e06d42f581dd009e02ca055c0f907021ba48da837f289602ac37386b70d5a442c29584171f064f6c9f380410c0e4f242a980a121fe0cb414f40f9a8961cb205ac8ed236a2fea057c19307c102aea2590530dd2291c374944b015e0e0405587270dce03e450c81cf0c66081417f81d703b202d461d41d983fe2b220ebd2971f7a1a3a0e7c6e901f2073c3748a4681571ba452386e90dce512c0578727070203e450c80ab039f05ec14f81cf03773c340d440ab8c661c0430a80aa815f512c07c86e90d722b7405781bb03ae27e44dc9047141d075ea2586e911720d245208eca815f02bca2586e70dd210ac03088b9069229040488e6b12de07fc4cc40af95ba512c37386e90d5a455c7e6929703ae10ac03088b924ae290404880ae83af1b9c3df86e918ba02d64ee8a47016a2aba0ddc1bb06d103e612e86e70dd241cc03080f9003e2a64523899d05762b2207cc25d022e03e2030c19300c1073e5528a1881cf377c0738d70839b34440d28c208377095489f41b584f2045a0cdc38911120e320bccabf086e36e20b5c16b02f1002600490f6813f002404f419980121bea0cac0091535023e004808e83270024516418b80120de20c4c00913b1061e00489c482fb00244d9417b80122b320bcc00912d105c6004899e82db00244c54167801227a20afc00914ad057600489ec82a30024548414f80122ab20a6c00913a1052e00489bc828f002436b414181ba431209ec00906ed04de11182191b1904ce52c829d132d04be42c827a80e7512c9f38072817f512c0979053017d04be92182f3251e195c363943906461b64373812f090e04cc313813714322b249078e5505b21c748c190930b8643ec42585fd19c6169a09bc12f047d04ce11f8a98825f14b47c140838106005600a829e810700244f8865701064a3ca2589dd139e47b44489131025e279c1d389ca825f04c4a2580a120a6) (ReplayFast.packedGroup 6 0x27e0448cd11a8a03fc0b787890f161dfc3b38871008e13bc76c855d1db5026e00a8aa500e206a402d805f136a02662a1802d013d025e0018fb3113e1f5c059809b012d01c65528091002a0d240db8099096e127c23c80710c92411204ccaa5012200541a481b700b602ec05381a5013201c40c240bb954a02441a481b70c922202053cc5117e205fc60a40999a7e31fc0bf8cfe80b72a9402d8091002a06dc1a48099014a05640a98d410176029c62940bb8c920f1c25b8ede814f067c6d74099954a016c0db83491c0a024400a83831b5e3eb40bb8cce80b72a940db83491dbe026455281a9014e0df402d40a780061b7c02b80bb231222743a1889f0fae02cc0be80970fb2029c05189a921d2030c4d240bb80061b7c02b9189113e1f5c05985c3012f19440be88eb0c8215544d482c3012e262204ccaa50352005404c8003061205f204fc30902e102665528349036e3b7a033c61302f9016e25b888c806b023c03380ed01d5007e05981b70b09005e00f80170175000609e800100b6026400a80351f5a05e202dc03500fa12dc25d403580fa034c09e80351b7215640528f0302b2335a01ac07d0132005401a805b00e3054c052403581a601f404c8071182e192404f81590ab200d204fc071182e03a404c81ca80e301f404c8015034202940a9815918061924329405b83460694680400d813e14cc0064045802a016c06280450d8e44ac0014045805a011403840c5802a0df4062802d008a25f202dc01500b60314077802d008a05aa077c15106fa02cc07e40c580b600541a9804f00f9016e00b80c4802b016c4e5805f0029016e1a9805b021204c407793ef13e50426a2580d280b7256c07781310a664fbc02d823f005a278202dcb4b026208fc02d40ef8d8e04c2062c0b301dd025e04b80c4820f4fdc14f40178cd2005a010c021053d0106334804080ab015414f410582260a7a076c0ed053d019e033829e80e319a40384103a4da0a7a080c2ff053d03f6334829281f30d6c14f40f589f20a7a075ce55053d03964a4829e81c7049414f40e18cea0a7a06dc8b7053d033e0e1829e819b1a3c14f40c78e8a0a7a062d147053d030e7da829e81830d6414f40a981520a7a05fc679053d02ee3c8829e816b176414f40b38cd2064a057c5df053d02ae2ee829e814f1a2414f40a38d0e0a7a04dc673053d025e32a829e811f18cc14f40738d160a7a030c4bf053d017e00f8323002d015e0168039011e25ba00bc29f289641cc030801680a734d46d0819f1885005e050829f18d601ca00ac01700290126248808e808f068c491404580be023a01fc0c302f900ee0ce8106802f00fc0984013860a30d2003c46908ea0f647684005800e00140e98497002e00140038943002e0014003803b03a60adc00985c8800f005c00382ab03a606c40d584430b91001e00b8fcd000e001497981d30362064402980491e1636fc5e48e51008a3a7c13192e2800f074c0d580491c46001497981b1002e011400385c924aa455c0aa809b061a16dc33d8898808b4c6c07585d5024218cc4fa4017800a074c0228017035646ca00bc04703a6015c0238de9000a01147c680cf1cba008c02381d3222e005a022c04703a6011402bc1b11ce901160238e75008e00140e982af1cba01146f4838f092e399a022c00503a6004e0099224807b1a540634017871e399a009c023229d00167bb801703a6001402980472586004c0c881ab018a3e1435886b7066e33746df8e751c2e3f340bb86810175005e0e981b11eee004e5ca8f84801f447c00b87b2801b14c40a74007800e2ef461384b70001001e00383490181001e74683031c1203040708bbd0002001c6a3800d001e03d472680130622334c204862111f5004e8e4833102b60f8c04d81091dda064c1f583f1162e3b949698ee2801f08c4007819324721a1c051400f84623b9c1f992391dd1003609f804500022ef4070809b0606003c18d830f001a334c11182cb042a23ec7768e6d0eea0a6c3ae8193067a029c34384271f360e849a2400f977a03d4726821b001d001e7048bbd0182015c00980f5007a001c91a8cd2800f03841818145000e003a01ed01507c6055404d8331239204247768105012d004e0608e0900ae026c1878013007a003618d8cd3028a2ef4070800d04ba003a02bc1550446015a01ec23107c6472401e40a39dda025e1fb8ee880af49f4776400d8636334c0a28bbd01c2003c162800c802701240238ee51cda19ec0ea92c50b6e0cda006c0e106060c6c66980f71a8e05141188bbd0062026c35487e10e9e1db43ba875b023203ec00680130146109c91c8ee90382005c9c08eed1dca49647368fe103aa4b1496685930b7d003e018830302821d347f3800f0f4e334c0f1831b1c9900fe01689f3007e256c25b934d11163dc47438aca807f19a409888cf119a00fc4e78631287212e494f8f7d0736138c4f9805b23ee449c4eb8acb0a7e228444f889d109e209c3a190e913ca4a4c4f385a5128e0f7c1e4821907ee146463291d91e6d00fe098803f13e6256ca1e888b1ee2063c1ac84e303861924319862d25a62f5433e89e4807f0c8c00f89cb0cae40f402d9421026100260168008804300fc0108967009f00b4047403f8042020ca25928f0856017c03e4021804247b412440218042013c51340219116)))) (q (q (ReplayFast.packedGroup 6 0x6e0138005002a003c0d18c5d00224f6c05e80590056009c00a8005001e06840d1838900363042015d13101c9009e00880bd27b6009c041944b226203cc01580e4804f00b40088649000a03a40e58051219200dc9ed8015001e068400b92b70072156402c8603108e01ea00fc001002a001400781a10346004452a80070026045c01b81b709a5004e00080bd14aa001c08b8c0324ba311c8b781f717e6004c0d4401b806e02f40a993cd236a453c1c680290216043412a8107000e0d9c10586eb00d5003e0088035001e0054168801f0022432466e801b09b62bf200dc00f00221564788400f80220054007802700361564073401b803e00140088015011a039c2b0801b0a7600c41f980df086a4df43af88210166129a018cc69033e358a00dc01f000a004400a876f09b6006a013c00f000a004400a80e7096e02340c0817f0a761dbc00dcbf7033e321a007c0110c92432400780d71ee9003e0088649000a03a40e58051017a03cc8ae90c9003e0054013800f006637240e981bd0ac200c401e801b190e136c6b5403d9982136c759401b8442006a018cccf09b604a200dc0dd0062006c6798ce9086a048c08d401b81ba021c018801b04ba05041f984db20d9006e0c5811706ba0c0c19788fb01ee1dd41fb83ef07e61d747a68f1d00364e6a019c011003e432400a8cf709b601b2007c0050022192407481cb00a2021c00f915d219237240e9855900b2018c01e8d711dbe088406e80310a2e3d3c67b83f3028203dc12e800e804f004400f90c901b2145c696401f8022009c019801f1e8215847ab4033802202f49ed944b005a44c400691b5006615740214027802202f49ed8493004e512c0169131001a46d4019804380ca06e407a4033800a004400a80331ace03240cf90c918d9009e0088005003e3d5c25b80b31ea6009c0198be1010e037c21a8a3f26fa3c8c3af8821094e12741f383f508d23ce47aa8ff3073a02d49cc4033817a4f6c00a80810c92054c2f1402782fe0604677876f17c1007e0088161039603a42af80151e22039c1c48077000e045c78340058022007c0028dd30abe377a002c033004e001400f8149028632648b78d0c8067007c00893db01a2072c0ac8c9909ba00e46e24027803e00441f98dcd0ac2377a002c01f000a009c0198c98804f007c008801502b245bc86493cd0396014c1108042800b004400f8027000a00549b78033193245bc0938d0c808747246d7403389b604b2013c033006232643b78b84800b010c0028c1e803f009c00f8015039a01060088035805a46d2013c01f002200dc8ae801700b2009c01a4039a56e1aaa01acd111b8236cc19a838d056e364a013c0112192192405e93db010644c400680f301ca01045d5401f802212dc0138008802f009c0084009802a007c25b808d005a512c25b8015002e4adc004401f896e00d200bce8702650036a25801700f900262998fab1d0e00240064011803e004400a81390d4a00d629281751729007e00880150d4a00b48ac4011805a007c008402b80b202e200fc01f0a4e22c487d80b6803f12dc00a843900ee04e2008c00103f2045c003c011000e3a02008c007154a0d240db805b049e00540088039008e00ac07481cb02c2331c00f8ec5006a12dc26d8ec6808f093c02d8aa5036e0d240038039006e00546fe81971b4d00e600a80ad00722ecc6244039a84e453a008c0151f5a00ac86482cc800f2a941a481b7000e3eb40088015007243241c140398022005455280071f5a0d240db805b1802056405281a90132000c8224011954a001c7d68349036e016c1a9819101220df402b8011007206f40ac811d01f6011c0db80030dbe2142023cdb318aa3514044816f0f121e2c3bf8767008e3b642ae8edb09de01ba01cc011154a27dc003401186fa015c55280910352001c0d780110166000c36f8097020200ec8e084a2802347042564007954a01c40d4809b00720df400381b1035e004403389b4802301cc5528349032206dc127825d011e01fc008803b01c202fc6688e07177601748fd407f80ae2a941a481b7049e0974045807f1a8a381c06d92e525e62eea03fc60d011e2a941a481b704ba022c6a28e0700aa01fc97282831775022e552834918fa06440db835300061b7c7d988a50e8e02543ca808b10a102563c2817281170714884839080e72a941a48057035206dc5848c8f160e36cc25b80031b5a1b7c7d9889d09aa50d201dc09508fa3eda003c09b06fa015c038805b03222a940d48349036e093c1a9809f0366029c02180071612323c5838d771b6600cc0a280d5016612dc001808f1b5a1b7c3288fb3012e2284080840f007636a42ad807301461d646d581031b623f3409b8294807715e43cd881f11fe11cc045849d0866210a003c05b154a0d240db80bb095a381c00390d3007502ee02d8191154a06a41a481b7049e0d4c12e80b30006023c36f809702e61e2c3c387670eba1e5c023882b0176156c3ac858b0af22e3205dcdff1a7a15e2053c191154a06a41a481b7049e0d4c12e8c25182a2fc462a81450166000c0fc92e3011e1b7c5a3809704fe05cc3ac878717a64ee204fc191035a029c04f8bf118aa12dc2af8c5109b6313a053cc8f1b6612dc2af8dad09b636aa04fc09f096e157c2b080a7008e1d8c3c38172814f3b4c66484db1da9) (ReplayFast.packedGroup 4 0x13c95b8092802700b403e801900090046016801100260022008c011002a0014082807d1d22005c02c803b0a4d005e0028015020a01f47488057082e004400784a326da005c2b490b3000e425406582e3004a1094031852b0d6e031c0cc82c50041005e082807d1d22003c25b825321664c5a00ac005001e013c0c192b7153205b40fa898c8027512c08840118022004c00a4011802206ca009c6a50023001400780130946055c00884b70a6e04d40248029004601f40268c6b000e024c992807480270164008c2531e96159c002944b009e003c95b8003807e000a007ce871f0a3ddc25b8059000a454c7e98191009e01f41a9800704ae07e40428117019e03040718303002206c47ad8af9212a221409d816312e2081c5d68deb038a1e543cb87850ee205cc0078d11066a364a008c0151d022a940d780450181003e6a288fb19a1003605780ab009500260178005020a0032002c005002a003c0d080110012004c00b80372192154c9ed8d691912137401c8d5a802f002400a8005001e06840d180411821004e0048011017a4f6c00a8005001e06840d1801701e237b42b1807700250026059800f004e0024013801f00220054002800f0342068c00d802b167a158c03b8c108037009c00a8005001e06840d1801100364f34015c1531821)) (q (ReplayFast.packedGroup 2 0x3a440fc8057000e06bc05881170606002c1b09151040e0b8c1f18e790f5e02845a28c7901ee326a005d097001601e2001c013001200440078a01000a07240e3804f04a64adc0ba85250a4e0094014807d0d7e496c0fc8007022e000c2b0806101520bac84b80cc8007000c02a4013801e004c02f8007000a) (q (ReplayFast.packedGroup 1 0x3e40068147000200b43764001882e0cf400e80690001001e0098009000a013c00881c70392000c29b8059096e1afc35b84d10992027403e81351d02) (ReplayFast.packedGroup 0 0x300b212dc0098009002200140e481c7000e14ac306842500ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31837 : (runProg 6 (evenMask 217) (s31837,get4 s31837 0) p31837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h31 h32 h42 h60 h64 h77 h78 h91 h96 h106 h109 h111 h112 h124
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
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
  have u45 := (R u109 Z2295 109)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s31837 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,(R (R Z5085 u60 60) u124 124),Z940,Z940⟩,⟨(R u68 Z1857 68),Z6906,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2735 53),Z7439,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3841,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1117,(R (R Z5556 u60 60) u124 124),Z1117,Z1117⟩,⟨Z2010,(R Z7043 u30 30),Z2010,Z2010⟩,⟨Z2899,Z7635,Z2899,Z2899⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4411 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z6193 u30 30),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,(R (R Z7178 u30 30) u77 77),Z2223,Z2223⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7762 u30 30) u64 64),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z661,(R Z4825 u78 78),Z661,Z661⟩,⟨Z1595,(R Z6774 u77 77),Z1595,Z1595⟩,⟨Z2576,(R Z7302 u77 77),Z2576,Z2576⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3696,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z987 4),Z5188,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1913 117),(R (R Z6931 u64 64) u77 77),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2758 53),(R Z7465 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z249,Z3884,Z249,Z249⟩,⟨(R Z1155 u31 31),(R (R Z5699 u60 60) u124 124),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2053,Z7071,Z2053,Z2053⟩,⟨(R u57 Z2920 57),(R (R Z7659 u31 31) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4610 u60 60) u124 124),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1331,(R Z6493 u30 30),Z1331,Z1331⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7199 u111 111),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3237 u31 31),(R Z7807 u64 64),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z718,(R Z4875 u78 78),Z718,Z718⟩,⟨(R u65 Z1694 65),Z6802,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R (R Z7340 u77 77) u111 111),Z2613,Z2613⟩,Z3489⟩⟩,⟨⟨⟨Z88,Z3776,Z88,Z88⟩,⟨(R u53 Z1032 53),Z5266,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1949,Z6976,Z1949,Z1949⟩,⟨(R u53 Z2807 53),(R Z7502 u30 30),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z322,Z4068,Z322,Z322⟩,⟨Z1181,(R (R Z5750 u60 60) u124 124),Z1181,Z1181⟩,⟨(R u112 Z2076 112),(R Z7115 u111 111),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7695 u30 30),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u4 Z554 4),Z4719,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u27 Z1396 27),(R Z6715 u77 77),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2419,(R Z7245 u111 111),Z2419,Z2419⟩,⟨Z3323,(R Z7834 u111 111),Z3323,Z3323⟩⟩,⟨⟨(R u32 Z770 32),Z4932,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R Z1763 u106 106),(R Z6844 u30 30),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2665,(R (R (R Z7369 u31 31) u64 64) u77 77),Z2665,Z2665⟩,Z3538⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3803,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1082,(R (R Z5370 u60 60) u124 124),Z1082,Z1082⟩,⟨Z1973,Z7017,Z1973,Z1973⟩,⟨(R u117 Z2845 117),(R Z7577 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4175,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1224,(R (R Z5867 u60 60) u124 124),Z1224,Z1224⟩,⟨(R u42 Z2154 42),Z7148,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u57 Z3013 57),(R Z7732 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4756 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1495 u125 125),Z6743,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u112 Z2500 112),(R Z7277 u64 64),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3382,(R (R Z7852 u64 64) u111 111),Z3382,Z3382⟩⟩,⟨⟨Z882,Z5028,Z882,Z882⟩,⟨Z1817,(R Z6875 u111 111),Z1817,Z1817⟩,⟨Z2704,(R (R Z7397 u64 64) u77 77),Z2704,Z2704⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3649,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z966,Z5113,Z966,Z966⟩,⟨(R u68 Z1863 68),Z6910,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2741 117),(R (R Z7444 u30 30) u31 31),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3868,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1122,(R (R Z5581 u60 60) u124 124),Z1122,Z1122⟩,⟨(R Z2024 u111 111),(R Z7052 u64 64),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2903,Z7641,Z2903,Z2903⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4502 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1311 u30 30),(R Z6251 u77 77),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2235,(R Z7182 u77 77),Z2235,Z2235⟩,⟨Z3200,(R (R Z7768 u30 30) u64 64),Z3200,Z3200⟩⟩,⟨⟨Z670,(R (R (R Z4846 u60 60) u78 78) u124 124),Z670,Z670⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z6778 u64 64) u77 77),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2598,(R (R Z7306 u64 64) u77 77),Z2598,Z2598⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3721,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),Z5192,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1928,Z6938,Z1928,Z1928⟩,⟨(R u53 Z2762 53),Z7475,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z3987 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1160,(R (R Z5705 u60 60) u124 124),Z1160,Z1160⟩,⟨(R u112 Z2058 112),Z7078,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2928 57),Z7667,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z515,(R (R Z4681 u60 60) u124 124),Z515,Z515⟩,⟨Z1335,(R Z6537 u30 30),Z1335,Z1335⟩,⟨(R (R u109 (R Z2346 u77 77) 109) u125 125),Z7220,(R (R u109 (R Z2346 u77 77) 109) u125 125),(R (R u109 (R Z2346 u77 77) 109) u125 125)⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z7814 u64 64),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R Z730 u31 31),(R (R (R Z4895 u60 60) u78 78) u124 124),(R Z730 u31 31),(R Z730 u31 31)⟩,⟨Z1712,(R Z6819 u30 30),Z1712,Z1712⟩,⟨Z2639,(R Z7347 u77 77),Z2639,Z2639⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3784,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1043 53),Z5284,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1957,(R Z6983 u31 31),Z1957,Z1957⟩,⟨(R u53 Z2817 53),Z7514,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z329,Z4104,Z329,Z329⟩,⟨(R u32 Z1191 32),(R (R Z5808 u60 60) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7122,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2953 57),(R (R Z7702 u31 31) u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4725 u60 60) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z6725,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z7250 u30 30),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3341,Z7838,Z3341,Z3341⟩⟩,⟨⟨(R u112 Z793 112),Z4975,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1782,(R (R Z6853 u31 31) u111 111),Z1782,Z1782⟩,⟨Z2672,(R Z7379 u77 77),Z2672,Z2672⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3823,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1100 u30 30),Z5389,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1977,(R Z7024 u111 111),Z1977,Z1977⟩,⟨Z2859,Z7586,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z365 68),Z4220,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1232 u96 96),Z5871,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u42 Z2162 42),(R Z7160 u111 111),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u121 Z3037 121),(R (R Z7736 u30 30) u31 31),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z602,(R Z4766 u78 78),Z602,Z602⟩,⟨(R (R Z1499 u77 77) u125 125),(R Z6747 u64 64),(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z7286 u64 64),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,Z3388⟩,⟨⟨Z892,Z5049,Z892,Z892⟩,⟨(R u4 Z1827 4),(R (R Z6882 u64 64) u111 111),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2715,(R Z7420 u111 111),Z2715,Z2715⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3675,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z970,(R (R Z5145 u60 60) u124 124),Z970,Z970⟩,⟨(R u53 Z1874 53),(R Z6916 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2747 117),(R Z7451 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3876,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1126,Z5586,Z1126,Z1126⟩,⟨(R Z2029 u111 111),(R (R Z7058 u30 30) u77 77),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2908,(R Z7645 u30 30),Z2908,Z2908⟩⟩,⟨⟨Z440,(R (R Z4543 u60 60) u124 124),Z440,Z440⟩,⟨Z1317,(R Z6409 u30 30),Z1317,Z1317⟩,⟨Z2239,(R (R Z7187 u64 64) u77 77),Z2239,Z2239⟩,⟨(R Z3207 u125 125),(R (R (R Z7795 u31 31) u64 64) u111 111),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z705,(R Z4855 u78 78),Z705,Z705⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z6785,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2602,(R Z7328 u77 77),Z2602,Z2602⟩,Z3460⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3732,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5232 u60 60) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,Z6944,Z1937,Z1937⟩,⟨(R u117 Z2782 117),(R Z7482 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R (R Z4038 u60 60) u78 78) u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1164,Z5723,Z1164,Z1164⟩,⟨(R u112 Z2065 112),Z7083,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z2933 121),(R Z7681 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4697 u60 60) u124 124),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1339,(R Z6553 u30 30),Z1339,Z1339⟩,⟨(R u42 Z2366 42),(R Z7228 u30 30),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R (R Z3263 u111 111) u125 125),Z7819,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z748,(R Z4900 u78 78),Z748,Z748⟩,⟨Z1724,(R Z6828 u64 64),Z1724,Z1724⟩,⟨Z2648,(R Z7351 u77 77),Z2648,Z2648⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3792,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z5307 u60 60) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1963,Z6988,Z1963,Z1963⟩,⟨(R u53 Z2821 53),(R (R Z7536 u31 31) u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z334,(R (R Z4112 u60 60) u124 124),Z334,Z334⟩,⟨(R u32 Z1200 32),(R (R Z5854 u60 60) u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z7127 u64 64),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2977 121),(R Z7717 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4739 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6731,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u112 Z2492 112),(R (R Z7256 u30 30) u64 64),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3355,(R Z7842 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z817 1),Z5000,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,(R Z6860 u111 111),Z1790,Z1790⟩,⟨Z2689,(R Z7388 u77 77),Z2689,Z2689⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3829,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1104,Z5413,Z1104,Z1104⟩,⟨Z1984,(R Z7031 u111 111),Z1984,Z1984⟩,⟨(R Z2883 u64 64),(R (R Z7596 u30 30) u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4246,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1242 57),Z5970,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,(R Z7166 u64 64),Z2198,Z2198⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7744 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4782 u78 78),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1544,Z6760,Z1544,Z1544⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7291 u64 64) u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3413⟩,⟨⟨Z903,(R (R Z5054 u60 60) u124 124),Z903,Z903⟩,⟨(R u4 Z1834 4),Z6890,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2721 53),Z7426,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R (R Z5162 u60 60) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z6923 u31 31) u77 77),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2754 53),(R (R Z7460 u31 31) u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z228,Z3880,Z228,Z228⟩,⟨Z1135,(R (R Z5677 u60 60) u124 124),Z1135,Z1135⟩,⟨Z2042,(R (R Z7065 u77 77) u111 111),Z2042,Z2042⟩,⟨(R u57 Z2914 57),(R (R Z7649 u30 30) u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z461,Z4548,Z461,Z461⟩,⟨Z1326,(R Z6481 u111 111),Z1326,Z1326⟩,⟨(R u42 Z2246 42),(R Z7193 u31 31),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R Z3232 u64 64),Z7803,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z710,(R Z4871 u78 78),Z710,Z710⟩,⟨(R u1 Z1663 1),(R Z6790 u111 111),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,(R Z7335 u77 77),Z2608,Z2608⟩,Z3471⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3756,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),Z5259,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1942,Z6964,Z1942,Z1942⟩,⟨(R u117 Z2786 117),(R (R Z7487 u64 64) u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z303,(R Z4044 u78 78),Z303,Z303⟩,⟨Z1175,Z5745,Z1175,Z1175⟩,⟨(R u112 Z2070 112),(R Z7106 u64 64),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2938 121),(R Z7687 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4709 u60 60) u124 124),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R u27 Z1364 27) u31 31),(R (R Z6567 u30 30) u64 64),(R (R u27 Z1364 27) u31 31),(R (R u27 Z1364 27) u31 31)⟩,⟨(R u112 (R u109 Z2377 109) 112),(R Z7238 u30 30),(R u112 (R u109 Z2377 109) 112),(R u112 (R u109 Z2377 109) 112)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7824 u111 111),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R Z756 u111 111),Z4912,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1750,(R Z6836 u111 111),Z1750,Z1750⟩,⟨Z2660,(R (R (R Z7359 u30 30) u77 77) u111 111),Z2660,Z2660⟩,Z3530⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3797,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),(R (R Z5311 u60 60) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1969,(R (R Z7000 u30 30) u64 64),Z1969,Z1969⟩,⟨(R u117 Z2835 117),(R Z7568 u30 30),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4143,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1212,(R (R Z5861 u60 60) u124 124),Z1212,Z1212⟩,⟨(R u42 Z2147 42),(R (R Z7136 u30 30) u64 64),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z2999,(R Z7722 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z583 68),(R Z4747 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1471 u30 30) u31 31),Z6736,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u112 Z2496 112),(R Z7269 u111 111),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3373,(R Z7848 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z849 65),Z5010,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1813,Z6870,Z1813,Z1813⟩,⟨Z2693,(R Z7393 u77 77),Z2693,Z2693⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3833,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1113,Z5417,Z1113,Z1113⟩,⟨Z2001,(R Z7036 u64 64),Z2001,Z2001⟩,⟨Z2895,(R Z7622 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4304 u60 60) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1268 121),(R Z6098 u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2210,(R Z7172 u64 64),Z2210,Z2210⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7753 u30 30) u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z654,(R Z4817 u78 78),Z654,Z654⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6767 u77 77),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7297 u30 30) u77 77),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3420⟩,⟨⟨Z913,Z5064,Z913,Z913⟩,⟨(R u68 Z1848 68),(R Z6900 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2726 53),(R Z7433 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3644,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z950,Z5087,Z950,Z950⟩,⟨(R u68 Z1859 68),(R Z6907 u30 30),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2736 53),Z7440,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z175,Z3854,Z175,Z175⟩,⟨Z1118,Z5573,Z1118,Z1118⟩,⟨Z2013,Z7046,Z2013,Z2013⟩,⟨Z2900,Z7638,Z2900,Z2900⟩⟩,⟨⟨Z410,Z4491,Z410,Z410⟩,⟨Z1288,(R Z6222 u111 111),Z1288,Z1288⟩,⟨Z2224,(R (R Z7179 u31 31) u77 77),Z2224,Z2224⟩,⟨Z3197,(R (R Z7763 u30 30) u111 111),Z3197,Z3197⟩⟩,⟨⟨Z663,(R Z4838 u78 78),Z663,Z663⟩,⟨Z1599,(R Z6775 u77 77),Z1599,Z1599⟩,⟨Z2581,(R Z7303 u77 77),Z2581,Z2581⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3707,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z989 4),Z5189,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6934,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2759 53),(R Z7471 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z250,Z3885,Z250,Z250⟩,⟨Z1156,(R (R Z5702 u60 60) u124 124),Z1156,Z1156⟩,⟨(R Z2054 u48 48),(R Z7072 u30 30),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u57 Z2922 57),Z7663,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z493,(R (R Z4611 u60 60) u124 124),Z493,Z493⟩,⟨Z1332,(R Z6497 u31 31),Z1332,Z1332⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z7200,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3244,(R Z7809 u111 111),Z3244,Z3244⟩⟩,⟨⟨Z720,(R Z4890 u78 78),Z720,Z720⟩,⟨(R u65 Z1698 65),(R Z6809 u31 31),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R (R Z7342 u64 64) u77 77),Z2623,Z2623⟩,Z3491⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3778,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),Z5267,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1950,(R Z6979 u111 111),Z1950,Z1950⟩,⟨(R u53 Z2808 53),(R Z7503 u31 31),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z323,Z4076,Z323,Z323⟩,⟨Z1182,(R (R Z5751 u60 60) u124 124),Z1182,Z1182⟩,⟨Z2079,(R Z7117 u64 64),Z2079,Z2079⟩,⟨Z2946,(R (R Z7696 u30 30) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4721 u60 60) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 (R u27 Z1399 27) 32),Z6716,(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨Z2420,Z7246,Z2420,Z2420⟩,⟨Z3331,Z7835,Z3331,Z3331⟩⟩,⟨⟨(R u32 Z772 32),(R (R Z4934 u60 60) u124 124),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R Z1764 u106 106),(R (R Z6845 u30 30) u111 111),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2666,(R Z7373 u77 77),Z2666,Z2666⟩,Z3539⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3805,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1088,Z5371,Z1088,Z1088⟩,⟨Z1974,Z7018,Z1974,Z1974⟩,⟨(R u117 Z2846 117),(R Z7579 u31 31),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4177 u60 60) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1229 u96 96),Z5868,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u42 Z2157 42),(R Z7151 u64 64),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7733 u30 30) u31 31),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4759 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1496 u77 77) u125 125),Z6744,(R (R Z1496 u77 77) u125 125),(R (R Z1496 u77 77) u125 125)⟩,⟨(R u112 (R Z2501 u111 111) 112),(R Z7280 u111 111),(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,Z3384⟩,⟨⟨Z885,Z5043,Z885,Z885⟩,⟨Z1818,(R Z6877 u64 64),Z1818,Z1818⟩,⟨Z2705,Z7407,Z2705,Z2705⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3651,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z967 u91 91),Z5134,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1864 68),Z6913,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2742 117),(R Z7448 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z187 1),Z3873,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1123,Z5582,Z1123,Z1123⟩,⟨(R Z2025 u111 111),(R Z7053 u77 77),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2905,(R Z7642 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4503 u60 60) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1313 u30 30),(R (R Z6253 u30 30) u77 77),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2236 u111 111),(R Z7184 u77 77),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3202,(R (R Z7779 u31 31) u111 111),Z3202,Z3202⟩⟩,⟨⟨(R Z675 u30 30),(R Z4847 u78 78),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1603 u96 96),Z6781,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2599,(R Z7316 u77 77),Z2599,Z2599⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3725,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),Z5199,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1931,Z6940,Z1931,Z1931⟩,⟨(R u53 Z2763 53),(R Z7476 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4002 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1161,(R (R Z5706 u60 60) u124 124),Z1161,Z1161⟩,⟨Z2059,(R Z7079 u111 111),Z2059,Z2059⟩,⟨(R u57 Z2929 57),(R Z7672 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z523,(R (R Z4682 u60 60) u124 124),Z523,Z523⟩,⟨Z1336,(R Z6541 u30 30),Z1336,Z1336⟩,⟨(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),(R Z7224 u111 111),(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125)⟩,⟨(R Z3259 u125 125),(R (R Z7816 u64 64) u111 111),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z736,(R Z4896 u78 78),Z736,Z736⟩,⟨(R u42 Z1717 42),Z6821,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2645,(R Z7348 u77 77),Z2645,Z2645⟩,Z3500⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3786,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z5300 u60 60) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1959,Z6985,Z1959,Z1959⟩,⟨(R u53 Z2818 53),Z7518,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z330,Z4108,Z330,Z330⟩,⟨(R u32 Z1193 32),(R (R Z5811 u60 60) u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 Z2123 121),Z7123,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R (R Z7704 u31 31) u64 64),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4726 u60 60) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z6727,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2425 u45 45) u48 48),(R Z7252 u30 30),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3351,(R Z7839 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4976 u60 60) u124 124),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1787,(R (R Z6855 u31 31) u64 64),Z1787,Z1787⟩,⟨Z2673,(R Z7384 u77 77),Z2673,Z2673⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3826,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1101 u30 30),(R (R Z5405 u60 60) u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1979,(R Z7026 u64 64),Z1979,Z1979⟩,⟨Z2878,(R Z7587 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z366 68),Z4239,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1233 u96 96),(R (R Z5872 u60 60) u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2189,(R Z7162 u64 64),Z2189,Z2189⟩,⟨(R u121 Z3039 121),(R (R Z7737 u30 30) u31 31),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z605,(R Z4772 u78 78),Z605,Z605⟩,⟨Z1531,(R Z6754 u30 30),Z1531,Z1531⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z7287 u111 111),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,Z3390⟩,⟨⟨Z895,(R (R Z5051 u60 60) u124 124),Z895,Z895⟩,⟨(R u4 Z1828 4),(R Z6883 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2716 u124 124),(R Z7422 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3677,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),Z5146,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1877 53),(R Z6917 u77 77),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2751 117),(R (R Z7452 u30 30) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3877,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1127,Z5654,Z1127,Z1127⟩,⟨Z2030,(R Z7062 u77 77),Z2030,Z2030⟩,⟨Z2909,(R Z7646 u30 30),Z2909,Z2909⟩⟩,⟨⟨(R u42 Z447 42),(R (R Z4544 u60 60) u124 124),(R u42 Z447 42),(R u42 Z447 42)⟩,⟨Z1320,Z6442,Z1320,Z1320⟩,⟨(R Z2240 u111 111),Z7190,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3208 u125 125),Z7797,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z706,(R (R (R Z4856 u60 60) u78 78) u124 124),Z706,Z706⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z6787,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2605,(R (R Z7331 u64 64) u77 77),Z2605,Z2605⟩,Z3462⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3750,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),Z5247,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1938,(R Z6945 u64 64),Z1938,Z1938⟩,⟨(R u117 Z2783 117),(R Z7483 u111 111),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z281,(R (R (R Z4039 u60 60) u78 78) u124 124),Z281,Z281⟩,⟨Z1165,(R (R Z5740 u60 60) u124 124),Z1165,Z1165⟩,⟨Z2066,Z7087,Z2066,Z2066⟩,⟨(R u121 Z2934 121),(R Z7682 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z541,(R (R Z4698 u60 60) u124 124),Z541,Z541⟩,⟨Z1340,(R (R Z6557 u30 30) u111 111),Z1340,Z1340⟩,⟨(R u42 Z2367 42),Z7232,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u112 Z3293 112),(R Z7820 u111 111),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R (R Z753 u77 77) u111 111),(R (R (R Z4901 u60 60) u78 78) u124 124),(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨(R u42 Z1729 42),(R Z6830 u31 31),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2649,(R (R Z7352 u64 64) u77 77),Z2649,Z2649⟩,Z3506⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3793,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1062 117),Z5308,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1965,(R Z6989 u111 111),Z1965,Z1965⟩,⟨(R u53 Z2822 53),(R Z7561 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4116,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1202 32),Z5855,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u42 Z2140 42),(R (R Z7128 u30 30) u31 31),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z2979 121),Z7718,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4740 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1447,(R Z6732 u77 77),Z1447,Z1447⟩,⟨(R u112 Z2493 112),(R Z7261 u31 31),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3357,(R Z7843 u111 111),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z819 1),Z5007,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1791,Z6861,Z1791,Z1791⟩,⟨(R Z2690 u60 60),(R (R Z7389 u77 77) u111 111),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3830,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1105,Z5414,Z1105,Z1105⟩,⟨Z1986,(R Z7033 u64 64),Z1986,Z1986⟩,⟨Z2890,(R Z7601 u31 31),Z2890,Z2890⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4301 u60 60) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5989 u30 30),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2202,(R Z7167 u111 111),Z2202,Z2202⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7747 u30 30) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z622 u45 45),(R Z4783 u78 78),(R Z622 u45 45),(R Z622 u45 45)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z6761 u111 111),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7292 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3415⟩,⟨⟨Z905,(R (R Z5055 u60 60) u124 124),Z905,Z905⟩,⟨(R u4 Z1836 4),(R Z6891 u30 30),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2722 53),Z7428,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R (R Z5180 u60 60) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1907 117),(R Z6924 u77 77),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2755 53),Z7462,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z237,Z3881,Z237,Z237⟩,⟨(R Z1151 u31 31),Z5678,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2046,(R Z7066 u77 77),Z2046,Z2046⟩,⟨(R u57 Z2916 57),(R Z7650 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4607,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1328,(R Z6489 u64 64),Z1328,Z1328⟩,⟨(R (R Z2267 u48 48) u60 60),Z7194,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R (R Z3233 u31 31) u64 64),Z7804,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z712,(R Z4872 u78 78),Z712,Z712⟩,⟨Z1680,Z6791,Z1680,Z1680⟩,⟨Z2609,(R Z7337 u77 77),Z2609,Z2609⟩,Z3472⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3757,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1023,Z5262,Z1023,Z1023⟩,⟨Z1945,(R Z6970 u64 64),Z1945,Z1945⟩,⟨(R u117 Z2787 117),(R Z7488 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z306,Z4052,Z306,Z306⟩,⟨Z1177,Z5746,Z1177,Z1177⟩,⟨(R u112 Z2071 112),Z7107,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2942 121),(R (R Z7688 u30 30) u31 31),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z546,(R (R Z4710 u60 60) u124 124),Z546,Z546⟩,⟨(R (R u27 Z1367 27) u31 31),(R Z6670 u64 64),(R (R u27 Z1367 27) u31 31),(R (R u27 Z1367 27) u31 31)⟩,⟨(R u109 Z2382 109),(R Z7239 u31 31),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3317,(R Z7827 u111 111),Z3317,Z3317⟩⟩,⟨⟨(R (R Z757 u77 77) u111 111),(R (R Z4918 u60 60) u124 124),(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨(R Z1760 u106 106),(R Z6838 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2661,(R (R (R Z7361 u30 30) u64 64) u77 77),Z2661,Z2661⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3799,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),Z5312,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1970,(R (R Z7006 u31 31) u111 111),Z1970,Z1970⟩,⟨(R u117 Z2836 117),(R Z7569 u31 31),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4153,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1215,Z5862,Z1215,Z1215⟩,⟨(R u42 Z2149 42),(R Z7141 u31 31),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u57 Z3010 57),(R Z7726 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4748 u60 60) u78 78) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1472 u30 30),Z6737,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u112 Z2497 112),(R Z7271 u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3375,(R Z7849 u111 111),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z851 65),Z5025,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,(R Z6871 u111 111),Z1814,Z1814⟩,⟨Z2696,(R (R Z7394 u64 64) u77 77),Z2696,Z2696⟩,Z3579⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3835,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1114,Z5528,Z1114,Z1114⟩,⟨Z2004,(R Z7037 u77 77),Z2004,Z2004⟩,⟨Z2896,(R Z7632 u64 64),Z2896,Z2896⟩⟩,⟨⟨Z387,Z4407,Z387,Z387⟩,⟨(R u121 Z1270 121),(R Z6106 u77 77),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2215,(R Z7173 u77 77),Z2215,Z2215⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7758 u30 30) u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z656,(R Z4822 u78 78),Z656,Z656⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6768 u77 77),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7298 u31 31) u77 77),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3422⟩,⟨⟨Z914,(R (R Z5070 u60 60) u124 124),Z914,Z914⟩,⟨(R u68 Z1851 68),(R Z6901 u77 77),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2728 53),(R Z7434 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3645,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z956,Z5111,Z956,Z956⟩,⟨(R u68 Z1860 68),(R Z6908 u31 31),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2737 117),(R Z7441 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3861,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1119,(R (R Z5574 u60 60) u124 124),Z1119,Z1119⟩,⟨Z2016,Z7049,Z2016,Z2016⟩,⟨Z2901,Z7639,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z415 65),Z4499,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1302,(R Z6234 u77 77),Z1302,Z1302⟩,⟨Z2225,(R Z7180 u77 77),Z2225,Z2225⟩,⟨Z3198,(R (R Z7765 u30 30) u64 64),Z3198,Z3198⟩⟩,⟨⟨Z665,(R Z4840 u78 78),Z665,Z665⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z6776 u77 77) u111 111),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2583,(R (R Z7304 u77 77) u111 111),Z2583,Z2583⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3710,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R (R Z5190 u60 60) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6935,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2760 53),(R Z7473 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z251,Z3886,Z251,Z251⟩,⟨Z1157,Z5703,Z1157,Z1157⟩,⟨(R Z2055 u48 48),Z7076,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2926 57),(R Z7664 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z497,(R (R Z4612 u60 60) u124 124),Z497,Z497⟩,⟨Z1333,(R Z6529 u64 64),Z1333,Z1333⟩,⟨(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),(R Z7201 u64 64),(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125)⟩,⟨Z3246,Z7810,Z3246,Z3246⟩⟩,⟨⟨Z723,(R (R (R Z4891 u60 60) u78 78) u124 124),Z723,Z723⟩,⟨(R u65 Z1700 65),Z6814,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,(R (R Z7343 u30 30) u77 77),Z2634,Z2634⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3780,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1039 53),Z5281,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1951,(R Z6981 u64 64),Z1951,Z1951⟩,⟨(R u53 Z2809 53),Z7508,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z327,Z4080,Z327,Z327⟩,⟨(R u32 Z1184 32),Z5752,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2083,(R Z7118 u30 30),Z2083,Z2083⟩,⟨(R u57 Z2951 57),(R Z7700 u31 31),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4722 u60 60) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 (R u27 Z1400 27) 32),Z6719,(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨Z2421,(R Z7247 u64 64),Z2421,Z2421⟩,⟨Z3337,(R Z7836 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z780 u48 48),Z4935,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1770,(R (R Z6847 u30 30) u64 64),Z1770,Z1770⟩,⟨Z2667,(R (R Z7374 u77 77) u111 111),Z2667,Z2667⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3806,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1097 u30 30),(R (R Z5387 u60 60) u124 124),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1975,(R Z7021 u64 64),Z1975,Z1975⟩,⟨(R u117 Z2847 117),Z7580,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4178 u60 60) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1230 u96 96),(R (R Z5869 u60 60) u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u42 Z2158 42),Z7154,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7734 u30 30) u31 31),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z600,(R Z4764 u78 78),Z600,Z600⟩,⟨(R (R Z1497 u77 77) u125 125),(R Z6745 u111 111),(R (R Z1497 u77 77) u125 125),(R (R Z1497 u77 77) u125 125)⟩,⟨(R u112 (R Z2502 u111 111) 112),(R Z7282 u64 64),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,Z3385⟩,⟨⟨Z887,(R (R Z5044 u60 60) u124 124),Z887,Z887⟩,⟨(R u4 Z1822 4),(R Z6878 u111 111),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2713 u124 124),(R Z7414 u31 31),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3671,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z968 u91 91),(R (R Z5135 u60 60) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1865,(R Z6914 u111 111),Z1865,Z1865⟩,⟨(R u117 Z2744 117),(R Z7449 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3874,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1124,(R (R Z5584 u60 60) u124 124),Z1124,Z1124⟩,⟨(R Z2027 u111 111),(R Z7056 u77 77),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2906,(R (R Z7643 u30 30) u31 31),Z2906,Z2906⟩⟩,⟨⟨(R u65 Z428 65),Z4520,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1315,(R Z6309 u30 30),Z1315,Z1315⟩,⟨(R Z2237 u111 111),(R (R Z7185 u77 77) u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3205 u125 125),(R (R Z7791 u31 31) u111 111),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4848 u78 78),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6782,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2600,(R Z7320 u77 77),Z2600,Z2600⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3727,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),(R (R Z5205 u60 60) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1933,Z6942,Z1933,Z1933⟩,⟨(R u117 Z2780 117),(R Z7478 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z277,(R Z4035 u78 78),Z277,Z277⟩,⟨Z1162,Z5707,Z1162,Z1162⟩,⟨(R u112 Z2061 112),Z7080,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2930 121),(R Z7675 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z526,(R (R Z4683 u60 60) u124 124),Z526,Z526⟩,⟨Z1337,(R Z6545 u30 30),Z1337,Z1337⟩,⟨Z2348,(R Z7226 u64 64),Z2348,Z2348⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z7817 u64 64),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨Z737,(R (R (R Z4898 u60 60) u78 78) u124 124),Z737,Z737⟩,⟨Z1718,Z6823,Z1718,Z1718⟩,⟨Z2646,(R Z7349 u77 77),Z2646,Z2646⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3787,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5304 u60 60) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1961,Z6986,Z1961,Z1961⟩,⟨(R u53 Z2819 53),(R (R Z7522 u30 30) u31 31),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z332,(R (R Z4109 u60 60) u124 124),Z332,Z332⟩,⟨(R u32 Z1196 32),(R (R Z5814 u60 60) u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u121 Z2125 121),Z7124,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2955 57),Z7712,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4727 u60 60) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z6728 u111 111),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2426 u48 48),(R Z7253 u30 30),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3352,(R Z7840 u111 111),Z3352,Z3352⟩⟩,⟨⟨Z811,Z4998,Z811,Z811⟩,⟨Z1788,Z6857,Z1788,Z1788⟩,⟨Z2678,(R (R Z7385 u77 77) u111 111),Z2678,Z2678⟩,Z3564⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3827,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1102 u30 30),(R (R Z5409 u60 60) u124 124),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1981,(R Z7028 u111 111),Z1981,Z1981⟩,⟨(R Z2880 u64 64),(R (R Z7588 u30 30) u31 31),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4242 u60 60) u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1234 u96 96),Z5958,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2194,Z7163,Z2194,Z2194⟩,⟨(R (R Z3050 u91 91) u124 124),(R (R Z7739 u30 30) u31 31),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z607,(R Z4775 u78 78),Z607,Z607⟩,⟨Z1533,(R Z6755 u31 31),Z1533,Z1533⟩,⟨(R u112 Z2506 112),(R Z7289 u64 64),(R u112 Z2506 112),(R u112 Z2506 112)⟩,Z3405⟩,⟨⟨Z899,Z5052,Z899,Z899⟩,⟨(R u4 Z1831 4),(R Z6885 u77 77),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2717 u124 124),Z7423,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3684,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z976 4),Z5160,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1900 117),(R Z6921 u77 77),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7457 u31 31),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u65 Z214 65),Z3878,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1128,(R (R Z5660 u60 60) u124 124),Z1128,Z1128⟩,⟨Z2033,(R Z7063 u77 77),Z2033,Z2033⟩,⟨Z2910,(R Z7647 u30 30),Z2910,Z2910⟩⟩,⟨⟨(R u42 Z453 42),Z4545,(R u42 Z453 42),(R u42 Z453 42)⟩,⟨Z1322,(R Z6453 u30 30),Z1322,Z1322⟩,⟨(R Z2241 u111 111),Z7191,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3209 u125 125),Z7799,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z707,(R Z4857 u78 78),Z707,Z707⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z6788,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2606,(R Z7332 u77 77),Z2606,Z2606⟩,Z3469⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3753,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),Z5254,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1939,(R Z6949 u30 30),Z1939,Z1939⟩,⟨(R u117 Z2784 117),(R Z7485 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z301,(R (R (R Z4040 u60 60) u78 78) u124 124),Z301,Z301⟩,⟨Z1169,Z5741,Z1169,Z1169⟩,⟨(R u112 Z2067 112),Z7091,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2936 121),(R Z7684 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4699 u60 60) u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u27 Z1349 27),(R Z6561 u30 30),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2368,(R Z7235 u111 111),Z2368,Z2368⟩,⟨(R u112 Z3298 112),Z7821,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R (R Z754 u77 77) u111 111),(R (R (R Z4902 u60 60) u78 78) u124 124),(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨Z1735,Z6831,Z1735,Z1735⟩,⟨Z2658,(R (R Z7357 u30 30) u77 77),Z2658,Z2658⟩,Z3527⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3794,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u117 Z1064 117),Z5309,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1966,(R Z6991 u64 64),Z1966,Z1966⟩,⟨(R u117 Z2833 117),(R (R Z7565 u64 64) u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4118,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1205,(R (R Z5857 u60 60) u124 124),Z1205,Z1205⟩,⟨(R u42 Z2143 42),(R Z7133 u30 30),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u121 Z2981 121),Z7719,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4742 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1469 u30 30) u31 31),Z6733,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u112 Z2494 112),(R (R Z7262 u31 31) u111 111),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3359,(R Z7846 u111 111),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z840 65),Z5008,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1799,(R Z6862 u64 64),Z1799,Z1799⟩,⟨(R Z2691 u60 60),(R (R Z7391 u64 64) u77 77),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3831,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1108,(R (R Z5415 u60 60) u124 124),Z1108,Z1108⟩,⟨Z1995,(R Z7034 u111 111),Z1995,Z1995⟩,⟨Z2893,(R (R Z7602 u31 31) u111 111),Z2893,Z2893⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4302 u60 60) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1253 57),Z6014,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2207,(R Z7169 u64 64),Z2207,Z2207⟩,⟨Z3158,(R Z7749 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R Z623 u45 45),(R (R (R Z4796 u60 60) u78 78) u124 124),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R Z1548 u96 96),(R Z6763 u64 64),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7295 u77 77),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3417⟩,⟨⟨Z908,Z5056,Z908,Z908⟩,⟨(R u4 Z1837 4),Z6897,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2723 53),Z7430,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3625⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),(R (R Z5184 u60 60) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1909 117),(R Z6928 u77 77),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2756 53),Z7463,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z243,Z3882,Z243,Z243⟩,⟨(R Z1153 u31 31),Z5694,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2051 u48 48),(R (R Z7067 u64 64) u77 77),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u57 Z2917 57),(R (R Z7651 u30 30) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4608,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1329,(R Z6490 u64 64),Z1329,Z1329⟩,⟨(R u112 Z2273 112),Z7195,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7805 u111 111),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z714,(R (R (R Z4873 u60 60) u78 78) u124 124),Z714,Z714⟩,⟨(R u65 Z1689 65),(R Z6792 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2610,(R Z7338 u77 77),Z2610,Z2610⟩,Z3475⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3763,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),Z5263,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1947,(R Z6972 u30 30),Z1947,Z1947⟩,⟨(R u117 Z2788 117),Z7490,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z316,Z4056,Z316,Z316⟩,⟨Z1178,(R (R Z5747 u60 60) u124 124),Z1178,Z1178⟩,⟨Z2072,(R Z7108 u30 30),Z2072,Z2072⟩,⟨(R u121 Z2943 121),(R Z7693 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4711 u60 60) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1394,(R Z6710 u64 64),Z1394,Z1394⟩,⟨(R u112 Z2388 112),Z7242,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3319,(R (R Z7831 u64 64) u111 111),Z3319,Z3319⟩⟩,⟨⟨Z758,Z4919,Z758,Z758⟩,⟨Z1761,(R (R Z6839 u30 30) u31 31),Z1761,Z1761⟩,⟨Z2662,(R (R Z7366 u31 31) u77 77),Z2662,Z2662⟩,Z3533⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3800,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1076,(R (R Z5337 u60 60) u124 124),Z1076,Z1076⟩,⟨Z1971,(R (R Z7008 u31 31) u64 64),Z1971,Z1971⟩,⟨(R u117 Z2843 117),(R Z7575 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4155,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1218,(R (R Z5863 u60 60) u124 124),Z1218,Z1218⟩,⟨(R u42 Z2151 42),(R (R Z7142 u31 31) u111 111),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z3011 57),(R Z7727 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4749 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1474,(R Z6738 u30 30),Z1474,Z1474⟩,⟨(R u112 Z2498 112),Z7272,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3376,(R (R Z7850 u64 64) u111 111),Z3376,Z3376⟩⟩,⟨⟨Z859,(R (R Z5026 u60 60) u124 124),Z859,Z859⟩,⟨Z1815,(R Z6873 u64 64),Z1815,Z1815⟩,⟨Z2698,(R (R Z7395 u77 77) u111 111),Z2698,Z2698⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3837,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1115,(R (R Z5529 u60 60) u124 124),Z1115,Z1115⟩,⟨Z2007,Z7038,Z2007,Z2007⟩,⟨Z2897,(R Z7633 u30 30),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4409 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),Z6110,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,(R Z7176 u77 77),Z2217,Z2217⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7759 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z657,(R (R (R Z4823 u60 60) u78 78) u124 124),Z657,Z657⟩,⟨Z1593,(R (R Z6769 u30 30) u77 77),Z1593,Z1593⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7299 u77 77),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3424⟩,⟨⟨Z917,Z5071,Z917,Z917⟩,⟨(R u68 Z1853 68),Z6902,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2729 53),(R Z7435 u31 31),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z964 u91 91),(R (R Z5112 u60 60) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1862 68),Z6909,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2740 117),(R Z7443 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3866,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1121,(R (R Z5578 u60 60) u124 124),Z1121,Z1121⟩,⟨Z2022,(R Z7050 u111 111),Z2022,Z2022⟩,⟨Z2902,(R Z7640 u111 111),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4501 u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1310 u30 30),(R Z6249 u77 77),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2230,(R Z7181 u77 77),Z2230,Z2230⟩,⟨Z3199,(R (R (R Z7767 u30 30) u64 64) u111 111),Z3199,Z3199⟩⟩,⟨⟨Z667,(R Z4845 u78 78),Z667,Z667⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6777 u77 77),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2585,(R Z7305 u77 77),Z2585,Z2585⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R (R Z5191 u60 60) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,(R Z6936 u30 30),Z1924,Z1924⟩,⟨(R u53 Z2761 53),Z7474,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z254,(R Z3975 u78 78),Z254,Z254⟩,⟨Z1158,Z5704,Z1158,Z1158⟩,⟨(R Z2056 u48 48),Z7077,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2927 57),(R Z7666 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u27 Z512 27),Z4679,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨Z1334,(R (R Z6533 u30 30) u31 31),Z1334,Z1334⟩,⟨(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),(R Z7212 u111 111),(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125)⟩,⟨Z3255,(R Z7812 u111 111),Z3255,Z3255⟩⟩,⟨⟨(R Z729 u31 31),(R Z4894 u78 78),(R Z729 u31 31),(R Z729 u31 31)⟩,⟨Z1706,Z6818,Z1706,Z1706⟩,⟨Z2635,(R (R Z7344 u31 31) u77 77),Z2635,Z2635⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3782,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z5282 u60 60) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1954,(R Z6982 u30 30),Z1954,Z1954⟩,⟨(R u53 Z2810 53),(R Z7511 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z328,Z4088,Z328,Z328⟩,⟨Z1186,(R (R Z5804 u60 60) u124 124),Z1186,Z1186⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z7119 u31 31),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z7701 u31 31),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4723 u60 60) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6720,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2422 u45 45) u48 48),(R (R Z7248 u30 30) u31 31),(R (R Z2422 u45 45) u48 48),(R (R Z2422 u45 45) u48 48)⟩,⟨Z3339,(R Z7837 u111 111),Z3339,Z3339⟩⟩,⟨⟨(R u112 Z791 112),(R (R Z4949 u60 60) u124 124),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1776,(R Z6852 u31 31),Z1776,Z1776⟩,⟨Z2669,(R (R Z7376 u64 64) u77 77),Z2669,Z2669⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3808,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1098 u30 30),Z5388,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1976,Z7023,Z1976,Z1976⟩,⟨(R u117 Z2848 117),(R Z7585 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4179 u60 60) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1231,(R (R Z5870 u60 60) u124 124),Z1231,Z1231⟩,⟨(R u42 Z2161 42),Z7159,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u121 Z3036 121),(R (R Z7735 u30 30) u31 31),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z601,(R (R (R Z4765 u60 60) u78 78) u124 124),Z601,Z601⟩,⟨(R (R Z1498 u77 77) u125 125),Z6746,(R (R Z1498 u77 77) u125 125),(R (R Z1498 u77 77) u125 125)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z7284 u111 111),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,Z3386⟩,⟨⟨Z888,(R (R Z5048 u60 60) u124 124),Z888,Z888⟩,⟨(R u4 Z1825 4),(R Z6880 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2714 u124 124),Z7419,(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3674,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z969 u91 91),Z5139,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1871,Z6915,Z1871,Z1871⟩,⟨(R u117 Z2745 117),(R (R Z7450 u30 30) u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3875,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1125,(R (R Z5585 u60 60) u124 124),Z1125,Z1125⟩,⟨(R Z2028 u111 111),(R Z7057 u77 77),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2907,(R Z7644 u30 30),Z2907,Z2907⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z4541 u60 60) u124 124),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1316,(R Z6361 u30 30),Z1316,Z1316⟩,⟨(R Z2238 u111 111),(R Z7186 u77 77),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3206 u125 125),(R (R Z7793 u31 31) u64 64),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4850 u78 78),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u32 Z1623 32),(R Z6783 u30 30),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2601,(R (R Z7323 u31 31) u77 77),Z2601,Z2601⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),Z5206,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1935,(R Z6943 u111 111),Z1935,Z1935⟩,⟨(R u117 Z2781 117),(R Z7480 u111 111),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z279 u78 78),(R (R (R Z4037 u60 60) u78 78) u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1163,(R (R Z5722 u60 60) u124 124),Z1163,Z1163⟩,⟨(R u112 Z2064 112),(R Z7081 u64 64),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2932 121),(R Z7677 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z532,Z4686,Z532,Z532⟩,⟨Z1338,(R Z6549 u30 30),Z1338,Z1338⟩,⟨(R u42 Z2365 42),Z7227,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R (R Z3261 u111 111) u125 125),Z7818,(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨Z739,(R Z4899 u78 78),Z739,Z739⟩,⟨(R u42 Z1723 42),Z6825,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2647,(R (R Z7350 u77 77) u111 111),Z2647,Z2647⟩,Z3503⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3789,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1058 117),Z5305,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1962,Z6987,Z1962,Z1962⟩,⟨(R u53 Z2820 53),(R (R Z7530 u30 30) u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z333,(R (R Z4111 u60 60) u124 124),Z333,Z333⟩,⟨(R u32 Z1197 32),(R (R Z5815 u60 60) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z7125 u111 111),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7715 u111 111),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4728 u60 60) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z6730 u64 64),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2491 112),(R (R Z7254 u30 30) u111 111),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3353,(R (R Z7841 u64 64) u111 111),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4999 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,Z6859,Z1789,Z1789⟩,⟨Z2679,(R (R Z7387 u64 64) u77 77),Z2679,Z2679⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3828,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1103,(R (R Z5412 u60 60) u124 124),Z1103,Z1103⟩,⟨Z1982,(R Z7030 u64 64),Z1982,Z1982⟩,⟨(R Z2881 u64 64),(R Z7595 u30 30),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4244 u60 60) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5966 u77 77),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2196,(R Z7164 u111 111),Z2196,Z2196⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z7740 u30 30) u31 31) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z620,(R (R (R Z4781 u60 60) u78 78) u124 124),Z620,Z620⟩,⟨Z1535,Z6759,Z1535,Z1535⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7290 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3412⟩,⟨⟨Z901,Z5053,Z901,Z901⟩,⟨(R u4 Z1833 4),Z6886,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2718 u124 124),(R Z7424 u30 30),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),Z5161,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1903 117),(R (R Z6922 u30 30) u77 77),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2753,(R (R Z7458 u31 31) u111 111),Z2753,Z2753⟩⟩,⟨⟨(R Z225 u77 77),Z3879,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1129,Z5661,Z1129,Z1129⟩,⟨Z2034,(R Z7064 u77 77),Z2034,Z2034⟩,⟨Z2911,(R Z7648 u30 30),Z2911,Z2911⟩⟩,⟨⟨(R u42 Z459 42),Z4547,(R u42 Z459 42),(R u42 Z459 42)⟩,⟨Z1325,(R Z6454 u30 30),Z1325,Z1325⟩,⟨Z2242,(R Z7192 u30 30),Z2242,Z2242⟩,⟨Z3211,Z7801,Z3211,Z3211⟩⟩,⟨⟨Z709,(R Z4858 u78 78),Z709,Z709⟩,⟨Z1659,Z6789,Z1659,Z1659⟩,⟨Z2607,(R (R Z7333 u30 30) u77 77),Z2607,Z2607⟩,Z3470⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3754,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5255 u60 60) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1940,(R Z6958 u64 64),Z1940,Z1940⟩,⟨(R u117 Z2785 117),(R Z7486 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z302,(R Z4042 u78 78),Z302,Z302⟩,⟨Z1172,(R (R Z5744 u60 60) u124 124),Z1172,Z1172⟩,⟨Z2068,Z7095,Z2068,Z2068⟩,⟨(R u121 Z2937 121),(R (R Z7686 u64 64) u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z544 u91 91),Z4702,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R u27 Z1363 27) u31 31),(R (R Z6565 u30 30) u64 64),(R (R u27 Z1363 27) u31 31),(R (R u27 Z1363 27) u31 31)⟩,⟨(R u112 (R u109 Z2376 109) 112),(R Z7237 u64 64),(R u112 (R u109 Z2376 109) 112),(R u112 (R u109 Z2376 109) 112)⟩,⟨(R u112 Z3304 112),(R Z7822 u64 64),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R (R Z755 u77 77) u111 111),(R Z4903 u78 78),(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨Z1744,Z6835,Z1744,Z1744⟩,⟨Z2659,(R (R Z7358 u30 30) u77 77),Z2659,Z2659⟩,Z3528⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3795,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1065 117),(R (R Z5310 u60 60) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1968,(R (R Z6998 u30 30) u111 111),Z1968,Z1968⟩,⟨(R u117 Z2834 117),Z7567,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4120,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1209,(R (R Z5860 u60 60) u124 124),Z1209,Z1209⟩,⟨(R u42 Z2145 42),(R (R Z7134 u30 30) u111 111),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7720 u111 111),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4746 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1470 u30 30) u31 31),Z6734,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u112 Z2495 112),(R (R Z7264 u31 31) u64 64),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3372,(R (R Z7847 u64 64) u111 111),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5009 u60 60) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1808,Z6865,Z1808,Z1808⟩,⟨(R Z2692 u60 60),(R (R Z7392 u77 77) u111 111),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3832,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1110,(R (R Z5416 u60 60) u124 124),Z1110,Z1110⟩,⟨Z1998,(R (R Z7035 u64 64) u111 111),Z1998,Z1998⟩,⟨Z2894,(R (R Z7604 u31 31) u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4303 u60 60) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1254 57),(R Z6061 u30 30),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2208,(R (R Z7171 u64 64) u111 111),Z2208,Z2208⟩,⟨(R Z3179 u64 64),(R (R Z7751 u30 30) u111 111),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z653,(R Z4814 u78 78),Z653,Z653⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6764 u77 77),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7296 u77 77),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3418⟩,⟨⟨Z911,Z5062,Z911,Z911⟩,⟨(R u4 Z1838 4),(R Z6898 u111 111),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2725 53),(R Z7431 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3692,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z986 4),(R (R Z5187 u60 60) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z6929 u77 77) u111 111),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2757 53),Z7464,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z248,Z3883,Z248,Z248⟩,⟨(R Z1154 u31 31),(R (R Z5695 u60 60) u124 124),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2052 u48 48),Z7070,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2918 57),(R (R Z7657 u31 31) u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4609 u60 60) u124 124),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1330,(R Z6491 u64 64),Z1330,Z1330⟩,⟨(R u112 Z2275 112),Z7198,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3235 u31 31) u64 64),Z7806,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z716,(R Z4874 u78 78),Z716,Z716⟩,⟨(R u65 Z1692 65),Z6798,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,(R Z7339 u77 77),Z2611,Z2611⟩,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3775,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1030 53),(R (R Z5265 u60 60) u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1948,Z6974,Z1948,Z1948⟩,⟨(R u117 Z2789 117),Z7501,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z317,Z4060,Z317,Z317⟩,⟨Z1179,Z5748,Z1179,Z1179⟩,⟨(R u112 Z2073 112),Z7114,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2944 121),(R (R Z7694 u30 30) u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4712 u60 60) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 (R u27 Z1395 27) 32),Z6713,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨Z2418,Z7244,Z2418,Z2418⟩,⟨Z3321,(R Z7832 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u32 Z761 32),Z4920,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R Z1762 u106 106),(R Z6843 u30 30),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2663,(R (R (R Z7367 u31 31) u77 77) u111 111),Z2663,Z2663⟩,Z3536⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3801,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1077,(R (R Z5360 u60 60) u124 124),Z1077,Z1077⟩,⟨Z1972,(R Z7015 u64 64),Z1972,Z1972⟩,⟨(R u117 Z2844 117),Z7576,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4167,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1221,(R (R Z5866 u60 60) u124 124),Z1221,Z1221⟩,⟨(R u42 Z2152 42),(R (R Z7144 u31 31) u64 64),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7731 u64 64) u111 111),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4750 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1475,Z6742,Z1475,Z1475⟩,⟨(R u112 Z2499 112),(R Z7275 u111 111),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3380,(R Z7851 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z864,Z5027,Z864,Z864⟩,⟨Z1816,Z6874,Z1816,Z1816⟩,⟨Z2699,(R (R (R Z7396 u64 64) u77 77) u111 111),Z2699,Z2699⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3839,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1116,(R (R Z5539 u60 60) u124 124),Z1116,Z1116⟩,⟨Z2009,Z7042,Z2009,Z2009⟩,⟨Z2898,(R Z7634 u31 31),Z2898,Z2898⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4410 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z6129 u30 30),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,(R Z7177 u77 77),Z2219,Z2219⟩,⟨(R Z3183 u30 30),(R (R Z7760 u30 30) u111 111),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z659,(R Z4824 u78 78),Z659,Z659⟩,⟨Z1594,(R Z6773 u77 77),Z1594,Z1594⟩,⟨Z2560,(R Z7301 u77 77),Z2560,Z2560⟩,Z3425⟩,⟨⟨(R u27 Z935 27),Z5072,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u68 Z1854 68),Z6905,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2732 53),Z7438,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31837 ok31837)
