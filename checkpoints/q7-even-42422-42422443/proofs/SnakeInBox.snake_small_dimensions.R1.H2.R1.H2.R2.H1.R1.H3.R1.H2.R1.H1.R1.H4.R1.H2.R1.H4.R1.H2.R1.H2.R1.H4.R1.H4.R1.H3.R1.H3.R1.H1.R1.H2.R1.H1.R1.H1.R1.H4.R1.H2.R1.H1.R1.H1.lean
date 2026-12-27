import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s35786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457393) (lf 8560081966206000955414) (lf 155653)) (node (lf 3825606697) (lf 1144050653250650117) (lf 3825606697) (lf 3825606697)) (node (lf 12322920480632667160590) (lf 131948912263222) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1085498367919390896) (lf 124805576097828) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1384601) (lf 139646903238684) (lf 122056528592928) (lf 1384601)) (node (lf 3691421747) (lf 117653516173340) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 9372062984415078187066) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050661371723990) (lf 15235530840) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 12013756563) (lf 123154228576310) (lf 855785088431390776) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 138546787041326) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 134705812644037) (lf 1080987063388209242) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260685) (lf 5903624714399380570126) (lf 3260685) (lf 3260685))) (node (node (lf 33537050976269) (lf 1008923973201428566) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217785703672605851654) (lf 918833286070501428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909387) (lf 16845488142) (lf 909387) (lf 909387)) (node (lf 3227973) (lf 14899331086) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204363) (lf 3391869) (lf 10067050518) (lf 1204363)) (node (lf 3959808043) (lf 138546786975772) (lf 3959808043) (lf 3959808043)) (node (lf 101553901350691461298454544) (lf 1144040757645852726) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007267) (lf 16845684774) (lf 2007267) (lf 2007267))) (node (node (lf 7453250302387237781643) (lf 8926216238) (lf 96768029491236) (lf 7453250302387237781643)) (node (lf 33538661720085) (lf 1144031961552699420) (lf 33538661720085) (lf 33538661720085)) (node (lf 12691900407449987383320) (lf 1135019264605634636) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1024123) (lf 78074720927756) (lf 1024123) (lf 1024123))) (node (node (lf 84023517546404981246148614) (lf 139646432886789) (lf 13153894460) (lf 84023517546404981246148614)) (node (lf 1564735) (lf 126450682937390) (lf 1564735) (lf 1564735)) (node (lf 128108608413863) (lf 9371981940512506298464) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408159) (lf 5903651735997144842254) (lf 3408159) (lf 3408159))) (node (node (lf 1288063580436086798) (lf 131950321729626) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 5973286981) (lf 8855446060660679245876) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 124809469132820) (lf 1859755) (lf 1859755)) (node (lf 3440975) (lf 999887088138846228) (lf 3440975) (lf 3440975)))) (node (node (node (lf 122887) (lf 126452897726469) (lf 91269800181786) (lf 122887)) (node (lf 129754184630436) (lf 112155286749212) (lf 129754184630436) (lf 129754184630436)) (node (lf 6107619411) (lf 9371864826031473524794) (lf 6107619411) (lf 6107619411)) (node (lf 8121131109) (lf 15235219512) (lf 8121131109) (lf 8121131109))) (node (node (lf 1187857) (lf 837768495663366196) (lf 828753594928267302) (lf 1187857)) (node (lf 34638441930791) (lf 1117018059967332380) (lf 34638441930791) (lf 34638441930791)) (node (lf 17047486687) (lf 1135024762163740750) (lf 17047486687) (lf 17047486687)) (node (lf 1139548161054703836) (lf 999883789067042828) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5973155865) (lf 1144016568389681157) (lf 999913479639531588) (lf 5973155865)) (node (lf 12416589985) (lf 1144037459110920238) (lf 12416589985) (lf 12416589985)) (node (lf 62129454227529) (lf 9150666050922397696102) (lf 62129454227529) (lf 62129454227529)) (node (lf 3506479) (lf 8560027918612425900046) (lf 3506479) (lf 3506479))) (node (node (lf 11476983971) (lf 1080989262411497477) (lf 11476983971) (lf 11476983971)) (node (lf 13758980291) (lf 9372080995515052818484) (lf 13758980291) (lf 13758980291)) (node (lf 15906676941) (lf 1022405086678351898) (lf 15906676941) (lf 15906676941)) (node (lf 3342681) (lf 855765297222090772) (lf 3342681) (lf 3342681)))) (node (node (node (lf 335889) (lf 6040027141) (lf 114359544709146) (lf 335889)) (node (lf 91277957943850287122137102) (lf 1026922976333217820) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16443285653) (lf 8486511182484352008250) (lf 16443285653) (lf 16443285653)) (node (lf 8523817079) (lf 1022425980218163268) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456909) (lf 1116991671687872517) (lf 14899527718) (lf 11879456909)) (node (lf 66524279119913) (lf 98962086723630) (lf 66524279119913) (lf 66524279119913)) (node (lf 843875) (lf 1080981565830021206) (lf 843875) (lf 843875)) (node (lf 3260675) (lf 7674638245168773726220) (lf 3260675) (lf 3260675))) (node (node (lf 50031738707979) (lf 6040436741) (lf 14765654096) (lf 50031738707979)) (node (lf 11953832472922519257092) (lf 98962086740020) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 132506789388489) (lf 1022408384273760268) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227961) (lf 1044913185855340558) (lf 3227961) (lf 3227961))) (node (node (lf 30239724199971) (lf 1117019160351539302) (lf 30239724199971) (lf 30239724199971)) (node (lf 114912724033677) (lf 1144026463994478646) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114734831) (lf 1022407286104293408) (lf 17114734831) (lf 17114734831)) (node (lf 3506533) (lf 7674539171474529533974) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548871) (lf 3391859) (lf 101165136543766) (lf 548871)) (node (lf 11879653543) (lf 98959536537628) (lf 11879653543) (lf 11879653543)) (node (lf 44535523155985) (lf 1026943867054456886) (lf 44535523155985) (lf 44535523155985)) (node (lf 958563) (lf 1044959919126413348) (lf 958563) (lf 958563))) (node (node (lf 1138699) (lf 9060139054) (lf 108862389141536) (lf 1138699)) (node (lf 12550840499) (lf 126450682937372) (lf 12550840499) (lf 12550840499)) (node (lf 135804116066455) (lf 1117004865827618892) (lf 135804116066455) (lf 135804116066455)) (node (lf 66527500640313) (lf 15235530972) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 83417800140907063963435012) (lf 126452897726518) (lf 999906881764360248) (lf 83417800140907063963435012)) (node (lf 105015911211163) (lf 963872580610506798) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003074085041039229092) (lf 1080990361923141722) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178773) (lf 999880490666328078) (lf 3178773) (lf 3178773))) (node (node (lf 2214813719) (lf 1080981567239487574) (lf 2214813719) (lf 2214813719)) (node (lf 127008023044291) (lf 98962086936628) (lf 127008023044291) (lf 127008023044291)) (node (lf 614443) (lf 1022405086275698708) (lf 614443) (lf 614443)) (node (lf 3162439) (lf 7010438369321756573716) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 3506557) (lf 14899396630) (lf 1597587)) (node (lf 1532075) (lf 918833285130780700) (lf 1532075) (lf 1532075)) (node (lf 132506252353741) (lf 1135043453861691446) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023651) (lf 1022425978875985968) (lf 2023651) (lf 2023651))) (node (node (lf 9887797105876965343236) (lf 126450682675205) (lf 101166076067876) (lf 9887797105876965343236)) (node (lf 101716973740197) (lf 131948912263196) (lf 101716973740197) (lf 101716973740197)) (node (lf 1558312547386998810) (lf 8486529206778466173004) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 2072827) (lf 666609714691473420) (lf 2072827) (lf 2072827))) (node (node (lf 117657945956486) (lf 102263507501114) (lf 720956) (lf 117657945956486)) (node (lf 4228341807) (lf 1080981565829988398) (lf 4228341807) (lf 4228341807)) (node (lf 8781695141208057757862) (lf 9298276029010826690656) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244321) (lf 990876589946519566) (lf 3244321) (lf 3244321))) (node (node (lf 2214830097) (lf 138546787336197) (lf 2214830097) (lf 2214830097)) (node (lf 7047159881) (lf 8855464075059188760628) (lf 7047159881) (lf 7047159881)) (node (lf 1941613) (lf 1022407285433204758) (lf 1941613) (lf 1941613)) (node (lf 3244369) (lf 990882087907393556) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1171591) (lf 139647037456389) (lf 101165404979226) (lf 1171591)) (node (lf 129754184581260) (lf 123151745204252) (lf 129754184581260) (lf 129754184581260)) (node (lf 6107586579) (lf 1080966172667134010) (lf 6107586579) (lf 6107586579)) (node (lf 7852564533) (lf 124808529051708) (lf 7852564533) (lf 7852564533))) (node (node (lf 5435957263) (lf 98964972617780) (lf 855775192826740774) (lf 5435957263)) (node (lf 34638307581975) (lf 1117019159478976540) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287299617) (lf 138546787336270) (lf 53332287299617) (lf 53332287299617)) (node (lf 1720444884832141374) (lf 720652910220017676) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10805780629) (lf 963882479503720524) (lf 13154058308) (lf 10805780629)) (node (lf 12752126112) (lf 1144039658134208558) (lf 12752126112) (lf 12752126112)) (node (lf 66528037642281) (lf 9372063008604333998182) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260721) (lf 7305658328797149446158) (lf 3260721) (lf 3260721))) (node (node (lf 10773132748219717271556) (lf 1117018060839911524) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 44535388921925) (lf 1008908577555300406) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941709) (lf 137999044542490) (lf 1941709) (lf 1941709)) (node (lf 3473755) (lf 999903580813508628) (lf 3473755) (lf 3473755)))) (node (node (node (lf 79791760605869320014184452) (lf 125353251864604) (lf 1044957169676255258) (lf 79791760605869320014184452)) (node (lf 62125695688721) (lf 1135009369000722460) (lf 62125695688721) (lf 62125695688721)) (node (lf 134154513055892) (lf 9371954898024021098554) (lf 134154513055892) (lf 134154513055892)) (node (lf 8523800679) (lf 124809469542470) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027202705) (lf 1135006070465789957) (lf 101166881374256) (lf 14027202705)) (node (lf 12416622761) (lf 1135006070465789998) (lf 12416622761) (lf 12416622761)) (node (lf 1892579) (lf 8855446079352376918102) (lf 1892579) (lf 1892579)) (node (lf 3514795) (lf 101164465455116) (lf 3514795) (lf 3514795))) (node (node (lf 12483518602) (lf 126450682937349) (lf 1818712) (lf 12483518602)) (node (lf 15369543875) (lf 1080962874132054068) (lf 15369543875) (lf 15369543875)) (node (lf 136905372803241) (lf 1022431474018287628) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391803) (lf 999903580410855438) (lf 3391803) (lf 3391803))) (node (node (lf 1035920284480454790) (lf 1135033558861054054) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121509793800333) (lf 131948912164918) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722499121) (lf 124805307662368) (lf 62129722499121) (lf 62129722499121)) (node (lf 3424615) (lf 720658407778156566) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 855766398478565398) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 5234868252) (lf 12416524453) (lf 12416524453)) (node (lf 53331750412305) (lf 1144037459110920246) (lf 53331750412305) (lf 53331750412305)) (node (lf 974931) (lf 124805710315558) (lf 974931) (lf 974931))) (node (node (lf 10403029131) (lf 102263641554990) (lf 14765260832) (lf 10403029131)) (node (lf 12550824083) (lf 139646433083420) (lf 12550824083) (lf 12550824083)) (node (lf 1108003719927611542) (lf 8412679180088710447180) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905775456441) (lf 2056414) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12147925139) (lf 131950455947318) (lf 114361557975096) (lf 12147925139)) (node (lf 1126002723126591642) (lf 1035930175722176558) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892455) (lf 1135039055815114842) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 5903633721598635327502) (lf 3293461) (lf 3293461))) (node (node (lf 4228128791) (lf 1144031961552699397) (lf 4228128791) (lf 4228128791)) (node (lf 1035945575462789254) (lf 1144013269854961716) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2056429) (lf 1022413882368851988) (lf 2056429) (lf 2056429)) (node (lf 3342663) (lf 693635710502256660) (lf 3342663) (lf 3342663)))) (node (node (node (lf 106501) (lf 3408255) (lf 720660606801412122) (lf 106501)) (node (lf 11879669925) (lf 1008905279020367900) (lf 11879669925) (lf 11879669925)) (node (lf 132506252353681) (lf 7896125300132025040954) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056403) (lf 15235153968) (lf 2056403) (lf 2056403))) (node (node (lf 1171471) (lf 136348368306222) (lf 104464611000356) (lf 1171471)) (node (lf 134702322458773) (lf 1026943867054456860) (lf 134702322458773) (lf 134702322458773)) (node (lf 16980386013) (lf 9150666036628746534988) (lf 16980386013) (lf 16980386013)) (node (lf 1711436586065756268) (lf 5903633720499123699724) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214797335) (lf 1026922976333217797) (lf 108864402407486) (lf 2214797335)) (node (lf 69823216672815) (lf 123151745499182) (lf 69823216672815) (lf 69823216672815)) (node (lf 62129454243941) (lf 9150621013826612281444) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260709) (lf 6493974567954688507918) (lf 3260709) (lf 3260709))) (node (node (lf 15100813465) (lf 1026943867054456837) (lf 15100813465) (lf 15100813465)) (node (lf 14027399365) (lf 9150620987438333214772) (lf 14027399365) (lf 14027399365)) (node (lf 8389501029) (lf 1022431474689376278) (lf 8389501029) (lf 8389501029)) (node (lf 3473751) (lf 91269397528596) (lf 3473751) (lf 3473751)))) (node (node (node (lf 204807) (lf 98965106622492) (lf 122056125939738) (lf 204807)) (node (lf 34637904994343) (lf 136347495350300) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134467) (lf 9150548933142830039098) (lf 14430134467) (lf 14430134467)) (node (lf 16712114357) (lf 127558583386172) (lf 16712114357) (lf 16712114357))) (node (node (lf 3288604689) (lf 1008905281503756340) (lf 990896382766727206) (lf 3288604689)) (node (lf 93696104703966975552176150) (lf 1135039055815114780) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123710025212065) (lf 1135030259721961550) (lf 123710025212065) (lf 123710025212065)) (node (lf 140204310257855) (lf 999887087601975308) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1269787) (lf 1035940071326973957) (lf 8560226107782356140102) (lf 1269787)) (node (lf 4765294659) (lf 1144040757645852718) (lf 4765294659) (lf 4765294659)) (node (lf 136904835916005) (lf 9372081028500401651824) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424565) (lf 828740400788733966) (lf 3424565) (lf 3424565))) (node (node (lf 125906229436579) (lf 1135032459349426276) (lf 125906229436579) (lf 125906229436579)) (node (lf 100344827885064449117683724) (lf 1135009369000722486) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584210991) (lf 84669039837210) (lf 7584210991) (lf 7584210991)) (node (lf 3375457) (lf 114359142055956) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1646727) (lf 131950321729564) (lf 747685503100567584) (lf 1646727)) (node (lf 1450153) (lf 112156226453532) (lf 1450153) (lf 1450153)) (node (lf 48934106587207) (lf 9298185936127558189114) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798647) (lf 124808529117264) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 102263507337270) (lf 107763951239216) (lf 1812111379)) (node (lf 16711622809) (lf 5234933806) (lf 16711622809) (lf 16711622809)) (node (lf 64328477483077) (lf 8855473100950141190230) (lf 64328477483077) (lf 64328477483077)) (node (lf 3211529) (lf 999903580276637708) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236557) (lf 131950455947342) (lf 15571075176) (lf 18143888236557)) (node (lf 15369609413) (lf 837768491972378676) (lf 15369609413) (lf 15369609413)) (node (lf 9150634525732254580904) (lf 15234859020) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3522875) (lf 8560181040999756775438) (lf 3522875) (lf 3522875))) (node (node (lf 1384489) (lf 1135039055815114757) (lf 1384489) (lf 1384489)) (node (lf 8707800064226900869260) (lf 1026938369496236086) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510795824) (lf 124805307891744) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3260777) (lf 990879889018322966) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 107762206408726) (lf 1597573)) (node (lf 15637881001) (lf 125351036829724) (lf 15637881001) (lf 15637881001)) (node (lf 62127843418129) (lf 1135032458745249846) (lf 62127843418129) (lf 62127843418129)) (node (lf 679987) (lf 1022431475763118118) (lf 679987) (lf 679987))) (node (node (lf 11476787339) (lf 117653515911173) (lf 7674593222366639472676) (lf 11476787339)) (node (lf 33538661834773) (lf 1035945568885194780) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526963769417) (lf 9298122895628379537484) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905708437688) (lf 6493893502061884063756) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3691192343) (lf 136348502523958) (lf 14899675192) (lf 3691192343)) (node (lf 68723570860061) (lf 1144016568389681198) (lf 68723570860061) (lf 68723570860061)) (node (lf 108203214782563297027211302) (lf 8855464099248444571744) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227927) (lf 7674521152677973508110) (lf 3227927) (lf 3227927))) (node (node (lf 4228079631) (lf 125351037190149) (lf 4228079631) (lf 4228079631)) (node (lf 5436416071) (lf 1080962874132348980) (lf 5436416071) (lf 5436416071)) (node (lf 2056431) (lf 1130511268542185492) (lf 2056431) (lf 2056431)) (node (lf 3457357) (lf 84672327663636) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1155205) (lf 3539327) (lf 999887088541499418) (lf 1155205)) (node (lf 15906250917) (lf 1116991671687872540) (lf 15906250917) (lf 15906250917)) (node (lf 1080987069898653840) (lf 8486421110491804434490) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1728691) (lf 1022425979412856888) (lf 1728691) (lf 1728691))) (node (node (lf 79174434898054) (lf 139646432821253) (lf 6789194543922755797030) (lf 79174434898054)) (node (lf 9002839869819446395028) (lf 1135030259721961500) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 140202833862871) (lf 9372062994310682837068) (lf 140202833862871) (lf 140202833862871)) (node (lf 14020088513050675347516) (lf 6789095450437302304780) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3825410069) (lf 1116994971095728186) (lf 14899724350) (lf 3825410069)) (node (lf 17047216314) (lf 139646433181742) (lf 17047216314) (lf 17047216314)) (node (lf 62129454243881) (lf 9372026978707803340900) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359023) (lf 990879888481452046) (lf 3359023) (lf 3359023))) (node (node (lf 2617548835) (lf 1117015861950873696) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 9298239976024551850036) (lf 1663051) (lf 1663051)) (node (lf 16980517101) (lf 1044959918186889238) (lf 16980517101) (lf 16980517101)) (node (lf 3211609) (lf 828743699323617300) (lf 3211609) (lf 3211609)))) (node (node (node (lf 204805) (lf 112159246352412) (lf 999903581216161818) (lf 204805)) (node (lf 34637770711055) (lf 102259816349724) (lf 34637770711055) (lf 34637770711055)) (node (lf 14161584277) (lf 1080966172667232314) (lf 14161584277) (lf 14161584277)) (node (lf 2007269) (lf 122058542374974) (lf 2007269) (lf 2007269))) (node (node (lf 10805715087) (lf 1035926879268028468) (lf 114360350015526) (lf 10805715087)) (node (lf 31339772813353) (lf 1144052852273938460) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709958095008) (lf 1135039055815114830) (lf 123709958095008) (lf 123709958095008)) (node (lf 1148555360443547838) (lf 90169349013516) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3959644179) (lf 1117004866700378188) (lf 14899789894) (lf 3959644179)) (node (lf 14161600707) (lf 1135043453861691438) (lf 14161600707) (lf 14161600707)) (node (lf 132506789404841) (lf 1022399588180606988) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424567) (lf 101164599672846) (lf 3424567) (lf 3424567))) (node (node (lf 8412526037914533249156) (lf 1080990361923141637) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 112713566560397) (lf 1026932871938015286) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735119) (lf 138003608715290) (lf 8523735119) (lf 8523735119)) (node (lf 3375461) (lf 14899380244) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1646725) (lf 136348502523932) (lf 96767761055776) (lf 1646725)) (node (lf 16174686353) (lf 1080976068271767580) (lf 16174686353) (lf 16174686353)) (node (lf 12618104419557713690646) (lf 9150666026733141884986) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16712130775) (lf 13959454800) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 8926117942) (lf 11811881008) (lf 14161191059)) (node (lf 34638710399003) (lf 125351036895278) (lf 34638710399003) (lf 34638710399003)) (node (lf 107598382910851810972958756) (lf 9372026971011221946454) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3326217) (lf 14765096972) (lf 3326217) (lf 3326217))) (node (node (lf 33537051025421) (lf 139646433083397) (lf 33537051025421) (lf 33537051025421)) (node (lf 56630687899719) (lf 8855274923874838855732) (lf 56630687899719) (lf 56630687899719)) (node (lf 893027) (lf 124804099702798) (lf 893027) (lf 893027)) (node (lf 3309885) (lf 9530179598) (lf 3309885) (lf 3309885))) (node (node (lf 7046766631) (lf 1144046255204073479) (lf 7046766631) (lf 7046766631)) (node (lf 43435743043599) (lf 1135024762163740726) (lf 43435743043599) (lf 43435743043599)) (node (lf 132506789224625) (lf 15235022880) (lf 132506789224625) (lf 132506789224625)) (node (lf 3285391) (lf 6494001593950499291158) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 96767089967126) (lf 548869)) (node (lf 7046832169) (lf 1144050653720461432) (lf 7046832169) (lf 7046832169)) (node (lf 1712209) (lf 136347495645238) (lf 1712209) (lf 1712209)) (node (lf 1085498367650955440) (lf 1022424878559035428) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1646745) (lf 98959536537605) (lf 10737909792) (lf 1646745)) (node (lf 3959857203) (lf 6040436764) (lf 3959857203) (lf 3959857203)) (node (lf 135804653068487) (lf 9372080998813587701818) (lf 135804653068487) (lf 135804653068487)) (node (lf 2039929) (lf 127558583386200) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 125351036895237) (lf 120958627577912) (lf 14161240211)) (node (lf 94905178115550791936065562) (lf 139646432886830) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 134705812644005) (lf 1117015860944044122) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293453) (lf 6124985643284297842702) (lf 3293453) (lf 3293453))) (node (node (lf 10478020867438799962132) (lf 1026938369496236037) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 98531217821732469624815622) (lf 9150503893848021368884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909355) (lf 1022399588717477908) (lf 909355) (lf 909355)) (node (lf 3260741) (lf 127552879132686) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335435) (lf 3416479) (lf 122060555862038) (lf 1335435)) (node (lf 3154468875) (lf 139646432821276) (lf 3154468875) (lf 3154468875)) (node (lf 101553901350691461164236816) (lf 1117024657037197366) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007251) (lf 1022418282294476848) (lf 2007251) (lf 2007251))) (node (node (lf 1155085) (lf 123154228576302) (lf 7010591500505180471332) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 123151745499164) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 50033349713947) (lf 1144026463994593356) (lf 50033349713947) (lf 50033349713947)) (node (lf 1040507) (lf 5682263784414951669772) (lf 1040507) (lf 1040507))) (node (node (lf 83573018345606) (lf 139646903238710) (lf 13288128572) (lf 83573018345606)) (node (lf 34638576148527) (lf 131948912164910) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805189808295) (lf 9150666047623862812768) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490079) (lf 6125012664882062114830) (lf 3490079) (lf 3490079))) (node (node (lf 1288063580033433614) (lf 131948912263175) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 7047028805) (lf 9150593965840568942644) (lf 7047028805) (lf 7047028805)) (node (lf 2056363) (lf 1044959918052671508) (lf 2056363) (lf 2056363)) (node (lf 3457359) (lf 87970862596116) (lf 3457359) (lf 3457359)))) (node (node (node (lf 188423) (lf 136348368306183) (lf 7010555466210603302938) (lf 188423)) (node (lf 1062946280492531852) (lf 5234933788) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 5839151171) (lf 102260621819962) (lf 5839151171) (lf 5839151171)) (node (lf 8121131061) (lf 124807320944700) (lf 8121131061) (lf 8121131061))) (node (node (lf 1140973581) (lf 918833285130780677) (lf 990893084231794726) (lf 1140973581)) (node (lf 34638441930775) (lf 1135032458745249820) (lf 34638441930775) (lf 34638441930775)) (node (lf 139653010940118) (lf 1144031961552699470) (lf 139653010940118) (lf 139653010940118)) (node (lf 2089087) (lf 8559982881516640485388) (lf 2089087) (lf 2089087))) (node (node (lf 10268893333) (lf 112155421147141) (lf 8560226106682844512324) (lf 10268893333)) (node (lf 104465954111648) (lf 1035953265466703918) (lf 104465954111648) (lf 104465954111648)) (node (lf 66527500738633) (lf 9298240003512342544486) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522863) (lf 90169483231246) (lf 3522863) (lf 3522863))) (node (node (lf 12013854883) (lf 1080989263820882020) (lf 12013854883) (lf 12013854883)) (node (lf 13758980235) (lf 918836583665713206) (lf 13758980235) (lf 13758980235)) (node (lf 1941733) (lf 1130491477735243802) (lf 1941733) (lf 1941733)) (node (lf 3359067) (lf 120956211658772) (lf 3359067) (lf 3359067)))) (node (node (node (lf 598033) (lf 6040027143) (lf 10335485978) (lf 598033)) (node (lf 91277957943849737030778894) (lf 1035930175722176540) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134155184259268) (lf 8855446063959214129210) (lf 134155184259268) (lf 134155184259268)) (node (lf 8121147495) (lf 15235317828) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 1116991672560844852) (lf 127554489745446) (lf 14026940557)) (node (lf 11511025036863824265240) (lf 1008905279020367918) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 811075) (lf 1117010363385856086) (lf 811075) (lf 811075)) (node (lf 3293443) (lf 96766418878476) (lf 3293443) (lf 3293443))) (node (node (lf 102264984453258) (lf 123154228576334) (lf 14899871824) (lf 102264984453258)) (node (lf 11953940559313576148996) (lf 1008905279020384308) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835899593) (lf 1022418279878557708) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277113) (lf 9529950222) (lf 3277113) (lf 3277113))) (node (node (lf 56628540203047) (lf 1117019159478976519) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510062301325) (lf 6040436790) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718439) (lf 1022408385615937568) (lf 17114718439) (lf 17114718439)) (node (lf 3539301) (lf 990876590483390486) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 155659) (lf 3424627) (lf 855766396733718550) (lf 155659)) (node (lf 12416524455) (lf 3624255516) (lf 12416524455) (lf 12416524455)) (node (lf 53331750412361) (lf 1080987063388209206) (lf 53331750412361) (lf 53331750412361)) (node (lf 958547) (lf 15235055652) (lf 958547) (lf 958547))) (node (node (lf 1006739467) (lf 102258474074117) (lf 114359947362336) (lf 1006739467)) (node (lf 12148170915) (lf 131948912164892) (lf 12148170915) (lf 12148170915)) (node (lf 1108007568553951430) (lf 1135019264605536332) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872496543863466164312) (lf 1859804) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10182728842672787832836) (lf 131948911968261) (lf 999907981276004408) (lf 10182728842672787832836)) (node (lf 1126004372998078634) (lf 102260621656110) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8707908163813707907236) (lf 1135033558256894042) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3195157) (lf 8559955861018387841038) (lf 3195157) (lf 3195157))) (node (node (lf 2214813711) (lf 1117010363385823237) (lf 2214813711) (lf 2214813711)) (node (lf 963880284776317062) (lf 1080962874132250676) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 109412288176133264657432618) (lf 1022407285298987028) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3211591) (lf 675621313871790100) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597603) (lf 3539325) (lf 127553416003606) (lf 1597603)) (node (lf 1400971) (lf 98961281417244) (lf 1400971) (lf 1400971)) (node (lf 123709085556881) (lf 1144050653250650166) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023635) (lf 1022431476434206768) (lf 2023635) (lf 2023635))) (node (node (lf 13758472331) (lf 126452763508782) (lf 855774093315112996) (lf 13758472331)) (node (lf 101716973740181) (lf 136347495645212) (lf 101716973740181) (lf 101716973740181)) (node (lf 12765696388194831515674) (lf 8855473095452583051340) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2089211) (lf 7010429357724455305228) (lf 2089211) (lf 2089211))) (node (node (lf 117657878806662) (lf 963872583764852794) (lf 1802300) (lf 117657878806662)) (node (lf 69823216705583) (lf 1117010363385823278) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076843046387410583718) (lf 9372063005305799114848) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277089) (lf 999883789201260558) (lf 3277089) (lf 3277089))) (node (node (lf 6509830173) (lf 138547391594586) (lf 6509830173) (lf 6509830173)) (node (lf 13490512069) (lf 9150611980239078457396) (lf 13490512069) (lf 13490512069)) (node (lf 7584194661) (lf 1022408384944848918) (lf 7584194661) (lf 7584194661)) (node (lf 3342673) (lf 90169885884436) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1237127) (lf 3087237125) (lf 855768595756974106) (lf 1237127)) (node (lf 26941189349415) (lf 125351036895260) (lf 26941189349415) (lf 26941189349415)) (node (lf 1761491) (lf 1116994970222968890) (lf 1761491) (lf 1761491)) (node (lf 16980582645) (lf 15234433084) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214731789) (lf 963869282075574277) (lf 120957419618342) (lf 2214731789)) (node (lf 65424633159703) (lf 1135033558256893980) (lf 65424633159703) (lf 65424633159703)) (node (lf 193520556769312) (lf 139646433181774) (lf 193520556769312) (lf 193520556769312)) (node (lf 1720444884832075838) (lf 7010483400919983849484) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 12416393365) (lf 112159112249420) (lf 14899773508) (lf 12416393365)) (node (lf 104465954111648) (lf 1080990361923141678) (lf 104465954111648) (lf 104465954111648)) (node (lf 108807751456828358694338600) (lf 9372081023002843512934) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309873) (lf 91268994875406) (lf 3309873) (lf 3309873))) (node (node (lf 10773348927599102173188) (lf 1117018059967332359) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 42336231399437) (lf 1026922976333217846) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211047) (lf 1022425977399590938) (lf 7584211047) (lf 7584211047)) (node (lf 3490139) (lf 104463537258516) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1187975) (lf 125353386082332) (lf 14899429402) (lf 1187975)) (node (lf 1369121227842846736) (lf 1144016568389681180) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1098999269451923604) (lf 8486529196882861523002) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8523800663) (lf 1044959921408114758) (lf 8523800663) (lf 8523800663))) (node (node (lf 7674638256168252850316) (lf 1135006071070359604) (lf 120958090706992) (lf 7674638256168252850316)) (node (lf 12416622745) (lf 1144013269854748718) (lf 12416622745) (lf 12416622745)) (node (lf 1859779) (lf 9150593984532266614870) (lf 1859779) (lf 1859779)) (node (lf 3547567) (lf 855760899175579660) (lf 3547567) (lf 3547567))) (node (node (lf 102264984453258) (lf 126452763508814) (lf 15570108504) (lf 102264984453258)) (node (lf 13758963909) (lf 1116991671687888948) (lf 13758963909) (lf 13758963909)) (node (lf 9150666052579048063176) (lf 124803965714444) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3440955) (lf 104463134605326) (lf 3440955) (lf 3440955))) (node (node (lf 1035920284480454790) (lf 1135033558995271782) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886822541) (lf 136347495546934) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454063665) (lf 1022424878290599968) (lf 62129454063665) (lf 62129454063665)) (node (lf 3457383) (lf 7010483406417541988374) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 990896381692985366) (lf 1138821)) (node (lf 15637749925) (lf 117653515911196) (lf 15637749925) (lf 15637749925)) (node (lf 62127843434513) (lf 1035953265466703926) (lf 62127843434513) (lf 62127843434513)) (node (lf 974899) (lf 1022421580158320678) (lf 974899) (lf 974899))) (node (node (lf 11476770955) (lf 112159112134702) (lf 1044957170078908448) (lf 11476770955)) (node (lf 837768498751226002) (lf 117653784674332) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108007568553853078) (lf 8486466156383682871372) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905641238713) (lf 15571116136) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12147957909) (lf 136347495350277) (lf 122058139435064) (lf 12147957909)) (node (lf 9224227823600260169882) (lf 1080966172666970158) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731273252903) (lf 1144046255204073562) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326229) (lf 6124994650483552600078) (lf 3326229) (lf 3326229))) (node (node (lf 4228128783) (lf 1144031962022789206) (lf 4228128783) (lf 4228128783)) (node (lf 1035945575395639430) (lf 8855401024664405458996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941707) (lf 1022418280415428628) (lf 1941707) (lf 1941707)) (node (lf 3375437) (lf 7010456383720266088468) (lf 3375437) (lf 3375437)))) (node (node (node (lf 172037) (lf 3441023) (lf 7010483408616565243930) (lf 172037)) (node (lf 11879669901) (lf 1026919677798285340) (lf 11879669901) (lf 11879669901)) (node (lf 1080987069898653896) (lf 918836584605384762) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2056371) (lf 16845766704) (lf 2056371) (lf 2056371))) (node (node (lf 5301739535) (lf 138546786975749) (lf 114360215797796) (lf 5301739535)) (node (lf 828761849185206420) (lf 1035951066443415580) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 139103322218701) (lf 9298239989218691383372) (lf 139103322218701) (lf 139103322218701)) (node (lf 14020088513050675347516) (lf 675616913946230796) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3825410071) (lf 1026922978548154426) (lf 114361960628286) (lf 3825410071)) (node (lf 8523341879) (lf 125351037190190) (lf 8523341879) (lf 8523341879)) (node (lf 66527500755045) (lf 9298194966416557129828) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309861) (lf 720654009731645454) (lf 3309861) (lf 3309861))) (node (node (lf 15100813457) (lf 1035951066443415557) (lf 15100813457) (lf 15100813457)) (node (lf 15638012101) (lf 9298194940028278063156) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 124804636803094) (lf 7315693645) (lf 7315693645)) (node (lf 3490135) (lf 7010555462912068419604) (lf 3490135) (lf 3490135)))) (node (node (node (lf 335879) (lf 9060139036) (lf 10335256602) (lf 335879)) (node (lf 26941189316623) (lf 138546787041308) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 9298122885732774887482) (lf 14430134419) (lf 14430134419)) (node (lf 16980549861) (lf 1859644) (lf 16980549861) (lf 16980549861))) (node (node (lf 5436088337) (lf 1026919677798285317) (lf 999903582021468198) (lf 5436088337)) (node (lf 93696104730989123407757334) (lf 1144046255204073500) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123710025113761) (lf 1080990361923141710) (lf 123710025113761) (lf 123710025113761)) (node (lf 140203773386943) (lf 87970325725196) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3959660571) (lf 1035940073407561804) (lf 114362497499206) (lf 3959660571)) (node (lf 13356277955) (lf 1117024657037197358) (lf 13356277955) (lf 13356277955)) (node (lf 128108608659657) (lf 9372081032898448162936) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473717) (lf 990893082621181966) (lf 3473717) (lf 3473717))) (node (node (lf 12148088997) (lf 1144039658134208517) (lf 12148088997) (lf 12148088997)) (node (lf 12249124497688531386380) (lf 1144016568389681206) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735143) (lf 124804905238554) (lf 8523735143) (lf 8523735143)) (node (lf 3408225) (lf 9932832788) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1187973) (lf 136347495137285) (lf 8560036935707285307424) (lf 1187973)) (node (lf 16174686377) (lf 1008918473160097820) (lf 16174686377) (lf 16174686377)) (node (lf 48934106488855) (lf 9371972912422530613306) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 124809335406672) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 102263641554998) (lf 108863462883376) (lf 10134659219)) (node (lf 1116994424494424216) (lf 117653515976750) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 57731139018789) (lf 9298194958719975735382) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227913) (lf 104463000387596) (lf 3227913) (lf 3227913))) (node (node (lf 33537319477275) (lf 136347495546885) (lf 33537319477275) (lf 33537319477275)) (node (lf 8412634141899923931268) (lf 837768492777685044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150666052579047833768) (lf 1022398488803180558) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3195197) (lf 108861181181966) (lf 3195197) (lf 3195197))) (node (node (lf 2751782949) (lf 1135039056419192944) (lf 2751782949) (lf 2751782949)) (node (lf 8707854109071898132620) (lf 1035945568885194806) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507191877809) (lf 124809335013408) (lf 132507191877809) (lf 132507191877809)) (node (lf 3359083) (lf 999887088273063958) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 108861718052886) (lf 1138823)) (node (lf 8560118009301034123428) (lf 126450682675228) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 62128917192777) (lf 1144039658134208566) (lf 62128917192777) (lf 62128917192777)) (node (lf 111830139851395718072385586) (lf 124805710544934) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13624270987) (lf 117656670355502) (lf 91270471270436) (lf 13624270987)) (node (lf 33538930286629) (lf 1080981565829988380) (lf 33538930286629) (lf 33538930286629)) (node (lf 12691792317210438467608) (lf 9371909871923351961676) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1121531563521933496) (lf 7010402336126691033100) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5838675991) (lf 138546787041285) (lf 127555697705016) (lf 5838675991)) (node (lf 68723570810909) (lf 963882476215304238) (lf 68723570810909) (lf 68723570810909)) (node (lf 131407277777095) (lf 9150612004428334268512) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293463) (lf 990874390923231246) (lf 3293463) (lf 3293463))) (node (node (lf 4228046863) (lf 125353251864666) (lf 4228046863) (lf 4228046863)) (node (lf 5973286983) (lf 1116991671688183860) (lf 5973286983) (lf 5973286983)) (node (lf 1958091) (lf 1022425976996937748) (lf 1958091) (lf 1958091)) (node (lf 3490125) (lf 720657308266528788) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1220741) (lf 9060335621) (lf 87971265249306) (lf 1220741)) (node (lf 15906250893) (lf 1135006070465789980) (lf 15906250893) (lf 15906250893)) (node (lf 1080987069898621072) (lf 8855355991966666555450) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 9224480056518695862450) (lf 1022431476971077688) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 79174434898054) (lf 139646903238702) (lf 999895885439959078) (lf 79174434898054)) (node (lf 1098977826827436180) (lf 1144037459110920220) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 139653010940118) (lf 9372081008709192351820) (lf 139653010940118) (lf 139653010940118)) (node (lf 1139548161054703836) (lf 693631312455745548) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5972893717) (lf 1116994970222804999) (lf 127556100358206) (lf 5972893717)) (node (lf 12819308721) (lf 1080987063388209198) (lf 12819308721) (lf 12819308721)) (node (lf 66527500755017) (lf 9298276031209849946212) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408175) (lf 999887087736193038) (lf 3408175) (lf 3408175))) (node (node (lf 11208532131) (lf 1135030260326170720) (lf 11208532131) (lf 11208532131)) (node (lf 5302231115) (lf 9372026952319524274228) (lf 5302231115) (lf 5302231115)) (node (lf 16175177933) (lf 10067140630) (lf 16175177933) (lf 16175177933)) (node (lf 3227993) (lf 7010591491709087449108) (lf 3227993) (lf 3227993)))) (node (node (node (lf 335877) (lf 9060335644) (lf 104463939911706) (lf 335877)) (node (lf 91276186993368266130636814) (lf 963872580610506780) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16443482309) (lf 1116994970223067194) (lf 16443482309) (lf 16443482309)) (node (lf 16443547829) (lf 138003609010238) (lf 16443547829) (lf 16443547829))) (node (node (lf 11879456911) (lf 1035926879402246196) (lf 122056931475494) (lf 11879456911)) (node (lf 66524279136309) (lf 98959670804526) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709957996704) (lf 1144046255204073550) (lf 123709957996704) (lf 123709957996704)) (node (lf 1148555359906676926) (lf 7010510422517748121612) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 3959644171) (lf 1135019264605519877) (lf 127556637229126) (lf 3959644171)) (node (lf 8338874188302428700867) (lf 1144050653250650158) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136904835915977) (lf 1022401787203895308) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473719) (lf 855761998687207438) (lf 3473719) (lf 3473719))) (node (node (lf 1368103) (lf 1080990363332509798) (lf 1368103) (lf 1368103)) (node (lf 121509793849485) (lf 1080976068271767606) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735087) (lf 1044959918455324698) (lf 8523735087) (lf 8523735087)) (node (lf 3391845) (lf 127553281785876) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1253521) (lf 138546786828293) (lf 101165807632416) (lf 1253521)) (node (lf 16174686377) (lf 1117004865827602460) (lf 16174686377) (lf 16174686377)) (node (lf 12618104419007622332438) (lf 9298239979323086733370) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114783975) (lf 15235416144) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403111059) (lf 117653515976709) (lf 14765391920) (lf 10403111059)) (node (lf 33539064422427) (lf 126450682740782) (lf 33539064422427) (lf 33539064422427)) (node (lf 107598678058756990325784612) (lf 9298276023513268551766) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3178765) (lf 14899314700) (lf 3178765) (lf 3178765))) (node (node (lf 18143888187405) (lf 139646903238734) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630151012419) (lf 9150422829054728552500) (lf 56630151012419) (lf 56630151012419)) (node (lf 893003) (lf 1022431474152505358) (lf 893003) (lf 893003)) (node (lf 3350935) (lf 122060555796494) (lf 3350935) (lf 3350935))) (node (node (lf 3288670245) (lf 1135043453861691397) (lf 3288670245) (lf 3288670245)) (node (lf 12322920481182758551622) (lf 123151745499190) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1085498367919587536) (lf 16845635616) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3375473) (lf 747680005542428694) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 90119) (lf 3506545) (lf 828744798835245078) (lf 90119)) (node (lf 7046897705) (lf 1144052852273938437) (lf 7046897705) (lf 7046897705)) (node (lf 53331750412365) (lf 138546787336246) (lf 53331750412365) (lf 53331750412365)) (node (lf 1085497268139327664) (lf 1022425978070679588) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1646761) (lf 98964972404782) (lf 999903581618815008) (lf 1646761)) (node (lf 3959873587) (lf 123151745400860) (lf 3959873587) (lf 3959873587)) (node (lf 122609976533143) (lf 963882476215320652) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528306077785) (lf 1859672) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 7748434236364146507923) (lf 125353251864630) (lf 12348522552) (lf 7748434236364146507923)) (node (lf 94905178124557991190806554) (lf 918836583665713198) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 128108474179749) (lf 1080989262411497562) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326221) (lf 7010429358823966933006) (lf 3326221) (lf 3326221))) (node (node (lf 10478020867438799962124) (lf 1035945571099918422) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 98531217821735768226848774) (lf 9298077846437966217268) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811083) (lf 1022401787740766228) (lf 811083) (lf 811083)) (node (lf 3293509) (lf 5903633724897170210836) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597579) (lf 3441021) (lf 14765178902) (lf 1597579)) (node (lf 3959775243) (lf 98959670804508) (lf 3959775243) (lf 3959775243)) (node (lf 123709085556937) (lf 1135039055815114806) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007219) (lf 124806381404208) (lf 2007219) (lf 2007219))) (node (node (lf 9887580933094851559428) (lf 125351036829701) (lf 990893084097576996) (lf 9887580933094851559428)) (node (lf 93091568007182266614972436) (lf 125351037190172) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1558312547387064394) (lf 8855446073854818779212) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1007707) (lf 6051198665889813790732) (lf 1007707) (lf 1007707))) (node (node (lf 963853893275631750) (lf 139647037456438) (lf 120960238354492) (lf 963853893275631750)) (node (lf 4228341815) (lf 136347495546926) (lf 4228341815) (lf 4228341815)) (node (lf 9076870068535266394310) (lf 9298240000213807661152) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522847) (lf 7010456380421731205134) (lf 3522847) (lf 3522847))) (node (node (lf 1318945) (lf 136347495645189) (lf 1318945) (lf 1318945)) (node (lf 5973352521) (lf 9298167918430513791028) (lf 5973352521) (lf 5973352521)) (node (lf 1663147) (lf 1022401787874983958) (lf 1663147) (lf 1663147)) (node (lf 3490127) (lf 7010501419716539875348) (lf 3490127) (lf 3490127)))) (node (node (node (lf 319495) (lf 138547525812229) (lf 96767358402586) (lf 319495)) (node (lf 129754184630412) (lf 117653515976732) (lf 129754184630412) (lf 129754184630412)) (node (lf 5839151123) (lf 1008908577555464250) (lf 5839151123) (lf 5839151123)) (node (lf 8389566565) (lf 124807723647036) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214731791) (lf 918833288956182580) (lf 8560118003799113007142) (lf 2214731791)) (node (lf 31339772698647) (lf 1144039658134208540) (lf 31339772698647) (lf 31339772698647)) (node (lf 17047478486) (lf 131948912263246) (lf 17047478486) (lf 17047478486)) (node (lf 1720444884832141422) (lf 84671790792716) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10805780631) (lf 112159112151116) (lf 114362363281476) (lf 10805780631)) (node (lf 12752191664) (lf 1080989262411497518) (lf 12752191664) (lf 12752191664)) (node (lf 66527500738601) (lf 9372026979807314968678) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211569) (lf 7010510423617259749390) (lf 3211569) (lf 3211569))) (node (node (lf 1351717) (lf 1080989263955099748) (lf 1351717) (lf 1351717)) (node (lf 112163810721930) (lf 102259816349750) (lf 112163810721930) (lf 112163810721930)) (node (lf 16980484301) (lf 1022418280818081818) (lf 16980484301) (lf 16980484301)) (node (lf 3391835) (lf 1044916484390223892) (lf 3391835) (lf 3391835)))) (node (node (node (lf 335897) (lf 9060433948) (lf 122060555894810) (lf 335897)) (node (lf 1450033) (lf 1080966172666970140) (lf 1450033) (lf 1450033)) (node (lf 120960373522580) (lf 9150593969139103825978) (lf 120960373522580) (lf 120960373522580)) (node (lf 8121147479) (lf 1022431477910601798) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879587985) (lf 1116991671687872519) (lf 990893084902883376) (lf 11879587985)) (node (lf 11511308765289750265880) (lf 1080962874132037678) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 811043) (lf 1135024762163773526) (lf 811043) (lf 811043)) (node (lf 3416479) (lf 828739301277106188) (lf 3416479) (lf 3416479))) (node (node (lf 10403070090) (lf 125351037091845) (lf 127557308317776) (lf 10403070090)) (node (lf 13758931139) (lf 1026919677798301748) (lf 13758931139) (lf 13758931139)) (node (lf 136904835899561) (lf 124803965485068) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309881) (lf 7231979438893234110478) (lf 3309881) (lf 3309881))) (node (node (lf 88859811084653856798556166) (lf 1117019160485757030) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323533) (lf 123151745400886) (lf 130306155323533) (lf 130306155323533)) (node (lf 139654084813030) (lf 1022413883174158368) (lf 139654084813030) (lf 139654084813030)) (node (lf 3359079) (lf 999883789738131478) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548875) (lf 3473779) (lf 122055857504278) (lf 548875)) (node (lf 15637749927) (lf 102258474074140) (lf 15637749927) (lf 15637749927)) (node (lf 62127843434569) (lf 1117015860944044086) (lf 62127843434569) (lf 62127843434569)) (node (lf 958515) (lf 1022413883576811558) (lf 958515) (lf 958515))) (node (node (lf 1812045835) (lf 102263507337262) (lf 10738139168) (lf 1812045835)) (node (lf 12148170899) (lf 136347495546908) (lf 12148170899) (lf 12148170899)) (node (lf 999917328870719638) (lf 1144026463994495052) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13872496543863466164280) (lf 2056412) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10182836929063844724740) (lf 131950321729590) (lf 108863999754296) (lf 10182836929063844724740)) (node (lf 1126004372998078618) (lf 1008908577555300398) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9003056068993060733092) (lf 1144040757645852762) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227925) (lf 81373390077966) (lf 3227925) (lf 3227925))) (node (node (lf 4228128795) (lf 1117010364258517078) (lf 4228128795) (lf 4228128795)) (node (lf 1035937878814244998) (lf 1116991671688085556) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958125) (lf 1130493676355878932) (lf 1958125) (lf 1958125)) (node (lf 3227975) (lf 82473304375316) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 6125039693076896153626) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 963869282075574300) (lf 12550758563) (lf 12550758563)) (node (lf 132505178579089) (lf 1144052852273938486) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023603) (lf 124806381633584) (lf 2023603) (lf 2023603))) (node (node (lf 13758505101) (lf 131950321729582) (lf 120957285400612) (lf 13758505101)) (node (lf 99517816152213) (lf 138546787336220) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765696388194831515674) (lf 9150621000632472748108) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2056379) (lf 8559955859918876213260) (lf 2056379) (lf 2056379))) (node (node (lf 1253401) (lf 102263507599418) (lf 1818684) (lf 1253401)) (node (lf 8523341883) (lf 1135024762163740718) (lf 8523341883) (lf 8523341883)) (node (lf 9076870067985174806694) (lf 9372081019704308629600) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195173) (lf 84671925010446) (lf 3195173) (lf 3195173))) (node (node (lf 6509830169) (lf 138546787336199) (lf 6509830169) (lf 6509830169)) (node (lf 14027399367) (lf 9371972909123995729972) (lf 14027399367) (lf 14027399367)) (node (lf 8389533805) (lf 1022418280549646358) (lf 8389533805) (lf 8389533805)) (node (lf 3408215) (lf 7010510426915794632724) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1368199) (lf 8925855772) (lf 936833390257602586) (lf 1368199)) (node (lf 34637904994347) (lf 126450682740764) (lf 34637904994347) (lf 34637904994347)) (node (lf 1728707) (lf 1135009369000886330) (lf 1728707) (lf 1728707)) (node (lf 16712114405) (lf 15235530812) (lf 16712114405) (lf 16712114405))) (node (node (lf 3288473613) (lf 963869285229969460) (lf 1044926379994873894) (lf 3288473613)) (node (lf 93696104730989123407855654) (lf 1144040757645852700) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 193520556703776) (lf 1080987063388209230) (lf 193520556703776) (lf 193520556703776)) (node (lf 14093884496544902529086) (lf 7674566187574735667212) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416458905) (lf 1026932871938015237) (lf 127556503011396) (lf 12416458905)) (node (lf 12349472928) (lf 1117019159478976558) (lf 12349472928) (lf 12349472928)) (node (lf 108807751488355205353373736) (lf 9298276037806919712880) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3375413) (lf 7305703364793423233038) (lf 3375413) (lf 3375413))) (node (node (lf 12148056227) (lf 1117018060974129252) (lf 12148056227) (lf 12148056227)) (node (lf 44535388872717) (lf 1080966172666970166) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 1022431474957811738) (lf 8523751535) (lf 8523751535)) (node (lf 3539291) (lf 107762072190996) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1253511) (lf 126450682527749) (lf 127553684439066) (lf 1253511)) (node (lf 11216124826914795094032) (lf 112155421147164) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134155184144532) (lf 8855464078357723643962) (lf 134155184144532) (lf 134155184144532)) (node (lf 8523800631) (lf 15235334214) (lf 8523800631) (lf 8523800631))) (node (node (lf 1204243) (lf 1144013269854748677) (lf 11811651632) (lf 1204243)) (node (lf 16711622837) (lf 102258474139694) (lf 16711622837) (lf 16711622837)) (node (lf 1859747) (lf 8486529212276024311894) (lf 1859747) (lf 1859747)) (node (lf 3383707) (lf 120955674787852) (lf 3383707) (lf 3383707))) (node (node (lf 102264984453258) (lf 131948912164869) (lf 1818844) (lf 102264984453258)) (node (lf 125907840344261) (lf 1144013269854765108) (lf 125907840344261) (lf 125907840344261)) (node (lf 9150666052579048063144) (lf 124809469067276) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473723) (lf 999906878945787918) (lf 3473723) (lf 3473723))) (node (node (lf 126455112851590) (lf 1144040757645852677) (lf 126455112851590) (lf 126455112851590)) (node (lf 130306960629901) (lf 138546787237942) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577312605488510992464) (lf 1022425977802244128) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3506535) (lf 7674566193072293806102) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 999903580947726358) (lf 1204357)) (node (lf 12416589993) (lf 6040174620) (lf 12416589993) (lf 12416589993)) (node (lf 62127843418185) (lf 1080989262411497526) (lf 62127843418185) (lf 62127843418185)) (node (lf 811091) (lf 1022424878693253158) (lf 811091) (lf 811091))) (node (node (lf 13624254603) (lf 5234868229) (lf 14899478560) (lf 13624254603)) (node (lf 1482805) (lf 1008923970718318620) (lf 1482805) (lf 1482805)) (node (lf 53332287348809) (lf 8855401037858544992332) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905708437736) (lf 5903597691702104670220) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 810731505810817156) (lf 136348368306230) (lf 12348751928) (lf 810731505810817156)) (node (lf 33539064504349) (lf 1116994970222805038) (lf 33539064504349) (lf 33539064504349)) (node (lf 108203214782563847118798918) (lf 1135043453861691482) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162391) (lf 675618013457858574) (lf 3162391) (lf 3162391))) (node (node (lf 1812127759) (lf 1144031962157006934) (lf 1812127759) (lf 1812127759)) (node (lf 1646665) (lf 9150548929844295155764) (lf 1646665) (lf 1646665)) (node (lf 1941675) (lf 124804502355988) (lf 1941675) (lf 1941675)) (node (lf 3391821) (lf 999883789603913748) (lf 3391821) (lf 3391821)))) (node (node (node (lf 303109) (lf 3473791) (lf 7674566195271317061658) (lf 303109)) (node (lf 11476967565) (lf 1035926877187244060) (lf 11476967565) (lf 11476967565)) (node (lf 1008921229187940496) (lf 8265060181606887161914) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1859795) (lf 124806918275128) (lf 1859795) (lf 1859795))) (node (node (lf 5301985295) (lf 138547391594542) (lf 14899511332) (lf 5301985295)) (node (lf 1098979476296319140) (lf 1080987063388209180) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16980353229) (lf 9372026965513663807564) (lf 16980353229) (lf 16980353229)) (node (lf 1711436586065756220) (lf 999881590043754508) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 5972893719) (lf 1080966174076698682) (lf 12751405118) (lf 5972893719)) (node (lf 8523341871) (lf 131948912263214) (lf 8523341871) (lf 8523341871)) (node (lf 66528037642343) (lf 9371981942711529554020) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227943) (lf 7010483402019495477262) (lf 3227943) (lf 3227943))) (node (node (lf 123156108083344) (lf 1080987064797626464) (lf 123156108083344) (lf 123156108083344)) (node (lf 15638077641) (lf 9371981916323250487348) (lf 15638077641) (lf 15638077641)) (node (lf 8389501005) (lf 124809334931478) (lf 8389501005) (lf 8389501005)) (node (lf 3539287) (lf 990888684977258516) (lf 3539287) (lf 3539287)))) (node (node (node (lf 598023) (lf 102263641554972) (lf 7674701303260138422298) (lf 598023)) (node (lf 34637904994319) (lf 139646432886812) (lf 34637904994319) (lf 34637904994319)) (node (lf 14832787653) (lf 1008908577555562554) (lf 14832787653) (lf 14832787653)) (node (lf 2072821) (lf 2056252) (lf 2072821) (lf 2072821))) (node (node (lf 5436219409) (lf 1026919680013271092) (lf 104464745218086) (lf 5436219409)) (node (lf 93696104730988573316399126) (lf 1135043453861691420) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709890896033) (lf 1135033558256894030) (lf 123709890896033) (lf 123709890896033)) (node (lf 1148555360443678942) (lf 738667308729532428) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 6107144219) (lf 1080976069681348684) (lf 1044943972181147718) (lf 6107144219)) (node (lf 13624713411) (lf 1135039055815114798) (lf 13624713411) (lf 13624713411)) (node (lf 128108608659625) (lf 1022395190134030348) (lf 128108608659625) (lf 128108608659625)) (node (lf 3522869) (lf 999900281875922958) (lf 3522869) (lf 3522869))) (node (node (lf 15369314469) (lf 1144039658604183652) (lf 15369314469) (lf 15369314469)) (node (lf 12249124496039062568972) (lf 963882476215304246) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449927759) (lf 138003474497562) (lf 7449927759) (lf 7449927759)) (node (lf 3490145) (lf 122060555845652) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1253509) (lf 136348368306204) (lf 91270202834976) (lf 1253509)) (node (lf 1450129) (lf 1026932871938015260) (lf 1450129) (lf 1450129)) (node (lf 12618104419557713788998) (lf 8855473085556978401338) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17114800375) (lf 124809469624400) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403094675) (lf 112155286749189) (lf 114361021104176) (lf 10403094675)) (node (lf 1531963) (lf 6040240174) (lf 1531963) (lf 1531963)) (node (lf 107598678076773038304280644) (lf 9150666042126304673878) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260681) (lf 114358605185036) (lf 3260681) (lf 3260681))) (node (node (lf 15944730714125) (lf 138546787237893) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 8264979113515059462196) (lf 1630279) (lf 1630279)) (node (lf 9150666052578913616040) (lf 1022405085873045518) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3244349) (lf 114358739402766) (lf 3244349) (lf 3244349))) (node (node (lf 3288670247) (lf 1144046255204073477) (lf 3288670247) (lf 3288670247)) (node (lf 8707854107422429315212) (lf 1080981565829988406) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057856721) (lf 138003608764448) (lf 132507057856721) (lf 132507057856721)) (node (lf 3391851) (lf 87970996813846) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 114359276273686) (lf 1204359)) (node (lf 1400875) (lf 131948911902748) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 1080990361923141686) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023669) (lf 1044959919260631078) (lf 2023669) (lf 2023669))) (node (node (lf 11476885643) (lf 117656804573230) (lf 6789194542823244169252) (lf 11476885643)) (node (lf 33538930286613) (lf 1117010363385823260) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691900403601495359512) (lf 1080976068271882316) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 136905708339384) (lf 7674485122781442850828) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 3691175955) (lf 138547391594550) (lf 122058541875260) (lf 3691175955)) (node (lf 1423171021246464028) (lf 1144026463994478638) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 131407277777063) (lf 8855473106447699329120) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490077) (lf 999881590177972238) (lf 3490077) (lf 3490077))) (node (node (lf 1288063580436119574) (lf 126450683035653) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 7047028807) (lf 1135006070466101300) (lf 7047028807) (lf 7047028807)) (node (lf 1958059) (lf 1022431474555158548) (lf 1958059) (lf 1958059)) (node (lf 3359055) (lf 7010483405318030360596) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1351813) (lf 117656804573189) (lf 90170288537626) (lf 1351813)) (node (lf 15906152589) (lf 1144013269854748700) (lf 15906152589) (lf 15906152589)) (node (lf 8855446076609772716176) (lf 9150503897146556252218) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007157) (lf 124806918504504) (lf 2007157) (lf 2007157))) (node (node (lf 9664848006) (lf 139647037456430) (lf 8560081975002093977638) (lf 9664848006)) (node (lf 1098979476296204436) (lf 1035953265466703900) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15034212566) (lf 1080981565829988430) (lf 15034212566) (lf 15034212566)) (node (lf 139105000128748) (lf 7010456379322219577356) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 3825475609) (lf 1135009369000722437) (lf 999907982081310788) (lf 3825475609)) (node (lf 12819308705) (lf 1117015860944044078) (lf 12819308705) (lf 12819308705)) (node (lf 66527500754985) (lf 9372063007504822370404) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440943) (lf 87970459942926) (lf 3440943) (lf 3440943))) (node (node (lf 11476967587) (lf 1035953265466703877) (lf 11476967587) (lf 11476967587)) (node (lf 6107537483) (lf 9298276004821570879540) (lf 6107537483) (lf 6107537483)) (node (lf 1974509) (lf 15234940950) (lf 1974509) (lf 1974509)) (node (lf 3277145) (lf 990893083023835156) (lf 3277145) (lf 3277145)))) (node (node (node (lf 598021) (lf 117653515763717) (lf 107762474844186) (lf 598021)) (node (lf 91277957943850287122169894) (lf 102260621656092) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14832672917) (lf 1135009369000984634) (lf 14832672917) (lf 14832672917)) (node (lf 2007221) (lf 15235268670) (lf 2007221) (lf 2007221))) (node (node (lf 14026940559) (lf 1080962874132037637) (lf 11140792358) (lf 14026940559)) (node (lf 66524279136297) (lf 837768490630152238) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709823778976) (lf 1135043453861691470) (lf 123709823778976) (lf 123709823778976)) (node (lf 9408965512754617893054) (lf 91268860657676) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6107389979) (lf 1135019265209892940) (lf 1044949469739286608) (lf 6107389979)) (node (lf 1613893) (lf 1144052852273938478) (lf 1613893) (lf 1613893)) (node (lf 136904835915945) (lf 1022405085738827788) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522871) (lf 120955809005582) (lf 3522871) (lf 3522871))) (node (node (lf 56628003282983) (lf 1080990363466727526) (lf 56628003282983) (lf 56628003282983)) (node (lf 121510062301381) (lf 1117004865827602486) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449731119) (lf 15234973722) (lf 7449731119) (lf 7449731119)) (node (lf 3424613) (lf 5903651740395191353366) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1384593) (lf 138546786828295) (lf 855771894291857440) (lf 1384593)) (node (lf 16174686353) (lf 1135019264605519900) (lf 16174686353) (lf 16174686353)) (node (lf 122609976631495) (lf 9372026955618059157562) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114783959) (lf 16846028880) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013723795) (lf 117656670355510) (lf 14899609648) (lf 12013723795)) (node (lf 94905178124558541550665770) (lf 131948911968302) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 107598678076771388835266596) (lf 9372062999808240975958) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195149) (lf 127552744914956) (lf 3195149) (lf 3195149))) (node (node (lf 33537319477269) (lf 139647037456462) (lf 33537319477269) (lf 33537319477269)) (node (lf 56630687948871) (lf 9371783757939645825076) (lf 56630687948871) (lf 56630687948871)) (node (lf 892971) (lf 124804099932174) (lf 892971) (lf 892971)) (node (lf 3547567) (lf 14765113358) (lf 3547567) (lf 3547567))) (node (node (lf 3825541157) (lf 1135043454465704056) (lf 3825541157) (lf 3825541157)) (node (lf 12322920481182758551566) (lf 125351037190198) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1085498367919587504) (lf 1022408385884373028) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 3408241) (lf 999890386807996438) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 155655) (lf 3539313) (lf 999900282412793878) (lf 155655)) (node (lf 11342766245) (lf 1144052852743716988) (lf 11342766245) (lf 11342766245)) (node (lf 62127843434573) (lf 139646433181750) (lf 62127843434573) (lf 62127843434573)) (node (lf 974965) (lf 124805576327204) (lf 974965) (lf 974965))) (node (node (lf 7379454317793767374980) (lf 8925921326) (lf 104464342564896) (lf 7379454317793767374980)) (node (lf 3691405347) (lf 125351037091868) (lf 3691405347) (lf 3691405347)) (node (lf 135804653068439) (lf 1080976068271784012) (lf 135804653068439) (lf 135804653068439)) (node (lf 66528305946681) (lf 2056280) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1220629) (lf 126450682740741) (lf 104465953177656) (lf 1220629)) (node (lf 105015911276699) (lf 102259816349742) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003074085041039229124) (lf 1117018059967332442) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162383) (lf 990873291411587086) (lf 3162383) (lf 3162383))) (node (node (lf 10478020865789331144716) (lf 1080981565829988357) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 127008023060679) (lf 9371864822732938641460) (lf 127008023060679) (lf 127008023060679)) (node (lf 811051) (lf 1130488178797658132) (lf 811051) (lf 811051)) (node (lf 3342661) (lf 675621311992741908) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335443) (lf 3473789) (lf 1044957169407819798) (lf 1335443)) (node (lf 1400995) (lf 837768490630152220) (lf 1400995) (lf 1400995)) (node (lf 132505178579145) (lf 1144046255204073526) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056439) (lf 1022421580829409328) (lf 2056439) (lf 2056439))) (node (node (lf 81000833945388945089052676) (lf 125353251864622) (lf 8560118002699601379364) (lf 81000833945388945089052676)) (node (lf 93091568025196665124454420) (lf 126450683035676) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1558312547387064346) (lf 9150593979034708475980) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1007675) (lf 6789068428839538032652) (lf 1007675) (lf 1007675))) (node (node (lf 963853893275631750) (lf 918836587491065914) (lf 13959299132) (lf 963853893275631750)) (node (lf 69823216705591) (lf 138546787237934) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870068535266394278) (lf 9372026976508780085344) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211553) (lf 7674539167076483022862) (lf 3211553) (lf 3211553))) (node (node (lf 2214830105) (lf 136348368306266) (lf 2214830105) (lf 2214830105)) (node (lf 7047094345) (lf 8486529193584326639668) (lf 7047094345) (lf 7047094345)) (node (lf 9224444023323630321834) (lf 1022405086409916438) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3211601) (lf 7231862348601457147924) (lf 3211601) (lf 3211601)))) (node (node (node (lf 581639) (lf 138547391594503) (lf 828746997858500634) (lf 581639)) (node (lf 129753781928076) (lf 6040240156) (lf 129753781928076) (lf 129753781928076)) (node (lf 6107586627) (lf 1035930175722340410) (lf 6107586627) (lf 6107586627)) (node (lf 8389566517) (lf 124807857881148) (lf 8389566517) (lf 8389566517))) (node (node (lf 3288473615) (lf 98961281417221) (lf 101166210285606) (lf 3288473615)) (node (lf 34638307680295) (lf 1080990361923141660) (lf 34638307680295) (lf 34638307680295)) (node (lf 1843297) (lf 136347495645262) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529086) (lf 6493974566855176880140) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416393367) (lf 963882479369502796) (lf 1044942872669519940) (lf 12416393367)) (node (lf 12752191648) (lf 1117018059967332398) (lf 12752191648) (lf 12752191648)) (node (lf 66528037642313) (lf 9298276032309361573990) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244337) (lf 7231871352502177021966) (lf 3244337) (lf 3244337))) (node (node (lf 55528894308389) (lf 1117018059967332357) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679437) (lf 102260621656118) (lf 1679437) (lf 1679437)) (node (lf 2072813) (lf 124804905009178) (lf 2072813) (lf 2072813)) (node (lf 3440987) (lf 9932603412) (lf 3440987) (lf 3440987)))) (node (node (node (lf 598057) (lf 123154362794012) (lf 14765211674) (lf 598057)) (node (lf 62125695688745) (lf 1116994970222805020) (lf 62125695688745) (lf 62125695688745)) (node (lf 134155184259220) (lf 9298167921729048674362) (lf 134155184259220) (lf 134155184259220)) (node (lf 8121147447) (lf 124807858028614) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027071633) (lf 1116991672695062580) (lf 8560118009296671146032) (lf 14027071633)) (node (lf 11511308765289616048152) (lf 1116991671687872558) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1876195) (lf 1144031961552732246) (lf 1876195) (lf 1876195)) (node (lf 3482023) (lf 999900281741705228) (lf 3482023) (lf 3482023))) (node (node (lf 12483518610) (lf 125353251864654) (lf 1802328) (lf 12483518610)) (node (lf 125907840311491) (lf 1035926877187260468) (lf 125907840311491) (lf 125907840311491)) (node (lf 136905372803273) (lf 1022425976460066828) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359035) (lf 990896381156114446) (lf 3359035) (lf 3359035))) (node (node (lf 92370185240710) (lf 1135033558256893957) (lf 92370185240710) (lf 92370185240710)) (node (lf 130306960629957) (lf 125351037091894) (lf 130306960629957) (lf 130306960629957)) (node (lf 1974385) (lf 1022418281220735008) (lf 1974385) (lf 1974385)) (node (lf 3408231) (lf 84672461881366) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548883) (lf 3506547) (lf 10066821142) (lf 548883)) (node (lf 11879653541) (lf 112155286683676) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192783) (lf 1135030259721961526) (lf 62128917192783) (lf 62128917192783)) (node (lf 974947) (lf 1022418281623388198) (lf 974947) (lf 974947))) (node (node (lf 9597722763) (lf 102258474074119) (lf 122060555943968) (lf 9597722763)) (node (lf 12550824099) (lf 138546787237916) (lf 12550824099) (lf 12550824099)) (node (lf 1108007568553951382) (lf 963882476483821644) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872496543863466033208) (lf 1859806) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10182836931263069331460) (lf 131948911968263) (lf 999913478834225208) (lf 10182836931263069331460)) (node (lf 1126004372998013082) (lf 1026922976333217838) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9003074083391570215076) (lf 1117024657037197402) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277077) (lf 5682272792713718054926) (lf 3277077) (lf 3277077))) (node (node (lf 2214780943) (lf 1135024762163740677) (lf 2214780943) (lf 2214780943)) (node (lf 8486466154191170060422) (lf 1135006070466002996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941731) (lf 1022408384810631188) (lf 1941731) (lf 1941731)) (node (lf 3260743) (lf 6789095454835348815892) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1089541) (lf 3383707) (lf 6789122479731647971354) (lf 1089541)) (node (lf 12550758539) (lf 98962086723612) (lf 12550758539) (lf 12550758539)) (node (lf 132506252353737) (lf 918836583800078394) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056419) (lf 1044959919931719728) (lf 2056419) (lf 2056419))) (node (node (lf 918813498284261508) (lf 136347495284741) (lf 11006345252) (lf 918813498284261508)) (node (lf 101716973625493) (lf 139646433181724) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101305037) (lf 9298194953222417596492) (lf 15101305037) (lf 15101305037)) (node (lf 2072701) (lf 81373255860236) (lf 2072701) (lf 2072701))) (node (node (lf 1677910037) (lf 1008908580038639674) (lf 15570108476) (lf 1677910037)) (node (lf 4228309039) (lf 1144031961552699438) (lf 4228309039) (lf 4228309039)) (node (lf 1908841) (lf 8855473108646722584676) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 6125039686479826386958) (lf 3227941) (lf 3227941))) (node (node (lf 10625756950164750401552) (lf 139646903238746) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15638012103) (lf 8855473082258443518004) (lf 15638012103) (lf 15638012103)) (node (lf 7584194637) (lf 124804636573718) (lf 7584194637) (lf 7584194637)) (node (lf 3424599) (lf 990883187419037716) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1630343) (lf 9060073500) (lf 120956614311962) (lf 1630343)) (node (lf 26941189349391) (lf 131948911968284) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728659) (lf 8855401027962940342330) (lf 1728659) (lf 1728659)) (node (lf 2040053) (lf 16846143548) (lf 2040053) (lf 2040053))) (node (node (lf 5435957261) (lf 98962086723589) (lf 11140562982) (lf 5435957261)) (node (lf 93696104730989123407855638) (lf 1117024657037197340) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123710025212113) (lf 1117015860944044110) (lf 123710025212113) (lf 123710025212113)) (node (lf 140204310388927) (lf 990879888347234316) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 828750302635278484) (lf 1026932874152804428) (lf 936857580050448454) (lf 828750302635278484)) (node (lf 1597507) (lf 1135033558256893998) (lf 1597507) (lf 1597507)) (node (lf 132506789404901) (lf 9372063014101892137072) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391797) (lf 96766553096206) (lf 3391797) (lf 3391797))) (node (node (lf 15369281699) (lf 1135032458745249797) (lf 15369281699) (lf 15369281699)) (node (lf 12249124497688531386436) (lf 1116994970222805046) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584211023) (lf 1130517866014703642) (lf 7584211023) (lf 7584211023)) (node (lf 3318163) (lf 108861583835156) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1384583) (lf 126452897726492) (lf 90170691190816) (lf 1384583)) (node (lf 1369155862660448272) (lf 963882476215304220) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1761367) (lf 9150611983537613340730) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 16845946950) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 1144013270325116980) (lf 104465416306736) (lf 1543675923)) (node (lf 16711622825) (lf 112155286749230) (lf 16711622825) (lf 16711622825)) (node (lf 1876069) (lf 9150611998930776129622) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 9395732492) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236565) (lf 131950321729614) (lf 15571058792) (lf 18143888236565)) (node (lf 15369576645) (lf 7527109350565335220276) (lf 15369576645) (lf 15369576645)) (node (lf 8855486620552901755048) (lf 1044959917515800588) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3506491) (lf 107761669537806) (lf 3506491) (lf 3506491))) (node (node (lf 126455045701766) (lf 1144040758250029158) (lf 126455045701766) (lf 126455045701766)) (node (lf 8707854109071898132676) (lf 117653784674358) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488510992432) (lf 1022431475360464928) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3539303) (lf 720658409657204758) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 104463671476246) (lf 1335429)) (node (lf 15637815465) (lf 123151745138716) (lf 15637815465) (lf 15637815465)) (node (lf 62128917192781) (lf 1117018059967332406) (lf 62128917192781) (lf 62128917192781)) (node (lf 811059) (lf 1022425978204897318) (lf 811059) (lf 811059))) (node (node (lf 10403045515) (lf 8926117934) (lf 127554087092256) (lf 10403045515)) (node (lf 33538661834789) (lf 1026938369496236060) (lf 33538661834789) (lf 33538661834789)) (node (lf 66526963769431) (lf 9150548943038434689100) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521933496) (lf 6124958620587021942796) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1237015) (lf 136347495350279) (lf 14765457464) (lf 1237015)) (node (lf 68723570860085) (lf 1135009369000722478) (lf 68723570860085) (lf 68723570860085)) (node (lf 108203214782563847118798886) (lf 1144052852273938522) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211543) (lf 7010438366023221690382) (lf 3211543) (lf 3211543))) (node (node (lf 4228079639) (lf 123154228576346) (lf 4228079639) (lf 4228079639)) (node (lf 4899528773) (lf 1035926877187555380) (lf 4899528773) (lf 4899528773)) (node (lf 1958115) (lf 1022424877485293588) (lf 1958115) (lf 1958115)) (node (lf 3440973) (lf 8559982885914686996500) (lf 3440973) (lf 3440973)))) (node (node (node (lf 565253) (lf 3506559) (lf 990879889286758426) (lf 565253)) (node (lf 11879620749) (lf 1080962874132037660) (lf 11879620749) (lf 11879620749)) (node (lf 1080978823225868432) (lf 8412634134196832010298) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1859763) (lf 1022421581366280248) (lf 1859763) (lf 1859763))) (node (node (lf 81605370723237347941498886) (lf 138547525812270) (lf 127554355527716) (lf 81605370723237347941498886)) (node (lf 1098979476296319124) (lf 1117015860944044060) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138553499295948) (lf 9298276018015710412876) (lf 138553499295948) (lf 138553499295948)) (node (lf 1711436586065690684) (lf 82472767504396) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 2214797333) (lf 1116994970222804997) (lf 14765506622) (lf 2214797333)) (node (lf 17114325179) (lf 138546787336238) (lf 17114325179) (lf 17114325179)) (node (lf 62129454243913) (lf 9298240002412830916708) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309863) (lf 7674566188674247294990) (lf 3309863) (lf 3309863))) (node (node (lf 1335331) (lf 1117015861816655968) (lf 1335331) (lf 1335331)) (node (lf 1044949476249747652) (lf 9150666023434607001652) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16175177957) (lf 124809469149206) (lf 16175177957) (lf 16175177957)) (node (lf 3178841) (lf 96766955749396) (lf 3178841) (lf 3178841)))) (node (node (node (lf 139269) (lf 112159112134684) (lf 990896381961420826) (lf 139269)) (node (lf 25841409253391) (lf 918836583665713180) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832787605) (lf 1035930175722438714) (lf 14832787605) (lf 14832787605)) (node (lf 16980549813) (lf 124807321157694) (lf 16980549813) (lf 16980549813))) (node (node (lf 9731956877) (lf 1035926877187244037) (lf 108862791794726) (lf 9731956877)) (node (lf 1515577) (lf 1144050653250650140) (lf 1515577) (lf 1515577)) (node (lf 123709958095056) (lf 1117024657037197390) (lf 123709958095056) (lf 123709958095056)) (node (lf 1148555360443678910) (lf 7231862344203410636812) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 50031738724379) (lf 1117004865827602437) (lf 13288276038) (lf 50031738724379)) (node (lf 13624729795) (lf 1144046255204073518) (lf 13624729795) (lf 13624729795)) (node (lf 136905372803303) (lf 1022398488668962828) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408183) (lf 8560117990604973473806) (lf 3408183) (lf 3408183))) (node (node (lf 15369412773) (lf 1144039658738401380) (lf 15369412773) (lf 15369412773)) (node (lf 114912724082829) (lf 112156226453558) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927727) (lf 124809469181978) (lf 7449927727) (lf 7449927727)) (node (lf 3514795) (lf 14765162516) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384581) (lf 136347495137287) (lf 7674638256163890004000) (lf 1384581)) (node (lf 1974449) (lf 1035940071326973980) (lf 1974449) (lf 1974449)) (node (lf 12618104419557713788950) (lf 9298194943326812946490) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16712130791) (lf 1044959922079203408) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 5234933765) (lf 122057602564144) (lf 12013707411)) (node (lf 34638710399019) (lf 123151745204270) (lf 34638710399019) (lf 34638710399019)) (node (lf 107598678076773038304280612) (lf 9298239994716249522262) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293449) (lf 122060555780108) (lf 3293449) (lf 3293449))) (node (node (lf 33537051025429) (lf 138547391594574) (lf 33537051025429) (lf 33537051025429)) (node (lf 56630151028807) (lf 8486340042399976734772) (lf 56630151028807) (lf 56630151028807)) (node (lf 909421) (lf 1022413881966198798) (lf 909421) (lf 909421)) (node (lf 3277117) (lf 122055320862734) (lf 3277117) (lf 3277117))) (node (node (lf 3825541159) (lf 1144046255673950320) (lf 3825541159) (lf 3825541159)) (node (lf 44535523106831) (lf 1117010363385823286) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057660081) (lf 1044959918857977888) (lf 132507057660081) (lf 132507057660081)) (node (lf 3457387) (lf 90170020102166) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 122055857733654) (lf 1335431)) (node (lf 3154468899) (lf 136347495284764) (lf 3154468899) (lf 3154468899)) (node (lf 101553310987325458780586000) (lf 1117019159478976566) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056437) (lf 15235072038) (lf 2056437) (lf 2056437))) (node (node (lf 13624369291) (lf 6040174597) (lf 8560081973902582349860) (lf 13624369291)) (node (lf 31339638464533) (lf 1135024762163740700) (lf 31339638464533) (lf 31339638464533)) (node (lf 103972048137830297584074776) (lf 1117004865827717196) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905574121656) (lf 999877191997177868) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 5838921751) (lf 138547525812278) (lf 12751192124) (lf 5838921751)) (node (lf 1423205656064065564) (lf 123151745400878) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 135805324288199) (lf 9150621011627589025888) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359007) (lf 82472901722126) (lf 3359007) (lf 3359007))) (node (node (lf 1288063580436119566) (lf 131948912263173) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 5436416069) (lf 1144013269855060020) (lf 5436416069) (lf 5436416069)) (node (lf 1859787) (lf 124804502585364) (lf 1859787) (lf 1859787)) (node (lf 3408207) (lf 720657310145576980) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1613957) (lf 8926216199) (lf 7010510430214329516058) (lf 1613957)) (node (lf 96768433094796) (lf 102258474139676) (lf 96768433094796) (lf 96768433094796)) (node (lf 1728595) (lf 9298077849736501100602) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 1044959920468590648) (lf 8389599349) (lf 8389599349))) (node (node (lf 9597698182) (lf 98964972421172) (lf 96768163708966) (lf 9597698182)) (node (lf 31339772796967) (lf 1080989262411497500) (lf 31339772796967) (lf 31339772796967)) (node (lf 139653010940118) (lf 1117010363385823310) (lf 139653010940118) (lf 139653010940118)) (node (lf 139105000063196) (lf 990876589812301836) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 5972959257) (lf 1135009369605242938) (lf 936856480538820676) (lf 5972959257)) (node (lf 12819243169) (lf 1135030259721961518) (lf 12819243169) (lf 12819243169)) (node (lf 66528037642341) (lf 9372081021903331885156) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457327) (lf 7674584203072756809742) (lf 3457327) (lf 3457327))) (node (node (lf 12013838499) (lf 1035953267547095140) (lf 12013838499) (lf 12013838499)) (node (lf 6107553867) (lf 9372062981116543303732) (lf 6107553867) (lf 6107553867)) (node (lf 16980484325) (lf 16845553686) (lf 16980484325) (lf 16980484325)) (node (lf 3293529) (lf 101165002326036) (lf 3293529) (lf 3293529)))) (node (node (node (lf 204817) (lf 117656804573212) (lf 108861986488346) (lf 204817)) (node (lf 91277957943850287122169870) (lf 1008908577555300380) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16443482261) (lf 1144016568389943354) (lf 16443482261) (lf 16443482261)) (node (lf 2023543) (lf 16845881406) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 1080962875541815348) (lf 14765309990) (lf 10805715085)) (node (lf 66524279136281) (lf 98961281417262) (lf 66524279136281) (lf 66524279136281)) (node (lf 827491) (lf 1144052852273938510) (lf 827491) (lf 827491)) (node (lf 3162371) (lf 7010555458514021908492) (lf 3162371) (lf 3162371))) (node (node (lf 50031738707987) (lf 1144026463994478597) (lf 13959364688) (lf 50031738707987)) (node (lf 55530505183301) (lf 837768490630168628) (lf 55530505183301) (lf 55530505183301)) (node (lf 136905372803301) (lf 1022407284762116108) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211577) (lf 122055320633358) (lf 3211577) (lf 3211577))) (node (node (lf 56628540153895) (lf 1117019159478976517) (lf 56628540153895) (lf 56628540153895)) (node (lf 130306155323589) (lf 1135019264605519926) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194343) (lf 16845586458) (lf 16175194343) (lf 16175194343)) (node (lf 3457381) (lf 7010456384819777716246) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1646737) (lf 138547525812252) (lf 120957016965152) (lf 1646737)) (node (lf 1466419) (lf 1144026463994478620) (lf 1466419) (lf 1466419)) (node (lf 122609976631447) (lf 9298276008120105762874) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577781975) (lf 15235514456) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 6040240133) (lf 127555160834096) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 136347495350318) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 130307766132933) (lf 9372081014206750490710) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244301) (lf 5534689832924518449166) (lf 3244301) (lf 3244301))) (node (node (lf 33537319477261) (lf 117656670388310) (lf 33537319477261) (lf 33537319477261)) (node (lf 98530627489893313900199942) (lf 7896125296833490157620) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909411) (lf 15234875406) (lf 909411) (lf 909411)) (node (lf 3195205) (lf 1044957168870948878) (lf 3195205) (lf 3195205))) (node (node (lf 7046766629) (lf 1135043453861691399) (lf 7046766629) (lf 7046766629)) (node (lf 12322920481182758518798) (lf 126450683035702) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8892402629997261095088) (lf 1022418281489170468) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 3441009) (lf 91269531746326) (lf 3441009) (lf 3441009)))))))
set_option maxRecDepth 524288 in
private def p35786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5928bad1b506151af62dc86bc8dcb0ecc04346cb973648ac2ed86a30d9620c4372917524762ef28bad17f0d5a171c8ba517fa456176c35186cb10621b943e28b9b25662ef425a8b8322fe28e2959d22b0bb61a8c36588310dca2e6c91dd23b24fd4ac622084a4a55f1bd4034476190221d823fac7f510461e7a3dfc7bf0ecb1f3c3b252ad888211da955c5bb0bf54aa62e692608ddb1bb436252a78c5a0c2a952c5cd0d894a8e258916c8fef1fdc2c552a18bc21b5294fc11f20514a7633e86d4a5370df48ac52998dca208290fc4070be11bb6352882d10621bb4372881f0f8a487c2bd86b6a4731a941de85b52471498635287d524c24932937d26f0f5d4a5e225848ea52b189431c8466a4c31f0c36286ed0c0e4982949c82f0f85493635284a9094e1604926527f8d4a1f14410927ea52349c45b5528f83564252946c6a30d954a2e03f808303694a263e984cca50f176436552858bc21b6a941c0b51ed14a0633686c88fab1a8441688310dda1b9440f87c524fd1ba637487d4a40b01a490282e6a4ff12a4253857b0c161ac293ec0fb025549ee2e691c0a4f343841629028a4ef078c8695275896e45b2939c44d089e00b2249c2910c751236249862b091949c62ed86a30cda0cc4363526f903220ca936c6a30d621da4935c6a30cd2174c363451989c21462934c20d040e14220f4c4e909da07a28bed17d0d891fce37687f30b15499e2c5881f105e1fca932c5bd23ee07a2931c6e90f95498640f86b0a4bf16d492ec6a324b21ac492dc81f0dda1f0c41691a0a4b30efc2ec86a30c0e182c36284390949495e41187c4a4ab16b42e6923d0d89494e1e183c1005910e621c87c4a4a300a40b2524fa44a20ca926c6110d89492e27584ed0059492633586c4a48f209c3ccc8030f3112ce25985c50d7d49162f792439042208c3fe5241a2ee1fea91fc739105e1fea8f9c5c923e548f61de86a3247148ee0aa8a38a47320c437287c5105a1bb440f86b10c16129291bc5cd246b1a8c3635233903e48c6376882d0d8948be0e181eea45b139c2e191f2a4570cc45b54769a41a20b23a1c59d0b1a0902373c59d0b320c2a1fcc4e10ed21db437286e70e761f9c3fb82630a320fe42c546eb8dd61d0a914c517244f1cf4912c8190fd1488e110825ca2f745ec2c5522186fa146290fc6a5094a182c35a521d850a0bf2127c57d0b1217c412783fca437103c131858907f9486605a811f0345485e110828506091b1635186c4a42b12c48ba5213894a0f4c908c7c3105e1e4a907c7c3241b20bc40f473f90061cfa905c73f100620d2092c0bf017a008403d8124a41300e407c8114a40f0b9403492058ec61bd63fc86f4a4070d4c1c6451d809a14740f442bd807a081c0dd81d885670acc31282bca403013410481e681f303e407b863aa3ff0a2418551fd8c5a18e424551fb89a618028fcc03b0296021a8fac04f23e947de1048207048147d61ab838aa3e71ab411485a6a3d301348f451f1809a082c04351ef81ea04528f6c20105c547ae07a814b022947a60f5802b071d479e241847d0c7547961d6843aa3c7013c1d78086a3c3425c2f5908aa3bf0cec83c51dd89d21aac33d863aa3b702bc8ecc5c90481475e19e834121dd1cb640e872ca3ab081c02681bb03d5474e026820903d91e2640d8788a3a3109404351cf860a068c8e6c76910461c828e5c6a1239212a417f87c30c1a1ae6376881f0d71472635087670ede1bb4374881f0f96129c254860b0af61ae28e3c329016a067a8e2c6a90b7e194c35e51c385de0bc404351c18d4619b419986cca37f0ed404351bd901620643b551bb905e1d9a8dcc6a3050a19b418291990d8d46de41787d088731b944184433886601fc21c51b58c4a1af28d9c6ad04520c3a8d8c6a30ed21dbc37286e910621f2c3628581095146be6a191ad8d52171c32a86bca3570a2415d51a989ce141a8d0c6a30bb20efc3628611094945fe0aa917ea33f0bb415b519d82ba0c12697d1770fa11b063608d411a8a34bc6a191918c96462e354918aa31f047c0ce518b8b8e1af2697cd2f18ea0cb48c7919c9a5f1a8c8c88d2f103e1bb4416919e9a5f1a8c8d0918b0d6a1adc31e86470c8a16a42da8baf1a5e32ac8d3c1d72347139c1b8850ea31746948d186451a5e170c8c551a58d5a08a418851a38d461ac42d485b1231634ba8d0c289175e191c35a831b158d467e364866d183946768ca8ac6a3371a8c36486cb0c0e15dc35951958d46054c8ca86ed103e1ad4303860d0d920bfc8ccc831232f208c3b451958d461d9c41682ff0c261b228c4c28305f945ce35486bc8d8335148c88d450cc21a8c36491891a861aa432a86c1232a45cc684519590621b943e284b5195645fc68451938d521b062e386c0a313351433086a32312207c376882d0d9246461998c1ca31318fc6a286a30d621ad42d485b11a5e462463a918f86322b1a8c4c6ad0452462c8c48310a31708a48c58307158e0c6c5d7865b03ae4636120833b0569462e356830b23130a24563831b175d461e35187c30f8a1bb4372881f10621ac42bb86c4a30b14bc346518182ba08848c084a6a307171435484b50d7d460630c8304a2ff0ef4254517d8b1620c48bdc8230fe945e6352815d060145de417882ca2eb1954360517382aa2b1a2b6c6e9106d15ae2b580850ad9) (ReplayFast.packedGroup 6 0x10342998513201236f45a2901b05b60e3c57283530cb6141a800c1e304a633c408f936f1e3d2bee863868921b92bce32c838f06a6141a48bd30504c514e60f685730a722bf49b890e288430e64210453983da15cc9b3440d823e2ca205cc1ed15e6103403d812d15f62bfc60f8913122e454c87f85370a7207b485f90f50a2643cc1c78025005202e40958f4f019240028a9d36304d2099c12991530bd614dc9039110a2a7459488d8f83240e02e41cc8025071e456a57dc07b15f649f40a2812b005200841c780b922a641e4822818b1e9d454e9b191e126be17ac8a98f750a26094c5a6440d95e607b4094808701822bec57f8c1f1226245c20690ff0a6e14e4800d0e92002400a206c12915f6245c4898c1f0182099c20685eb0a6e444480e90018266481a206c129122e244c0609165223640ac0999207081a2faa57dcafb26d2400257dd36326d2446c162902a95e707b49ab935300f64db49b18afb15e649f40a2936102552bee29a85eb15f639f473d82531eea4dce05c80990136169a579c07b15e6094c7c180b90132023c122535783da021c9a9936d26c64d5c29a85eb15f6094c9b78f74a6af4d5c9b8c2531f064dbe06c834ca6af04a4579d35715e54db69b393530bd64444344915ea6d34da49b5d0bf21d20b148015369a6c617ac88882c520394d9e871911b058a40ac93e8129028a04ac03d9361a6c2425a9b2d04120ea062c7a55363a1c617ac86c5361804202e49afcf83031641b29aec53521c5400685e90e7058a40029adc1e3023e3ffa9acc1b306994d5e815916b08e60e448ad5355892e40827fcc11f03c63fe29a9d0ff21f21a2487453518c7604143d2534f8b4208bc116863b08a2114c016534da106449c26491288f4b16842cf80a124951b362e985168adb1a8c2ec83fd0d9a15b43d2534b86ae0e329a4c6210c521a52905c5db016a47049058262a68f19342af8694a68b1a943518d1686b30d64027848ca687175c33486cca68313b42d081d904854cfe1dd840507f933ce334866b19e54cf67b5825321a94cee33c93398c9e1a6299bc5db0ba62d3a1acc679091a123c1ac838ca66b112c234533386e61a7e32784688d3b1a7430e869ea663051c34c4ff18c9e115431d401f80de007c0ec4f39a06e3fc40ca8f38a65f006c00e8164a65b193c34a46b98d421ae2416c82f105a4702995d1770fb14c9e195832312454af627085d70ce24c9a410d2bd10414ca629785fca64f078c28b46c78d421b1a992c03b007e1192991d22704b94c8632285b10d671a84359531789d24c5a98fc67526014c768578fc7053e441298dc1751b814c6601d803d0ca246aa35ac6a10d6946261109188a62f155c33b92eca62b099412e53139f463b4c0ba903aa41b155c818c5df0bf93b2622084a68d8f1acc90686c68f47200c3d14ebb8ece3b240ba90308ecf05bc0bd8eba8d731ae43b35311852618ea987c6a704420c8c17e530d91d64c2e17682b2a61309dc12453078b3a1802982c73f0ed946f68de861aa453175c33881e32452098239cc82f0e714c0e0f98e1ca603178436b52ed8bbe149a973c6790d294b8e13b92e2a5af139c96b52e3807200f412447e98fd220643d052d78c9a157c28346278c4e00e401e92e30b464b5c2fc82428fbf200c3ef52d78b324b5a96fc5d30a291f2e40886f300d1108621087cb00d1189e2cc862725af09dc3004e8d80d24b5c0e44e878fba20644124e6f828e021a710d2ed093d227644e86988e2b206c38a489d829a4b9a404c8231012186a313d2e325be3a34313861f0d3217e48e18e871c6618c4313804b009201340278dbf1b023884737849104a611cc44e52ff8f721c2e40e870a9d1b10c42168e8c87a30eec1e852fd8e8a09ba97dc3a109413a3625b8e8c8f771eec40892f98e5206ba97bc431010d4bd616792f390661d6640c8758a5e31924405c8191016186a3a7c8230e9d4bbe40887ba8e0f206c38352ed8f76204439452eb8cd2174c24883750d9a493c28a52e9a58a1db237ec81d0df94b9e0728086a5cb0c9c1958b00a5c71664970c2770bf94b7e313861f0ace1a5296ec0e7010d4b6e0d2834ca5b309dc1a652d78e5a1bc296ad2c50ea54b4e25086f580d21bd43de47cb8f961bca4ebc3a5027e1324250842313ab1eec3e5c8110f511cbe408872e895b27544eb808682d319ac22084a70f961f5c3b788370602160c366416782d200840b3427b84fa09ec043446d86021dc4256446588ca188c23652d183561332967c35906a6118a966c291051e494a965c6a5050a05748ce84a70ee31dc43be87cca54f1aac33d85e30dad48ee3538327250146de26687c3a36e1f0a90ac67324751fd635492148d971fd45bd86cb177e16542c8858d066e2eae95386d68f5f20643d747f59756171c5de458b8b9e101c2c587f507f54b263eb87a4a2fb1734335917ca57f1df43b84bab8b922e0c3538bab103e20bc3e18b9b077a4afa963c75b258b200c3f5521d8d4e0c9c90e46c7905a1d9c35186c70c260bf2961d1bb103d2eae35385a90d6219142e18baaa5831a9c95fc15d095145d63569174a57b208c3e952bb86fa39b295cc81f0f3b20bc3ce522189c2488295bcb6b256b1a8c1999280a56719a42e986c4a49b036c05d523b823e0b52915c37d0a2946d63ea924c8d971b2c573517f812e)) (q (ReplayFast.packedGroup 6 0x46a29a2d0fd22c64d0e06a826ea683145c12590fea63f308c31f8335183a15ac2b982130cb2143c1b88bdb261316d49365301891a122c2298122a5db4cec05c522984ea021a579c64d0add02e605c8c1d15fa2444914839117d22bcc05a80db1ee548a69148bf4a5d7125c34552df84420c1296dc2170ae54b5e0c79094a597036c05e52b182aa293a950c911121a036c940c271010d437686e851322ad499688c868922d148f61a9838ea45745ec3f3522986fa2fa205cc911235a02e290bc65522e5484e36f86e0a4171a8c97543f98bba0fe2210c047084111b6353846ca2fb1a8c8be458b8776162a127c5dd049d48263529212a39f1a9c8e75181865246028efc04926e5476e2739340a3730c9496541698d4e05a28cec04d24c946560a49208a31300e48ed4ec9865e482a5d5c4e12451275e06989d6905f19bc91548238d562eaa40ec5ad2479206e18c919490331a9c8ce4817864e46e2366c4e10d99204635193428ecf05f43b3480f8d4e4622406c4e125bd200e2de930890031a8c76447f98d4a4ac2092c04b02491fde19192168fe31a8c94047e5867a477a180c6a7060113d626f84f4821300cc084451589c214520e4c03503910d8601b836086c700dc1b140a9806202a2052c0310149029e01880a68243010c090410d8066043205bc041016d079602281e4821f00cc08741cb806a072a085c03302150e0602383808707011c1c1437f808e0dfa1c2c04707091b2635186c88a2f138428b479590461e523edc8230fb51f5e41787e48e3f20bc38f40118ff200423c1c7f90f051cc63fc87308e031fe4380478f8ff21fc23a4c7f90e911e363fc878e8f0320443c0473590221cd238cc8110e311c36408870c8efb20443c6475d8efa1d723aac77d0ea91c963be87248f671f5c3d9479b8fae1e6a391c7d70e451c763eb871c8fbb200c3fb47cf900620023e0c819102d1d4640c87508f0f20643ee477b8ef61e1a3d5c77b0f811e463bd87aa8eff1dec3c847798f9e1de23a5c7cf0e951cde3e787368e671f3c3994773903a1dfa37cc81d0ee51b7e40d86de8c37203c30d46f7901a186a034c6f900d11bc637b80688ddf1bc403446e18dde01a2008c6e100211b8e3718010a53b0cb40ae82ff0c321a8c18085890c26160c91a88310f8b208c3e284aaa50f1a8c94342fd8d4e0bf2182c6a706090bfe35382fe86071a9c18146b18d421ac235bc6a10d6d12a635284a8894b1a9425244a78d4a129a255c6a5095513de26f84f689f7137c27d44f989be13e227ec4df09f94a16027934aa4ff1aac98f527d8d564c02926c049249949a627492ec8c4f1aa4313522f8d564a1235ec6a90d79480e35592a0a3ff1aac94e51ef809a48ba28ec2090a3947ae2739268a2a7013c90150d9809649f2259c6a9096540062ec92489ff31ab48ff47eb807647aa379c03b23dd079e02681e683d701340f541ef809a07ba1c7c04f071d0e4e0278392871b013c1c6438b809e0e2a1c8c04f07211b6635586d88daf1aac36b46db8d561b6a36ac6ab0da91b7635586dc83db01340f643138d5a0c4a057c039015d0d6e275835a822b00ec08a40bf809202fa296c4e90a59049e02581268257012c0954129809604a205ec049017902ee02480ba8247012c091450989ce1422286c4e70a1914ae274852a8a5313a4294452789d2149a292c4e90a49076601e81d886e700fc1b9430b8d5a0c2a186c6ad06190c3e356830e86231ab4188450b89ce142a287c4e70a1d1afe35486be8d771aa435d453b8d424d1200fc03d003d0de62db92d683d301340f440b9984a02e45fa8c010b521a842e185c9182a2f6c32283bd0d62483c958411b82ba47248bc40b9823602e210dc3bf1801046e2f28afd17ea30741c88be915e60df403e90f322b207b436990d704a244c205ccc1d184a086c05c853b0252242c4878bf50d062bf4613833509c219bc935883510061fac36681dd0bae14541bc86f3121a2bec60a8565010e3fe426380c1097e40a408d91189ff34d646054afb8b62191493646f3a2ca446c87f8afb205514ee5fa81290d5619d436b86f31802400c29d8195208a3d3619b81668a771aac33a853a8de71aac60e866f15fa175c27086a11802110437982530a2e1f9c41187c524fe12940ca83b91ffe36f42d381c103dd1bce3558675180214ee36b8321066e2f340ae927f10461c8496d819e8173243405c807d15e5086e10d853b1e9a42fc0f6807d0de53d363418bf5121e242c094820315e601f406081ed21b2431c7ff83a702352bee06a811b8236481a579cafd17ea30741c88be9017a02d43a3c37d1ee51bce57e8bf5183a0e445f480bd016a0df47a646df8dbe004229dc21b121a308c05c8c1d0a66305427386f30d1214ec86e46f389ce431c29dc65924d1086e10d85398a5e1a72283c1ab149d10363278696843730740ed852f121a308c05c85330436075460a40b98ae602e40f68129010e103429c850721fd14e66a08c2316a63fe467a4507825207b42b9936b183a14cc60a84e7217e144c57990f2881b04a40f6840d1a82308c5a9935b19e9103629c812903da103457e8afb183a14ec5fa82030182144c129850720021bcc09e811b1fe91bce487890b04df01a437988110e8e09ba800c0d907223dca283c3912219103629c812903da15cc57d90011696) (q (ReplayFast.packedGroup 6 0x497c41a883117b64b1492b842526c230549d5836b184615ac2999383076d4e669de93b927314efe3eb8812a77b2fa426093b9184618fc60580b900fe3074486867d18024ebc9c882d726fd4ebe2258085010601fc2b591e3076619649d753bba11a42242398ff4a77312f405c93b7921a4eaa1b6c5c106da46a29dac80910614eae33c8085010601fc225932d23c60ecc24893ab0d3d4ece16b82b4a763498c30d53af88d212449d5c0f302454e3694c8814a70312bc26b537781f64dae0a3812286b319e41ac814702464c04014838c817302e4487515b97b6302c5f48433080a458a487cbe915fa4dac05a807b017a3e0205cc0b9121e4e0460e82d718464e345fa93af18022fa41c8837d22b614cc60a937726f34dcc9bc538d8cc612e45f48c2718024acc41988310f82495c9d5936118294e0648780b9183a4e045fa9395184e4acc600883124ae309c9c68bf4a75306cc8e1539598024ea45f45381983a12e433c8be9184e3004959883124ae4d849968b69843215ba487c0b9121e309c5b49381097d2da660e92b310624a6441987c10cd20b5c61193ab182a4e5431f937b16d14eae32085330d194e066008679183a4acc17793ab184a192c8e29380a75720c494c923927562f6a9d7c2190ae5243e25e8c0b0172243c9d6d1ad1849243e5f48c0105ae30744878c230c7e4dfe1df8afd016a4dfc33185d50f921f1c3d187c1267e2da69bc868c921f2fa460e85d518022fa41df867d05da2bf45b4890f17b64eac40f929326fd4eae1768b690c8e1ad435885a91222243417682f123862da494080ad062e09141148bcca75319d42ea84e10cde0df49d3882f0a5e4cb29d3c3bf08821f9c3f6925725921ecc2558401032a11ea9d2c7f50a6616fc60a53a3a4ae12929cec7af0f8d1d2e3a586f0a727052c08a5389a73e12a29c0c56f0d294d2e04b80bea54317049a5529ba5424b02487c647077e02d42da933f121e1e7c36b92570b3a4b042548bcd02a20c3a932c4e706e211a48abc0f902290dde84b908d0d1241ea136c6f10e9609b205cc3770172020494d8af3184615cc406d26522e10dde9c980b9010230745f4939d184615cc1bb8bf507220df4886915b0d12455a1bbcc1d1846198c09684b9184e3004959883510621f7c962925726c230549c086410a6620341bd837727464e2461253a3980212e4613846f098e497c2d8849b09ea1ee43b98360a74312bc26e539fa41e1aca9cec0b901021a742b7864d0d3219d457984c4a7274e4c94d9393273a4e665fa8c010882302c611849727314de69bc8bdaa73b4e4c25f939b8cea4ce29ccca4f0f8706ac0aa87c2a72f048438a86e0a72b471461253938172020403d8af3184615cc9c8cbe915fa02f405a8f591f061a247bc4af38cf2020434e8af30d314d869c8936118494e4692f8bdb271f12bc1b8844b0cb2118a9c6d2b11001493604b924ca717025c05d538988961fd4258865526c2118c2d48c15270f0d74320853309e94d8632c85bf26c14e1695887d4a7070dd4406529b97d230745fa839125354e066118c1d182a15ac299916a8f87129c3e184caa6ff4ac4254537d856a2da29bdc5b50d614de62978533182a4d4e2e09352a6ef30949bac5bf0fe94dce31f87478b6a48a4283d20f0d61077696183008173141c05c840315fa30745f480b503ba309c9b88f8109722fd41c88746a6e3037405e536f8f461f222e2c5c5096a1aea9b6c0e703694d9e0c584cca6833094976c5c70fe9141e05c8c0b15fa10ec5f480e701ba02d42838f3ca453110410dc3bd0949077619a8669016a086c2b640b98172077457e8c1d25da308c9b584b917d2302c9a080b5184a48a460a856b0a6645947c18405017a02fc06b8bdb0786171425a83f2a45302e40ee867d26d612e49a08c250ca616fc27392ed0d564d9c8d49153089648a431d53678ca612e49b38c0aa6d72bf45f480b51f0202f405f80d90042025c84a812326d341ac0c49028a6834bb4611863f0d4230743318afd0bae13849b48c150ad616c42998be9180202d41df8f830d6202f441380db258a4d043ee53698cb2307457e85d725da308c31f8c0b017207745f480b526d2139c33e86ab089618ec9b391a922a648a69148490a6d316a42e086b117b6209c3d1933ea6cf2bf45f480b50ae601f410980bd1eea10145ed85c123454d8e79e81911e3d4d0e10b856ea63f0efc25252a18f9a1c946008a4f035605540cf528184ea4a02914c0fd0245243e1908337179a0c5c35992c3101d20461c680290245108607d812283bb2bf46138335183a204441a883310624b143e0925725da308c48792db084230942e393630c8214cc0ee442198462bf46138335102220cc3e08835258a18fc0ee8533182a19642e18911121a1424107922883bb309c3348afd066a175c485911b22ca145c28a913b0d16077419f81412542425c7c180d3099202d4210490fa5da308c57e8c27066a307448785a90b8e309431f926c921f4bb46118afd184e0cd460e88111062495c41987c1106a4b1433485d71216243c98f8c2526ce4d0c9b1d36318294d0e32085330d1a1a2c8b2851521fe08041cd814126854d9e2b593638ca64d8635d84b5149e30045ed935982aa4d5e1de84a8a63f4bb46118afd184e0cd460e863f263e2bec60a930917b64d4e32c934b86e2) (ReplayFast.packedGroup 6 0x19b43e39263101620dc2bf91c0a8a3493c95e544f8cfe149a963c67103c64af496382cca89b1384338880aa8970a241865441a8820ccc6a75449864a31f2a23c66d287a51160ae815514c9510e0aa9404a883353c567866d287f0554a1ec7d50d914eae03c93aaa8771624254422f845e0c3aa1cd3eb0d6150de2978526a86b12a425383bd08823252a19c3bf077a321aa03c32f280d469e32c91a6a863075c287542f864a50b6142942b86320bfaa14c31b284f191c35a54258f821a3aa11c0b50bba097a9d8c15d050a4ec2a10c2d726754ffe350815706324ffaa0fc285242950760f190d4a67f02d42ee933ea83718fc9bd541985022de29d8d1b9094e161c9d8519f8ca2467aa0bc4e50dbd50562d28244a827047c33992aca8230efc05a85dd07f94a6e05c929b1a02344455481ab0d425044a098c5902ce0c940a9905aa8272aa459a93db065e2e6418d911ea8230cdc62c8b3502a61fdc3b78723238e3312a06c32528130a1417f5405a3920bfa94dc4b72536059c05c9405281a055482980b92812503e19783251625503653283252817057482d5405896e4a6c0b380b9064250140aa905328135024692831918c550260aa81ab28122d54a038cd8a81306ac0aa831916263124a03c3bf016a12a40cf87250f9950163528a1d14ca05743fb876f1516498c1df92c0a80750045dc831518f5500618d831916f14ffe8e487f6a7fb2a6c50e8a650f4f110411091b881531e9c37e80a8a7f7082c0f653f580fa02040da529b866e4a6c9fb93f527f316342ca8822a7ef187431286e70dad4fd605c93db27ea0cbc59d8a1d16a62d5457281ab06360b6c84193f322094fd69ed8337254e02e49fa91b304520c2c8f793f703564fe29fbcd251a3a2cec5d0831b27ed4fd605c8ac7143a4fd40f181a521aa474c1a453f9a7b60cdc1149087066e0c2c31c8291051e05940488245048e09c413a81d9036a0dc40a48468a7ef078c86453f5817228dc56782db220e421c9f9c14d27e306d403e82f2a5370cdc95386ab0cea193c36b859d0b2e0c3c7fc830b097a18e4148933b02ca1fac94d8469004a0eac1c653ef80fe0dca9f6c44b08cd4fae90784a8a7d30d9423153e782a60bfa9f2c289056d4f8e0a28122a7c31c2c37753df83ae4f762e1850ea7b70cdc95153d9865a206a9ebc22906154f56144863aa7a7139c31d53d1a4c620dc36453c78cc24f1a9e7c83125321ac29e5c5b10c8a1ac2958c099017d4a8e1148ff8a2b708b45edc22f24e502e605c8c00852f073412040b9852e456c05c92a3184902e65f4915b01720a5c9e68c2724be2f6c257916c8a5719dc295515b81720a5c9e68c2722b64ac460053858e3a0612958c64f18464ac49e5515b980202e414b93cd184e2fa48ad85d90b8a30949c2925d0d8a16c43308c1518464a862a892a0a79b19ec2f186d4a797195461253c9888219ac9e3c63f278b461c252857b0b024f0e91986b0a563198431f9187256246d29e0c497099549be9378476a77b1df43d453b98fa61f4494c91770d6215dc36253b78a5e1a529cac52f06ea1492295c5510a4a14ac2c691e7a3d6479a9bec7690d654d8633b93418aa21a528f3c1e7037614225fac35307152bf635992c305fd0a5e5f48c01077e479c5fa8441052e18f432a8c250cb230542d8890f8d62207c94984a48aab02d47ac42978172479c26285e30cf630045fa8441121e2fa41df9341184619949ca8c250c7e4dcc5ed84af0aaa30542d89361052e14941ba86b1104e209440f87a30f5e4a4c23d84ab032a10042ee8afc852f12bc1b584630c721a9429784a50b62137c31f87c90f8e498c3ef87c1101620a427b868d0d66071414b82d726f94d869b092cf07154e8e3d9861a8aab2fd49b98bdb095e170495083710aa615542878463089a0e2c29681bb03cd4e5648793838962464a9b0c5e30cf614b4292820d0ae94d068f384c51802243c9a080b90cf64e0c9b08c1517ea11045f483bf094a19149ca53838ab61a529b0c5e30cf6154434b85250a4e082c1c5802b03cd479e4878be9180212e461385d923ce308c33086c51062495c9b08c1527064d028f3c90f0972309c05c867f18022fa49d186950ab6479a9d1c64b0c9a30949c18c14a3cf243c5f484b9184e02e433f8c0109d21a5434c8551182a479c9c1c5b124b9479e61286a927460e2423e938323cd4ebe2258462a74b062480b53a38d5202e433f84e908964a6a487cbe9121e1302605c20d03cd243e05c92a71816243c60053958b62141a9c8c8290d614e1e0e181e6a70717141b9846902964dfe07c82ab02294a6e31d849101fa4daa487c321077e0cdc57e8bcd016a4a6a05cc0b9121d4dd69d18830983b0c6c35943b786c21dec03440b9a6ea02e45fa83b7184a30745f4937f184630041be85d50cde13849d393a5105d4dfe60e80b927054dd605c84bc8d0b0ebc34a40b9876e309405c8c1d121a1a1425c8c27256620d43ef9375182a112c32a87f509624eac2d48463270e308a9bcc64109e91a1605c83b7184a30745f493b71846302c03f890d1802130433e86550b8a4ebc5ed84332722101416b916522be1a149bf43b7876e2fd49ca8be918463074600837d0baa19bc270937927334e9c4175395983a0edc9c1cbf5272a13121dbd3990172307448684b917d2309c60086692566)))) (q (q (ReplayFast.packedGroup 6 0xc6c9518b9889270c64a21437b8172124c1bd8333288d0dee05c8493066619b410f8cf906f612bca1f865114f10dee199866d0d86510425b863f287a1b240aa883510621cfc94c8a1d06f61ac42ed80b50afa16a47c0825f017e099411480ab0489349e257864f0d5a112c33c933b09161a5424782f1075e048c0148015052203cc9e9933299f302e424983330cda087c1ac8cf91a4e191ca1f8a369a4f0ccc336943d278a05542208a9a99f3193c05c828905da0adc15a8113242604a48ea92792231194691c86c8892702e49fe849318fa0c94142815d280a0c645694493a7fa124c6a7863f0ca212bc5698cb502aa16d41de94388ca302e49fe8d2715a605540d58b57280e336a249c65127fa1a8410f80b915a605541ac8cf90ce6110425387c724c620a49a043598c9e1ab4225867926760d6424782f109d2124c091452b8c9a14aa9ffc58509491946144865105da0adc15a93fd16ae087c17680b92676044c67c92130252047c6a291d503c63ff29fec21f27fa4ffa652c5b519494ffea22816720d50d6699d93ab06b14ff610f93b1866e1b9e36c86db0c5a1b9a94dc6750db1334e0f18cd2a4ef0cbc93b47ed811e00b2168c0b51755088e282856e843f02e4168821f0fda34446a88cf70446498c41b91c10bb62d5260ec6770a59088e11188008fdb087c168929b01721fb46898ce1066619b49d88d0f0c7e1b244189299183a1ac29d8caa9105b047c336833327622e6414093fd0eb20b3c16b84af0c9e327434c85b50cee15fc684881f0ba620b29fec825106615fc2bb91c0a78f20cc8e053b1a4260bb4684869d0ba614bc8e0918d906a4b1495e8b348fdb0b4410f853b253602e48c687eca6c319349b052138cee519a8c6c3330cda50fc54d8441242628dc8c693c7159d484e22082810c8e514c91484af14f14636a3382ed0cee1a74678cac70a5e174c50e945123811fb667c84410ce62b4c0aa84a70f8e498c41493410882055425387c9258a1fb46a7863f095e1d1c65a47eda8ce0bb433b869d1a8a14bc95e8b56843f0b4494d80b9043e344c6888cc518ea20c494c8aa90fda30762da84af19391fb62bf8b990dbe343c370c63f0d611b7e33c94668aff191c60e444983ae4634185421f85a202e410f8d51050f336463a83bf1062495c254822382aa2b4210fc2d10172087ca22822319b62a2c624831923924a72111d445077e12a43e69263257e20dc63a8ad3285e31f210fd29b05a2134405c8287087e182c30886190fda0dec1df821f0afe498c111437b95160dec0aa87d4843f4a6c16883bf043e088e254815515a612bc92f8a78843f0efc05c929b05a21344143843f0c16184430c87ed088e112430a853b0f921f3493187a3258a1c9441b8c7513ea27e45698d4f02aa12bc65a85b504523fe41908b57016a1774a0394110802068c3ee81a703520e641ba81170446087c9cf86df0cfe1b846a2853d25791fb633c94670afe4b2493187ed15160554257943309511fb633c83bf09520554569833318ea176499d883305ae1d641678117032a12441ba84008aff20a441b857f238231d42bb8a8b183a2e2a2bfcad317760c6c25786b30b6a32d2143c53b017251843e39263105220dc2bf87ed06f631d4143934086f71fb466d83330d910a1e05c853b28c21f1c9318829106e15fc3e4873f18ea353c31f82871ff20d245ab821d04ca33c2143c0b928c2498c41b8c7515a605544fc89f5077e1f3439287c9258a1e8c39f87c70a760c845ab80b50bba501ca0884010346069c0d4839906ea045c08e939f0cfe35140f1837b257a5134131853d050e088c909539f889612423f6c66d0cce353a2bfc67928ce1fb49a091c118ea15fc5c582810c8e202a9a0cad317760a04323831b28d6202a63ac5d923811fb6303866d0ce22b4c5dd8d4506361acc2d88d390c9a4d02168d29b09a202e425c82d11a2233dc66c811f0ce611041df84a50f8e1d643d7847b06ea0df46a1867b254e178c2968321066e076c63d828505a90b4605c8c7519c2331408f82d10fd9486633a94668fdb3164142832515520c640a982ff0ede1c8c0d180b516690b46339811f198a0cdc9538d090baa0df490c85190fda1fbc3d9875d08f6186416882d7068d486619b92a71a1235060f18b3498eb31d405c4cf5850a5062678c32f284531d69cf8cf1288a12bca1a87c70f9a1ebc39292bf19ea4a9c63a861908822a6c6278325285533d6a22832127fa50b46248c4f24322c4a63ad3b10d4231d431f8cf519ae51746a053b18ce6199c67a4c75a8b64ec46248c4f28ba31d2678c6a1066e4a9c9ff860b0c2a110454d8cbd19e212bc0aa83bf0baa3254a1a85b50f92498c3ee8829043a1acc7fc831b17254ffe19b92a728c24a8ca2f539f8cea519c9ff860b08822a6c5c984af02aa0c6c64a94350b6a4e7a9ffc6a128c21f3493192bf10525194a2293fd2802517c953832128d24ffc14086470c3651ae2bc86b2a7ff2de49ff8ae4a8d3184c33982ff189d519e32882ed0d31519619b92a70dae517ca31c59d1ff1518625284a7077e0554545545fa8b61a843e392630f5e20a4a2f82810c8e202ca268579183a2b1aa2fd45b17162e4c5d7945d823e0df423d545b8ce219cc67854598286048a94dd29b0981515e3e69263257e20dc40c8583238151560eb8508a8a7) (ReplayFast.packedGroup 6 0x18ac2268695109b0ecc1b941d189e2285c31e884d109e479c50785c124aa288431f8647143e2824257837108c6143c232844f03a250c28f3d1e7144249562df84f10fea285a8f3d1e71429484e1be9001106a1e8c1fd51e78c7e287c31e91e7143a157c67c8a2324be28428f3c63f143e191c50486072426486450d8a230ba653aa2e2c35d079d13c62e28a2109e2288c31f8a1f0cea191ca338a088b8b171c31e917289e3479c51084f1143e19048e28a1889e3171430395051432495450e8417254a17342d988350f321f3c2f684f12a014956a828a190c9228248f38a210b724952a82c5c50c0e182c50a821b24c620dc9528a1d268e19dca825501879e0ef450a54558b9a16bc20b85eca4ab479c9a78a20a3cf18f431f86450c8e287c50c8a0923ce20c494c8449143a16dc2af9454a3cf191450c863f143e1714303863d142a49549598a1b143a15442db91e7262d171631e8a0f2a0220c42e28a210c7e191450f8a19254254169598a1a8b8b283c31e85c4aa03540450755038a5e09942f75501a53218f4a8085c51441540631f86450892287c50c8a1d29ff0dc41bc54fd8a5e4d4a920c5cd0cc214fc92051938caa464a920d241246953ee120824704ea02ba5edc63929922f6c18851a78b92469aa7cc333231d4ece41a88330fbe1f0427b868d038a4ecaa7bc62d056953d62d686b6a9cf539c41a54318226494ca1854ed8a0a11a256fc1d70b860902224c5ad15be53b4a7286b10c7a18fc32294ef162a2d1c14482290b861122a79c7db0ff9521ea438832966714fc27b8b330d1953c629f84f4a9df18fc3238ae6a9db2b7c2d686b10c7e287a599c7db10292b7e56f937b0c0e49542d686470c8a18f450a94e5166622344488add161e0bb40eb85c30566143c15a811302220da41b7828b005a4a04115824096672b8414482ed16660ad2a75c81d0d8950c62e083ef07ea46a407185650ac6021a56fcadf0b5a50c450a94e5161553a61248245039a08ac01654e586321adaa18c64f15be16b42e692610d6219143239431160a055c5075431a9ca50c41b894e8a8631724a1894e9961e055c50c54e595ba055c5044adf8b5a5394358864715c2497456f54e78f9e17baa72c5ad0d62181c32282890c9e0bb415a93d706425394599c1d716655396a1e815123494cae99584f6a9c716b435854e18c8e0c5c35954df8b5a537632386b0a9b717241f754d986e211aaa6bc5c328a919463568650a48349042f653878aba4e1c29654d58ad24b8c04354d3853e0722a68c12701ff03fc07e863aa99f03bc08654cd8b1a166c1f84c1d8ade30742ba54cb87da0f6c2d354c9851e08b418854c782120b8ca62c7650e21530e1cb8351021652c41b054c18a26079227fc14704160bca1efc4ff07be0dcaa5fc0cb0062010c07786ef0e1652f60bd810aa97703c40b7810a8f77019c03280610f76126aa5cc35106c152de2f186dca2d713248b4470586c21dec38250dda1ba45aaa5ac3af072152ce2c6859b07e552c63bd8712a2e317ac8b852458b5a4912a57c39d0f950f962c985a504810f5e1eb83e50b4d52b60fe8035008604cc95754aba58a1bdaa54c1010c75529e077810aa94b06fc0ec42b18426009c07c82b12947140c0ec4207840e079aa50c5050ae9527e084949d80160292a4dc0f102ea042aa4cc4850715525e04880aea92b02740b247338e661c42a49c08b016d524604780d70175523e91a948da3320bf2a45c09301c602baa44c20f03b1491692286b08dcb00fc3724d8d806600d46c64d99806600dc6cc54878f821a3223ac665092e11d2a42c65d24e611a2743ce8709e9184e30982fca9070e9473b54818c5a18e4247425f8442097a91ec3ab247951fe3e08832a8fb06e40e4547b865208848e391cd060134be9468d2f09993b260f18ec8a8f3462c1148625062151de0a28128a8eb447c19e9104a8e7036405e547181220592a37c5db24693cd60ca8f34a8db18fc35a546b861a0c3c316859d0dad51a6380870ea8cb0ef41ea545fa55e517aa30c6610d91517e3de849c8153033c0548422a8bb16d435b545b81f6049aa2bc6110b021292a29c281059d511e6248405187551162ce8312a88708848bc54418cc2349aa1cc65d0c75087e8d6821ea85f1f3493192bf106e50baa1ac831232e2062a19c3350d9150be196928d0d92160c3098304a8330cd4a0c542d8b621ac2a15c317101d50662ed928ca80f14bc27b53f9866e4fdc9fc9172a8031de437153fd8cc6202a9e9c0e503694d3e32b9172a68b0ca41108818a6830c6418b8a36a6670ca411087cd257e2062941c15d060533e633a86948ca30a249a78ff886f70efc2ee8400850f0a141929456843f0dec10f80b91a2231ec0ae86a516aa1fdc3b7926309520efc66c421f86f602e410f86511aa20dec05c82871a2120b621c84a88ca30cdc36c86db16aa18b42ce832f06264d2c9418cd886f7087c1bd86511059268e0f19214905b3164554816702a641aa328c0b906f6087c55486511a260ccc336899f134633e468084af193a16d44168d0f0c7e349e35887690d9120b61bd821f1346267c55480b90ca2344c336833319f23404693882d19c133e60d586c92272425441b833d067e1ba488c90fd25a2132c100814108060e949a24651866e194467c832f166933e619b911c8ca3)) (q (ReplayFast.packedGroup 6 0x139c27495568d77135435d556d8e3a1dbaaabd5572ada2af629a853f157955e65d48533175d12260a18488aaef139c276954aaaeb139c2748ab30a662ac2ab9c021015d37ae2798dea84df034413755718c5218d427484eb071a1242ab7ce931d0a1a24720556d89ce13a4ab5cac70a662afaab4c5890955559e27384ed2acb084c0ec55638882129a13cc2790c015586039807d01c603a48ed555f9d0a39ec2648df8aabb0f74aadc3b106e509ce13982190bf955661628da6aa9300ecaa4555789ce13a4aaacac1159e14c4564555389ce13a4038806f0add55463148621076a1a52342c6290c421a12aa5c21103b136de7348e8108e636daaa4c0f50122492aaa1c4e709d2020c040856ea9af1f3495f82fea77b0efc2544843876a17e437ac0e90875152e2e686612469148e32d94d680a3010c0288f1e89031bd424d4055a77a107a028c047008a3dcc7a584810a42148caa586951ef2550c2778051008a3d2c27f8f591afe36040238f730902148caa580ff0a423e0c288805500a61a242a5878f0f7a210caa48126aa8701440228f4b09fe3d646bf8d81008e3dcc24085232a9603fc2908f83057a3d0c7bc868911ca550c14f81151e19552e0238f73008a3d2c24085211f060144327865909fe0af47ac8f432aa23de28f4c5c3235112060228f4b008e3dcc6c08d7f2a9607ac01381c32aa612048f48126aaa7011c7b980451e96552c7bc91d51e860144327865909fe3d64aa88f83075e15c2aa8c6590c9e554c3448f6f11ca118414f8f0caa9701147a591d51e863de40228f4b04163d641068f8301020144344869d11ca0a7c786848981e60452028c0471ee655440228f4b008e3dcc0288489028e47a47ac8f790a421a247c14051852a001c02884890226552478687b90e160432244c4890cba01147a580471ee636046bf954aaa93014402a81451e7a3de4aa484a09087014402a846f093a3de2244c489008e3dcc1d580830cba11a4225844f024d1226041865d008e3dcc6c08d7f01e612247ac82ab10851226042808300fe197424455538d1213cc4e5478389360d8c3c187bcaa97049c01480ff0a460e3a244c0451e96011c7b98d811afe12240f580270386210e240812689133de40228f4b008e3dcc0258d811afe1484291954b1f0603fc344812710860e1c04344818902122431d5551890a3e028f4c083010247a2aa7c20b03d555360798143024d552e29085230d2955260228f4b008e3dcc2648f751f020eb4a4c8485005200ac093808103cd550e0a181471e1a0a7c7ac4475888211d2116c28f045a0c2aa9dc149022954e62968c0b0a4954ce28782132351543e2e48246a9e31904a7855098cea5432487c0e701d20d22409c0d9271517de2fb85f30b4d192e4878a1d0c9648bc51188132a66284aa7ec44109555096a128832a45f0cdc917542d89b606c40d993990ace501e30183410d394e668e180870ad21a72995c123091948c63369234902754e45118813103e45dca874813aa72288caa18a2103a24cac50f86610d6253f42bb923110254caeaa18a2103a24dec507890f143a53fca168a18a4db009c0ec464ba732284c4878a1d2a12287caa28a192a12287c4878a1d0b7a4cac50d864b24d94caea848a1f23222884114953b1446243c50e92b3106a1f7c3259406a4db177c2ab85fa8c97243c50e85bd045254ec511932b0c4a192c1858a21064216c49368a1b2a8f09dc906526d83a249b2995c90f143a16f41149399142619e4a9d8a2303a2462c51085b10d2a14bc2ab85f91436090495981c52655551633c9346a80f16f40e885b104ee090430181c5280d5426aa18a212a8a20c494c88330f8254ec51194fd83a24dec507890f143a16f4330942d14325424a7e868caa8b54eca878a22aa87243ca9a8a1caa8316c429993b2aa7f13a433f9438aa7b11a41f48466aa774e6450995398cfa243c50e95378bc254329a7c5b9269d50e62259438aa67243c50e9533144254d62dc9216aa67074450a95318cd611049e2552fa6fa1b128bac4412785181611491748c0718142c68602905f13844175399921e2874a9791ad1442074450a84410e8e283c2dd84292732288c33593c4a733243c50e85e1066e17ec508927d254e14bc32f8a1b0baa4e62a97c46f121e287425f952d866e49f4a95c62d27ad543e95a8a0aa7871ac4907931e921f074450a93c314261104a878a210b5a54ac487539989c228441be9398aa5728541df8a10aa53199424b95238d6254869c6868aa78728549e18a2303a2548c25c8a17142254849b3c40f077e173c2d686b1104e207c41487a325261ba41fe93670951549e93185ad2721549633e86d8aa474f0c511867d0db24f0c19b8a22aa1f4f0ca875521a7f22882a8fc337254d54760a38128aa37436481455198fae207aa8bc8270f9e17b2a8ac43322c54be63e592f8aa27170c12253c3a35a28842d685cd235a28840e88a0b0cda4f0aa88c53f0d15543e9fc8a22aa1b0cdc36b550b86ba13d28d1c6592345542613b8229048a090450581d714120b6c50f855f06f20f843025507a35a2882a82c6ff01491d16066826b014a1bf43a25501851a03e415d54eba46a160c17e54318d1a1f043ff53838bc247fa92ac4b927991bde3ee86f689e34e4c34c41d18c7a13c450b81d1143219149c18a20a3cf) (q (ReplayFast.packedGroup 6 0x13cb1e51d188564742b43c15d28795a160aa91b4ad0716f4b40c229048159feb3994c8a90f14fca43854aa647078c9919666acfb08642ba54e78b9a16ac2a5853f29cd59ee33a86d6acf314cc95e446d82ba4a3436485830b0218442365677875e0e2ab3ac6490a7e598ab11c5db016a588c91a54898b92543ca448244ace7008c0138164a7130ef49c456718b1a187436b566f8c3212aaa18d4310bdd59b6011822729f518162e38604acd714fca3f55b38b5614c4ad99666a8ff0cc4b31947f0a954df69be9234a5ef10bc97b56698b5a191c330854b0a7e20d441988310fbe1f0494c84f70d1a0a6c35952c3a9c24b0ca1556678a624af2b32c283062a4f9ab31c2db0cce1a32ae8c4e12ba1528e10c94a2800f04dc00347bf82821efaa6ac56729a9499632c9264a417138490553cf8b5a4f3ab25c62527ad580e09d9602ab2f163cacb478d808e1e32a63c139298d4e1e31693868b1716bc2c55209877a48228c0c6a72301590e0a0964aac830ea4b20552f8cc254baadbc58f2b6d52fe09894bea8b303cca2c52138bb2484a579c08315e5476e2c791daac7b178cb3152318b9a48c2b1cc3a92c794b7602592dcac530854b1442738b7a09caa5ec137297952e61cd94b8ac6f04d4a6754c183f25302a69c1fd29a557ee10995faac33084cb2143df876a0f7aaf9c3af2c7157361da963687870f0cb0c548582225212154c2110551528610994a0ab470eccae65595841a57caa3ec1f328f955862c79560a9e316aca7854b78b1e5652a4cc1712b4520be2ea882ea9270eb4a4c53df8186524a950c64d25411b3633486cc8fef1a9c3fb4a0d8c962832028c04100a14a1633d94b68cb7196c9ef4627875a4a122c8c5910c4d454e1d59152acc719eca9c53cfa79e48c2b1ac28d2c6959861d495bb827656eab2fd2bf10561ad2b2ec675240515862b0836cacb7055c2545659a4c612a2411c3371045595e2549655887248d2b29c5770afa523ab28c3b50bf2593e10b8574ac9b19642864391875a0e42afdc3b32bf5116622c84610c75592e34482e4ac93010c09a87caac8f1934284564581ba4e2ab21c50503b15906102963f82821f2ab1ec1410d121282004c0370f021f2c0048360ac77038c1f19496a37f085c8df409d813e02742d356398a360e32b1bc5f925b558060719600ac6b0a2c01642078376081a1e7c5b5077a0f3a96ec14525b958ce33e927ca7ab1ab49ea563187760f3ab17c6230c561a62b16c3ad071958a6108823e8b7316e43fa54f9ac5253e2b15c289233d58a639288392381589e41387df09f9588eb11819eac4b051421056238e4620dab10c40f2c39587e18a82feac3b02d47ba561b8b5a5382a97c63f2a5d5866055961784560282b0ac221102d584e31586230d29529e09794a6ac231214093449fa55e1ef424f54a9820652a2b07c08b2c1d468e2e091a2ac1f030c053560d846a169ab05c3d7015d582606c95d6ac0f011c97c5605875a0e2ab01c10b25fe1272b00c3e1015d57fe2688167066e12faac9c0e32b2557f606e80ba8beb0ed42e185f50ae909263b282e6847f08fc2ca8248a90b008400e8015004e5212a76c2950219528e0ec94a329d957ee2828570abf314440f555f782f657d60d7949f0e4d1e0e03380650f0557ce29081eaabe305d4af355efa3d20762af6c3e9015d388671081aeabd7037c05755e9819e0f3405355e7811a029aaf2c219010d578e3b2871aabc3157c2db85fcabbf1c9c0d755dd811e035c05755db8426478aaecc091231152be02394aeabaf005400e8086abab06fc14955d38026006c043549f8dfa527aa62d4c5021d0d561aa8372aba320243f38518ab9f045432780f885530aa40ec54bb843215c204ac1372975024e04980950b4d001e01981af0e4e1ca438587cb000e042a3dfc4a10f7e0b9aae6c50506e556b601995acab9729845198317158509e62de8278ab9300e406f8086ab8f0e5c1a8837f0f170d843b9878aab8b18fc35955c38102020c2908572a9430ecca5055c189a206d2adfc6f12b7b1d9417155bb82164bfc24d55b988961a7a3c6c78d255e000c1bf4bf587562fd28dfc0e9237d3a8e01b83a1255d1d9e3b38ea302e63aa2ac1c5c72b0556aead5817f02e6356aadbc5a109ce13b4aca80af00fa03840ec8240ab6b11cc6dc55b389ee1f6e3ed87e6ab63374c2648dccab2b1684ad84dffab2a37fc71a82a11b2535ee0628d7aab63091cace8244ab2318d4310835d08d14c0e14e813902113826ac893031c1156be09f81371b3d56b6957870f021556ae6e381711ac956a671a817f1ac5569e01e8039048d565e2d0863709ce13b4310824504825524acb55a5a55e1a243b182e6ab47032cad0c08d0149567e72381731b95567627384ed2911566e06a80c71af5566625a8372ab2f0adc0ec5595ab2a365414d8d8aab2b0a7414f8e00ab270f8c057559183fe07e46fe4e03806e00d47014e8d83723a32ac5d58b0ddd563e06580d31ad155d6aba8ab6ab1b1f2c37786ff293f1c2ca4f558b8e16043a6cbc033006e365aac4c01b00d602baac3c2412b0b0abcabb55838c4245ca8fbce7709923a0a717d1f703d538367068e2f03ea3872706c20303f23832ac0ce7509923a02abfcd9f09923672abecdef02de37326c1cd9b08e6360aabdd5571d2549062d59240aaaf) (ReplayFast.packedGroup 6 0xb3c3478ac30a5e151c32c85c326a6142453e81c50b5e0ef415282a32b76529c17d917d0e12138ca0b5789a35a585451057638cba118c233836b2f11595e193978eac3f0c9c13993292ec5502e8d68b9ca65318fcba0518582ae587a139c273230a4ca29a0c39d25f14616bbd83190c7e199c9a08a1d064e2aa4bca8a79234e2afc26f85b1281509ce8c28272a8170a14353974d2c2a20d4bcb8832a30b0bd40b383270d860ce4a054273a65209ccbbd8319154521960dd961884e75dec18b83190c7e1b0c17a82772d925dac13982d70cce21945178a1505d65d3497b88330c061f048c25329a65246b468883270cce0a14b2b8ad0a6535d8c8d683270d86199c14282f504ee5dacb29932905ae48d441988310eb2495c16697992c2a078c0ab9792a65316f413b91ad064e1b0c333828505ea5dacb2982d7246a20cc41887590f82495c16693292f332884b2d8b26a653199cb0a81e302ae2b2c56185df0c824ca2b2bc157247620c48cb9656af2f202c2519790aec746b417a9762af2b16d46935793959609dcb9857918d4e176c11087dcacdb190cb3141cd839a59b2bc7c54b1062465c333828502ae595a8d8c1572362595abc6d4f106ba118aa88c6412a2110e621c9760acaf0c142c185892cad5e2e08f8ce4af13044c043565b877e596abc3c2eb25ed5e164169760a91716f413b823f0e860904a45969aa53b454c248446da53a46642365783a57e20e43b79263088248d42c084aaaf03123c33f9152aeff112c246848f0c3a19fcbbed15308d15dee333863f26f95dbe29a882ead9b5b3425557618bb248d2b29c5db2edd4df614283272ca61accbb0937caef35dd41a65777862a2ba2bbac07d00f60bcabb9c2310472169abb8c1791da55dbe2ec8b26aedb0ce41a4576b86720d12bb4d20106995d9e2148602aecb2fd429454ab89c252ac95e5763864e1b0c556815302ce0ce482d56158bb65852a89c2292a25514e16d9452a6fb594c9be5761903e160c8dd921caebf0554833575d84425d4abadc1d70cb60fa411f5759aca64df42c197528aab0b6c2aa5329a6521a328dec2850d4a46f2babc0fd02555d562de85fcaea71ae417e57318bbe5cc237bc4df0ded53ce29f94f2ad8b178c33d96c4aea30bac174827b010e10b4300574f829a06d2ba6c33128dd5d2e16d96c0ad271f04b49427384221d0c139574983c61dac3ac82ccae8f009c0b15395877617b49ca83faae8b495c98f569f8baa5a7ab4ed69d0f614ba63fb92e925795cc62db9730ae870ed421a57418b9a4f3ab9fc1e3016a3d12b97c2212e5d55a6ab48304a7ff209440f880b25264ffa9cec11f02aa4ab49ce84a6a44f489c131573d83c65ba28dec15d2e7a12ac2c48585237a2062b9ec325050a0574b66573b8a6a1452b9cc66125495cde2e69248ae6b13a42b58e92aadb0244af54187aada061aa47c32b0bb60884a4757338f9209943d1860108065042b98c54f0bf95cbe2ee83bb0fe55bc61df96f0ae5b12f436c572b84ee0d22b94c59d04895c9e2db91a8ae4b0d9c1ad54eba2ee46eca7557238bb21b12b90c5bd04895c7e195946e83bb077435a570d862e5c32a21c15d2392510a892c40722495c762d587dcae370ca496154438652510ab8cd129225e1a2488247b58cfa18ea3aec75d0f695c5e01e803b05755c5631686dcae270574a1784a6ae234234810818920c55c3e9e58ab0887310e498f570dacbe203ab85c48f091a11441c65709a1223f5c0bd8ef8a8f7054ca3d5269813a49a2b83d6cb07e95c162f18524ae0700fc01e850eae0319f424556ff81b2477ab7ec06b00594ff627093fcadf71d5441556f98752127ab7bc15d02a62abab7ac5c107e15bce33b8524ade317743ee56ef809a013c29656ed8b4a090ab75d64d114d5ba62e585350cc6145a20cc419019617c42c083d2adcf03c408456e58a6a198c34656e38b9e17baa1bc4e1286d1cde03d95728dc71cdc3715311805200ac98856e1880e58c2b6fc4ab0b120c02b6ec5cf2da95b6e048816aadb3020c0408574adaf16ac29f85ecadab101c2f654f3a9e253cc2f654378cde202a12ec73f0f9e09742f781db286d5b4e2978522ada3178c33d8526ad9f4c14a1156cd8d4e1f1c3e6880b257e161c18253a786fa4e9c417425f8ff61ce412f56cb8b26169412356c9807a00e411f56c782a6057455656c583b6149a0b6c025005205b2934d4a902d9410e33f92689f670eec1ea4edf9f66410c0ba8edead8708a41448310a43f173c90f56c183c65a82b5fc535175534de6a68d370a66350ab5ec53f1a8d0f661ec83eb0b4d5aee3ab82ce966716ac59956b9877a12aab5bc093015d53eea7d8091048d5ad62d5853f29e25acea7985eead6316342cd83eead5f1544b56c6770a4d49460129250ad5714bc0e28508ad53013c1c4802cad4f1f5c3fd56a58a6a34d2b51c025017554cea99857323515a8633185cb0a6a145c9df868c8a3317541be93a70a315a7e33984e106fa574430d82c90f6611eab4ed2c50a314dd6924844126e9195e32b918aad3709dcb4cc5bd0c015a5e110828503c60b3412e96958e7e1d6aa7bc61d29ed0a5e1138296ad270b5c34656919eb2547478f4099a69602fc04c8310ad1f54740948143056d5026142815d088246f4a04568d8b62191427b568b877a4fac9e55689805a))))) (q (q (q (ReplayFast.packedGroup 6 0x2bec5d191831a520c6c60684ef137226dc19b93d70c5a18dc966953723e6348c2f18b3d23de347c2b5853103c6433257dcafb194e469c68d86571a0634a4b6181512796207cbc2929309565ea61df8cce95f7195c57d8d230b5e4a8c19082291a520cdc59e8c0d1a56176cba092710c8a20d468d87cf02c15e1640f9177104e4b1457d8d2325460c84144865d087e184491b8d2b23ba303459e96671a3d33ae048802c95f74a8cbf682890d5a5e1457d8d03194e5b0c0a88ceb077a5ea495153d1a7a212a2bc2cd030bc234ac2ef8d1f0cd2333c95183212d8605441df978495f74a8c57d97ed866e34aa57dd7eb15f634a4ac197ec95f74a8c19097ed09d2139c68f8afb1a355fb695196c31a060c840a891f3199e0ee4bc24ceb8cd219ac68f953f19d55fae3368c0c896b12a41de84b5194d5fa619692349a770c9460645278a5a34ec29351d984524762bf3cf592012063c83d57e5808a3a32b83c6a708154aae2f092aaacdf0c64ba9528382ba4a0c30c84a6a38f1724b83472188820574255440b82ba0efcbe3876d0f9209beb379344835b0ca40ae83bf0e4206b43b687c92fc906b60d680b50bba0ca411086a709be1cfc3d197c72846098ca0885ab03ea102c137472182ba0efc8e3872124ae465cbf2c4ab0c324b7ab48c0b5023e5a42975c66525d55b562e796d4afc74a649bd57e1875e0e32b97c6a72e5d3a1e2d88e872795571639f9222a71b4e34ae257df8a5e0dd4b8253c183564f02beed17724e15b5629f96d4afb707f4b4657d998ba057c60257d782be2f7abead1c128662c02be9c82527955f460af8a52af9f4a649e557cd8cd62a72180c329060143ae18c8ab6a19743ac7ae825321955f2e57f832716295f2607094968c274a3436485830c255f1e11096f0ae9b16f413b974caf8b1e8ca0857c3906a5062be0c5bd0e861802b4ed69d08f55efe1938c0caf7b0cc4ba057bb82a25b0abd7c5cd25195e9e2988baaadd314c441751cf823e473a9d3c66f274d59560748436aa33103c968537d8cda4df29c8c221239d460694991bb230134ee1d782130ae931de2d696e92a321ac2635d36f2821318609995be98af59544004c478a6a14c469d4c398cea4d1a531ca6318ad2c4613b97208a0f16d430886070a0e086a531ca6318720ef4bd78c61188e2c4420294110f3e495cbd384a896ef191c9b34a6394c605549c8926310522ddc8c18c7696ef50a49e58b77234e31aa9c8c4a9077e311a8dac7d5236a50f494692630c0e15dc9c857b7823e4092bd7cc572f5e5d7c53157afaf5e5edc63b84af09a2059c62b8a63187205542da83bd09525a2c81d926318d620a435b857f02fa2ddc7cc845d0cb557961da95e4af5b059cbd657b99f02063c81457b78962298c62b975f82ce5d7abdac3bd26e95ece13b8602af63198436245098cb21422bd7cc5702ce298cbd6c15520d55eae30586b0af5312a419093d0af4f055453157a5841248eabd1c6750db95e863d184009d1b07cc746579f8252048c33c80feaf3b0524379431385220c4abcdc70f021948ae91592bcaf33008403d8114af2f110498f57038b765c0abcac0ef2b595e4e297966c88db0cb4236573589ce5cd2b21c2052c8533e633597608553193c67c41bf837e0aa2aa0c6452a814ece32093b2af2316ec2fe578f8a9e4d4abc4c1372b595e1e2998d38ae930a14ba4930eaef712e48ff574d869a18041749786ad9f0884b67942aae0b19ecb8251cd8356054c3fb91cd238d5c0e21486008b0f1f1c3e6880b257e161c181550b8106542ab6bc4292cf31784b4d5663841e0d3220cc0d108312ea629a853317511fe692b87f8acaf0c94182561f850a0c940c483048b7f16fcb81561584ee55a632d81d715be1d0c401822b2c025a6aa88c4052c61542e03d8436a7cf0a1419293e6aa07173c20785eca82f0c8c57554018a7e2b12913c1e3244e59e23a0d2c90e814e0e355867d23fa18ea8dec32523794c3e142930ea65312e49c1521f8b5e487a920c5cf081e5b5a91dc22703cd46c61a98372a2fb465c92b9568941f19648f444e5882e16bc2f8431f8b9a17b20afc15f235a0c9c3338285063e5b1cb0a431f944246c459b42738b6a16c453a415f864e199c31f82732ef60c640af84c7235a12dc18f91a709ca5d34b0a883125324f2c0ae8aa489cb139450c431f862e0c641939687145d09ce31f83270cce5e5418f82732ef60c6431f866722fa0c9c53c8d27247616c441a8a75258a148c297854f141e4af453b517d84e65dec18c863f064e199c2e491a722fa09dc9208aa509be16c450a974d106a1f7c96297912cf20ee455385df265217fc1f793c58a5e542a994d77b063228540af84c7064e1b0c17a8a83016a130419c93711ed1490619386672d0d45f655f84e58b62349a18fd77b062e0c645148a2f2ef60c5c18c863f064e199c69393c50b6210fc51982fb8cb20dc423142738c7e0c9cba041618a46540c56f415f864e09cc994961f064e09cc2a58835235a199c142965710fa21ecbc4816102be0bec51d917d1586469c53e8a210b5e0ef4a479791063e138c2729400a2fb0c9c2a588330f8220d43ef8667050a1a9c26f864129ce521c92094f12a22202c06a82df05ba0e84220848085f7057c0b0887b10fa0c9c2a588330f821d643a88667050a0b6c32196752cc6) (ReplayFast.packedGroup 6 0x3a4c73184f31c15159e9c984af2ae509f631a869e838f071cbfa82ed2ace077e2d0858f0481071e13e95532e920864aa186e52fea0bb4ab38e0309ce13a45b48685076a0e545a084c70d0613b40f5852f0b4218dc2c7862106760d0418591730ace077c70d8e191c2e37f47098de31c22011c09f80d3058e127c0e38b5d0646320a24fd41716f9071e18b831b18e6071c97c42c7985a2db418b8bd283bf18842c791730c6e168418584e709d201140ef8c1b184230b45b68bd30b56191414183171c02391c0f9849e83bf18842c7917309ce13a44be8d351a7e2eb40ef85ad0c8e0b1a4bec6210b1e45cc4be86490c8a2f024bec5ab0c42163c8b9897d03be0b1a4bec6370b420c2c2748d4b176a298c18b8e4306462d42163c0450c42163c8b984c70b96078c3388b5d058e14547328e671c0a37b43f3813f01a64a6497c857f1d190b1e0f186370b420c2c1638b19062e2baa163c0451c860b1c24f45678c42163c8b984e709d235144fc8d39184e2eec67a8d5118fa192418b85b11c22391c0ef849e84fb5fd42c7856712fa0bc413e94d492fb18a431a84e90096013c4f7849112fa4aec4ca4567afea159c27484ed043207acb8e8c1109d2012c49289ef117a55c40f189951c3636ac2398e1698235fd427384eb0ace2d042cb970306e6163c3008431043218d48fc869e96835fd427484ed043207ac27397f905da0bc45a097f7076a2da460895611c623972ab0c8bb2ac138c627384e9076a2da42fc8d2184a238c2608c4e909da08640f58e1e968318dc2748d21168230440f18e1306464f5c63457f9afea16842c782ed0676559c120489d843218a427384e90c422da444e97eaafef5fd417695670b42163caaf83410481558645e956127315fd627484e70ad60864b2c97f38b2e5a6a98dd31b02f605c46c257f1842e4332bf7c02127255fb6a9e8372afd7165c2c786009c8b359472283cd1c915bf627684eb00e65bf29c6d38d0d195f8610681eaa6374c6c6c441e9841207a2bdfc3e106e538566fe84f31c29481e3449206af6312bc1b94deb9bd63782bd4c5d10b962d4224fce491c961a842638de901a604fc359849f104a11c4a1b578585060c5c1515783841a07a2ba4c4e709d201fc03e856eae3b13a427597e0ad4b13a4b52853f0a623522b52c4e709d25a9469e56fb8bd638c2b77c00b29795ae62999734ad2b13a4273856b2cbf18a43108698a15b0a7414f90acacb30ed4866562395ae2b142998accabb716542ce85fc8ca31974b8b8650a91b12e436c5125a24a20c2a1ec5ad24b9507e8489167099245829fcc5c30aa2591a9b7c5670ad2021a7fec11f1ff9086e92b92990436182c9bd52138776484a9afc5d92f614c162f1867b2ddd4b369af9096a4cf0c6c6915221863650a4b7d82a6a39f00f4aed4d4f80520e2a6a6c20b03cd34a6103823e92e325c44b7802c9a1f5abc2e18551040e591a681c3352c45335e2399028996302bc2de809298f303641a1d7750685308e199833515fd2ede90a969504c52d4e14291ce959f343c8d68cb11a9a2b3c19b8b5318f12b3e6a68b5318f2308c9318829159e50a49518bb6984732c46118c79066e48746814c23959e596c66b4b53959e0c640ab8c2316a647249874cb1a442353c5678d291062495c9338d4d02aa32c2933d2211a9e34a441892572d0a2b3a910cd4f0666308a90ec151236532c625483bd230632c28c2c1552779160e97784a084c31cfc131425b84c2160c12d46c78bb61b1a8bcc325283d10061df979726de1002892d25727793bae0bd8eea845f02ec9c5822ea1d7062c7b44d298fe2308a182c4412f0645f418288310b0648d268dc81f25265ae2681c4a9077e335a366d26b249e1b32653c3ad071d31963359234896b12d468148238cde208a606c6712e9112d625a8d292306329a5d1c4df2e392cf61109423260a45e255bc4df0b62499c99044b5896a31946068ba3062e191c1418ab702ae597c25a8c650606162459e46b98d720c0a59ed6591679329e8758ca6981b2adc25a8c6502ae0c643578167209e12dc8d38d1b0b621914359881f23764f9c60650eb877a2cf493184b525823192180c2210601433627484e70ae134ae156846a907312d46328d2b107216d465385b11a36469c5d1831708da340a41cc4b518ca43ac69584b518ca5efc69584b518ca43342c18c0d243a4afc41588392335433669590cd103e45dcbf592348d8f1b1c892860d2919449691a86070d8d433655b84b529ca319269dc32724612cf625a8c651a7634a48758b3d0ede12d4632930f181934ee55b8d3b0cae2e8a69dd0cd0ede12d46328d3b230a340a69dc4b51a763192866c4b518ca0a146064d238b5a1aca68fc5ad2585333e10c82f295f7197410381e704160ad24dbd00f031e3d8a411c5d5244112d625a8d1b104647146944823981a208c1978b3c90472adc6818155181a2bec5d18229136e348c4118d2b0cda50f2411c5e1104526de2d6857f103e4a4c4db49b98b6a15fa4dbc1552f5212a225acd03181a26e4695866d136e329c59e94331062495c25a92391a5112d62e386bf156e055425a49b9936e0cdc9eb862d2a6e4fe46948afb17462adc18d8ca71a4612dc6678433224926de4db8d2b181a19b455b8afb1746460c694831b0b621924359881f22ee5c8c66749b7956e)) (q (ReplayFast.packedGroup 6 0x13a42b886831d12127229ec4e922a618a431a84e709d637b41fb8def0762304474683731aba0f1c01880c32c1e1bfc97786fb1be20e6ca2c8da7092211ccb248135153207c424e853d0d0643346fb46fb8c6a188423340b78142398c05b86fb1b8e37b237dce6309ce13a427586fb0762304407383731b8e375c2148da115122a1c9a488bd1cd51bee73184e922a6139c73186fb076600fc31484e910b61c1c2b8889d26711c1e10b820d1c52385c1298a108df7371c735859709ce163c2748a891af22a1a05bc0a11cc6352405b8e7b1c86139c27583b106e60f1cb0786fb0e0e4f7c0738c110c52165c6c48321066a071c36e84d31bad36266ca8d891c46389e1a0833d1c4d388e711833f1c6d36266ca8e4309ce13ac1d88373078e583c37f80c300620dd401f8e2d25ba3622716c04103e238c4716833f1cad365672184e709d60ec41b983c72c1e1bec38393df0162094c60883750c6a18846ca810708cd3656746803f09d213b46ca8d8900961e9407981ef1b1d36261d8957101ce30446eb84d31b1136560738c111bae134c6ca4e5d9cba039c314863509164d0e26981b49d2704bcbca4e439d1a35c26ebcdd70369368631484e709d218842148da09be7139c2748df29c630e6cb1f4da18ad62da434c40b789ce13a42758def0762304474683731aba0f1c018808b0186029c37f86fb0e0e02dc6d097831bc6094c6f28df38bf24d0a6d0cdf71be20e7402086350c4259042338de72b0a37840ff964928b2369a6a4c0a1080635247318df306ea139c2758a871b4214bc1d995991cc22a3a6d0c4e91512139c54385970b1e37dc5a08531151607a42ff4d4986ea02847318d491d1618a42cb863508ba0fa47188a6d2b062a3c6d084d109161b549a48a831502071c9e48a8c9b43100c5428e4d082e2a2a6a4c0a11a9136563148635091639746c4cdb715013526ac18a8f09ce2a1c2d0858f1a92091a6bcc5310bf62a2a050ce631c8602846e08df308ba36240bb8de88143390c7318d791d1611740504d5baade2b3c74996fb1cf5028673180b11d16356c2cf85a1014200fc31486350c6e18bc3108da109a2365408293512dfa01b40da4d9581623654a3b4da19b4205d46b64d959b8e00fc31486351c0612443d280f31b2a05dc0ba8d649b2b355c0bc8d949b8f13a48a94d5b9ab6398c745845d1b0a06046e34e4d8b2e163c2fd4dd7807e18d427384eb01060204036807b1c9a0dca6bcce431bae398c74584d107d235e2744c4731b793936bb18e4c9c6b037c314859709ce163c27483b31c6238d40a481b523f62da499c856a9c9b18d4310836b08ce0524aeb81149baf398c6eb8e4d02ee368422e8e88a5c31a6495dc59709ce163c274856b2fe21802746c4e709d60ec4bdf4e439c863a3a743ce7507ee39a2730c6451d0d39760a2945a9c8f139c275809107d24fbcaf64ceb809603ec6754e439c26398c31a84e709d618846fc8e4307560dcca9e81670b4218dc2c7830b067e0912721d6250c5218d4310849108ce134425e4e4181be06d271ac6292fe20d0499c4e318c6a139c275862107665fb2712c14926d9384e731845d1d1538165b493389c0718a431a804b009e1242444c2c911111fb602487ec9bfb298c628837d189535e6ac184b69a9307144fc4ca789d213ac6534ceb89da13ac01c8cea9a8b023406680a4984303c46104d358c6e188415b959c984304dc08448bd8a6614c456741c7838e390461088bd0582351267ac2c91b59308669a88bd064213a427681ef19ea2c0a45ec8bd0c5218840e38698917b352445e85970b42163c61085fd0c02596410982409a9322f469ac1c72cbe09dc610c4e91842139c60d96b918552ed669a8de6969329ac0aa8c5e924b0574a0248bd924a22f40e38e3516920b6c31486210d322d6a5a4c1c715d618dc71a84e90c420ad415b91d5176922f645e89252b062d22690cb5117822df418c8a3c96a32d4418d831519052d4656c831714d52d265ae8aeb0636288a45ec925117a18840e38637056a07142d0958303a62d24acb831116ba2c6418c8a229693560c27384e904ca09dc5a48b5d16ae2d442d897a91a4134d6aac8de29a435accb464bb5a8b2380a492c4e909da07bc70f8d351a42078c2748925038e168431b858f0c4245cc1a683111a96204c5668bb51c4a094c6bc4bb5838e18dc274862106362ed415a81d32b2d34d669081c70c52168431b84e90c42351449281e31bfa0cfc1888acd1c0a34d46a4869704ee5a52702ce351bce05f4ad495491b2534d62748acd0c6e168418881c70c420b1416d8bb527ca5164aa48daf1b4e05fc6ac4d219a6a13a427681ef1a42387a701cdaf058a38426fec63727ad34d63108629038e1a642748d451a92139c0f18d350c820884142858f0c4245cc6a585b12cde2b326a2c4e909da07bc70f4d2194c6078c58c4cf59c3e348472e4b5189ce13a45a88b570a622d220e3c1c70c52188434a8d4519e935266a48c2b03c62d6a6a2c1c70b1e165c9704cf599ea3a4a69fcbad1cc92d065a08dec99eb5a9427384e9159e5e1c6a24c7398e60ea41d38e7098e7520c7414c1189ce13acaae4bad9cee144c70c4b419bc6144c6fb497d92fa3a4a4fcc5b10c8a589c9e549ef89d213b4aa749959cc213cc702497d9c3e144c7364925924a27bc0f188bc8d0b) (q (ReplayFast.packedGroup 6 0xdcc03f89d513961274ad886830846525c6b444239cca05eca5e94bf021e003c6d88295070613fc69f41279cc63a2c60880a109920f1c1f48d6902f65bbc05340958142000c7318e8b18221174abf4003800e398c7458c1118e614f41c08095014204fc16b84e709d6000c1e3837308ba108c09385ff090211bc3c8951d1b051e461c0813f05ae17fc96984810106272c2378ddd0f2205ec6b3847328b635623c8c683150d049e7458e63182231cc003853d09d6139c00183c708ba108c1b9808300fe0e04050813f1c8e577405780210f2200cc4e584811b9611bc23981271b491e466c2818b1ae5108e7318c11014235ecaee958e8007398c7458c110142023c7458e63182231cc00380950a7a000c1c080a1027e0b5c4a689b10bfe35c437780690dfa1e4443b842308ba366a211cc1108ba36746c2842307ee17ac6b9924d1b2126c67318c1108ba0fa46ce8d9b07ee57746b9494d9d16398c6088c73000e025429e8381014204fc01980690f961e44394894d1ae20fa424092d313aa1a0c21185e70a6a32a24a6c0a102f606ba43bc1712bcd17fe01980350062357c6ab438193de3622001c0a1027e398c60884e70bfe21dc4ea841f0f524bbc2508e6d0efa52bc00183810a6626c4257894c93ab11bc050813f1cc63044732804708e636c40a3945b1b9a272c22e8d9c939705bc67a48779cc63044050808f818235ecac7808f2bd917fe09f849b0f6e1e242ff80d301a23994715838503d22eb22ffc49b0f7a27543c68e648a7b371c73140959cc613a48a980a1027e398c7458c1123ee02546b78e7701a631cc735804700621bbc385800708ba12046d1846f195a52f40a380ed024d025673580470142398c7458c111cee034c8fb813f18e611746d180330129001e7318e8b182231cc05084e709d635fc29e80070bfe3a0c73b8d6f23ee034c22e83e91b460dcc01983ab1cd6011c04ac4810dde32b43858ceb012a376a2ffce631d1614f400380a11afe304463984e709d611742ff8e3d1c76358c6c984c901a60fa40198373075638e402384810dde11cc3858dad012a33ac6e245ff9cc63a2c608845d0bfe14f400386290c421a6c0508d7f18e6272c7458e6308ba304405089e31ce2367c6b580d31c8e21dc37795b10e1602524f1ce8b1cc6117460880a1034a1a244f184c92afe35a41f48e472bba55f4ad88d7b19eb03c4ad649e39d16398c22e8c11014221dc25a80d31af612bcaee8d688bff18a4310869b0b2e139c2c784e9006633d46cf8d350d1217fc6d449cb9cc63a2c29e80070c52188434d8c110b2e139c2c784e90082352434489cb13c617ec45e4d499ad635246be48779d16028473186ef00d21c2c3d596391b3e35ac04a8e471ba514f62d0858f09d213b429e820503f238bc707453d83e213a42768e3f03ee07ac70e40079bae02840658e631d163044639853d10ee11740038da290ef0284731817b08ba368a29ece8b0142398c29e887702f611746c948779cc63a2c608853d1bae028406580310c52188434d8d7f18e6384cb038e388a7b375c05086290c421a6c6bf8e631d16304463988770a7a11746cf453d8142032c0188e6309ce13ac34484b50a7a117496980471b3521de6eb80a1019600c431486210d3635fc7318e8b182231cc0bd8e131c2e1a2443b92f89c2f385c7334e1389ce13ac1d58373095e55d26ebc0a11afe398c7458c1118e613a4ac091f71c2655fc6eb8e3d040a385c733923d090a52fc6d94e17840a02840bd80cb0062011ca5786ef0dfe1c2ca4e94bc9baf02847318e8b182247dc709957f2b02131c06580311afe31cc2648e3b0d1208146eb8e65008e01a43d5849d1c0b11bc25e4dd78142398c274923d090a52fc6d84da993be22f44e34da184321b926afcd5f2b0a358a4eac3a5083e275424d49d789ce13a4866856f0d06179c4eb4d95827e04c46d94d8b88e612026c4c047008a385a6bfc13f027a38f26bdc0d31af533d601980351b1532b674195b51cd532ae7078cf51c6d32a627384e9195632b429f8ca89af329140af8a5a9a930fa4aee40a1814235246fc4d6d843247e26a4d4731afd1e962688e8e8df7139c27583b32f6114f61d597b0838f52446bf40b78bf655ea050ce63014202dc0e3853c8d7716aca7941c79cc6071c35d87a508ba13a48a98e8709ce352437d862909ce13a470293489a93163c2cf84e709d60dcc1f985971c6a17ea35dc4e922a60ecc35d9349150f3934aab47a589d2454c74386350c42119c268862909ce13ac94583732a7a12f42488145036a03943a2c58f0b420912383c1f504a61d1237dc56b2aae1aee73b83f71cd5071e73181c718221bea0e3ce631d1a13a48a980b1007e05240e3804b01e639743d241c79cc6139c27583b106e60f1c74684e922a618a431a8491038e1bfcb078a871ad9071e73184e922a618d4314849109ce13ac1d883731d1a100c01f85970b1e18846a48db70e0e1aec2148da126921b540e385d9152e2a7c54d8a9d0b6253ca383c0e7087639a46b687071d01352627491530c6a18a42488a8789a612f239ac4d31c491c1e061803125de052407380410b42163c1cd87072c9238c46d6958523e236a46d581b90e6a37cc12147359b561cd46dc94c104a6096471347078292039c0f88087009a1c1c13b8e0c8e0f01940f8839b09ce) (ReplayFast.packedGroup 6 0x538a41fc4151ae6173441f97b529c618fc32289a71aae266a41fcced007600fc9bd863f0c8e26344668d852e2d10566b9881f22ee105431e86070c8e33b491b889b065622844958d771199105620a86591aa9105620a881f22ee20fc676889b24e223f4450d7371ae5226e6b985cd11365ed4450483f903e45dc41387cf0fbe35cc2d685cd0d461974327888511aa238c29f94f10a9617bc2f683c9049a2e8a20ac4c71b22363c32c88f9104a1f0441387cf1ae616b42e685e7005e22844d3883f12fe3044330846f0bde17b4345868d04ce09a420a8141090123e66c88d8f0cb223e440f9177104a1f046b99271114e59d445848f9a4be23e26c7c81f22ee35cc2e68ced1b1d25fe40f91771ae617344bf4d91903e45dc6b985cd007600fcadc8d8f9b1e25fe924897e9b1f207c8bb8d730b9a5ed46c4c89b24e223f26b9cd7b1b122b3c31f8661115a176c6b9923326f536266bd88ad0bb635cc01d803f2b722624bda89a09b0b18e434f4d83807600fc330866b116256e444d4d739af635cc01e895511be468c2e489c30b62360c45683311219360e45692c3126a35fe11495a69ae735ec6b946c784421b1a6b9c03b007a243415982ed1ae535f631f864711c535ee2de92e29aef00ec01e8d758cba46aa6b9c65d007600e401e8d7302be46ac40189349ae700e401e8803159d35be1408b409ad34a946b3c76929c5358e2e68333279d358601d82b29abf19346af4613a37645dc19686129abf00f401f85c10a1d35662e685ee9aaf193c6aac03f007a4f726a4c0431d2534fe33b8d358aae1a5267ac64526f533b601d803f266933ae4e8853f13e5251601d803f08ca12c44a5895d0b6249744a242a385b60a041514cad80864e5a655d35f0ed2506a654c039007e3bf48a683cd22c9329e40f91772e7131ce29a89be9823268429f899a976b18fc150829f27192eb603a8073007a00fc03b80790a5e14fcb2684ac9683137c9784a8788824e8ca0949e388e6571a4ebd2c10b124a0a4eac5b52711272e0ca8ff2936318e423549958c7211a24a6d0331e6a3faa43bc15d0fdb535c2534791807600f4985477f9d523e6c0b88f908df724cc2df893e8cab18fca944653923a23ac16d89fc8b7f194c2df43ab875646c2135c25304d5108ebe88ad487270e4c32a842314d6193c53386610d920ccc51f465590624a6432c85ffa796298229ec29f1f89108e2118a650cba289c32c864f0caa29845338a69279620943e09675147d108e2f08a3f0cba289c32c864f0caa29845338a69279620942de82770f825e4c2fe43ef8ce252aa1c9c65514d10e0652c925d14b90dfeb368a3e860b480c5324063a2820fdc89e405f86fe018c1c9805e824f007408a405f80be000c1ae86350c42118a02fd58300c6017c1f184b6821f0c2c0b3406381420dfc02f810f0b1e167c001835d0182018c01080af07de052425781b480c7052431b862100c6045409382370569043e1bf805f021e018c1a08127ab3635dc0648e2a821f56141bf805f0182168401083412311018e01c84ed09d61fb202fcd7100be018c066810f1bca03040e380a1ab22000a031c063060a329c6b880c3021e0304001835d09ce13a403480a103d20d046d38d751be237dc5a08ded08e633b46f5938b2b0a4c6c54c40a180c601a41828ca7021e03040f48381014218a4310869b0846379a050c1e90c5201a4310869b060a329c093956f09ce13a460b8c1f17ee0284656442389d237c46fb8b410d12307a093cd350c5201a4310869b060a329cab78bf7024e36da1c0c1e9176a0e046de82c51c3d0e060f4833f19550c163148635060a1242031c0631ae10dfe0878df880c7033c73d405f9ae2033c314863500be12440478e7a80bf35c4087837f0702018c02f8da709aa36d2031cdf109aa39fa02fc4c7019a043c02f806300060e4c6f28ded00d207a41a8847316820e0c3c487b709350e4e26a8e8a870335c4067810f1bde39cc2688e7486ff13a42758392860b0eb4ab841c7829206d2093c1492685043e08780cb018a35549b8958e821f03140e340a180060d744ca85131c29025633682850609023e27484eb2c5901a61da8df280cb0d441bf406181a206ba003c10f0e16577a001c0a11cc6139c2758e8b1822000c1d9837308ba0f1c1f48007042e019403089d71b3e05ec6b540659cc63a2c60880030766139c05081a52abe13acacc86fb0a5e0192003ce6300060ecc7458c1109ce13a400397eb16d101965588e611571001e7318e8b1822000c1d9800680c335a40bd8d9c800f18a431092e08007001c00180611d0607e44f78e1a80c3000c0038095000601a40fc808f000e398c7458c110142019470c84c900c101964f7800680c3019403089ef1b1e35847049577052a57da034c08f0006019403080071cc63a2c60880a123ee368c0349577052a39440be81272bea35ba093c00700060256034823713de3832047c003000e5614034c9ef1c11000e7318e8b08ba000c6cf80a12b5e001c29e83811cc63a2c6088e7101a631cc4e58dd300d2391c6b54069800602847318e8b182231ccad78d9f1ce2034c003853d070200cc377870b297e52f46d980ed26d5000e7318e8b1822028404780a1000613240038e631d163044639853d070204fc27384eb012a00cc37780690dfa1c2c3bf87ab024e)))) (q (q (ReplayFast.packedGroup 6 0x21a41fc89290aaa24e21fcc0190b5a005412e887510d1005603b8075114200bc179886904ba0a0400a8123066e0c8400c801300e602ec8d688b5116253bc44685ad05b60c5c57e8f59032a4022017c86904ba0a044508075002a048c19b83210032004c03980bb1af646b403c83f9087600bc45a88971146223432385ad081e0c5c80e8afd032a3dd2017c8a1066e00640318869235a00bc4ae889b124d00be1fc886904ba0a044508337064200648d6802f1abe10544238977137624fc4d581ad13a1105643486470b5a1054494892f26ce24b220ac64709e50fe6434825d0502228419b832100c646b499284af12962574493849310ad09764508337003221a48d6891d110e226c47840199af6097400c890c84bb35ec12e84151386228429786fb0a7a2b3c0318955077301cc01c803f00f24a6cb3d858d0b3653341fa84cf087500666bd88ad1142097429786fb13b6078c33891ad13e610544e185b10d42005c0098015003225c44348321066e24d411083f9285509766bd88a1077209744ed8077082a01e42b78019071a005c009801512e222b403980bb107226241be80b51ee10ee66bd84151386005c0098015003225c445685dd00e601e421d83b889e70c5cbae441580c635ec4aa803d23450ee601f803900c635ec4aa91ad13e61a844568869082a172449a83f1062e08841dc8ab680c7018c6bd896f09e6105c4b188a104ba23146bd88a104ba232601e803f00ee01e46ab85c30ae6142a462c06312d635ec4b7807300f20f1c21b80770ade259c2988ca889e720fc03191ad12ee21a427987fd25322302279c063112e35ec4b785d1235a25dc2da85f080c735ec03188ad080e173c8d688b50b6a0eec0398079078e10dc4508869002e00f403b88c51182209c3d187cf07f617b41ba852f09e65c140f588ab0a264262462c03f228923062da94dc89e700f401f852f09e65baa031c8a110d235ec8d688c113e6191c4628405136a232419080b500c612e44c487471341018e03980791af60f1c21b88a1002602ec01c8019007e4a141c68063079a3a7a464c8c11af623148d689f30b6a21a49618935016a2284009807301760cdc01c803f1eca0f3474d48c59af601cc03c83c7086e004c05d961c918301cc03c8d7b078e10dc00980bb007a101c46080b51e7d230601d8fd110d20a8489348bf8b4a0fc2450c24d10d235ec4fb897b114220943e0881f252646b41268a070c8e00ec01f89af2f2e264cadc892314060b6c3338bad0d1922861268d7b13ee46b450388690c8e499c440489b8b5a5c6a442c5ad10eb0c8c96148718ce25a5a434c86911a235ec46f888500e6004c03c80bb087658844644869910a093447780730026005c03b80bb119209740f588d9016a22fc0f18f4a907301e400c825d071a01d400a84b92655097600b801900f20972407c5b12e351bee00b807703ce5b422dfc53d18e5018e0318f6c8a7b14fc29989da84bb178c33d93cd09720e2ca9c424d9142464412688c511c6171cad382291272097418a887484bb20e44509191049a171cad3822912720cac2df89c91af62b3c2d5859d043a5b2413288c511c6176c44d880f0cbe19a43b6825d13c10936450824d0b8e35fa126c8c50a7a20fc126453d8cc235ec41c893511be226c18a8870849b22842df8661118a20e4126853d0df6235444d831510d114f603b8d7b00f222842df86830aea198441c85db007619042d5853f29ce17bca18832b0ffe23043c3853d09ed231632b88a1849a00ec01e88a11aee247449f815f261627f2450c24d11d6093445089fd0c8635ec4f98839007a00fc47c89d10b8623f428548a1918a00ec01e88cd11423eaa466c24d1af6355c4e8864913e616ac41f88c51072176c01c803d123a19b4938889b106a24fc3ef87cf082a13f42f88ed5079a2572450c8cd118a20e4126803d053a228419d891d066242c2466c83f118a00f485048c5907e2314126803b007a4c341268d7b13e623146ab89d10b5600ec01f88cd0ff635642798fcd05424482462c24d13fa09346bd89f3107224044e888c529cd24066bd824d13e620e401e803f0b86196c287850b11d618f447ec52f28fe247247cc643049a59ac48e48cd849a20e4bee891c918b0cc448e48a1807600f485482a11f7d226e141948e907309348d688b48a7b0a6c29e47dd862e0f2a363c52f2489105601c803d0452543a1e5c32b0d8d09361e5824d103e45dc6b98d8325490f2e126881f22ee35ccb9b927111fa093440f91771ae600ec01f95b92e722452126c24d1ae616b401e94e3279618fc32383cb082a468c46a8869263253944994415807e253c32d88c4879700f44ac91a31391093601f88a1049a209ca0d937b19ea35f432d89c8849b01cc03c84151ae6179c1e3843d007220e420b88a11dea00fc8a283cb007a42cc73c85cd113616b435187cf0fba17b42f8852f09e659344e488a7049a152a450c8391ae6173444d9737007600fcadc8d889137105c2d688350f9e17c441fc2652d9120e620a8d730b9a1b0c01d803f107e20e4adc89812f6a265a41fc415114635cc31f94e3103e45dc93889008ddb105c8b04415807600fc232883f19da10546b985ad0b9a12bc42b894b128e498433586ed02ae0c6c4938d77118920fe20a8659264a12bc4a2894e882b35cc20a883f0c7a) (q (ReplayFast.packedGroup 6 0x255c0c391ad13f616c44fb87d90fae22bc48992bd0a5e22f4454c4292f6521b601a80370a6213e20c3c187235a279a420c5c304525b0c0eb91a729f50f4632382832441061e4548969016a21044ef818707a2235c4f6935f1062495c43696851339235e2f088d72d350f4642089df115225a44a883d11366241ea0d92b9267d0f464a88969030e21044ef863f07a227b492f899c87a325442da89692cf20f4492386b091af4dc401880371ede0f847504841915221040c3c9d90b5a061c4f6899d24ba25a2420c969016a09dc420857b0b6226f42af8c390c06241c4f684030cda0cc42b6484184ee25a401880371082235c3ec879313ee26f42af94ff1406180a420c841006a00dc01789f291af45dc4b489b3283227b42f089072a12298c8e6886c830f22a44b480b511ae21b40c38ab714c5061e018803302a6061c1804ab7866e241c9eb91b3065e0a448bf8f5a91af21b418d831911ae4f6c5314a07806200dc7d943d1806200dc201842907a1280e20183d187a22542017c277005e157c0ea8603137627f6178869c93ef00d401b864509f927ce4fc89bc913b0a74a634013802622724f4c01326dd2786009974c93b7004cbb149d180265d424e4c0132d51270e00991d0937f004cb4449bb80264bda4dac01325b926be00996349357004ca1649a7802646fa4d1c0132731268600994e89337004c8ad499780262f6a4c9c0132751263600991da9313004c940427b802609ea4c0c01324a525fe009927292f7004c92549778026478a016c0130059021e009808692e31ab40b3496f826a362a4b5c5db125125764ae8967a33e18b4a33495d81ea25740b2496383c6254a4aec33f012216f407a949504892566be5833106562f3a4aac09f07891ed635587b492a7208c9278cf8929f07b49fd820d0d39252e26f8649050220224a3d3630336064c7fa4945864a2d4a49fc0db18f124e62eb9226883316bc20c4935865e268a135c0c704d524ce0238e308ca30a24328492f86522cf2496c0352fc924ae2d596d4925319ac62b49278d4a5f1a462c67311890aee20382ba9247191cbc2491d828a06d248ac1452b8124363239266920b1764bf449018baa4e9a47ec63f18ed23e61918c0c914319044504009825e002241cc0f1107101961cb806491e305bc61048ef851201e2475c67d2919238e32e93e491bf19749ea42b78cba0ada204c44b0811236613b968291ab1a9ca0448d18cba5502466c65d2765232604e8164918b11049ce48bb8d4a4ffa45ac32d2d0d22c62e59322915b1974b4748ab8c8e5c32453c6a52de1228e3208b3291431984a4341098cba540200bc62323cd00362d796e0801303bc0844005879a002437f80a7000a003400b489781ea45fa449d0952272064c7c041dd8632077217ed299232e0a0ca70857d05f9223618c93e68f63004c1b8844f24e6494c05583f486f7110423d837b0f461ec2180c1530601221e8128f7d031e4242440d025032a3df2438c18b1e3521a60c490248f230574b89942f28761e4242bc44b08291d2e0fa874b04d51026027804b0cf21242059c3bb081202cc1fe48479f024b5c814483f8ed25cda41cc17726050ae632e82b8900b051c0918129090e03fa3f4d2c910091e4619686110c3250d436445598ab240c237dc1791a891b8e00991c28ca7004caf241e5808a1b8c0f2436386a20e5c1b145bfac02564c2324555889619e4245453d8d5a0a24a9f450d86fa11d2285c07f00fa15ca279c6650b9e0df429a84ad8a2a1fa41fd44158c9e119a1fcc5cf0f9e1e8c203939487731f043ac866705b659b4166852f2d890aee1dd85cf07f50ad6227816484bb19e4996424d9f8e05ec77740798cba0ad203bc65d051a0aea03ac417080e3112031c76f257e498c41584ab0af61ada01fc5c7007b08fc1228039837a0762017c5b70abe591a00cc013009639ba00bc037079a0e7c1db40138026005c13f865d2e2d005e00c802f002e19142d8824d007222ec99382212ea60c64440403980ea004c32e97170c5a00e401e96c906761b5c01dc58d0b3a091a00cc019005e4f2c00b40198026018c47880191272199c01780170c8a137c350865d007600fc412880b087e11a203ac013007a358200bc063002600fc00b865b126501ce31f9244802f004c126807500e600ec01c8017007a00fc03b807904ba196c25696c903ce2414159880304ca0c8c16b82ed2cfa270cb6885d110e226fa12ec013007e196c45340639aee004a017d6c9002646b401f865b005e09dc4f9402f907e46b44e885e700ee01e400c8575235a22d42e8824d140e004c00b80771aee24fc0f3891d04420c8cb68932313d100663c88012802b0ee47c1401380c6228443491ad007600f400c8015254e0fe420a802f002622d444988ab0b5a097445886631fb62ed485b4415807a00fc28696710a15004e1fc801700ee228400a92a703d60ee400943f9914200549538d7b00ee01e4464856e877344ec12c90e2805f228400a92a70032018c6bd85bf005e09744f085311391097600a88a11af60ee2017c9530a62253a009c01300e602ec434803b007a3d0478582a11ec10056031801300e602ec6bd91ad00ea00f403b8079005e0bcc00a825d12ee25744fe8653016a468c67585751ead097600a807700ea228401782f304ba0cdc00980730176) (ReplayFast.packedGroup 6 0x2256323831726f921ce8559101053e3f02436ceeb1f812176196815d236921260d981b1134627a42179406908b10c421786e30d3a17e41a5481d850a45e40ae881c907b02d4796483b83c6175c1978221050a245c40c48218a22078c9fd8f4b269602fc05e9041004201ec06c812320ea06247ff481da2fa1d5a345c4cd10421ada28ac63b08c60d7400144718cca48943e093fd0a2a11c434546418c821e1c3e084f70d1a071416b80788fe705540d591b709511fbe7ce817f1d551f9e16d86670d1d1f8e0f3820b041a1a5a3f0d1eb03cd1f66371933a8faf40741e68eb68f7b084c10c82b88f5319143a3479b9ace5cda24fc49f064e0cc456e479780f20a2c0f3478f81de4c0a3aac0e3046a1d4e049960a8e9b00c406692ae8b1713841be858a85fb0c5c17e4705abd20f3438245618ac21b24946926328ad192610297da8c0f0d1410780788b6719b433c933b0896097416b852f059e045c90545658cee156c99645618aca46442b045658ac220dcbd794612a6a2b3a17fc61905fd158641b88290ac24a1c364928d0c0e15dc3588bec8ac320dc3f841dd82ae077221ec3b5087915361b48111005913f6074884306da10ea27dc031006a00dc0198fa91d4a0fa47d344f9866e49fa23cc33728c6542220fc6472441102e0e787b108c50f9633a869885ef157c291421d81c610da0c3c3b1086d016e417924f2001015e0c391ad09f20bdc02b89cf0c9a016c50286751166486434a869911d214bc16b891b065e107a02ec11f24de470202dc187235a015c17b84f9139e016c4c785d30cd2087402e869c843b016c4c7852f1236174c8e08835258a20bc4ba405d85ae0bb4474891b05020ccc08f92f52381016e2e9864d0cf21b7c973869911d214bc16b891b06664f1c14086690eb20b3c08b844b2415015e17b84f900ae016c0c3805d0552274c326821d25ce264210ec921043a4d4c34e895f08161d4c3d1897904f70df415d421d8502148c476405d80b6061c297821d13a6259402e88a50dbe23ac4698903066e2214498421d84f6159449089790a5e061c2e585e7006e22e42f281ed016a0cbc0f192bd17561fbc13286eb04c6170c10e8221128248b41f282450a0a52447a3440b806a00cc16b82ed11da191c152427b8ac619342978187006e000c13d840b112a19d490c869905ae23dc19784fa881719d4326852f24321a6416b84fd08f220bc48087e711fe1d3c205447991f60cbc23c44fd9132240444f44fb91ee107c463447991f6232c20fc281258d09ee33a86ab08f1016e0c380370006016c3558675055214bc13d864d0ac6157c20f847989725c2c998979e883f25b40c389871202267a13dc96513824ca402ec9831202266202dc9d3109200bc4fa405984ca491202bc18709f20bdc02d89650cd2131c02b805900ba00dc41d8479128609ec4b685ad254a20d43e784fb0a5e0c7c20f87a925de12841b8914889f719a423c9353128509ee326855f2ece15844fe827a88f320ec23c802f12d911e6952881d12c1102e01a803305ae0bb423c88ce80b70bdc27c818700b6266420589030d4213f4469864709f513f617686df0d3a16cc4c144fb850213ec4c18441289a5a7c4198cf889f7174c334803500664cec12e82d70a5e0a9496a8514881700dc001837506fa260c33c86df0c9e4cec225825d05e21244091979f28b2009ca518d8c80b7061c2e9866905ee00c401b840b06fa400441a8799258a1454297805b26a623d42da8fb280b7061c17b840b06fa174c3349001106a4b1428a852f10661ebc3a887a309f2016c15d803500664d4c34e82d705da230c23cc64712d1016e263805d00b615343c787bd023e016402e84a108f112ae19889628817102c27d82ed0d3a23ec29784ab106a4b1495e889889f7102c27e84fb130d13f641e802e89f7102c46584ab10624a64486885c895719a4b91440b8cf21b7c9a3864d0d320b5c34a852f081616b42e992b3106a359c3e786470bda101c9c788c2881700d4019890b11ba191c14082a50e9a45dc63a42f789f2061c4e384fb1316102c17b8a00881746b44fd86a109c24ca44758973115e2b3c19b85ad126e102c4d242f7931646b44fd84e10ba64e3c4ab85b509fa1e4c3cc9177104e49ac4d28321252616d435083bd26f61fcc35b860b0c8e0bdc25588e1126e0544a2544fb89f2271c0c3897309f6255c9a989a50b6714bc48044fba35a27ec27d87970f324894413882f0a5e21cc4dc852311c113ee2da8a0689f346b427d85b309f227ec4fb87e10f3613f627e89a489f313ec0c3891309f113f6018803728c913e62d991ad006a00dc48d84fd0c9223a4176869d0a5e13e43ec87d710d913f62d98037006a13f43f18755108a1f643eb869d0a5e21b695e88b2908b00d401982d705da25a447444fb830e46b446b891312b622cc27d89f10b5621b43ec87d72cce246a27dc429116626a4422893d140a19a4a1988350fbe00d401b84c50dbe23a413b86490c0614bc27d493d897225d44c7866f13261462422c8b313521a942708845140a4a6cb2e8975066e27c449e85ab081521164598845006a254c4c786df11d2192448d95b313e210a44d549539166267448d81e312a625d24cec3311235264e0f1891a92d30a04152495185e20bbc4c989c309b90c0618c8300922700d401b89f891af))) (q (ReplayFast.packedGroup 6 0x36466c88d931dda05c48274d9382e6364a3f0c9810fc20d6a6d4c63f22e925ee31b863512f536964d782b69b472dbc20b8b7485730a2c15c4d9f92ca3f8a3b3c7672625367618a831b17a1366e2e195329b2705fc75f4d91a0fe3b3c0bc90369b1f28c455c831714bd363656a8a67062e28e26c5c0910569362609e92049b0b008c0ec4d838b1e1684123425f84be17c26bfc5a1048135f6119823b0b4d35eea6d80ae9aef164ca0a4d738b1a5ca255ec5e7157923de355926891eb179c47a88f7081e29b255ecabd2aa93586607840f17d9357e802910105924302699c23d2c192ea62c996ec974f179c5d4853f174d0d6e016897f06b534c6af7865903b1311e62396bd1a65348e3238d2298f3008cba349e798f2279a5d6cbad1efd31e60688c7893cf31e406a80cd1d9915068348189204d14de2a085470a6e34c24a6c9e7129926c631289b093bf277c1c6497b820a25ea4efc4eb262101060218040929b25344ef8f2103363f726acc1890322416204ec09d0059355e0fe8205213d304614e8c10808301140208f129aab1744ae24d459e9e41140ca90029a5741e47a7818f200533e683c8189200533b64a38f6b210e063c80b4ceb87660eac60e4b3d8066562a599c2051665034e0698b3c99531c3c38095f093cf277c4f3819303223c3a581c325160531e663c80cb01a63b8263ccec7019e41da631cc631e62030c7634c7798ee31e406780c91d2931e676680c31e6d31de06580d3018a3a72639d03b1e7a06547fa4c659eea063c80e4b3d818a3dd2003c137000d2ade59e8ab71dfd318e06580c51d31235633988d498af0ecc1a983ab0aa20e32622d009209206547ac4c21a0c2422c0c4901c937f1aac2f1809d137d2e8e09b8ba2982304e4a6282e687c30f84ad14c0d873245525f9c2f506392f6e0c78fe097a7031c0668e94976f03bc090496f808625ba5dad02b031e3e0a5d6c18f204d2e8e09d812f1fdd2d4e098813f1f152cf60c781931f112cce1d495a4956f06447824a0784a209547814a05890a04aa501c5c30c9a46a2500c037076d261623989848c0f0ba43034705873e0d44382459f8b1e167c1f842ad8cba0ab431d49fd93fa280410181f5218928064fe90b903f2439a4fec1f7040a080485e49f9a18e07d487449f7837648024fac29d0542428a1b1d4b106c5108e2118a6893e71de418e49f1abc60b8a02ec66b00b91dfe4b68a368ecf1dfc0bf876693db19fc248468f85be0b3c09a868e8eff3aec3bf49e79fbe40cc0c78f2493bf277c0cc818d032e3c424efc94d0316062478b496b93b225ac0c48f1c93b340e44b58f3a937b3d3c1fb90f28fe307f410090a0800b0e7c00246d782be2b4a182c289060a195c5344305851228fc1828a6b134a1b5c40f91770fe11b5e4de82890dae297c31c8625095e4f2c53091a306e234aa4dec28914ae0a2431694672836299a3f0c36500591b5e14489a5147e0c1453587f1106a1f3c50686d714c21f8453289bd0a5e153c4c78a62937b0a2436b852314c11f86b699455234e295a36bc289134a28fc1828a6b0cda16c41bdc6451a4d0c161448a3f05160c149e68a6303de28340f190e0860b0a2452c830514be1b5c14586250da6297450687e1263e182c9b38a652c2a5a6c530840327964ae4a08430585122964506828b051218b41bd830505120a2c1bd93cd0c5a1b542c685e7051228fc53181e3051607bc4d2827f0c4a261c52d91fd0dbe299c4de935c930f078c1be898686f728fc25c8a5d14b602d4339811f06f60dd41be963d14c51b5e5068289147e269414586d70bc6298c0f7941c8fc3283451f87c924c64b1441493cb14c2170c29187e10a5e4af453196af2c7a153c533837514ca18fc4e046d78c5a1b5a4e9c1e31e89273e0f188fc93972094a7149c7a532538a4e0c40f0b9e0efc1fd92b929c526f62b583af22a654ca4d9c32514a926964d289ab86520c9450549a5851228fc1978a0c934719cc4cfc441237926764c091f2812b057404a499989b2135c4c9c14d01ce194a4c8c4e70b86169a4c7d45124e1262e07a9470930f02d42ee9215176e1d6c2c497a0930704cc077829d021925e6019958c92eb0364b51838a92e7013c1d78d6c8a3b0fa4a4b450581d217e41da843686ab06ec28e804d07661414bb9898106a90836103820d0f2d25b605c82db159d25ae0c589ca92d359948cc8c648527008c1494965822e3ce40c4818f1e51258e0b78fd892c305544b5495f85060a145b6495bac5e11a24abc66d0cd219ac5f94953899241824a1c93120d525061d284a0927b3e8c7cc81891f1924c64988a5f02aa3152498c15302ba2a8a490c35d109a000c988429380420a4a48dc04d041a021a48bcfd9122705bc84a490b905a4702481d3b7063d23fe2e885cf0b962c8206dc0db069121b614881648fdf1fbc765907d03023e723f7c86d02fa1fba47dd16b22c523de20b8405151523d655a8a73080e2a12476c4d1225923a633c929680eb01d4a238c6280eb01d461a840f185d237682290610bd641b246bc333066a2b6a469c037006a00c476b48cf86520cd45e948cb96320ccc57648c78cda0b323f6c15708821fb2461c5d9246a33e4935866d17e522e65e1828116dd22ce25283bd094e055452b48af97a60a045be48a5866a2b7244fc35d087e118a44cc4292741) (q (ReplayFast.packedGroup 6 0xd740064d678c7e359cb9c4fad8a5e263a7d4c31929e93e9e31f952128d93cfe339828510153c867e3908302de414a772d2bf105653d248bc91720d53b7e790912a9aaf20a4051938483ff3b947dc8175208d07ee6ab81ff214e07ec8734a07940e3b7a6accf3f1ab242126a6cd4d2ed11c1e04587069f3f2d4c5d18f9e9f3700cc9f088389f2f07dc10090be9f2338a40618f3c9f1709dcbaa491b875e570c48d41ff840607fa2cfc00306ba167a3a2c745055a08fa7b3c6210c6e18d428a4f1b810601ec21d4ed79dae3d9c809819520ad3b5e76b8f29032e3c6a78ecf8b1f12065c78e495392a640ea47dc8fb21293aae75590948df741ac37d90fc9f1706647c446fb9df63f648969119107251a437d4f3f9ab23cfa7c4cf6920b2065480a40399ae6578401c4f7fabfa0094b024f759eea06348754f75a0b2064c7954d599eea35647f24ca58b5a329221ec0e90bf210f2348c6930d2218ea7bdd03b1e7a06648434f75831a062480a4f7184522c427b6c8d904ee568c30148cd906a1f7c29f88cd0c725e327b2c53f1199363e54a93c915452e963238d6296eb363c5d28d8f06320c6c5ba43cb86320f2a7b0d3ef292d3d5e25f916c9e8f269415b4f4182be282a79fd039032e3fca79cc64f265a3cde3158462807309dc2de8803048a58a401c4f3586660cb451f4f3181060bca793d12b1e4742440bf8ef89e4342440be8fd69e1f26ac7874f139af22a72787ca0d066a3c3a788cf111e252d7e18a8c4c858f0b1c6ce8b5f06562b6a27ec4fd08652f065a88b7d06322f025afcd9d16bd3c66a018a3715a20c5c5324f1781c6525a789d44901713c4619980b8919f0cbc467439d873a453a107c20f010d2c0e58188ca966705045994f0f865e2952785cb5114793c162fc834c9e0730fcbeb8cb69d2f29a474b8ad49def4b9477b4eff8c7e510277bc335162d3bb65109777162d3bae4f48694884f10b421380869a5b089c0164c679a5a319a2c9c5930b361802765d0591f9205d477846d7959e299436b8a4e8fc302ac3f04e9b82be291a74bd7d115b134b67658d2c9cdf29240af8a5e940f281c737825104aa3a5a737ce6f1d35281e50381751dd6094412a8f229dd73c94129903e940f281c7d682531e093b8678682531f613b6e2f096989daf06640cd8fe2813b31e40b680fb01393b5678f82531ffd3b3e68a97d91a2d3b363308643256a0b6ca124ecb82be303a763cc59166a4c3c60046a38d4619a49da92b29d87496492d86b49d7f45dc8d04df78aa2280a6edc0b5107536e66fb8ddb031236e2757ceaf21290f2e2d683ca9d770b0c7df496392c64c4a757cfd902f63bea755c18d22713aa62d692a89d4b423c811818f1ef53a7e192833111953a7627384e90bce2af4b9a4e99a1fa3a4e99e825104aa3d2a746cfcb1de605d482d4e899d123a340cb81991e3d3a36796819b1fcd3a267b59017032a416a72dca91151a29640af8a4292c7258c8354e199c323eda4fecddf031236fa0ffc1ff040a27f415e909c9beb396c6fa4e87a16a0a7c7ec4e8181f651c24afd137204a066c7be4005819e001204ac327012922be4af88ae9cff16b4a81426b83ea09aa28cc66f0a3139ee09794ce976f04bc5db4d578402355a73cc1491c812d4e09b8b5287830f04b92474b808a1d2a4e8c5bb13a1234633188d0895b17542564e5b9cb606346ec4c7194c614c46384e77a0ea3ffc0c78f4a9ceb0cd419688ca9ce7039c21d4ba98b922ea41fa4db3a29a36cc8784e6f84a63b6a654c0cf195139ae8b1917121f939a632c94d892b325647348c81064630aa734c95916b5398ea488e629ccf291c0af8a5c9ccb41947ea816f211d398e77b906502e2423a730c307067139767e18fbd05363ea272bc02303824622728d369212905ae04880f502d53936176834c9c8f078cae84e4381e23f9a5d2cc67062a2e9271ec0c901aa3d3a71dc16718e52eb65d690928a8315048494e39819a033c87a46db8db61b62126c24d21051f5e3eb90188db71b6c31694449c6f16b42d78a7c9c4f07f40fb909a98c7389c86b4bd397a6318a71ac17f02fa3aba6dbc137027a3efa4ecd0671fae05d477c496b92d636dc4ec4e3191be059a4dbc9b7210538b6ac28d829c5717244644bb5976a425a714c0c501963a82713c2c52035388e2e18d849c3305ec7714987865e261a632cc652115385e83d8ff5058a41d26d9c5eb228936b60b7817d20a5367e6d688dd1b6605bc6cf4bd381a22f4a70ac3c3135d384e0ba81771ddd38367cb81811d8537ce2e482449bdf04c409e90089bdb0b2416291069bd7405c7ff82c1201136c6176807897b736c46f5818b17b537ae79381891e31379e14e91069bcb3dd483081952039375e53e8407151d220644090669ba74244895817320cd06460c8903b1fea065c8434dcd9dc63bf42f58ef48323373482d81911fcd37360c693a49b973edc7ed85eb1fa1371e0c58f6a9b8b52446394db5a2c243ec2f5916e98e731cc6da8db79e5a063c7f34db58316062478f486990d242426d8cfed1e6e065481a4d9f9f6e17ac7ed4877888221da67cccf9208921a6434906692cb36c483c48719b3e25944388f389b6723746d6816f1fa115762ae80869b633edc0b790449b5b478483c4ab7956e1fbc0be819103263c526c9cf5d02e63ca245fc595117d) (ReplayFast.packedGroup 6 0x38346ce9353174e3bb2163c16707d207ec0ff83b71f823a348d682c683f70fcc01e80e5123a0edc0fd43f3876e0d1a1f4c03d07d20fb607281c687d300f41db848902ce4b2c4a643b7807a0cfc0b3803f007a0cfc0de823704660ce435586d3076e08ec7c786be876f059c6e98e23096d06f613b803c80830cfc3b3403d837a00f4020816727e61d9a0dec03d02964fc40208167007f4314809403d8082059c01f803d096e27640de807b00fa010426081150d560d143688458837b010401f803d096e059c4ec8041007e00f425b8167038e364201ec4c1008200fc1db803d00fa01fc2e4834d1ae635dc12280e704f208ac0de83f2807b0edc020803c87b71874802403d8b920d3412293f5036a08ac113803d00da0f664bf90a6876f130402083b700fa01ec4c68115004e113c07b84bd0f6a117c230865917510ede0e3834c807f00fc9fa834c874703647444041a35a01020fdd491020b059c744404180820414096c0df2e9d04160208d7f0982059c1a48dd30da612dcbba80ab020a1684abb9188820b374c1f683e30c020f6c3558d3323463cc46cf40419afe059c880834d09820d143698d7f02ce40d406f81b500da059c48e80ab12f60f1c096949125164fd435583e907c60f6ca6584fb07b23f54be08227247619640828575069e07ec1d180411bca38f41db91211b66500a8a4d4911299388e1f194cb2346557c27484b50ad655ba6bfce7909821aac0b3834d06924e4c3688021089e5dd405785c91ba6052c9328d7e9b3752dc11f80bb1c46477a0dec4b70b9200f432c935306e2366c98281bc88b303dc01394b7047e11641588d30820b25fc016953d0c4a04128a3ce5703cd3a9ea018d5f017107fe75381fe975307645d4461f80424e4c30f4d7fa726117c01380f70c76552c6bf455591d209742aa83af0031450eb1482f28b8f560c2e387430125367e6cf94031e414506adc8c570aa944fe3f58eaea1d74644875513d8fd642da880c4b7206900fe8e2803e9e6308647988574a1d7112c32790e7aa7a12da86bc25d0aae19e4225929d2b71432616490c6a18b4314bb8903aa18b05cc0bf8ec4a17342e488250c1af3a34da85ed5fb0c0542e683d817d1f7d3666b1d90b69abf36646af900b058a43226d6cdad02ee40ea85bc24d1c6b38d476981811f4542ce7148f911da542ae22583ad0762122c30e9334a15305cc7cc50a786e2196423450a39e36045284ec40f1335424e312844b2efa47f281acfd720ce05dc8954fed9cd640d27f4ce9321de42fc12c8f4e9f3f37b486a45598ab2079a2cac595260d15662ac81ee93bf120c23e89de9f1f1aa4ac183eb81c20faa75cc44b21393ab624883ab08c53a9e753817903023e3a753cea702ee3ae2706ce0d02ee05e47564d999abe0b0c1608ffa9b2f193ca9e43eb87d65ada3c5c351072e1e2c1c14c1f9fda2d723a9c0e30ea52e8e24488e8893f19843368c1e858f256424f82c68c3f0284234861f0125127e16d849e96bf052c66744fb9b2e13ec6cc8d3296a72d4c5d1499b93362d7c84946238c3a188c2474c1f8cd2307a68dcb0115ea2b6c68d8aee97472e8c7cf81351f090e8e7f490a322ba0e8c89f491baa260762285c91b0a42142a7f4c3a5214d3ace7598fe8a14f0e7c1d39146a1470e841d491429f77080cb7c455d8ab615727d2d5ab1bd13e1e037806d05e53ace7c3817b1d6527d64fa8fa505363eea72bc1bb1cad4246ac190908bcb146c2f24eed9dda2ef25a1c5350a7e2d0a84fc44b2efa5c0284ec489091d42661d2848093bf0ebc4ef509393362e3a3a5c0c70e95424611485c71ae635dc2d343eb8466532a1ecc3d907da0fac2324fc19f82414a1ecd53d01260f62847c14922ad00f62e4803c87b325fc11383d90b4d06f6122823f037a25fcb0c846887b302841ed83d908c93f067098fc69d7f2f7c6028fc1160135866b08c248fa7103c26687d30fa2495c75f507faf2e30ca3f3c4970fcd1fe629a94e3248639fa32ad2eb0caa20542bd87f8a0ef14bc1ba970514c51bb625b86eca09f08a4b9591b32ada2c42776cacf16d62b9c8278b7a9177110445d4d9d86363c6418a8eed1b3a31fc8188a62a0d3190c3f3504f86323b949874d698cc2190c6b44fed9fda2c5a823ceed06360c6456e503f91b240deb3f81d88ee31dc4ab1436d8c9a158c1b64d0d8ac60dbc5014b39967234340f18c06a06b203456750318c865d2a1c7c02b071d405633590149a37346c4dc50278c7e191c5ca502383e64b4a30dc63f29c515e641486470afe15e430d440b8c9e12bc8d183710815407631f8bbf0c8e354a0abc31502ad1a8e27086a2a0374efcb7250158cc219b45fb41578cca055a809d0831dde05c48294d379df244ac0c08fd6988f311c69b50058c5611a217dd1a305f6073c3d84fed9602057c5ac4feb8cc251ba7f1c64d0d293f860eb93f8889320c494c84489f7314bc50741578882055c7dc97968f6317243d8499b86360c645b8447186322dca1dcc28107710bfe0ab82ff2dbd0afeb7282bf08e1202e29a966c8d733fe44cd88de8d671acc40f929302ae12a425385890c321ae2271c4e30886202a7eed6a70bd93f562e48d3307e13f469a98ab09f8b18b434c4fc3889a4fa27e0c5db2f690fe62d783f89f7b07148d14fb98506190c2c3c6a70b0d3d9e3148f669f67)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25aa283cc7309db04a439b812a89d7000c349880489d3155499d44e7864236b2256d2010ab1102e2e4840a873f054478e427d909221120fcd757115907a69c396f283bf028c7c84173850a595a087d2390a0e4a9205bce15056d02a63398a86814311bcb48408f834a2ada037c6670d1d01a6337969c80bf0c9446a40598c9e256a01bc32d12d1004e73784b480073a2c0018e03002601bc027804d009613a47428dbd12fa261473640039d1e017c034959d006e004c01e80590682023c00183ed1bfd01a602f8059006e0d0431b83ed056d000eace800306ba139c3428a3280b301a402f808f00b2004c274956f159207a450f8e1f03c6294202cc069011e017c05095850026000c1ae84e71d3a09dc02c40698152017c00980a1006e168431b803d016e01e411b8d5d021e3d3403440b7814256146c1954902e502a604780b70b1e18848b980a1015205ca047c4e909ce017c00982770ad501a604786290c6a12fca2c849080bf028402f8149006e4db403480a0815300dcaa481f880bf02842d0858f2b0e0d3201bc037099e3a3a01bc7a5006e5164050403784fa131c25680a101ea18bc02f839f0026000c01b85970b42163c27484ed1b0656147178dab015213ac2fd956f03be555c9698e8289d7004c2cb84e709d25a6c2b540a99b5618bc02f839f000600dc30f80a92ade077c96940a989da13ac0168089073e004c27384e90ad6179c0548df902fe35c2054c00306ba39246b28e45015112b600984e909ce09f46ae84ad2fe615aa256c0130b2e163c2fd95571b7109f605094590142131c2cb86370b1e017c3178069046e12b403c81e91b56167c2fd827c8b3f004c95d8083022a12bc01095b6895b0284aa480130b2e163c25685fb2af605ce6fc8e5302e63772256c0a100d2262414a84e709da08dc317805f0b420e7c00984e90ad646744b940698b42163cac38068816f004c2cb858f016d09f61cf8013000600dc27384e90ad655bc70492d31d0901a6009859709ce163c27486010ad6356a009c6210c521a64009834100d107e62cf84b6824f01b409341df83be08140fc8e0e83bf38fc0fb8e1c80d30bb4abb81de80b31a1455f4013acbe3a2c050801300b2561431485a10b1e188434a806904850166ac9802105da4e4a009c0131c5a0282009c0a104fa557c31486210d2a25bc29795850296004c27384e92b062ae45588867156619147758ab50b9601640ef427dacbe09f41788403002618a427384e90c421a54aa8852f04322da421489bb10de380c42f885b10b219bc1be83bb095909f631086290d3209f41cf84c705da56143418003006e13a4276848900be18bcaa78dab13de37c46f090231bc527be0098683000600dc0d792f90e524bbc97d8e0703e6386a4c4d5850b42163c2b380e1048125ce705892d1c3d25be2cb858f01c23672317cd951b4d0e7e001839f074239c228ac21300f1004e31486210d32004c31486210d32028428a82ed0fd5187e6b58df08a2b597c6ae862f1ece02840a586290c421a54798955f2b06561428a8003006e0d742cb86350b4218dc2c789ef05da12249c9861f00be00741888dc116ea03844c48de91c9636bc7008e1112e60e54acf81f312dd3cc61f180e32b12194a009cf3100fe01ac073801326913cc628a86290c425d3c34c45158a2a3a3a6d3cdf1026a369a6d5c045008636aa28ac6290c421a6413e814b0a2a519c3794d6b9ad605fc725427d80060d7413e45158b42145431b83108a2b18a431085151d161a64050958503be0384a3385669b83165c2d0858f0c025d248c445158a2a059c6aed5ab1f4a35740bc8dc08a2b18a431a86370c5e188426885149b3b1804ba4423d84ee08f476d84c0847b130435585e11e6208f47808dd2847b00f42f0823d1b3a59e211ec5e10d5605acb6d8077046e5a6411e87549f1f197499a4f0181c60f8c6584e959e02060474a4f7b82ce52547fc4f3184ee00fc79883489eb70ea4b244f3192f6059a037c07100de433215cc2070572079a790d54d0ecd3c5eb1b94b1297111fe243847f11bd3c0e2da8efe9ddb0ef49e847f98c7e1fe2753c32f06522f226cfd40f01710d2e402834a931b04f44c6460592fe119a01ec03d1afe51e46bf86051b3e39e42448dc49b3f35fc01e86051b3e08a418886250c7254f24fccf9713f1388e8948fd302ee418a6f6cf591b67094c8634dad9ef6064c0c68f2c9b3f12dc6bf8605206a39e46e94d9d8d5a3c5c11483d69aff181401e84c1066e4f5c08094709a67262c76f49d99f1a063c78646058c0a00f48d98605007a27649fa833f299230366b9823f1aee48b40ec4ba9866e54aa4ecc605007d263609981411fdd229604f81648c0b00f44c68605007a22944ec898d2f3a59cc25b822927ae522431c90a693b344f41a3898d807a25ee19b84c092a7039c8f248a5a1823c9a35fc95320c513ee86a8ded202d11667908dad21523e8a1f9c083010a0bca0b7d0871f9605bc82d42159782085482343e987c610ca1dbc0bf2f3202f2163cf5b20160654825421586563bdc18d88a483f73c0c65d41bd8c02180c2ef8570828f0e9c1d28c0c807b059c01e81bd068200fc01e81bd042a0cec1a081fb028e0bca0fdc167229106f61f9803d01ca247416383b7254e4a2c0de92db03f60fa48e991ad1d4e059c69b8fc1096e) (ReplayFast.packedGroup 6 0x296c18b8a2c90bf16d43c1c3331dfd1a7e330863f230e5a12342c69f0d0a1e0c037480184ee5b0c46c860310020d323c1c44b04ee522c301834d06921e0c4008338905b33246458b2702aa0ef44169432903731d45ee4801acfe2d7ca514783855e3e3a1a5c34b12991cde0aa868f895220041de8c988d0b01bc2c8869f0cf24cb499c864f0896198e0a595b88a93255ca19926b11862c82223c113029d05be53f93c914dd03ae25c9373153502ce569925f151501be10f80eb02de1524556806f09b612e45478dd7153e5e5c3e487a328222882037caad15aa2b64b9c88350b9a29f41de883124ae129422386190c1620cc3e087590f9e1e8c3cc937514a60ccc037887b10fa29f471b84c7151e375c495800d057602ccb6e908b22be1e0c9a0445f8972117a2a4ce370a922aac538863f29c6209c3d192c50f9e152c55784db09722a0c549976f05765b74bef8aa68a972aac31f8d63148d15261e484db0972152431f94e3103e4a4c22f8a6d2f2e29ba22fc63f29c6207c94988270f460ef49b984a908be2a022a4ca7b151a2a7420392290f921e8ca088a1e88ff0ef431f93eb29c50f261e4863f29c6209c40f87a3252645dcb9c8a7f077a12a4548845f8b9e101c845818b07f90f2653d810f15ad0afe08f90d91fe5095e80d825684f718fca7188250f821a842e58535057e23f212bc6630d0906a60aa9563277a12a41de8c84834f05549de84a9077a32320c8d7391062495c9de84a9077a322a0b7c0eb098e136c13d81911352328468a89ad0b5e05bc23784b91a2e3324b9c8407106a422c8af91450f9e069c0d483a109021524b6e416f832234546508ce508be14ec68b9739106220dc3918ecf0b9a32842d7816f04ae05442cb954d1279095e6728ca106422cdc75f811f0346095c2cb954d1fcd095e058967321b235346328e771b76406412b83c922f5117e6648407077613cc68592a706420cdc6028b3718ba047c14280b502a64e420c8c4db098e1a3c25c846f02aa1cdc22f816720c2064440d93bd080e498c65d88370a95117e0aa845f0642206c9de87c924c61e8c41b97af197611fc5ae481b99be322c3d3c6611dd91cde0aa8d53196e27fc4fd8cdd277a16bc20387c92116457c3e781a70352487c7dd831e8d1f136c34784c482df256c0b790d902de1a4c080c10127ad141eaa68596850f31fc6a98cdd2cb60a1c614447f880e50421dbcc7f19f630a43d38b5884f7136c07585ad04f6141c25c83b702ce11fc39b819186420644a2c816e8e6f3bfc40d8c5a88ff059c39b8c5f2dee41821dbc47f076e117e22f964b26691cde65184071995117ea2c88d4876f117c22c9459076d117e3569673060e4d2c6a6845f216e5f24bbc949688bf000c225845f28b218ec4db8e770cfe0c6c3188ae088ff000c2d6853d115a11fcb3f96c31a9a4d2c1908c651cee2ce477f8c9f080e331a283c5070d1f1a3c0b387370b2e55341dbc3b718e51cdea42812b12791a3e19b88ad066e256c0b7862ba1b233b449f938a8a0f18ac28381670b2e5534347450782ce328c62f96f720c241741e685071d8918ae315885f1282256c0b790d90e6e33b4aee8e3492b7553446a49418b5a0c8477f873706362e6a42fc5ad115a40541908eff1a4e191432d8d068c5718ac5cf831b1282165c67390d910bd2506673954d10bf301c08f900e8c57328c673894103f25b0c603898b0c5509ee13d86b382aa3aa213dc4db01d609ec25c86b310b324a41de8859203a538c40f929310bd24a665c8c8d0c7e0554a9393bc90b35eec42c427b81d624a44ad827b12c7059c22c427b866e22b413d815512c6207c9499563277a32124b1d4e3121a18fc5c1495b82aa250480e94e3103e4a4cab1935919352506a4281f90d2524a626d954d098a24a40b3893d98e6577401f4929aa9a0cdc46acced112e064213dc337254e0ef413d921d095109ee3e492630f4620a4a71890d0c7e409c5c6827b176122b6a428f7b28951ace0aa86b317820c6442c8c4090bf05542544859877a12a4b4592631052538c31f865b1a7903ae10f80eb08ae217c42c4867a4ba043c53646b38b5a53d440f92930952129c1de860b0d66310242fc64f0d5619d4154885b82964e6a42cc0eb08ae193c26d84c525ce19e499d814b12e237ec6ef818928b236fa348c4071b9d052e001814b26fe1a42422c0030d5a237c8ab47d79dee05543eb83bd125212a45fc828718a51f5e64c8bdf066624a234fc4c509b51a3e0b387370d1e4312318cb6103c62e5a315c11f0fad13ae55682b594fa5ed454f40eb8006193c27584db0d3e18ac34a86312672201410c844f0d06131c42281672ce60ad4a38917f18ee33b419d82f11a5603ac3258d4d2ba63b841338ed5072a3522422cb5318425c444a087b90e1624f408594a71c851e963e487cf2db913ae26d869f0c5618c432793390d2a13ac22786938d2651c485b4737a9ea207c8bb92a52e6e19b45ea810f17dd1a4e3b3868fabba31ca342c5cb2e7519be9658bda8c6f1b0c73a463589da258a317d2cb18e518a67f28eb502e23fca310cbed171e0b6c66e461f8cc25f322fdce951e6516867c281811d61167e2cf8f752072066479d459f9eea42120b7c76702de577427345978ece141eaee85068b1f26cc53545598b9a176454545558c4a3f12276d5dd09da)) (q (ReplayFast.packedGroup 6 0x117a2bcc81b1911117e80a8c2308be5d845f544f98d4a100c0aa81a90f92498c3cc87a3105213e42e98597193632e45c38c8d088219942bc94110502346a2cbc5b5077a0f4e1e9857f81463dc227cc00303521f243d186ad099e100c27c88df0d0215fc2cb8431085e177c1078f0105d247e4757457f9986504459745498c9e136c2a48ba3228209722a4c57f02aa06a47549263105220dc2cc827d1a7e0c842a44599817231d464389b9171515fe20181a924c620a42bf85990d2310c421786e31e0a1a722bfc1a924c620a43e487a30b5a15fc315cb9128222baa26dc2ed09b61a72107c8e3069a53dc089820e8b2f0554ab192631052174c2cb8be126e630aa2e9d01d29c6166665a89b91775165e08f951b2d8513e622b89972c763aba26dc9671c9a044c4d34037895e00da22fc66d18ea50cc592428782ce40ea0c9c1e31ced05a613b903f05de0d32075d3bd241e15fa047c5cd0ba6350a037c81f02aa1b8201bc169050e01bc0b480370326023c1ae84db01d629f45568a9f14d25b1c54795630f921e64006967915a103ae0b3835d2cf2069c22f8acf14f203ac554445f8b2e117c2e78691080e1664845818b20c1023e001816927361aac037845b09b6201433a8ff10326059c90c808e832713e40378169006e0d745fa81932cf2087a0c9c19314fa2ab454f8a8f001a4844bcb41939c6e136c2cb845f0c56064c348ca711b5229ea0c9c5cf080e16640c9908a88bf2a4c537845f153918ae19b92a7226244cc1be840714ed165e5418a8d08be29b227cc00300de05a4355803706ba19d4154939b0c963fc42978bf505ae09fc147963d0b2e13e410f459791fe165c05a862b0b3229ba2cbca43065e165a315c0b50b3229c44808a768b330eec00684070f261e741fe459794864b1c54443c986761a720d3c5ad0b6a29e20b4c03702d2069c1e443d59e06295a1a5ce9b155502ce1ea834b0166057452b43c98b32165c211834b01660f2453c4599955e18ac2cbc2772ed90d0e45a8a66834f05a4037803709b6069c2c88597068629f4547859915a10d0e2c8834314e22aa45418599880e39f21a1c34314f238dc433459782ce29fc5358a912dee1a445694343821e087a0b4c06f006e16640b440b3821e02ca0b4c69302d20d745478a7d14a631d441a8799001a165a0b4c69302d20d0a349caaf02d218ae56c83c915a5165e0b48ad088ab187c2cb845510624a921a1c343043d15662ac85fb0af616b49ba8a9a8bf749744338a8a8b33136c03786ad034d14ee29d8aa115b229fc5578a55147a19cc22092290c8e0a043e3943716822b349b08ac48b2f2aa45678ad127922a6a243c6610cda294222ad29924ae230ca0d816e87ab06441ea8aa9016629e21eacea90a9506465688aad03222b521a5c54b15510d0e1e4854a84872a8456c8a7f155e4dcc56b4037806e090c143c4b909b5090e03782430685023e149808e8487090c037803708ba0cdc4a0862b2365090e001806f006e19d43558ff105224e6ca8e845d0d25069e22a845b034d00de01b84da811f02fc639403780de00dc047816708aa116c14385bd2d3609dc2cc859d0bbe180cafd82432bba0ce4001834a8687059c22e8596850f16440d341fb82aa594c41691252fa9069e2d084c4811f01bc01b84c508aa116c35685a1011d05a6b4d827711b2177c85e408f900249447b6403780de0f5426d808f0d0a116c22a845d06ba00dc0fd81691dee3b3c3d3828682d3354468b8cdf034e484400640378d0a059c4b380370b42370c6c3817d1b9100de1a18ef7006e17346888c7b19ee500c0b440378fae339462e803717390d0e6168c83115e345c5e08cff064a1fb2047c4db011e117422c408f8006023c356845b08aa11742fd848712820d0c6768805068d0d0e92683432715121e00186ad1cc2026431d84870e6e26da2fdc08f08ba17ec39bce3512825f24bbc851c8bf7117486c90b72bba26da047c6ad08b6115404785a1800619e499d825d100a315c248408f88ba259cb39821f21b224f439b83492f9249343f7808f0bf6066c2d047378006436435683211cc235347f8865f0cee1cdc6168cff1a964d6c5ae47378b9a48d441988310eb2495c39b8ce5180a2cdc5ce8d0b050224d249ec45d21b259cc49e83492f92493475987ef011e066c2fd493d8006436435683211cc235347f8865f0cee255c99b92351062495c39b8c05166e5e2c49e8d0a92af30b467f8b5d1a96047c49ec1e31ff50f561ea806f08ba258a1eac3d500dd1b86949956287ab117410f85ad07aa1b8449e8ca3193e17344a0952f06362e0249ec35d043e16b449e88270f32003440f917719965ce46634941a16e116492888411ec124f62bf93cb26f618fc482cd0710822e6a370c45d0dc2328c5eb89671ac6191c5c046e188ba0d744b386e1104e1e640068b8919962e945f146e18b5a0d742bf8b9f16c217348e088350f3200345c443d5843e16b422e81551d52069c3e492630f3220a42bf890507aa1b8465c43d58b5a0d741de83d4920b3aa422e890512ce2e1a482c5ad08ba0d741de84a90f921e641eac3d5014642da034c5d706fa261c08f81e300d11a160aa96c718b901a630c8068876f0edc68a406f8d0a59e403748fdad8e4494482416f82de29c246aca8315024dcc53648c394f62aac9148a9c915b) (q (ReplayFast.packedGroup 6 0x1aac35391790eb61d5c3ef880909ea10fc1ae885b08d1070e2f186750ce60a1435381db22f21d5c404843f23ba070c0f481e72b2a082c34d45c58bc6343a2c7ca0b023e19cc50684df0c2a286429596af06ea076c23d875d22f115fe50a857f142628340e889a3141515fe5068a1502ba192c0b3857f144612e4835457f941a28542368a0d2a0e15b618b8a090dbe15667a08a1e8a9709dc40187430d49152610387968a770bb496c45079d2643ba282c34119d913b630f8aa10cca2b5a20cc4191cc913a627488bd169614fc5a644eb889249ea274cb4716862d1226dc22b1a59133e7d08f0903163e52258c63f2a4511fe0b3906b08ab5bdc5a44439a49a0d320c8c1911ca10f5679a858e87a7233c58143c98cce514a1a1c1511d510afe3c986988353026c1c3408f8962023a059cd9908b1023e0478037035202cc267932926e225aca8e92d8816706a40478037099e4dc49e684af016506a60b380370352023a121c3370db5083e28283c88167542c05941a9899e4ec20b8c44b2e01029e01b84cf011e1aac9b880a708624ca42f0922f08521a940b38f2112d5029e25784cf26e24f34a85817111d64ec40b380a682e3542c9b8833702ce02ce053867d26024a5c1d68810814f04a44b5408f814e023c55680370166133c21583e3212a3bec0b881a8816702cc10780a7011e00dc2018ca119920eec68a8661180a0ccc2b680b5166d02ce01b80b3099e12bc1e940b3806e023c0538ce5099e301408f8243095e02ca121c11f2c76436415f8eb502fe4032107c0a7011e345a0c8d38b108d029e1218037032210a4218808f041e133c05383d4841f090c01b8191099e083c48b94591ca1083e225842902ce0d0c10793770fd65dfa1dec02126d5090e12180370322023c1de4419aa9a25aa1a1c34302cd0ef621483bd07ab29c45578aab10be291a1ded2d92a3a10a421884cf09f20ef4276896b0ece5fbc05d43bdac7644fa1a1c6ad24a20d344aa85a706120d1a121c0370d22064210ed213154d0646257821d0322023c01b84cf07a6090a15ac3bb0f32171210ec037099e0644a8582b51ca25164855821d0ecd0ad6b228421108d064625782b50322023c01b845515262aa441f8aa929be136c51742b58322023c55742439552152c5574191806e133c0c8963b21b2211c04b816501ea3aba0c8c5071ca102ce27686352a9a18a2053c25d26760864274408f811e029c56c8037080612bc53e83bd016610c42178a8f03221f6456a866111fa29a452983330ada02d43254191951e176427540b3895e023c0538ad9006e133c26380b307a62b543308ad114fa06440a88eab212a5ce47288321031220d4419945914a61e643e787591fb21064a29800681672b442e682b4814f023c01b84cf098e02cc1e3842b07c642548b48efb027e032c0d787270dfa029cb07808901763e020b7c4e1044248aa059c243011e00dc267816f087202cc218842f0fb2396c2438f35077e176491a883124ae12a40ae83d514cd02ce1e980b282df10e42ac816f08be187c1a1445f867209f221cc16714d605748354243811e00dc2678243086210bc21c844b041e236413b8f71069a159c10885488873100c22f86910c3e05bc5468a9d088210e20b7c16f24be235222fca7f154216d4220857f2411090e0d3824306b217ec53f8ad315ae11fc84a818b26e23e02121c1a70bf6090c26d853a811f12bc047845e8007000c780475380061d4a45ac0032dfd08f6001823c87d7000c1f548af8006423a433c00322ad1ae600186b890b3000c7ea42ad80060ab2416c0031af90276001809c9037000cb5b480b800638aa402c00323bd20060018e308fdb000ca6847d7800623da3dac003137d1e9e001899c86ab000c1aa475580061d523c9c00310091cde00197728dc3000c3da46a5800632c2349c0032f3d1a3e00192688c77000c9c1462b8006237a049c003012517de00195ce8ba7000ca5445a7800617da2ccc003287103fe00180fe8213000c08445978006532a158c00305610f5e00183d681f3000c07c45798006465224fc00323e5122e00188c8870f000c2d341fb800618ea0d4d06b212a3abc9c594592f71023e0d48037099e15e40478387000600dc267808f0d5a165c225820f03f619fc2ef8eb91e023aba0fdc49f03f50e1e2cb844b0ba6166433f848b070e10dcb2a97788ba7000c35682892872197c0fd4597a02a07ea047c64f06b2023c69f8cf303f5023e1ac85d30aca33cc04785968ba710dc03d80dd0252211a2ccc08f02aa16646598c25077a242a2ccc599106620c43e0925709520ef46578b8517be202c65b45998b9a5ce48e08c288b2f05543479263106e5f522bcc1a902aa00dc2018cdf277a1f243d1941116b906a625781a8863f16b418f454980325dfa0d4c1a908bf00dc26797ac87a723a412e9459228106a601b84cf0a9206a420181550d3e3aa456783d3191244942bc43d38b6a0ef425487c90f320f4a107c003085e10c410788de835306a4201815508be165c64693bd0f921e8ca088b1c8b2f0ef480e8155095227543e4831b0f4618aa22fc0030896100c46f845f086210bc107c20f09f30ba417589ba88bf117c4948cb488bf0ef40aa84a90f921e643d183cf06ba216466d941116ad06a60d484f8887310e4190904e83531a7c0d49263106e) (ReplayFast.packedGroup 6 0xcfc19b833b279a4b2c02097052da25da40138a050125010610b833f066e4b2c13a80410b865b644bb963d004e048c049cc7918e5010613a8217067e0cdc19d8071021219ec2f193cd25961aac10480410a160ebc4bb964f05620b440a7882d01260d5c1e2414f8cf64f343558247044e08ac0a79459140a03fc07d87670725053e0a7840d011e0e2c0b68870881b26dcbf38e7718ca0b147fb829b0819053e9e684b9139201d40a780f50cdd0b461d786ab0e6e140c8fa868f0972121403a8bda8563085c13a8977075e19ec2f193cd259601c419d8337067e1aac16884390e6e073c8fa8981090a0ac40a74439842e09d44bb867b00e20cec19f86ab2d96091c1f8850106a6136c07c80ff029d0b46355882d0466165c8fa8167090a21c2020c33f00e2082413a867b0bc60cdc355963d0a5a009c1138207048e0b44041881b0b2e202c26e941f022a010452f42d1840e089c12386ab04ea593c8d1881a8413178c35583b52ca2064cb1e81cf044e1d4c123419384ea178c9e686ab23ca595425c808f23ea2fd44168737238d042633d85e325961aac32e81632da214b41d7964f04120acc084807928b20a2c2e1850f06a6064a104c1632da219ec2f1852d075e075cb2741938f6a31ca0b1c2090a9102c613b833702c619ec53191d30da20cec19f832105a202c48e2856b032622f42988c6c8327150421c8bac8163099463f8b1718f6064c29a80b117550b460b186cf0cfa187419b833f0d56516486c918b0b11058e0388337067e099419081630afe145c9e68a6305a2471463f8b1718f6313405a96be85a30cdc28b93cd0daa1634190833f00e2058c2bf8265242e0b422c7cb1518de2b3c62580b52f4d0b465318b17189a311c1684517a35a145a298c5350a6231ba020c33f0081145e0b186d306420cfc19b80710afe516435585170b1329a4020cdd300820fae11d83ea8a2f31ec58b86ab04ca313404e8517016a170c5318c71175515fe90191ad0afe4ca404790d91ba629a22bfc23d14d1145e86c8c79090a58f2206cda316f1058e19f8337259638ea038c337067e012c024804d260a01c45318891032623ca038c33b066e0cfc190858902c601c48c8891f0632214a038d30502c624644848049009601c496c891125b614d45da4163a60a01c4132840d0a2e0c5c18c80030442058c4f288e725b22b3c96d88b10a4627320b1c277009a0124025807125b6058c0c988da82c70884026852302c627744e281e30a6624e4839818b25d1058e00e801b00922af40b192cc8a2f15fc28b91ad116d15fe8d689ea8a2f0884142867103c6175c2bf873d0e761d648cb82d525be01340248516881b0a14982804d0092464420689eb116e19c40f185d7044215fc39e873b0eb2465c16a92df0a2f587c0ca8f2e881b0c6400183190cea08842c7867103c6175c2bf873d244a145c297840c8b1f4c14437458980960cfc02489b689e303e42784065a6621fb202ac399079a015403240a789a2029a2bfc347069a0c8498a456d9da23b040c68ef088f303fc095444587fa1e8cbe14443888611149768c98888b11e46188445063229ba222c47918622f541428325088a325c31f856d14de2bf40aa8c8e8adb15b42d885ad1922585464a4445888a326c33a94670adb15b464a85ad08f230c45bf971b163515b65bf857f192e15b42228c9b08f230c418b867b17aa324c16d88f9163515b65bf8445193611e461882830ada49f22bfc4451936178423c8c31050659ec2b6c321191e124c5374479888a326c23c8c95066e413a2acc0b5065e274a23cc479088a326c19b92a71926156464b8bd50ada0b5c16d8b7f2896238c07a8f7a8adb5b0458d4559888a326c19b8c85163602d42228c9b254e324c221894917aa253c19781e31e8a4dc4a3984f5811e137223cc445193618fc3238c9708f22dfa222ca6f088a30c418c846d191d11162228c9517aa09dc2de88d9038a321458d8c75106a1f7c96284f50a5e4af4b468c932e62324227acc8518ea20d43d180b50bb2180c2fe84030bbe0ff464985891d9111165ea8a6f24f620c492b9685191d110e53791ad191e12dc0aa844302ce12f48324443a35a110c19b84b717aa2c6c1979136888746b4112c4b71ead07ce19681e9862e184c17e881f1062466a0d4d2b1035202fa0f2c6790c9e112c0fd41d1ae0e2a8a0e1d2630dd21eccab184cb03124ab2054ca0d0006288c05481b9942a000c5118a0d03a254c4509856d0006288c0e88a0d26fa282a054ca2123221562001c57f142e28443258a0d03a2000c50e840f142a059c0ae936720c228848c1843280072834054864b142a05740b385e10afe19f44d58a0b050a1aac22591ad1442249418b906714125a6c13b84b70cba000c1ee874508d102a60dc8a1f0afe285c50984971416283414286a70c96074450a816702ba374405441b99416284c50689ab0c9e06e450d84e10386110450a41c3823e19cc50682850d4e0744404875703c906e6509864f0cea282c08f8673141a0a1435381d10bc6163c0e1852d06ea06e440487ad08f506e60e88a0d141626ac50985e30b1e19cc08f85c51432193c0e196ad262e28742d581e90a5e1444142884b088611140dc81e5859e0b5c1f241b98eb61d5c3ef919709ee07cc0dc81e5044a056c0b941e98a5e193c33a8673050a)))) (q (q (ReplayFast.packedGroup 6 0x4dc80194591f6d0a7e07794ad053e5e6a080c1650202059a13cc29d03ee2cf2137cf55221e0fdc885425f8ba214d47ee973c848f06cc0d88086847710c413c4169a32208ecaa2840910921b7c0b4423b88124ca4424845f006d0826225864f0cf2198a0eec1dd041108ce0258c72841310a425784d7041210242624209909222620eec6750bc249f40389702833b294c56c8a9f151e12ac5654037806e13720abc123252d042632e8113213d03a67a582c51e3d024e25b916080e30cec9cd807080e712e426c4071a35a055c0848073008201c419d8337067e0994190820902ba024c5ac80e92ed2058c63c8ae905b64122074c10906420cfc19b833b00e20104039815701262d641138b3f01d21b4c0ee40e982120c8419f8337067601c4020807302ae024c132820902ba2d641138233169e2cfc225867d23fe08ec0ce80e9048e096e11e8002848f3c6c8f28b55092214d4210906c84772cfc421819d867e0672119cb3f0bc6513c421819d82ce1afa049c26504120a1411093450eda1dac39f8759284606741138cd1046608ec0f18cd50bc6024ca27423b850a099410493450ed61d64110876d0e7e508c1198cdd0cce057416a825b031e059c816423399ba199c0ed81630c420b32113c4b9013906761108285268a1db439f9423033a023c668419d84420a149a2876d0e7e508c3b7872324c6057496085812446059c54781ab205e0b140ce4209850a2cdc664822128461cec8cb96c725bd064e01e906a82af01c419f8209097a023c8c9833702ce0cfc08480730082099419096c7076e089c0c98b37164e2cb4001815715d1064e142822103264b7a113c1f90c5d083e167868708ed082619f833704124b2c19f884721b201c404e83371285082696584c7097a059c4b58129010623ec13b86f483bb131c47d88431019064e3b6876b0e7e1d64a118cc119ba2e3c08f83c8823702d44a2410986420cfc19d804100e6042408d8277062e0c6450a822104ca4b2c554819302c62aac2d68a8300a2174411080b528463d6479e8f4b0e761bac16e82c5232e201c78f87f72dc617c4a2c81590a8e104cbc48f0c83272e6c5c4863f2846271c39d411b866e0cfc96590831ec6062c0b390528213010403982850642124c0018075850a08848dc860b02ba460496f881f0ede1ac4931857b258101ce020833b064201d4104810904ee099405c811b15ea300c2e8889b16c2058c039852f0a6a5b445ff411b82362bfc31f936715e1046e110811b0632460440f94e30c7e2942084c277041201d4020832102122fec25a8af70c7e08840ee8a4882130cfc038820900ea010419d83370642027404786d30da212e426e810904ca083c3558192841f2bfc6018bf717d608840ae820e832711e4965805104e203a431797e7136e31e4347898d062e35342e48239047617d4b2a81871c4e234c1bb83951c5256fa084c6590642010403a82090cba0cfc038808f09ba027425c86d10da64b2c19d833704ca59440c996552a160eb4094852523a60424113815d1805089e0848aff18062fdc5f58221041f11040a7410982125c6418b8b668327023c26e96510cba027425c80b90d5610940c9820f07ae522463c8d91149628944078a0a841f17242d2823307ea1184b848a47148a293455e89011485064e0c99704841301d4020807106760cfc3558675041209dc113808f013a1a6434e84dd0da6193410b820f084a17242b78193183a081cbd283d7048d089e1328bfb15ee089c18b921916c5089e4978be48413131c33a807500820cec19f832104ee02e413292190d321a7431e852f1086082457b8be52d9e2d8a104d34d062e49142e88ada829f508c1df87c50e7501d613b833b27360104132832100ea4bb45808bed0442508c39d9257232e3014058c15d077e09ba03ac075235a303a03ac04104ca0c8403a857d0b5215dc2bd921716022fb46b080b528461d041fe407584ca01d405c80b1238a2f9c57c85dd016a103c12f40b181722c045f68d6104421744a11923f0be101d605c8265235a2c0461482210ba214fc2f787fb0e72508c5f6404180e20cec19b833f008201d48d68bd080eb01d413b8bc915da09945e685d101622f3c0a78073222e1a248b3414f8c7e16b457685d10d56099403986b10a5e14d44138a630f9e178cb6884e5040e5e945e185972a1d02c65e68aed0ba2099433a86990d3a18f436340939086507a03acbc7011e5d7c51f404180820cec9cd404184ee02c419b82650082474c53180750125027604784d8812743840f18b15162618fc29a85cb248901d636883370082474c19f833b00e2024c27a833f066e0cec03880b1064201048e986d30da2024c03a92cb14c6027409490d90256020c01492db0716053c86e409d9cee078c58a8b1304f62c2203aca630d564b2c03a8e7703c62c545868b13160e2c2c31f936680eb4b2c5318265090a01d42b592db0b86020c04e812326ca03fc0f1863d161a2c4c5839367161501d686e814f013a17242e180750b1e45943449110829f4d94966851303c644343448b14812709d435595cd26e2024ca2c82091e3610840918459029d082635584b9011e43640958dd3029f0e4c07f409394c6024c25c83910212298c58a8dfd1896078c05a8f4882135f9c5da868921b9024e8f297e71cee2ed42898c628083) (ReplayFast.packedGroup 6 0x2da1adc00106b5149600087a68a2f00044cc427d800209f2289c0011091143e000854c805f0004017450b80023682281c00112a1140600087b089eb000432944e9800235b2272c00113d1133e00089e0899300044ed44ab80022742249c0011385123600089ba890700044d7447d8002572223bc001134d118600089a088bf00044cb43fd80021b92119c001130102ce000897e805b000401640878002021a036c0010dc501ae2e98f7a809714bc29184e88093103c345401d8982123200dc0b31dbd0006997806d00d600040da823280030ff400084d1003a006c024804b02ca2202000c01b003a05940004445866e1b6221cc19b1fc910668b48cd722b1104e330975886470c8c03a42b182660ac2206c2530181005629a8014881308a4a4444018b624de2000c04900960004814819520d50ff69978233809208ca15dce7f0fd20aea16ac2d50cb50fd632e822b07ea136a182c3050b310fd607c8da487c71704a9943d7a67e0ca43cf919725bd0ede2e783bb080e0ff213cc5d9016a1112124c279177a1b2c12487f509690926124816716f628e40a984c7032509e65cd8ae704922dec1948b6b04922dec1428493147109265738a3907ae00f49d88a39096a06ac01e88e111ca2efc19a85db076e425489c8d2f0fa20cf419f84cb223203040a0820101aa092413c43d787ae2b9c19b8b8d016a23ac5ca92a717620df42ea840117350f5e51c8bbf1736055457392911062495c9de8b8c878b134404743b7a2ee4ada1ccc48d0c46112cbc093ae82af020c0ab42c98c5a0b221c7c63707a50d8e8438dc720b50b561b484da859b03640e342c9a7da516416442cba57a59b451a42c988963ab214cc7c9106a46820efc3331491065e731841882f725aca2c84ce82f340e4828817d02fe3e547609459292225aa07fd3e328ee19f407f416f851236c2098c1e5097d049e2eb816e81a71614a7e404f8c9e119c23296131b4258ba026c14528b2048c14682b6803f187479b400986c6042a000c0011eb2012c78f806b003a006c09380af00123d8c00f8f3d026205f47868f7d2726034c0bc401f80023d640268f4b00963c7c1a0833d01823dac749888880133d8c03680011eb2013c7b9804d1e96012c78f801d001204544288f0d05420a647a1801f1f0e214c29582c910de144c96380a88013049c0008f59009a3d2c0258f1f003a0a5442982c91ed60cec19e80c11e7a034409881791e1a00243888c730ef22fccb6d4179852a00047ac804f1ee601347a582af05aa24b47a140d387c6034a093c1271e7a3a840008f59009a3d2c0258f1f00da00740bc81151e1a05ec4288f6305423d0c00f91c510fe0c5c42a951310a60cec1648f6a82f300047ac82ed052a012c78f81271e7a04c475081df009a3d2c7b1817f10a621e416482cb1ed60cec06081f5047e07140eb82af10d63c34451949f25f9049e75080011eb200740938f0d27260abc1a0823e824f00047ac804d06820cf47b180c103023a4c4274001824e0004786804b1e3e0b3402680e9176e04cc7a581f713e100060bc82cd009a012c0748f4b03ee3c7c099804f1ee601ac00d8051015e0b541e3838f0e361e140908001001e1bc41b081971ede3cf4b0080d2871f049c026804b01d23d2c0fb8f1f026656f20bcc127009a012c0748f4b03ee3c7c0278f7300360144750803105aa0e3c63080cd01820cfc7b1885302f20404796438f8062049c026804b01d23d2c0fb8f1f026601440ef95be85ab0e6c7bc4127824e3c3414e8f62824f0a5409342cd80963c7c0278f7308e63de2158c1f7058a32b213cc3a502821bc20cbc14901be06d42578f7c826f524401f40c1826e41e4060900305aa09e46a29045032e43bc19e90e90266036402181c729224dc48768fb721f23b8c87a8e39053a00cc59983a521fe3e6c4fc87f10376302a13cd0fd21f604dc83c80c120060b347db812f2ce60b549fa8167056243cc13c80e72c765914ba78ee321f23d3c87488e301860e6c14f891b214109e609b907921ea204c15890f3073204dc83c80c120060b347db812f2ce60b549fa8167008638cc7a78e3d033643bc8eb95ff060e43a447190ed03ca079c6bf8279217d0b3615890f3026e41e406090030e6a225c22e90f521e243e44de82cd13c50ac687d813720f2030480188131e9e066c87782d52bfe4fd4b39846f090611f487691d721f20ac487481e7026a3edc85f89f9053a0b144f88bb681e703cc9b543858a3652d21bbc3af2b2a14841c740c185aa030487a80e712390306b12904528b23edc0a281a505aa43b41db87e521d204e441c87090f12048ca3b802708de43f424290f321f2011c1cd93f5036a4a2c06080d906ee3e6c1c295f913f10ede1a290ed2c4a41140a28e33024603f418683b70f2643f21dbd0ef05f251647db817707250dde4de90fd2c2212146a742e18e520b842c142d585aa04dc83c4357810a07c41c5834f14010b5687e84d121f50b361e383cd2ada3b8a158c8012f3904de0d282cd19f234ac09b9491112e386209bc2cd034a33e469588971f6e06941668d2b19f2400cb2290f5012e0ac409b94a70e161c9c0d784c921f10b3616681a505a34dac1a642cd81f641140c58f4f034a03cc4b28fb701da008487c80bb00f6037487a84c9074a04a423795ba8563030405d41378262)) (q (ReplayFast.packedGroup 6 0x173c2d783051592162c1be83fb0f421e7491287fb1046092c2f843058cf6178c1fc87c924522aaa058c003016218fc08780b5076e5f8c3cf40b185ee46b408783bb006e02d41db879f24ae465c1b482ad09722ab418280b10cf6178ca868a6886d31e743fd879f0f2a46b408785cf006e16bc92085ed158614bc7d98a0e85ef0f1c2f3836908660bda1b4c10f015202d404e94731f010c1656584f3153d097e12f83c522c50bde01b9162830f10dc0c383b51e71097e12b8432821f0cac17b8a8d0d5e00dc1e385e7021e10cc542941b10521ba426681a5096e507a087c25f05ee2a3431f810f09722a043a38a8284bf097c087ca91021e2a0a12fc2f7151a00dc2d793cd01522a2412f8a4285ef0c1454882f70dbe28ac3238d6314850bde1828a910b9a0bdc5404305860a00dc1e385e706d20fd426b84d901ce10dc1da82a887eb023c26a916286d30c1401b83c70bce5452182c6af078e179c541810f15220c1454084b908661bb454243058e8e191c90c8a2a806f0f1c20188f5080e0da4357830515220fd425c803709a2100c47a80371502290ca3b97b687eb101c1828a9107ea4ec452c43f5880e0c1454880a914864f345448369110a28ac4e7921915190c161b48407060a2a3431f937b080e0c146538a8c860b101c1b4830507ea207c8bb927b14850fd64608a2a860b101c18286df15010da6203832ba35a2a3a182c4070b9a0bdebda8a82855b46b455c427f9d6e3a840c78ed281a7084c123405f84b609fc332863f055a29241428aa31262110402f858701a50ab633285e11f1614bc24b8fa684ff096c13f86470c8a0924b0a8ac084ff1ad452882850ce622ec555425b94b6096c55091ad153e09fc54d82ad060a2a7452285e11f1614bc17b8a2d2cda0b6c40a92990e9e506c990892308863ef454b42f78bc23e2c297969b04ee2a7452286670c7e585454b82f726420d34b498824860b09fc54d825b15420ab42f091ad153e1aac52d88ad0cba16f47c582770b1a5a6cb0a82f7069a0baca5d80dd025219ec3eb8c7285ef29142a4834501520c8403a8a92855b096c55091ad153e0ab490c88ac855b296c12d8aa1235a2a7c13f8a9b24fe0c845228285124a2a4a13fc0a9235a2a7c13f8a9d0c7e296c5499181103e538a13fd1ad153e16b412d8aa114b602a490c8a2d10ea291212dc25b04da2a6c52d8a9f055a16ec13b8f13241a2a0454c85d90cd21b14418929905ee09fc51642f7953e0bdc9e58a96855b2a7c22180a9055a2a5c322826d1536296c19585bd04ee35e454e920d26122a62156c5b504da2a6c52d82ad0abe3c4a156c0a90fba148c516427f912a291213ec329077e0574b8386150c12183c30b96cc82c3196c0eb816106d253dc2d183f484db46b454f85ad15024974549425b9af2464454e425789aa023a113c44f052207ea104ca27060a296a00bc467002e1192020c227161a010458480a90412125c57688c51615089e97680a91616059c0aa975f014e41aa020c041235a2c5a020c227161a010458985ad041218fc58586b1104e207c3e791772e722c64583863f13821fe483b8e7e844f0824113866100822c4c58592a51062495c2e24227963212e4225970106ea19f494b86ab04120104589863f24aa298c576822704ae03fc16d865d15b901065858041161a4ca458c827d04110106585827f279620a4374881f252620943e084491632082431f825b00822c1c98f8611099a1a3420184050a5e4aac58240418412112458c827f2796209c12d88290dd21f7c33e85e7111e222c324927d160e2bb402084cb099a0b7c0608499082209b212dc67d098e082434181a504b6480a13fc44916322c3c2c0827f104e1e6432c8b05098e1abc25b844b0b6a118c1ae9511160d09fe2248b190cfa1aac225865923461b840e280a904fe429c08382ad083e2b722c0c209283651b458286af234e411c001444984122c2c13ec69f0151082658a8581160e464458b820916320ce413e8b1315da112463a427d8a2609f42c44581962a464458b82091632160458985d708925eba2edd0470151160658a820906722c542eb9191162e082458c913915da4ad441892990b024f2c58745d78412232a2e2d685015108265838b0b0b8a2c34104932916120aa429785571202298a104c5c5161a1aac154939b0bae112c25c82092e024f348a945d78b8a2c34154852f16162c242eb8b05095e24042b28a628baf2c2c5848b1323222c5c2d682a90a5e1e9491445c5898e19d435585c52cba175632784bd0896097499d8d3f0f261244a3389de8b971e7c30597448b8b2c4c20785cf0cea193c8c894670d2a2c5c56e852f0b5a545ca6f45a5a8e21fba230c0ab08c1165e81981771f39163e5d382488b1b3e2c1da969a81bb03744024589811e13722c2c393231629a22c1c3a5075245422b2c6770aca140c99c4581aa8a12fa2bfc67905aa09722bdc65d119915de31f86548abb01c430042d58896193c99d814b10ad000600082d487eb00041fa43c580020f12027c001009d0276000809c85f7000417d42478002091a2a6c0010ca1029e00080a6844f000411344db8002136a27cc00109f1023e000808e8a9300044c943d980020f622a3c0010c091506000855c88170004205453f80021ae2298c0010fc1109e00084268a5b00046d240b78002) (q (ReplayFast.packedGroup 6 0x44a4891813f008e0e6ca2c8fc7006604740788eef01a21eec24041d1843a42ba068d1290736011c841813f098e4d3489580d126e20ab47b183c707ba583c89086ff0f020742068d08322524d348828fc7027e030406882010e9a5914387949b20a50ab68828fc7006644a421e912f2e320814a2f40f1a8b212148919083054a03c49a6949122563d8cb1d818b20a503c67e39129073611bcadd80ed01e251c4829411da10604749a6937720a6062c9b58f63004257f208ec2a51caa1e4c32e912b011e0472155c0cb018a3bbca488f62854b516422c8e81216d09e61d2821b2926449a068cf63210644140c589b7225a414c07d91292106030404580310402034450291231266541212fc2332de908768828e5503ee080410290cf21da0874897424b808e2fd4891421d90ca0d541468111056d086e1cd83a122460d4c89042179952526a0efc2e92cc601e20e8c351072e0d820e0c149010d061e33e929682ff1a343e087a080c31cac030410f86a657cc1ef95950a42070431383868213085c1fe40eba7ea4a2c0a2960927c502de3278793267500de00986ab0cfa00dc07591ad089604240878187007a18ac7538931209605fc7c9818102fa415c75e8597292204b405b417fa09651640e89033129a05fca488ebc83a30fb40e8418782125492087c67d0896059c315803d2a49042619b816701d6112c00991ad0cfa1aac0388109007a1664087833d28e6061c0e8ce790e89061e01e9035016f112c25b865d08d20d9405b4157a1ce119a087c03d0cba0d343c982ab1b8a1d9a084c67d00e2059c22591ad0d56043c5ba865d0b3218ec1468157279a04241c68123004a02fc4b593f508fa35cc8ff410f82ce24c482840eb81d619f4a9b965d0d561752075d1910cfa1aac327844b267609749d582ef05e20b540a58693096e4cd485383e70ade178c953950903521a3c19e8c72806f00dc59d80b10cfa004c5988b1f02aa4ef43e692bf2a6e2bdc4468b0c806f02c42d680370cfa004c598804102aa0cdc2a68b1f01d62b8a01bc037016346b459f40378026054c2d6831916622c7c1df91cb064a2bda009c0b114be02a411082ad006e2ad40878a4902e64afc41580130c3612d2009c01324320472009c0b114be0ab401b8ab50b5a2aec2e6811d1492004c69d82ed106a20c43e7929902c25c3a08eca31055a00dc55a80b1235a2dd4691881f2376297c524940d021f24c4058c2ad006e2ad40588abb021e4a8c5188ba51491043e52480b1157619b401b8ab50b9a0ab4190923510624a6408794df1461043e0588abb006e2ad42e68a490cda0c8491a883125320ab4420970e81630cdc0588675149254248d9822d27ee02a42f187e3150a4d2c2ac8ab28163292425a8667055a00dc55a85ad01620a249ed92a3108202a455d8321156217447b2923481630ab425a863f006e2ad45248a3105b602a4b608ab301622aec2f1833727ae46cc14888a5065e48b41dc97d3156102c601b8ab5096a0ab4049c63f2f7900de05482ad01622acc01b8abb254e01c4b988ab10b62137c0498a5f03a22a12058c09314be29245428ddb1545024e01b952d157500de04981df096a02c452f803714625184156863f10661d443ac87c111b229240e2828105b60f24b369069054a047408f9660806f12d40588a5f055a02a401b853d1b1d00de5248ab303c600da049c0b114be1b0c04940b185ea004c341832d05ea1b0c15680b1152a19ac364883105fa28c417682772ed500de15684b50c7e3fac36688310a5e14cc94c937b006d03ce2ab825c816312d433c85910c9e112c99d825d1a7e0bc42978ab30d26482a049cabb149202c4518828101520ccc3368093286620cc3ac9215118e508454a40b194920bb40b7962b2676081ca2c80a9152a12fc7fe809383b6078c98b8ab2806f3f4453940178f0e1974bc686390c81003601b810f0776005c01b810f235a000c00680b115ae18fc2e785af29c6209c3cc87cf2c6224ac2f6835d1f722b12006c037078e179c006825f001a0f1c2f3809309b2135c0d981868127000c049864f078e131422593af0b421ab44b884551ba9024e006864f006e0f1c2f3809304be215c9d786790c9e4b9c99d8c5701e64e7a049c64f235a043c01b85af01262a7c8009213106a2b2c3e786771205024e087925f006e024c33b821d1525024e92f8a930c9e400441a87cf276e0c7a006c21b000646b4087803704962aec006837504f22a8433c939f0dbe16bc1e38a3d0912537c04982b5104d00361dd85cf07f60aec3cf852f0f2a4a640068cf506ba280c562427986ea0df45668279104e33d42958ac484f319dc32785cf0b5e1f3c9db85ec8497043c1dd8037002d086e8d68003021e00dc058cad90776005e13c80a88007000c3278675002e1a52049c4b708c9005e00b8003235a043c2d7852f2dba1ffc3fd92250152294c95e8acb0bc61544a848ac314d2137cb974017800600dc1e385e7002e54549cd82a90a2e023c19e929a802f000c08780370b5e024c25c82a90a5e5b743ff87fd244a495c3ca8016812746b401b83c70bce10cc04940178cea193c34a852f26721aac1dd83c7078a02c4549882f24320bc455388670aa2005a058c3cf113e1292001c0b1235a2b5417b810f006e000c1258a9d097212d4555933f04361e7a125c6a10776) (ReplayFast.packedGroup 6 0x9c412381d106d60dbc1a081090d3a03b497680f1067e099413b812f078a002478c82171a6e55b40cd4217823a572c6c694e71e1504be0b3812e83a303b42328167078a0cfc1ed86d925da03c4097410981da4bb407881b101ca0cfc0848465078a059c1ed86d9025f074409740ed8362039419f80ed02124f5c101c625132903b6138833f048e03c41a0869d27ae189431c929508d20f141b794a501d9061e0c3824883ff0c3414893e283a300140cdc21502e9061e4fa887282eb416c0bb8fca825f44e408ec0a913560cbc51f410d82aa054c62d40f1867e03c41a0810d02223deca2c810fa5963a22086c65d132a0ada078d2ed036203941a0833f04ca0d74084827104ee148c951869d021a0adc15982b90c5a0a3494a823727c60f1436c8167021e07fc34e80091c46383434480f0821b1174086410f8152043c05c8a4b0ba25ad4528410f9bd60cbc7cf410da8b20cfc965895e81e303c44ac84fa82170b1486a40f198520c645e740eda2322034743824881bb048c094845301fa1b82068c6ab016e435a063c4b9030d030e19e869880a75244029408d89061662029d4731b21011e0aa815318b100ce0ba96e6800b001400482ab210500260028e5500123d8c06480c3018e449c77790ed225a134c89583eb0be60fa2004d491000a3bbc06780dc800b011c263912d1c0a44a40238009224e44b41d2934d00a63d8c2638005201e02347e380ef025e010c01980d10e121c4c38a87ab176e12740cd82dd28e90346002900f008602347e3812f01de44a402384c70012449c1d2912d00664d340298f630216043414a803d0d0612743db8715176e066c16c9474801344b40298005136e011c263800922460eb48948005201e02347e380ef025e010c72a80e712a610d42dd83c701a211bc24a8bf507160e448fa9121069e177c1ab8a0106c20e1c043877b029a1c4c882810d04024c7411890ec81a3002489183ad008e131c0738435078e014c7b18005201e02347e380ef025e034408581950e1e414c380960f01e1034602384c70012448c4a980e722520014807808d1f8e03bc0978043021e00ccba791050402081487685f9225d00260298047098e44a4002900f011a3f1c077812f00860e6c239912d006603b407380d12242002408e83c729723c5c3b982950f7200f4341849c823b039c9458434801344a4002900f08e60e6c0468fc701de04bcb0194c300120f1c2a29743225d00ce019945f0d060742068c3b101a103769b8912681a307c408e814d010d014e0238005201e51cc841934d2c8a0342023c08d01ba080c029821b042e02347e394911026011a029d129000a403c239912308de0e84029421b81ba080c2378005225a03b47b19129201e11cc891808d1f8e04bc01980430436441414f90af032a066c829911f2bfe34dcab68237078e03041008bf525a64484b8c8a01069e59da10dc005043a403a101c0dd000a403c101821b1ec626dc10ec19b0495086e046821d292244b406c8d3709a25d3a101c0dd021e44a4002900f011a3f1c0978033008612048829129000a403c0468fc7025e126c3db87b90e2a1c2c5db82d92c6d043e8948005201e02347e380ef025e0e941d083a90736086c8939121225e448c00d8549220a043c09087170e16080c98e8e7a8407568c1f083dd1a6d043e002900f1caa0b1408790ce81bb080c06e424b867a447a06ed129000a403c0468fc701de04bc72a95bb02160e941d083a90736086c3849127224244bc89183df0e2a57cc5db810f219e0b1488280dd0a9226da101d129000a403c0468fc701de04bc021846f08e6448c085870f04063a8c0294203800a403c0468fc701de04bc08587130f5644a42399123225a11bc03384a10496420c10191052e3207dc1bb90ce840709348978203068243b2126c005201e0ebc4ba8f63032a066c829911f2bfe44aa125c1a5000a403c4db81892696414a10ec08d042f524412641d1806656b4957803d0e1e53b2078ceef2c7644aa076c005136d0236078912b011a03d4bce80ed225a57fc7bd40ed811a03b4078979d0cba4ebc476808d01e25e7407a912d02ce25ec7bd413f89aa4db2078d12d011a03c4829808d000a403c0ca81c701b23d8a078c4d1225503b622e912a811b00148079083011a03460c49052811b001444b89b680a72fd48904005800a44b2023ce1320a5001602380051dde030c0668f63259643b2023c0471dde001600280d12255011e02991052252050409f80f120a600140a280472246121413c96112a9a00a40768fc72926449c10b83cd2242092c08e95ac808f04fc829803100a6441489480f1008e24cc37f95a0808f04fc829808d01e2014c8828005028a0804102811d21da44bc0238477224d04feb12800481e30014a2c8fc720a640d470980d181be2452029c0531ec6001419e911f033258948294053800a036448a912a808f1c14890400581a243648418005269a414c0c593711ec50016068951d008e448c068908305560a94882813d225209e409f8bf51efe5244aa69121224e3bbc0788053000904fe0239123225209e484180d105560a94028954d01e1011e068954d22520e6c841804701a20aac152951d01e33f1c0789128823b44140fe81d081e3420c019813f25f24414841813f035e0b8400340d1a1060aac152846f090a))))) (q (q (q (ReplayFast.packedGroup 6 0x12dc123839501823ba486390091eb2445401881350e95060611482ad0c5a0c4415582d505560d340c080e70585060611482ad0c5a0c44155834d047e544c15e881301820ae400282cb05465c846f98d7303020a941ed4181aa2608a4b90810f05820ad46e681811b950b0e11497211be610dc04282c2859708fc10982c3acfe303215ccee9218e0b0c3838f58855b0ae415682ab0452544c11f82cb05ab5e741a642cba9920c4422f81d90c4a020442242b98c560ab422b916c855b08fca898d7304525c8415588e3057a149c2b582b922360ab4161c0051dd206047df42b98556238ca89810f04525c84151823f057a35cc29382b505720b0656780b912da2eecabc8baf131e2b9215cc2ab11c608fca898d7304525c8415e8527021e0ae4623858f05770c6c00242b98556238c11f95131ae608a4b9082bd0a4e15ac0028efd03023f6a15ac1c7055a1dfc78780a9056a294456b898f15910ad616d8a5314aa59a452542ad957a55ac56742ab847e544c11481bf06160c4419e93772696211a152d4a1075614a2151cd73066e0a7eb8a93d685331fac9c980f706190a36038963284f716ecb39897101ea1174a4a82330b4e0fc20bdc179122605ea11ec3c5047909e64718259853a071a126c5130b1210c4217806c81ab03540668ef4809f519c027424b84fa02a2122c6610af65ce2118d66d14a9089e33e953684370574a368217a392207c94989d6822319747e185c90cba0a5c10b822b09b604442a342178b920a5c120824503a602ac05680b30991071e0548a2b145e047451e91ad1476071c92f8a28838f28bc515811d147a46b451d943d146e0a6492e92c50b6228cca7f824926be20cc9a9978f0f8214bc10b404f895e4ce417885030bee013a08ed1ad147604740e38a37145a086c33a867b0492289413d8a348437071c51b91ad147616b451586c3015202d4517827d144e086ca869339144a178c4108a34843b110440e41c7945e28ac08e8a2d0bc20efc512821d146a19ec9539537064202a40e38a26843b14640f180a8823b19f48d68a3b0152087451b9537144e289408e8075145d08760548a2b043a004c8d68a3b081e28bc9b385cb28210876515867d265212e451b80a9145e46b42228a3b144e16b413e421b947a086ca8f8a348437289451e8249235a0cdc51d863f0c965b0416b80e8842f0b2c51241ff94fa003456841db8cea3f8a0e3c27d0b5208840ae84410e425ccc0a741b989fe37dcbf041b585da09dc1a680e912ba144c01c833911c60a240a4831126da1652071cdb3018100e601c927f067a4e6a01cc1b50bc209dc1a68edb2eaa00e407184f4836b19d4178933881df09dc2f0852f2ea9033e077889c80ff1a9c79f404f80fe013a02ac0cf00a9061e19d850480730bb401c417580a6364a078c08501e1058e32182a281ff1aac07f410f8d5a4242085c3c5096d04261cd8582820b17847c540ed8d5a089a074c34500120d1a01cc277007103961629040802b03a47ac4009867e058c953810501da03941a0928b27ea04248d68a4d0012294c116821d037207ac1178a5104ee02e496d80148213058c0768341067e0424373821d021600f2084c167067e03b407281b5028a043a004c16301da0cfc1a080e5036a05140e38009020a46b408481d11e8e076a0b1d1ad02c6042c19f822d02ea061c004810501da0d048d992012f3a3c3c0edd10703fe0a747e5416382ea061c08280ed06820cfc0ed82950012058c1c781ff81ca441c80b90d5026607dc171875f0e161e3c0e38fca83b705d4004810503a105d600480ed01ca0cfc0e381db071e059c0ba41dba35a039407681c7001204141a0833f11c64f5c8d985551afe44e40ed8c2d06362db20edc33516020c6c46b41d1947e289418b8a5282733f5c14e9116825f500456b410b867e4a8a082c105029203b49e94109867e4a9c8e9410586820cfc0e88105045a042490084fa821358940ff410583a2042c07680e506820cfc08491c5232206d40a2918b0cba09dcb6c8105025e09246f38d5e821307441a0833f220e001410b81d102160d0419f810904360a7409c8b7d254e474ca0e8a6282730a740d292b5106e1c8c09c90d5058a068405a8b708273081c90090b1004e06dc9f194d3202e1ccc4c1410982160a7410b81d101ca0cfc1428231049a04240ed8207240242c401381b727c6405c125870f0e62534a084c29d0272435408481f72c4a4f8c82d8021107202ec3888f6b0eca0b9c0af80b51721093695391d321aa078c5d980750c61092e14e826510721e3c96f83190eda09dc6aa8bb8846307441a0833f0435085e0e88341067e085c8d680050bb6086e0b1804d0211085e0e88341067e441a0e8c0e506820cfc0e88217000a086cb1293e3004203f405d830d218e41247ac82f904b2010210dc33f0682074410b821a843b4fdc1f2421ba192402210bd20123a608b49538e9f07a5074608581d1053a00120e8c2c105860d0419f819b11c608b446b9201065e2baca3596251ffd066e192832f0081042e085818781da039448e410b867e042c7e5412fa38a464415e818682173e341a08eba8203024408041098216405a082d107226a1a2489d40f18cb20dbcaf7964c81db0cfc07880ed2f3a06c408a80e5004202ec2448e8881db0cfc076810911d64b2ca3b81048213) (ReplayFast.packedGroup 6 0x4f020e1c13f1832070460d8a4b03864f645e541c382023054068813f183207045258277098e11bc002831b16ca393425f80f0838304fc60c80d10202305401c8c17020a14bc2bb8bfc827f464460b813f01a330240808c1501a216e460c40d1820230540688c1b038200e460b41c18c7e040460a80d1183607045ec874717f9070608096d7182906060e18828820304046048bfd17ce0efc20787f3149504fe5fe849708821f0c525410182024bb460c41018202306c0c08337027e2f2a0c0cbfd0202306c47592a717e2304c5f389010a5e14d41548c16827f001418c8a4a82030404525865718321acc5fe4101820204ee8d68c188203292c5b2890d103e4a4cb428bfc81a32ff42dc8c1901a22f6492f8be681a32ff40ee8c170d3e292a066c67d0d5659749a3864f03ca03441f2869502020b2200ec01d027609dc2ca80cd05d6111a09dc289003a09dc30180870a760a2400e85950622180c2c988410b7a5a64be08d73052e177cafd80910ae252141d7835a810f021403e87bd010e13a428a407985d60ba4043401d803a04fc262865d0d7a0a2403c8ff901d2181c48782eb09ea109caed8009027501e69b8801d027e13140fc828903020c4442380e700120cf4aed88e300f20ed410981c08303060400e813f0cba1af414481df04160bac21382248417060400e813f098a197435e88e3131638947ab834d04f604ea0efd3f503bd060600e813f02ef13140a1c1d3013904fe00e8337245e03a427c84bc8277027493a401d844e08a41448311003a10c4216934f0276108426084b70731007609d828904520c44210801d05d2077c4718735027e0e6200ec13b051208a41888421091a021c1d6801c82770bac471814925b10336144831126ee050c47140339e1e001419e81b3001200cc06681c705323f2c15090b1042209ac0bb40cd845a0a24054822f15f63fa2019c14d001206cc19e820b05d2091c1ca82ed052a030426382d704d60604779823f0dae033415781d71f9604eca4f87b9226a09bc15290170842416cad0946900650a9608f849a84df295452888a1149504ee09d913484d7524405491471fd1082e72f826b292202a47f4820b228d09ae11f8d732c5202a41038d9b1fd108567f480a8826f04dc63941d589ca180a0ddc4e706c5040622b814a81bf053419e80df020206ea0e9c00901e106ee0ea80df067a00240bb81668373134c9b64177845a303206fc1d32922074c0ea847d067a00240dc80df0e860aaa06fc009067a037c13591b30429037e0e980df02ee075423e80091cae0bcc2ad954e8373074c06f81770a160cf413782bd037606e4744426f84d60cf48d9800904de085600282150a0e411a137c33d03a6037c0bb850b0a92075423e812d04de4a6cb3d8563078a166c0ec80231af509be0ea82f282ef09ac0e9826f03aa04b400482a501be04b419e91b302ed09ae0ea91c504d505de0028f1902ee159c6da42abacf60fca0bbcf191b9605dc46e42a581be04fc24980af0042045481a426f83a604b4004826f0c065d9c2468211291509be0e9812d0a26333a135c1d3025a037c259826f1b0a02ba0e9c2a503a60cf40048299000a08fc103904704d603647f442a584d603640ea82f303a60cf400480052366411c11f8d73040e59ec10a8a0684d7075417981d3067a0024043826b054a00146b991b32cf6085474642a5a7263434936426b801208fa0eac1d500fa08449fa826b04df002435481d30966171c05741d5800a082c9fa821100fa0cf4b1480092ada5764a4884b304520752135c2ef04160cf400491432366524400281d59fd2411a0e9d191228506066b997550a925a6a0abd0ad214a0a8488141339f6a3ebc1298f06821f0d94257846a81e3012c11480f1021e037caec956d026608b495180e92a960db40364133809608a4078810f2ada0cf44c5962f1b2d043e1878311067a1552078c04b01be08a4356810f2d860c44312862d115e04cc057802501e202140c081d502ad0606042822906225a042e1815786e6080a078c04b01be04cc05780250452043c188862d2d861ab431288af235a0c3c19e94c901e25a04b4185c304062134aad8fec81e3037c05780250c7218940ec818101e2091c0ab4181ab46080a099c229021e0c4431696c30d5a189445786392a7a012a087c04b01be08a4aec810f0102074c720979d009655b402580910b7e4e02087c04b01be08a4aec810f2ada262c4718133004e040c85381d8826751c4025410f829a0cf410892a305e5012e155804b047e1a74109951300aa40da02bc07d181901560258e4d00960bb432e86992d86204c025962b0292516411f820705da074c14a82292e4237cc6b995130cee0154945856f0d39015634184c70d3a06cc123805719d6473c1da8395021e09bc885910f2212401c773911308e60152087c10f0f7e407c86d8f7721ee04cc3a5410f840207dc85d404b85560d34a8982291be65c8415182ab055a18b4188818111c6043c11f820728b20ad46b98813018227e40258681054a49e477d902921c23e048a580310266094c3a58aef06be2be2025c2950cfe15ac025813324f247b43b18749057209ac87042b980a23a847c185370e990ad693c80b8809740ac76a804a821f0aac0c088e328b208fc0e98229055a18b41888df3021e081c1a68813222e)) (q (ReplayFast.packedGroup 6 0x4f2c4208cee86270d8418c93cb28ba33bc8d3844285bb4a8c06f41bb91d60b740a381bb21b2257a16ec14711d60f1436c81bb1752059a0a3c13528e6023a08bd37706264daa084c147022e04248ae406985f202e417982f700d246ba0ddc1bb28ee3a22154c34910263fa2118cb2b016a32fa10fc21f21a1066e19b93d682c712bc17d40ef84622b5a00bc4ef025e2b5c19a85b10c8a005c4e540939786295c0498a63185e031c62082dd01de0c6c5b7816310624a6415485231f5a01020b1c0c718ea3102077c0c7188230bc0cd82dc819b19640b14093818e31040208331019a30ec0498c3d14ae031c62082dd246220c494c890d01de2dba0cdcec3186503be16e8fe10551024e02080cd1876031c620809305b903360638c4100820cc43368c2f0bb20b7491a8831253203342a782a8819b031c6208041066219b461785d905ba48d441892990552177c2db86592e4e142410390432ec9031e063844301de30d40668bc3186630bc0cd8a63279a4a9c1e28041016a04e452b419b80d20102066cc3b019a30f416e863f018e110ca71881f2526066a077c2dd019a30f40638443186603bc0c08c3a81df033461e80c708860b7461980ef0aed066e83f8c2e819b00e41f040c7833630f406380cd1875066e1f28c3b2652066a1f2c3e507cf23ac014c4b9005202721f2c2dd0c7e30cc61a9367185d0f860638c3a85534f2c61b41db88824c7c3e387af0aee11d42869076833730cc0c681da818f031c61a8c330082486416e8b6f0c8e093c61740c785ba30cc06392190882066c22141dbaebe295a0cdc19b03b6066c33a86ab087e193c0fd8551055230d425c84f121250aa62978b6f0552209ca148a568337193c33a86ab0c1610fc0cd825d0a5e24849d7846901f254ec0478c3529c6209c154c7cf1cfe30ba0cdc443088230ca063c6a10c9e2f0c1f08c41055248649cd8041033614bc5b788b905ae0bc496380dd14c6031c2a88443186e19cc08f894b2d750f865e186a107c2110c36f825d16de22e43238c2f0cda5c8c351883314c635bc2a88c3687c330ccb9b883124ae22ca0cad06b205206547c041c383860f7e01488ea87b7037c01943d389ba0ed499640679b161052003c067053a304424c800687130e244f643cf8bc215721e6d45910e10f26174828527590eeea9e818c83a346b40e841ffa35a07fa0ced1ad03390ede8d68e96814f46b405343b1a35a1a121d6d1ad1a410eae8d68422874f46b471b43a5a35a411a1d0d1ad13350e7e8d68c1e873b46b46b04399a35a319a1cbd1ad1e310e468d68d8c821746b4085438da35a2dd21c5d1ad16a10e1e8d696c686fb46b44fd4377a35a27fa1b7d1ad10f50db68d68c4c86d746b46604369a35a2b521b1d1ad19b90d868d68cfa86bf46b463f435ba35a34921abd1ad15590d568d68a5286a746b45654351a35a29f21a3d1ad15a10d168d6887c868346b468a433fa35a317219ad1ad15b10c7e8d68bec861f46b46a3430da35a30a2185d1ad16b10c168d68d52860746b466842fda35a2c9a17cd1ad19ed0bde8d68cd885e746b45aa42eba35a3542174d1ad18f50b8e8d68cc885c346b468842dda35a30fa149d1ad158506368d684b682570a440164117874e0ea41ce40db831a167c6ac80db022e197406e807b0179045e2cf94910ada063406d944b052a3564a2c876707aa421482c8fc911e21c3c380949881b7167c06d929b127e02f206dc59f29223564a2c8767022e0b7406d8df50b3e356411780bb00420a4c0f2812a85bb46b40548f0f038e24fc1178d2103a236341e492f31fd5063688e9051031a420216cd491259635ca0fad1ad213a3c620e1d1ad011e12da0b8c1491cf24f4cb904029818e051425c93cd02e2454cbbd93290cfa002419e81c3009a4ce406e94590052009c010865908ca0e342b584af010a57ac698803a83e307bcb398f8882fb04949a58d5882af055c72e4139864209dc8c2815504d61f34794872502ce067c7ae81a502fa0d3400e87eb1e0d04d69b8947309b903268d680a7098e0b2416c84d301923a04a2c8d368193001416c881300a259cc0b3846f204a459c4af8f7d22c204d406483a503e2262c19e81391fae04d424d92ff1cf507c62378d371df25e74018853d0012426406081f103ea07ac86f42d9800a0b466998f22859346b416480a70597014c44042c9a35a029ca2c903481a34f2c06841818c7e199424b818129c5093ea7188270f9e1e8c2d6840f2786093c30a88a6858729b40068a8a8583024402542bda9020ada15cc0f92baa07ea015c02b0046023215aca91159a0df455042afaeea039c78242ad867203a2155c15d2302207ca71860b0c1a4ccc25342a58882199427093a30a190a8601e81ab21010a6699c869d278a007a13dc04720d5058e3e087512cda5aac0b1426f863251ea135d34b00a5091e9a58f32848b589404e40638d6a1adc305860d0afa018c181422785fa1d5c1e442258b622afa105c39f1f1210e479541dfa8b203eca3897088017002ca8241c3a7c60b4209dc2450275070605a8c48827f29c40068aa8827704ec068cbfd01a22f2c0ae813f1836040460a967917ce2be42018c6b277903465fe80d1183604fe52581550faa506457c40d181a22fc408082271829034609f8c1901a2070460d8a4b0cd6070c60b863f2772) (q (ReplayFast.packedGroup 6 0x68e52c819714d605fc53386750d560e4c2c28a5d26ce4f0c8ba8a65087e096c104965d016e0a5412e84911a7e277a0bfca590b0a05fc52b8907008105fe0bf8667147d05fe52c85850c7e29749b38a650b76065c53585e103b6096c33e86ab041249f451f828d01520f3c16d9791080614bc0bf9410832f16140d18a670cc229640cb8cab14ad068e52c858503ba295c2da81cd03461764362883510621e6494c951119ea0d741bc8a6083bb065c0e6c1a30726197c3348d3514c5068e2c28a650b5a0e020cbc58514b217643628831253229749e5943d14c22994a7f8a67039a07740e38831253220cc3e081970345077641892990b0a469c2ff41cd8d8629741ea8560834729849a9852f06fd065e9e5858482c70774533866114b25c8c41a87df095e16140ee8a6708525a6c13b81632d62180c530835d0a5e10020a8ca652dae004a09dc13b14b205440888a6a82a350f452e413b8b5a04440a0805d038e1a0c25791a7027629545628667002d04ee0af813a82230f840a0805d038e12bc0884141801a024c2f382c3074e092c09f411988de047c0fc9354821b179c0ff405d821a0c5c02e8a63023235a41c5411994b2046492a801316ee297208cca590c86096c2d6917514b9043602e83530b0a0434190811907160d5405483b904421dac1c3817282331a0c1d5410d8d060edc2c281bb002602a40b3832b070e0ca405a8f25081e4dc482a40778a02118a02ec29500ba0a5432196a10152078c0e8405d85b6074202acfe119e2148a015d2cb292208fa014c001155600a4124800106d2191c054802b049e2a32015c0290492000452883690c8e02a425a82612f7a2b5a014c00114a20994000805501524a8c19093db15ae48c441a92c5108200a45609667159214f42614029a7b62b5c13492a306425b0c0a88841052a0bd49188833106220dc3ac92990e4619b4263836915824c8418e86f90e4e00a46818a8c805306bc08c813d0346094c169400180ba0734000802b032e00a402e807704ca015406480a7027207e4bdb405580aa03c4a48834d2d864ddc42340778b5a12d40d58077000a0c6c12488411a7a19149e5882710521f7c37484cd108234f413285eb082e13dc65c81c523b101de19786b32e82191c322890480bb00ac0cb802900020c1433680772d86054402e84b50356340c1b1405d800201dcb618151052a00a40cb832f00560c1491888370e4620cc3d787590cda0ddc1be826904ce1744132810d03be03240a081390c32047ca7c847b00ba068c1cd82531b120b4a0efd6c300aa5244122884680ef00a40cb832f00560c1491888370e4620cc3ac800104ca09241408077021a05040bdc04b292205ec740884682eb05ec0ef8ea482830cbc06480a70272047c90a8253034606840a88174821b03c40d880c9014e04a4bdb813880ef12d401e80f1251d00ae0cb8029065e0004132826127b60cdc25a803d01e206ac84240298002065c132830d005209849ed8337096a00f412481ab01e20c6c03b4029861a30ac3598c028003065c000802900560c341e58c2a8057054c11085d102e6205c95f830510563ea2014c35f19021acc62d400184ca094412a81410052207c9e580008053094401484b50356065c12a8bcf065e1c7c0158139021a463a015c79d0282065c1288255179e00a425a86ab0ba219f4015820d04a6078c531963d18960dd420783fe841b12d45e7832f18961e7439c85d1016a486a0a0c19704a200a40a084b4839b0aec1244141839a0922014c25104aa00a4124890d103e4a4c62d9185189500a60dd819704a209545e7893b126e09a413385e7052a00a409c81f9023e4084131833d2012050459982e720561d7c3b1820d0e5a3a8c7ff947d203252847fb4263811e5d7c62d425586320012128c1970ba20d7c186815304a212d48e6836284a3094405a836284a308840b9876d0e7e0ca413181e3061e49544a28138839b06ac2f385ad06365c6c0248c4a832f0c2c13281cd032e09849ed8337096a00f412491b3054606aca14831b02a2355a0e6caff0616010418c8ee527cd01de132907d04aa09447999071292234a2000cc6f0b862b7c32d81d7234e073411580010a1e01da130c3370375091e19d80c0832f2d6c18584eb15fd04e654e8139159e065c002423187c203020cbc36106320c6c628824927b60f9209cc26b096a0d8409c831b04c2092209ccce3027231441b09443165504e61b08139034a09ac25a808f04ee007481384d919c605544ea84432e061784262413984d612d409c823104de091c047819684df51cc7af4139898a09ac25a81bb04de0f1465f82310272338a137cb2b06c2480c5d48c5104de32fa135c26b1655012656785ad009109ae1b0826b103e46ec1808c5110521ba48bb941919fa54b45679519197d09ae1b0826b18a20ca418988ab049109ae1b0826b28520922135c33106c1098613581a5197e098467e8b2b153a0d841378c512d86054480a8d0284c332fc13581f9153a0d840dd833706420cf4a398c5117ee2cac1188319044222342ee8f151ea21db4162826084d7131c1f48a9d06c2023c1a483eb19fa0cdc628823104d60c647ae43eb997e176454e81f906c22fdc8e08831232e223462882890132221a1f4c4b5153a0d8413b8acf07c20f9667e86b319c50f8603881ba8663) (ReplayFast.packedGroup 6 0x15d4bb490e280ff00147a1829b063a1dd4397815b28fa06dcbb48f4a808b0014837829b063a1dd4397815b28fa06dcbb4907480770384114833b11de1ab417a827704ea01640a8800500e2002492680bb29220c4403f803b0042022404d950f245a0114084829b038d042683780cb1db10116713816102c641bc81e8ed9213600c4022813d0e4e18b431281af0312131c7fb90b50dde10ccbab8123057e1214b6c810882c70a6c18e87750eee1cbc380947d014a3b720b0c6fd0df2029418e829b1db1056e14d81fd03910386038833880b3002402c803f807e1164a48945918e5016602c80050012038405382d081c3002404e8059a49a0cec004815b216e3b7c07082370a3a0acc02c8e810012211a02cc0590079056e0048071249a51640acc4c1108d054619d800902a242e4a2c815882a30cec0a88ee9001241eca488f590316412419d800902b205447408ee882a30cec0388151098e130488c4159a01241ecbf38189249a41220a8c33b001241ec065815902a206ba0accdb728b237ba0a8c7270dfa56840529049011649347ac411993b23e8a05bc0b70cea06ecb9640b78dbe02dc95380e927f604641a492cb19d90466074947301be046205bd29b0d5602da058c39d065e0bcc058840f05f9050606d813ba49a0d22099c0d927c6008405d412fa19604cc14e8f532186094c8724125853a372c4b6411980120852088ca63189231644808c4e820327cc38140f393ce59145e940ef85da037a066c42909b9025607483db069101fe90094c9067101ce42b864f275e112c1d984e90a2e137421585a080db495c94c97ab263d018647181c68023004412d4055a432015202fc5ad0b560a4a02ac2ed0559005e00180a9066a0aac5574011802201540308ad300da05048d3801100aa11bc02f84ed15ae018456980170026125c19a85ad025e12c200bc05f0022018402a8ad300da050423784ed234e12bc00b8ac480db01b4030c01100aa0cd402f8ad70c7e11bc276800304ee018454880a9155e11041df8a551522177411083350d4e0a1403985df2e625c0c56282730ded01ce54885dd159a0ad4723406d80aa0044569805f15ae0cd400181c7075a586c412806d025e170c0668a5480db004402a83350006071cb0d88250f8203bc02fc05f00c3004402a846f097e11fa02fc055002211bc02f8a5528ee047c008805508aa059c7f3405f80ca004402a8335011e2b4c2d68a91001a29fc2c4840b0aca10ac2128ac5159a01b432296e90fb60a6202ac05500060d5404a835680ab19ac008800300aa017c0e381d10506191c1ea975880bf015402f8061036a293c8d381010c8a1e6a030c05f00aa29040da8a4f0b9a5ed4523405580be000c44a81c700e606d40d3806114f2015455487a9157d018602f8003112a071c17683270cd6173491b8835106620c43e7929902c201849e58aa480c31104bda806114e901ce02f8003112a071c0da83270cd6469c03f807306f62afa03fc0030cd60c9c91b883125324f2c03f40d38b920a5c230802c80ff000c44a81c7234e2174552406189be191403f405f8006017c42e834a80bf0edc008c0030022017c03092190152071c1948d1f06a9018602f801100c2004c528811100090186008805f06aa29440c08a4680bf000c054801100be16b4192816701a6018490c92c3038d01861428325023e02a403080711556057409d40d3800600441428325023e017c05485ad0c7e089cbae81c70222046400940618b5a11bc0dd80131136071c90c80610c7e125cbae80f3202101862378aab02ba21dc0798fde80bf017c0014011800600441aa805f850a0c94054822106ae0e1c3b88818802302a402f812500260f842f09703000600445238a410b6a09f4521401180260f842f0970300ca000c19486ab027605740ad815910c2218c555863f04620044a1581c70b1a041411d854b01a6133a008c11f0ce60a1419486a70ed61dbc3ac84e30e4645e416781e104a60b7c0088061034104ee1108173128a1dac3ac840d22f1049602f801300060ca411080b91552057410e894504a608c2079c31703f2071a02fc0f30006131c355846f151601942f0805f14860c5c08f81c704ee16f40fc8297018206a42568ed481e702d4263846f02ce12f47c0812528e63942039c5ad04490196032803904ee000c05480730b7a48340ce407380720cd41aa83270cda0a14b8f883301e61d642d9835280cb00e400180a907aa06d402dc8ab038d000e1c98003002604ec0b1808f00e6016c53586ab0cea059c032886880b7058c09d80030026016c2c4824d05de0bc45328493001a295a02dc07304b604ec0a8867714c6296429c805a82a3000c009813b032e295c0068a65049a05420cbc003002604ec0b1817f811e4ce41e9850280e7161400180130276058c0478a5902d201cc5328a5d287a29aa0b1c13b0006004c1c9816314d606ec33a80c282c704ec0018013036606c452c83930d8600cc0b18a6302a21a7433c852f00b6096a0b1c6770a821a5a0a8d3390277000c009858502a22994533813b000905462c28003002629640a88a6b14ba497c0b1809282a3179c2c28a670c7e000c009932902a2096c52b874714b9000e0cb8a6b0b0a05fc53381cd0346191c32281c714c230e45328003234e024a0e6c5850b5a16c45328c3914c1)))) (q (q (ReplayFast.packedGroup 6 0x10c69c40479802011c680808300d233840458acf092e344c25f8ecd253e07e45cc406981162b3c01d80471a0218fc0418ce1180201a403b88250f82207c8dd87e717324f6c76340698076026c62c8ba9066e14fc03440479552028462c8c010106338459a8221008e046c66240a1807630041308d1301424ad402188312f9e3412050c03b193a16d41308d13011630043c18ace810f0ecc04382228117028416b8c010116344c19993390d3a19dc2978d09231a49aa050cc010116344c199808319c2047c33980a11a1249ac41987591a820b4a050c6771802022c68983330106338408f8673198a31d44198759059e0a04a338b988117022c680808319c230049cd82d7198a2cd40a380a0811700ec055808b173250a4554408b810633840558077098e022c25f8c01023e07e4814408b807601640458c588157131c327808319c2300440f9177256a344c355867508f212f494f4083810630040558aa9016602c41f38337007a08b49428d0903de49dc59a40b381060164058c03b01562e64554831b1802344c95a876900ed02ae041844b007618ac29e82890cbe19f433c8d09166a344c567943311a22104682408398b2020c04dc03b01170c64554408380ee207c8dd8aa918b200ec4468c0080ff00ec0548a8b120e29e203bc03b264251746828043193901c601d85b1194a010c68c406997320c6c554400f801e0d32022c4a92ac60efc65e40438cb217048d183710086073c02284af00d2113c22680b30466136c05583f109fa37ca034c043214d01168d181cf0a0239a2021c107234e010c9a9852f06e2468c0348083076a0ebc2a982fb095e01c437980f700ee22fc0e28311008a00ec00883d1022101de11a8311072e0012034d1a3039e0dc432c8069095e01da034d3532346084c0348573039e010c8d383710cb2022c03f823300e2146c08a85251e360e5c0088859007a393a045d3532346084c2b9851106e20f1c33d851f2a9a12ec8ac914b08321e2a034c04326a64a84a5a8107234e468c29781c50cb200ec205804500d201c403f86750116309c5f48ec31801022e01d864705020a9c3a88825284d01fe07a80f901da1aac00884bb008e3762038d1a3039e0dc429890a304bd01a69a9852f0086469c950804500760c5c18d8aa9151601844808a9a80c31b045318059866e02da022cb9317322ebc4808b8a8087469c02186ad08964d4c1b88659008a19e4adc92a10bee052c57940458086112c8d1935304260dc432c8469008a18b433f857301061bcc8d2404586e2112c32c846909121ab49a9926501da07ec9cf8083051e0f8c28d85248087010c8d1865906e24e3c8d3844b08d20114355867d0571011636b8167007a09ea021d1a7271e112c1b891a30cb219e4adc8eb905721aac260403b868e4eb417b803b065e0bca01dc2e1007646143e6872506b606ac0aa819f016a0bca01dc2f700760bac9d68c751062495c1709185068d00ee1f393ad00860bac01d8337254e01a2021c34705e60ccc170896105f100ee17c82e901720c941e482e102ba1dc496f82f2806b02e401a832f007651cc0a0403583762cec01a8b22807706ec942803b0172010c869803519a62c8a021cccd16765cfc68e403ba3a647540f781ed047e009c11680812922367c09181f0806b103c94280352f461b7414f867d01722b3c6cf80691cb218fc01d80b51ed251cc0be403b959e2d2c0208b29050a0a9459a4035881e167416c80351ff200ec88e8f69016a0bcc572831b015100ee20780350b3a3fe405c81bb065e02c4572929b01520c6c0e982a0806b0b6401a80410382367c7b4403585b2367c88e8f69016a0bcc018c31901510056a9696330021003e00380e88017000c1d681d102be0e42003d2cb001200140a88059001601c419d800728b20ce413c8fa2800f00140a88007020e0a7402c80710676018419c40078016003c00394591fa5003e0a8800b006a27dc0fb94591f61001e003818b018a054409e8059001600d402880710676003c7cc8fd901f6038447190d9140a11bc7e7839b006206bc97c8e210e5600543c682db016a220a018c4c709810056394872b0ec23a8c17296431f9a1a0c7ed82772941001e0a880091e7a04f4028800b006a0164002823721663a841038f4b03ee3de4a2c8f0d053a001c4bc400fa8b2002e01a81510676002411b8045001e063c01d92cb001642cc13f8bb5040e08140188043131a00547bc83a9240d00ee6c0924d13f9002e022800f031e002401a823704ee05444c68059000a01c419d92cb216631cc13f82071cee00540fb80cf0232032c7bc8f7303ee00c4021839b08e60ac43e5800a801f00240228035046e09dc0a8898d00b20014038833b1bf600ec76992cb006242cc6398f3d0116029437f877d0e1a1c643c78fa300fe425c846809b0242003c0659089073624cc1c181f70a22475483a40cb8bca03d411c848a813737ec23793bb075e0e148fa873680ff08147ad908c808b00240a8898d1fea016401a82371d6e032c13a819125963c7c04580a50dfa1c9c0d784c700e2130201dc9f71c2d00d602c8151000a0cec004827104ee038417a88ef00760144022807f027a031401a809b04b23eaa04dd459031e3fda01ac005006a0a6c0fe831d0eea1d8439787cb05ce056c0e5947d072a1a0c2a181b709de) (q (ReplayFast.packedGroup 6 0x6611480c7292202cc030801d2eea0fcc108812d0032056203cd70909123a9202fc1c7025e02a202ac191108e035c025401d851259fc57d96c304523fe40038061052a0bd400e88e3001e01dc07a898b0e6a204c0b28089000a030406a815b01520c743bb8701014a3b741298ea0803b5b0c92882291ff2001c14a82f5067a4ddc002801d02ca034c04482c1012e0244079810b04fe3c9c08080a4803b08a47fc833d003a091c01496c326ee0b5c03083211082197435680f50206174c6ba865f038a228c02a8ac500be3bfc1494055800a0b4485b9491108e0f141dd404181c63d6201dc055001500e600580f700de4a2c9fa80df007604b401c82b3056e075c319812701321d5201dc0df001603dc037829727ea079c94580c7010635cc2d1822b03ae22d407680e7136a01e401c852d056e05b4316804100fe04142b8803b0979010619c838f058e281c1cf8319008103b607b80b99ae602e206fc0f7029204f49b680ec819f003c07c8588817f02a405a833d1f024d2c05f83bd1ca101de078800e80bb35cc11f89912ac9002e0b3800a80b744e40cc8f8080170014005805b00ba037c0678077007a00e601c82ac80ef01bc07b8077013301c4156405d8016026402e81788133002c02d815b016201c401c810526e2003c087813f043200646e9811d12d5016e005805d01320e8402d838d02564ef43e497c50749056e26081538192131202dc00b00b601740bc80a71ba5016e02d838d0016026402e81a502a60eb43e983a082a7002c06f939b0326002a02dc05b019f002c02e906a81330264238940a81330c6c18a833e80bb054c0aa83b106362dca02dc00b0067029c81a84890595005610b94f48017000c0e382830016019400a805b0c8e0c5c01981f304362b5a019caab00662aba02dc0cd002b002c00181c7050600440508013015200541b78387068a0d5c195835507ae02d40d6835110760a4c0678352802b002c00180a9002a0c8402d4033865a104a005c00b038e000c0088167006602641c3835706d20174236833507be004c945832b01c2103c8264099838e026400140338006071c0198099913602a2019c1670016000c00883870066026400940cd86ae000c3c8833480670f7c019933a80170334008800b038e000c1f38679001a056c19681e902fe04320adc17f14fd002e066801102b612e4005415b813a0332005c003038e0a0c00583d5076e191c2d68d2315fa207cb7b848729d503360b380130006071c0028317070e026619580a9081e02d483093711e5901ce3568359267609741e280c9006601ca015c007292251cc04c802b2a2606fc00740598bce0162043c5e7010d00d60668034824b179c0924015802a00d2024c5e7009105460da803480cb019401a414baa8e00d20a3d5690069007600e8034827f0abc01a413d82e200d2095c5e703e9049e0de80348243093401a411d847a00d208dc1d5006904662f3813e82230a3401a4039807200d2087c58d006904160828034821322a401a410782d200d207dd2d9006903e627c803481ef09dc01a40ed8b2a00d2070c5e71ce5033ebc7803481973dc401a40c7962200d2062c427006902e6b4c8034816f144c01a402f805e00d2059c8d9006902c6b3c8034815754b401a40a3ac2a00d2050d3290069027e255803481375cc401a40938bce54ca045c5e72941020e401803480ff480c01a4077a3f600d203ac55f006901c62f0803480df16f401a406d8ad200d2035c5e708750186a96805980b20cdc1308061015201aca25803d048501ae03080a900b20cdc1308ba90db21ab401e865d00d501a6147812a80c7103c036928880c30164030833703364a9c8d991ef01d243649a581870551018601a8ba9066e153413086d9007a4a9c0e3806106a60d54818836880c301845238aa7139e2aaa030c01329be2ddc4138a89151a4b14b9e8a42808f1a9c093404583860632021c44d021d00ee2288388806b00ec021803500d2207c949804701162b4a01dc063066e487402380350076018c02c8acf28da207c94993bd151600d401d806300b22b3ca3688290e3a1ba440f9293066e09845d4804702aa01848c29357094e06ac968843f03060614201862b020e028c01e92850dba0114643909f299a116ca594063808e01c403b806300de020c03a4077808e01c401a804300d231f440f929323763c4417f4075806a1adc01d4063808e057401a8063007501c601a8047007629940ae8063842e018a037c03b0b6216d403b80c680c300ec023803500e200dc35b806f19d100d603086ab007600d418b8319008e0bd408e80110cfa166405c89a500ea02a2030c03b006a0c640304035806a024c5328337045a016456782610026066c8d980a90522026c0b28ac7013e178c24f807e813702e4197851103c607bc10f4093806a01860218ad2806b018401d831b0086011c0498bbb04c2016419b803d174200d45c583bf0fe5024e023804300764f6c4208d392796207c949808ba30a336a030c047072e02e40308083903e4a4c8c28c4880c3011c0aa803b279631b4041852300824dec9ab852f0c7e1f2456792c51fc24af40304043811602e4023803b256a20c491c929914f24f2c0218abe811702e43368333008e50fc01d406980764c84a2e8068810731b4021809280ef010c6364069996a) (ReplayFast.packedGroup 6 0x41c00a4021802e00340108013020e2aac733800d0042004c08380188043291c0108003002e4ad4418929910661d6419984c7001a03dc03780190452032c05981510296524410380a9038e01fc323828105ae0bbc178937b118e078c53b80ad018a046a010c017001a0bd40af80651555005e0068017006a01c400980210016019400180110222059c054803b15062aac4838a710162043c2258025013e03ea01dc15d23020c8c833881f008a5d6c068402180c2005e00b800d00422b3455780f701362b1426f85b12796209c00c80030152249c5484021802e003407b80190016051c00b80190006144456b863f155e1a8456296230b6202a452a804725d20a1425183ee802f0034032815100422b3400b807500da40dc0594021801a01bc0a54017815229540f18aaf1522146412e8aa0801b00ec00b800d04da004402c8021097e0d545238343004d00ee006801100b2005c5508a55004312fc01390d9253d005e006801100b205da006c00d007601640068073002b13041ac400d8032000c00680170696003400b800310ba0082006c015001601040068003004211bc05485d1055604645238a83081e02d48d389cf154a490435d87fb0f161e741ff402186ae00f402c832b00160084001403d809600f436f800a807b1ab40258679007a112c2bf864f26760794315818d09e20bc4a9e828f24ca1022025c019076d00f619a803d00320eaa01ec67900760434356804e8043057401e401b8096134c026801b000e3934010404b89a6006c269804a809b134c00d84d32c8a5164676404b878a3c9c00c816a8093002cb3980190092001c0058019047e303410882130d3901261e2898b00cd00760b3801c807b016432e8167004e00f402084bd00220f146e984d320c204d479683f720be4b3cb3b800911b901061f38036807b01640b383bf081e1fcc83080a926e220f2018c03100b2002c0ae83e7060619f402c86ab0cba1664145832b02ce0c7c0d58325050e416c07f833d27ea3f9c82481e701c900c61b58015063e05742208665050a267c08f832522fa1d5c3d6820e802b010401e805902ce009c25c84b5009600545558cc703560c64024401582ba0aac0188014809716b462d8003189606ac031404180b201040b384bd004d010601e80590082316c12a80108083016400881672ebe0f14013403d8082178c1a0836300965dec01e404b86820d8c1df805906be057409c84410e421f243d1804b03760c84185822104fa053c2f4941080970d8c1a0803d807a12d2020c0410681010e0b3802680830c3c1b1830b00b20d7c05a883b061900f61df840f0fe60da201ac061014206ec355816700160044013865d078a1b4423c82ca804f00740048035067a01dc01a8027003a00ac0054035803a009c835813300b5009e0ca9473003b0274014801d004e516448b402980520074013945922da0044009800b0cba0634225846907ba23ea014c029003a5d5c8d2402986b20062013c01d27ea0024945814508fa012c00e8e91028a03ac9fa928b001600a423e800928b204a4091802701fa54fc0f5802b1d3202a41c78eca80570cf402640298cba0372012c65d26da044c234802908cd0076728801d001600949b68113029a0adc94a820300530f740c640259ca200a401282cd0329009600e800b1ca2009419e80091cd6259c15b82b30116080a014ce51004a0cf400e800b005200ac73c82bd002100ae728801d007100a6728800901710096728820b01d2008e06c974e803b00744748018803b0074003802312d652440254023803a001c19e819529220b3437d401d81b6082c117807b02520e8a00cc019003a009401e80230452001c13a822f005100960118007001205044494023803a0064011803d01e205ea011c019004603c40259491011e05d2011c01900c2054a010c7eb05a90066015800700420064b3f802280330094010802b000e007411486ad0032032c6bb823f2a2659fc0b281d900ba03d4aa58081040e001c0204019804a0084015800700320074114803500fa020405791890de6081c1088213021201061a68007015200740e380f1037200140928040806b00ac0128021000e0074114967f131600d42e4824107b2076201ac0af2ada5de2012c0210056001c00c801d04520c44a648625052201a40118025008600d40579775011100d614886390c4a007411485c90a4a02b412094a507820d9c8f4851b239e0ebc04981b102860f1401a404380fa020405781150085009611483110522532400e804b181a08fc1e280812c52081c08a805e80470074a488057017500860158007003200741148025004600840358311010652440258df3181a544c1e2808501020dcc08a89b0810701ac010800700c20074041808907b64dac639408984520c4400e86ad01120f1403b40898c5a18940448579079902260e3805f040e055a041cd772c2d01ae0108023000e02a400e81c70582025c04883c5181a08fc0409629040e0454097402b8032007411491b327ae21b404b802980c202540748009022e33b200cc013003a0184054801900525dd41f9806b017a58841958a911ace2a32014c0610152004c074800f000e00ac94580e101825884014832b1ace2a4200cc0a9003a071c11480b3018e081ca48801900ff03dc00280c1001e04f4770829d1bd9))) (q (ReplayFast.packedGroup 4 0x59c01f401d86da00c417140138022006400e4011804a003c012801105da12243f58012804b03bc9cd800701de059c013933b097d0046012800701de004400582b70cba18b40614025805e0164014800d060e58ac356864f03ca12fc0128eaf1b160eea017c00b02ce48640144025ae1252440124029804e374c3b390eb097d009603c8e811d4900860298ed6803f06341654017802e010c01b84bc802f12d41cc801718d21a7c62a4017896a09541cc4015863e0c645e24013826e000a003c019001a001c19e85552349001e00381d3078a06cc0d8800d067a1a742a080b7060e01240b79467010e007a003c6ad001a0cf418380070cf25894030962f0262123a003c00d000e03c403084be801b00640068003002303bc074400da54646cc006800327ae0a4407487eb0b49003619091b30642003409d832100224ddc0744011928e0036006800306420b72006c32101d1000e008836f068a003400a800b00060d5c00b80350026028c19580a9035a0a4a00bc011019a005600c800d002a02ac260810709890056008800d01ee01dc0788349017e0caa008c021002e1b0c00a84bf0052004400690d901ee08a403b80c7025a0152010c0150022003400c80b3005e054405b967f2a96003a00ac0170042005442e8002802b005c00686c30032) (q (ReplayFast.packedGroup 3 0x140198026800b00fc00080052d8600e2002c0070015000600080050b12002400381668013000416480110012010c01392512ce603d40168097000e211a008d4590013010c0008007004e0914423819101ae42da002c001000a134c0038042800b000412b809d0036374a000c013004a01640058023005600440028167003e0f1c01486d100120304000928b067a005c355947301c212f40288c451bca080420e840f0836005400e83c305be0c640468c43069e0d940aa8a0120b900a602c80428047009402c800b0cba004c011805902cd008e07f8022804b004c003815b0085008e07480231d11004e009815b00b2) (ReplayFast.packedGroup 2 0x6001400380610001001e003800582ce0012000c0190002001400683090012003c07b934b018e4ddc178800b09823a92005c005000258ec08d80ad03190026004800101ee0d34090801880130004067800a800b00040028009019e009c00496c30002001401a80c9014e51dc19c80208013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35786 : (runProg 6 (evenMask 217) (s35786,get4 s35786 0) p35786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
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
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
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
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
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
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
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
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6591 := (m.poolC false [30, 46] [60] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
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
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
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
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h47 h64 h78 h79 h86 h87 h91 h94 h96 h103 h106 h108 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,Z7236,(R u1 Z5 1)⟩,⟨(R u4 Z987 4),Z4725,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2003 u47 47),(R (R Z5484 u91 91) u109 109),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2909 u128 128),(R Z6362 u94 94),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4046 u78 78),(R (R Z7450 u47 47) u94 94),(R u68 Z171 68)⟩,⟨(R u57 Z1239 57),(R (R Z4850 u78 78) u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2230,Z5585,Z2230,Z2230⟩,⟨(R Z3050 u91 91),(R (R Z6678 u47 47) u108 108),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4342 u91 91),(R Z7688 u94 94),(R u65 Z430 65)⟩,⟨Z1471,(R (R Z5220 u87 87) u91 91),Z1471,Z1471⟩,⟨Z2600,(R Z5819 u109 109),Z2600,Z2600⟩,⟨Z3376,Z6886,Z3376,Z3376⟩⟩,⟨⟨Z669,Z4594,Z669,Z669⟩,⟨Z1788,(R Z5355 u109 109),Z1788,Z1788⟩,⟨(R u53 Z2728 53),(R (R Z6100 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3635,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3874,(R (R (R Z7286 u64 64) u108 108) u128 128),(R u65 Z28 65)⟩,⟨(R u53 Z1038 53),(R (R Z4782 u78 78) u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2055,(R Z5502 u91 91),Z2055,Z2055⟩,⟨(R u121 Z2932 121),(R (R Z6448 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z225,(R (R Z4222 u87 87) u109 109),(R (R Z7511 u64 64) u128 128),Z225⟩,⟨Z1305,(R Z4875 u78 78),Z1305,Z1305⟩,⟨(R Z2268 u42 42),(R Z5685 u109 109),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6730 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z517,(R Z4365 u91 91),(R (R (R Z7747 u64 64) u94 94) u128 128),Z517⟩,⟨Z1553,(R (R Z5263 u87 87) u103 103),Z1553,Z1553⟩,⟨Z2649,Z5846,Z2649,Z2649⟩,⟨Z3462,Z6917,Z3462,Z3462⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z4634 u109 109),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u4 Z1833 4),Z5399,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),(R Z6158 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3683,(R Z7079 u47 47),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3954,(R (R Z7331 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R u86 Z1124 86) u94 94),(R (R Z4801 u78 78) u91 91),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R u57 Z2095 57),Z5531,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2948 57),(R (R Z6530 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z334,Z4258,(R Z7578 u94 94),Z334⟩,⟨Z1346,(R Z4891 u78 78),Z1346,Z1346⟩,⟨(R (R (R Z2451 u79 79) u103 103) u109 109),(R Z5723 u103 103),(R (R (R Z2451 u79 79) u103 103) u109 109),(R (R (R Z2451 u79 79) u103 103) u109 109)⟩,⟨(R Z3209 u94 94),(R Z6776 u47 47),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u4 Z566 4),Z4417,(R Z7805 u47 47),(R u4 Z566 4)⟩,⟨(R u96 Z1649 96),(R Z5297 u87 87),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2678,Z5863,Z2678,Z2678⟩,⟨Z3542,Z6957,Z3542,Z3542⟩⟩,⟨⟨(R u65 Z849 65),Z4677,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1903 117),Z5417,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2785 117),Z6234,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3732,(R Z7128 u94 94),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4017 u78 78) u109 109),(R (R Z7387 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1154,(R Z4820 u78 78),Z1154,Z1154⟩,⟨(R u106 Z2182 106),Z5567,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3000 57),Z6602,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4301,(R (R (R Z7631 u47 47) u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1409,(R (R Z5200 u87 87) u109 109),Z1409,Z1409⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5792 u109 109),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3323,Z6823,Z3323,Z3323⟩⟩,⟨⟨Z619,(R (R Z4521 u103 103) u109 109),(R (R (R Z7839 u46 46) u64 64) u128 128),Z619⟩,⟨(R Z1734 u42 42),(R (R Z5319 u91 91) u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2704,Z5978,Z2704,Z2704⟩,⟨Z3583,(R Z6999 u94 94),Z3583,Z3583⟩⟩,⟨⟨Z928,Z4698,Z928,Z928⟩,⟨Z1963,(R Z5453 u91 91),Z1963,Z1963⟩,⟨(R u117 Z2834 117),Z6294,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3782,Z7182,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3835,(R (R Z7247 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u68 Z1002 68),(R (R Z4768 u78 78) u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2034,(R Z5488 u91 91),Z2034,Z2034⟩,⟨(R u57 Z2916 57),Z6394,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z175,(R (R Z4196 u87 87) u91 91),(R (R Z7473 u64 64) u128 128),Z175⟩,⟨(R u121 Z1268 121),(R (R Z4854 u78 78) u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2235,(R Z5660 u103 103),Z2235,Z2235⟩,⟨Z3072,(R (R Z6690 u46 46) u47 47),Z3072,Z3072⟩⟩,⟨⟨Z461,(R Z4352 u91 91),(R Z7709 u47 47),Z461⟩,⟨Z1487,(R Z5226 u87 87),Z1487,Z1487⟩,⟨Z2608,(R Z5828 u109 109),Z2608,Z2608⟩,⟨Z3412,(R Z6898 u47 47),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z706 15),Z4606,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1805,(R (R Z5365 u103 103) u109 109),Z1805,Z1805⟩,⟨(R u53 Z2735 53),Z6110,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3642,Z7044,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R (R (R Z7291 u47 47) u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4787 u78 78),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2070,(R Z5506 u91 91),Z2070,Z2070⟩,⟨(R u121 Z2936 121),Z6466,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4233 u87 87),(R (R Z7521 u64 64) u128 128),(R Z251 u22 22)⟩,⟨Z1316,(R (R Z4879 u78 78) u109 109),Z1316,Z1316⟩,⟨(R (R Z2319 u46 46) u47 47),Z5693,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6738 u94 94),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4378 u103 103),(R (R (R (R Z7762 u64 64) u94 94) u108 108) u128 128),(R (R Z544 u79 79) u91 91)⟩,⟨(R u15 Z1567 15),(R Z5281 u87 87),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2662,Z5850,Z2662,Z2662⟩,⟨Z3471,(R Z6928 u46 46),Z3471,Z3471⟩⟩,⟨⟨(R u15 Z760 15),(R Z4641 u109 109),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u4 Z1838 4),Z5404,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2753,Z6178,Z2753,Z2753⟩,⟨Z3691,(R Z7091 u46 46),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3970,(R (R Z7352 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R u86 Z1128 86) u94 94),(R (R Z4806 u78 78) u91 91),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R u57 Z2102 57),(R Z5538 u103 103),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2955 57),(R Z6546 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4270 u103 103),(R Z7588 u94 94),(R u4 Z341 4)⟩,⟨Z1358,(R Z4895 u78 78),Z1358,Z1358⟩,⟨Z2472,(R (R Z5730 u103 103) u109 109),Z2472,Z2472⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6783 u94 94),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4480,(R (R (R Z7811 u64 64) u108 108) u128 128),(R u68 Z583 68)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5302 u87 87),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2684,Z5867,Z2684,Z2684⟩,⟨Z3548,Z6964,Z3548,Z3548⟩⟩,⟨⟨(R Z885 u22 22),Z4682,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1925,(R Z5424 u91 91),Z1925,Z1925⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6256 u94 94),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,⟨Z3738,(R Z7142 u47 47),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4026 u78 78),(R Z7395 u47 47),(R u4 Z158 4)⟩,⟨Z1192,(R Z4824 u78 78),Z1192,Z1192⟩,⟨(R (R u106 Z2186 106) u108 108),Z5571,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u57 Z3010 57),(R Z6642 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4305,(R (R Z7642 u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R u96 Z1431 96),(R Z5206 u87 87),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5798,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3337,(R (R Z6838 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4533 u103 103),(R (R (R (R Z7847 u47 47) u64 64) u108 108) u128 128),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u106 Z1746 106),(R Z5323 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2710,Z6006,Z2710,Z2710⟩,⟨Z3591,(R Z7006 u47 47),Z3591,Z3591⟩⟩,⟨⟨(R Z966 u87 87),Z4702,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1968,(R (R Z5460 u91 91) u103 103),Z1968,Z1968⟩,⟨Z2875,(R Z6310 u94 94),Z2875,Z2875⟩,⟨Z3787,(R Z7192 u94 94),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R Z7260 u108 108),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),(R (R (R Z4773 u78 78) u87 87) u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2039,(R Z5493 u91 91),Z2039,Z2039⟩,⟨(R u57 Z2921 57),(R Z6410 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4200 u87 87),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R u121 Z1280 121),(R (R Z4858 u78 78) u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2239 u108 108),Z5674,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3087,(R (R (R Z6708 u47 47) u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u106 Z476 106),(R Z4356 u91 91),(R (R Z7722 u64 64) u128 128),(R u106 Z476 106)⟩,⟨(R Z1498 u94 94),(R Z5230 u87 87),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2613,(R Z5833 u109 109),Z2613,Z2613⟩,⟨Z3418,Z6902,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z711 15),Z4617,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1816 u103 103),(R Z5372 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2739 117),Z6122,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3651,(R Z7058 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3882,(R Z7297 u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1103 86),(R Z4792 u78 78),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2076,Z5523,Z2076,Z2076⟩,⟨(R u121 Z2940 121),(R (R Z6490 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z281,(R Z4242 u87 87),(R (R Z7538 u64 64) u128 128),Z281⟩,⟨Z1334,(R Z4883 u78 78),Z1334,Z1334⟩,⟨(R u106 Z2386 106),Z5702,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6749,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4397,(R (R Z7781 u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1571,(R (R Z5285 u87 87) u109 109),Z1571,Z1571⟩,⟨Z2667,Z5854,Z2667,Z2667⟩,⟨Z3493,Z6934,Z3493,Z3493⟩⟩,⟨⟨(R u96 Z803 96),Z4649,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u68 Z1857 68),Z5409,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2758 53),Z6210,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3721,(R (R Z7106 u64 64) u128 128),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z3988 u78 78),(R (R Z7359 u47 47) u94 94),(R u4 Z145 4)⟩,⟨Z1134,(R (R Z4810 u78 78) u91 91),Z1134,Z1134⟩,⟨(R u121 Z2123 121),Z5556,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2976 121),(R Z6562 u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4286,(R Z7601 u46 46),(R u4 Z351 4)⟩,⟨Z1365,(R Z4899 u78 78),Z1365,Z1365⟩,⟨Z2484,(R Z5736 u103 103),Z2484,Z2484⟩,⟨Z3256,(R Z6790 u47 47),Z3256,Z3256⟩⟩,⟨⟨Z599,Z4493,Z7821,Z599⟩,⟨(R u1 Z1663 1),(R Z5306 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2694,Z5871,Z2694,Z2694⟩,⟨Z3566,(R Z6982 u94 94),Z3566,Z3566⟩⟩,⟨⟨Z899,Z4686,Z899,Z899⟩,⟨Z1947,(R Z5429 u91 91),Z1947,Z1947⟩,⟨(R u53 Z2810 53),(R Z6273 u108 108),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3758,(R (R Z7162 u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4034 u78 78),(R Z7413 u94 94),(R u68 Z163 68)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R (R Z4841 u78 78) u109 109),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2191,Z5575,Z2191,Z2191⟩,⟨(R u57 Z3014 57),(R Z6654 u108 108),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4314 u91 91),(R (R Z7666 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R u96 Z1439 96),(R (R (R Z5211 u87 87) u91 91) u103 103),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2574,Z5807,Z2574,Z2574⟩,⟨Z3352,(R Z6853 u47 47),Z3352,Z3352⟩⟩,⟨⟨Z654,(R Z4540 u103 103),(R (R (R Z7852 u47 47) u64 64) u128 128),Z654⟩,⟨(R u106 Z1755 106),(R Z5329 u103 103),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2716,(R (R Z6026 u64 64) u128 128),Z2716,Z2716⟩,⟨Z3596,Z7020,Z3596,Z3596⟩⟩,⟨⟨Z970,Z4713,Z970,Z970⟩,⟨Z1973,(R Z5475 u91 91),Z1973,Z1973⟩,⟨(R Z2883 u64 64),(R Z6330 u108 108),(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3797,(R Z7198 u46 46),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R (R Z7271 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z1016 68),(R (R Z4778 u78 78) u87 87),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2046,(R Z5497 u91 91),Z2046,Z2046⟩,⟨(R u57 Z2928 57),Z6426,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4217 u87 87),Z7495,(R u65 Z213 65)⟩,⟨Z1294,(R Z4871 u78 78),Z1294,Z1294⟩,⟨Z2259,Z5678,Z2259,Z2259⟩,⟨(R (R Z3101 u108 108) u128 128),Z6719,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z499 15),(R Z4360 u91 91),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u15 Z499 15)⟩,⟨Z1510,(R Z5234 u87 87),Z1510,Z1510⟩,⟨Z2639,Z5839,Z2639,Z2639⟩,⟨Z3425,Z6911,Z3425,Z3425⟩⟩,⟨⟨(R u15 Z719 15),(R Z4625 u109 109),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1825 4),(R Z5393 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2743 117),Z6140,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3675,(R (R Z7067 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3886,(R Z7304 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1115 86),(R Z4796 u78 78),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R Z2080 u103 103),Z5527,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u121 Z2944 121),Z6506,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4249 u87 87),Z7567,(R (R Z328 u79 79) u87 87)⟩,⟨Z1338,(R Z4887 u78 78),Z1338,Z1338⟩,⟨Z2433,Z5706,Z2433,Z2433⟩,⟨(R Z3183 u46 46),Z6768,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z560 4),Z4410,(R (R (R Z7795 u47 47) u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R Z5291 u87 87) u109 109),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2673,Z5859,Z2673,Z2673⟩,⟨Z3536,(R Z6942 u46 46),Z3536,Z3536⟩⟩,⟨⟨(R u1 Z814 1),Z4664,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z5413,Z1871,Z1871⟩,⟨(R u117 Z2781 117),Z6226,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3726,(R Z7118 u94 94),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4004 u78 78),(R Z7367 u47 47),(R u4 Z149 4)⟩,⟨Z1146,(R (R Z4815 u78 78) u103 103),Z1146,Z1146⟩,⟨(R u106 Z2171 106),(R Z5562 u109 109),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6591 u47 47),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4294,(R (R Z7622 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1396,(R Z4903 u78 78),Z1396,Z1396⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z5748 u103 103),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨(R Z3260 u128 128),(R (R Z6805 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u15 Z611 15),Z4502,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u15 Z611 15)⟩,⟨(R u65 Z1700 65),(R Z5310 u87 87),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2699,Z5962,Z2699,Z2699⟩,⟨Z3575,(R (R Z6991 u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨Z914,Z4693,Z914,Z914⟩,⟨Z1957,(R Z5448 u91 91),Z1957,Z1957⟩,⟨(R u53 Z2820 53),(R Z6284 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3775,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4040 u78 78),(R (R Z7433 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R u86 Z1224 86),(R Z4845 u78 78),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R Z2214 u47 47),Z5581,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z3028 121),(R (R Z6669 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4326 u91 91) u103 103),(R (R (R Z7681 u64 64) u108 108) u128 128),(R u65 Z422 65)⟩,⟨Z1450,(R (R Z5216 u87 87) u91 91),Z1450,Z1450⟩,⟨Z2583,Z5813,Z2583,Z2583⟩,⟨Z3359,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z660,(R Z4549 u103 103),Z660,Z660⟩,⟨Z1773,Z5336,Z1773,Z1773⟩,⟨(R u53 Z2722 53),(R Z6062 u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3603,(R (R (R Z7030 u64 64) u108 108) u128 128),Z3603,Z3603⟩⟩,⟨⟨(R u4 Z980 4),Z4719,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1990,(R Z5479 u91 91),Z1990,Z1990⟩,⟨Z2904,(R (R Z6346 u64 64) u128 128),Z2904,Z2904⟩,⟨Z3823,Z7215,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R (R Z7237 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R u4 Z989 4),Z4726,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2030,(R (R Z5485 u91 91) u109 109),Z2030,Z2030⟩,⟨(R Z2910 u128 128),Z6370,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4189 u87 87),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u68 Z172 68)⟩,⟨(R u57 Z1242 57),(R (R (R Z4851 u78 78) u103 103) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2232,Z5586,Z2232,Z2232⟩,⟨Z3052,(R Z6682 u108 108),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z431 65),(R Z4345 u91 91),(R (R Z7693 u46 46) u94 94),(R u65 Z431 65)⟩,⟨Z1472,(R (R Z5221 u87 87) u91 91),Z1472,Z1472⟩,⟨Z2601,(R Z5820 u109 109),Z2601,Z2601⟩,⟨Z3378,Z6888,Z3378,Z3378⟩⟩,⟨⟨(R Z675 u46 46),Z4597,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1789,Z5360,Z1789,Z1789⟩,⟨(R u53 Z2729 53),Z6102,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3637,(R (R Z7036 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R (R Z7287 u46 46) u47 47),(R u65 Z29 65)⟩,⟨(R u53 Z1039 53),(R (R Z4783 u78 78) u87 87),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2056,(R Z5503 u91 91),Z2056,Z2056⟩,⟨(R u121 Z2933 121),Z6450,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z228,(R Z4226 u87 87),Z7513,Z228⟩,⟨Z1310,(R (R Z4876 u78 78) u109 109),Z1310,Z1310⟩,⟨Z2313,(R Z5686 u109 109),Z2313,Z2313⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6732,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4366 u91 91),(R (R (R Z7753 u64 64) u94 94) u128 128),(R (R Z540 u79 79) u91 91)⟩,⟨Z1564,(R (R Z5264 u87 87) u103 103),Z1564,Z1564⟩,⟨Z2659,Z5847,Z2659,Z2659⟩,⟨Z3465,Z6919,Z3465,Z3465⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4635 u109 109),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u4 Z1834 4),Z5400,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2750 117),Z6162,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3684,(R (R Z7081 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3963,Z7334,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1125 86),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u57 Z2097 57),(R (R Z5534 u103 103) u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2950 57),(R Z6534 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4265,(R Z7584 u46 46),(R u4 Z335 4)⟩,⟨Z1347,(R Z4892 u78 78),Z1347,Z1347⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z5724 u103 103),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3211,Z6777,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z574 68),(R Z4469 u103 103),Z7806,(R u68 Z574 68)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5298 u87 87),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2680,Z5864,Z2680,Z2680⟩,⟨Z3543,(R (R Z6958 u64 64) u128 128),Z3543,Z3543⟩⟩,⟨⟨(R u65 Z851 65),Z4678,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1907 117),(R Z5419 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6236,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,⟨Z3733,(R (R Z7133 u46 46) u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4019 u78 78) u109 109),(R (R (R Z7391 u64 64) u108 108) u128 128),(R u4 Z154 4)⟩,⟨Z1155,(R Z4821 u78 78),Z1155,Z1155⟩,⟨(R (R u106 Z2183 106) u108 108),Z5568,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u57 Z3001 57),(R (R Z6626 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4302,(R (R Z7632 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R Z1415 u32 32),(R Z5201 u87 87),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5793 u109 109),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3325,(R (R Z6828 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4526 u103 103),(R (R (R Z7841 u47 47) u64 64) u128 128),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1736 u42 42),(R Z5320 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2706,Z5986,Z2706,Z2706⟩,⟨Z3585,(R (R (R Z7000 u64 64) u94 94) u128 128),Z3585,Z3585⟩⟩,⟨⟨Z935,Z4699,Z935,Z935⟩,⟨Z1965,(R (R (R Z5456 u91 91) u103 103) u109 109),Z1965,Z1965⟩,⟨(R u117 Z2843 117),Z6298,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3783,(R Z7184 u46 46),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3837,(R Z7248 u94 94),(R u1 Z12 1)⟩,⟨(R u68 Z1004 68),(R (R (R Z4769 u78 78) u87 87) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2035,(R Z5490 u91 91),Z2035,Z2035⟩,⟨(R u57 Z2917 57),(R (R Z6398 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4197 u87 87),(R (R Z7478 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R u121 Z1270 121),(R (R Z4855 u78 78) u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2236 u108 108),(R Z5661 u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3073 u64 64),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4353 u91 91),(R Z7715 u47 47),(R Z462 u42 42)⟩,⟨(R Z1495 u94 94),(R (R Z5227 u87 87) u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2609,(R Z5830 u109 109),Z2609,Z2609⟩,⟨Z3413,Z6899,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z707 15),Z4609,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1813 u103 103),(R Z5369 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2736 53),Z6114,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3644,(R Z7048 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3879,(R (R Z7292 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4788 u78 78) u103 103),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2071,(R Z5507 u91 91),Z2071,Z2071⟩,⟨(R u121 Z2937 121),Z6470,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4234 u87 87),(R Z7522 u94 94),(R u86 Z264 86)⟩,⟨Z1317,(R (R Z4880 u78 78) u109 109),Z1317,Z1317⟩,⟨(R Z2320 u46 46),Z5698,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6739,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4386,(R (R (R (R Z7765 u46 46) u64 64) u94 94) u128 128),(R (R Z545 u79 79) u91 91)⟩,⟨Z1568,(R Z5282 u87 87),Z1568,Z1568⟩,⟨Z2663,Z5851,Z2663,Z2663⟩,⟨Z3472,(R Z6929 u47 47),Z3472,Z3472⟩⟩,⟨⟨(R u15 Z762 15),(R Z4642 u109 109),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u68 Z1848 68),Z5405,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2754 53),Z6182,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3696,(R (R Z7094 u64 64) u128 128),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z3981 u78 78) u87 87),(R Z7353 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1130,(R (R Z4807 u78 78) u91 91),Z1130,Z1130⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5539 u103 103),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2973 121),(R (R Z6550 u94 94) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4277,(R (R Z7593 u46 46) u94 94),(R u4 Z345 4)⟩,⟨Z1361,(R Z4896 u78 78),Z1361,Z1361⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z5731 u103 103) u109 109),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6784,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4482 u109 109),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5303 u87 87),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2690,Z5868,Z2690,Z2690⟩,⟨Z3550,(R (R Z6970 u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R Z890 u22 22),Z4683,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1931,(R Z5425 u91 91),Z1931,Z1931⟩,⟨(R u53 Z2807 53),Z6266,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3739,(R (R Z7144 u64 64) u128 128),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4028 u78 78),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4825 u78 78),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u106 Z2187 106),Z5572,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z3011 57),Z6646,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z384,Z4306,(R (R Z7648 u46 46) u94 94),Z384⟩,⟨(R u96 Z1432 96),(R Z5207 u87 87),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5799,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3339,(R Z6839 u94 94),Z3339,Z3339⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4534 u103 103),(R (R (R Z7848 u64 64) u108 108) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨(R u106 Z1749 106),(R Z5324 u91 91),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2713,(R Z6010 u108 108),Z2713,Z2713⟩,⟨Z3593,(R (R Z7008 u64 64) u128 128),Z3593,Z3593⟩⟩,⟨⟨(R Z967 u91 91),Z4704,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1969,(R (R Z5461 u91 91) u103 103),Z1969,Z1969⟩,⟨Z2878,Z6318,Z2878,Z2878⟩,⟨Z3789,Z7193,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R Z7261 u46 46),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),(R (R Z4775 u78 78) u87 87),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2040,(R Z5494 u91 91),Z2040,Z2040⟩,⟨(R u57 Z2922 57),Z6414,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4206 u87 87),(R Z7486 u47 47),(R u65 Z207 65)⟩,⟨(R Z1282 u91 91),(R (R Z4868 u78 78) u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2240 u108 108),Z5675,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3093,(R (R Z6710 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u106 Z482 106),(R Z4357 u91 91),(R (R Z7724 u47 47) u108 108),(R u106 Z482 106)⟩,⟨Z1499,(R Z5231 u87 87),Z1499,Z1499⟩,⟨Z2623,(R Z5834 u109 109),Z2623,Z2623⟩,⟨Z3420,Z6904,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z713 15),Z4618,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1817 u103 103),Z5386,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2740 117),Z6126,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3671,Z7059,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3883,Z7298,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1105 86),(R Z4793 u78 78),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z2077 u103 103),(R Z5524 u109 109),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u121 Z2941 121),(R (R Z6492 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4245 u87 87),(R (R Z7556 u64 64) u128 128),(R u15 Z290 15)⟩,⟨(R Z1335 u94 94),(R Z4884 u78 78),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2388,Z5703,Z2388,Z2388⟩,⟨(R Z3180 u64 64),(R Z6754 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4398,(R (R Z7786 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R u15 Z1572 15),(R (R Z5286 u87 87) u109 109),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2668,Z5855,Z2668,Z2668⟩,⟨Z3495,(R Z6936 u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u96 Z804 96),Z4653,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1860 68),Z5410,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2759 53),(R Z6214 u108 108),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3722,Z7109,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z3992 u78 78) u91 91),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u4 Z146 4)⟩,⟨Z1135,(R (R Z4811 u78 78) u91 91),Z1135,Z1135⟩,⟨(R u121 Z2125 121),Z5557,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2977 121),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4289,(R Z7602 u47 47),(R u4 Z352 4)⟩,⟨Z1366,(R Z4900 u78 78),Z1366,Z1366⟩,⟨Z2489,(R Z5743 u103 103),Z2489,Z2489⟩,⟨Z3257,(R (R Z6792 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R u15 Z602 15),Z4494,(R (R Z7822 u64 64) u128 128),(R u15 Z602 15)⟩,⟨(R u65 Z1689 65),(R Z5307 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2695,Z5872,Z2695,Z2695⟩,⟨Z3568,(R Z6988 u46 46),Z3568,Z3568⟩⟩,⟨⟨(R u86 Z901 86),Z4689,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R Z1948 u46 46),(R Z5430 u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2817 53),(R Z6274 u108 108),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3759,(R (R (R Z7166 u64 64) u108 108) u128 128),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4037 u78 78),Z7421,(R u68 Z164 68)⟩,⟨(R u86 Z1221 86),(R Z4842 u78 78),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2198,Z5576,Z2198,Z2198⟩,⟨(R u57 Z3015 57),(R Z6658 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4316 u91 91),(R (R Z7672 u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R Z1444 u91 91),(R (R Z5213 u87 87) u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2576,Z5809,Z2576,Z2576⟩,⟨Z3353,(R (R Z6855 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z655,(R Z4541 u103 103),Z655,Z655⟩,⟨Z1761,(R Z5332 u109 109),Z1761,Z1761⟩,⟨Z2717,Z6030,Z2717,Z2717⟩,⟨Z3599,(R (R Z7021 u64 64) u128 128),Z3599,Z3599⟩⟩,⟨⟨(R u4 Z973 4),Z4714,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1974,(R Z5476 u91 91),Z1974,Z1974⟩,⟨Z2895,(R Z6334 u46 46),Z2895,Z2895⟩,⟨Z3801,(R Z7199 u47 47),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R (R Z7277 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1018,(R (R Z4779 u78 78) u87 87),Z1018,Z1018⟩,⟨Z2047,(R Z5498 u91 91),Z2047,Z2047⟩,⟨(R u57 Z2929 57),(R Z6430 u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4218 u87 87),(R (R Z7500 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1299,(R Z4872 u78 78),Z1299,Z1299⟩,⟨(R Z2264 u42 42),Z5679,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3102 u108 108),Z6722,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4361 u91 91),(R (R Z7732 u64 64) u128 128),(R u15 Z500 15)⟩,⟨Z1519,(R Z5249 u87 87),Z1519,Z1519⟩,⟨Z2645,Z5840,Z2645,Z2645⟩,⟨Z3428,(R Z6913 u46 46),Z3428,Z3428⟩⟩,⟨⟨(R u15 Z722 15),(R Z4626 u109 109),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1827 4),(R Z5394 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2744 117),Z6142,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3677,(R Z7072 u94 94),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3930 u103 103),(R (R Z7306 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1118 86),(R Z4797 u78 78),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z2081 u103 103),Z5528,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2945 121),Z6510,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4250 u87 87),(R Z7575 u47 47),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1339 u94 94),(R Z4888 u78 78),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2448 u103 103) u109 109),Z5707,(R (R Z2448 u103 103) u109 109),(R (R Z2448 u103 103) u109 109)⟩,⟨(R Z3205 u128 128),(R Z6769 u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4411,(R (R Z7796 u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R u96 Z1637 96),(R Z5294 u87 87),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2674,Z5860,Z2674,Z2674⟩,⟨Z3538,(R Z6943 u47 47),Z3538,Z3538⟩⟩,⟨⟨(R u65 Z840 65),Z4666,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1874 53),Z5414,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2782 117),(R (R Z6229 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3727,Z7119,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4008 u78 78) u103 103),(R (R Z7369 u64 64) u128 128),(R u4 Z150 4)⟩,⟨Z1150,(R Z4817 u78 78),Z1150,Z1150⟩,⟨(R u106 Z2179 106),(R Z5563 u109 109),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2981 121),(R Z6592 u47 47),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4296,(R (R Z7624 u47 47) u108 108),(R u68 Z366 68)⟩,⟨Z1398,(R (R Z5193 u87 87) u91 91),Z1398,Z1398⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z5749 u103 103),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨(R Z3261 u128 128),Z6809,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u15 Z613 15),Z4505,(R (R Z7832 u64 64) u128 128),(R u15 Z613 15)⟩,⟨Z1706,(R Z5311 u87 87),Z1706,Z1706⟩,⟨Z2700,Z5966,Z2700,Z2700⟩,⟨Z3577,(R Z6992 u94 94),Z3577,Z3577⟩⟩,⟨⟨Z917,Z4694,Z917,Z917⟩,⟨Z1959,(R Z5450 u91 91),Z1959,Z1959⟩,⟨(R u53 Z2821 53),Z6286,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3776,(R (R Z7172 u64 64) u128 128),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4041 u78 78),(R (R Z7443 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u96 Z1226 96),(R Z4846 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2215 u47 47),Z5582,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3036 121),(R (R Z6670 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4333 u91 91),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1455,(R (R Z5217 u87 87) u91 91),Z1455,Z1455⟩,⟨Z2584,Z5814,Z2584,Z2584⟩,⟨Z3372,(R (R (R Z6882 u47 47) u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z663,(R Z4550 u103 103),Z663,Z663⟩,⟨Z1777,Z5337,Z1777,Z1777⟩,⟨(R u53 Z2724 53),Z6078,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3613,(R (R Z7031 u46 46) u47 47),Z3613,Z3613⟩⟩,⟨⟨(R u4 Z982 4),Z4721,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1998 u47 47),(R (R Z5481 u91 91) u109 109),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z2906 u128 128),(R (R Z6348 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩,⟨Z3826,(R Z7217 u94 94),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3831,(R Z7238 u94 94),(R u1 Z8 1)⟩,⟨(R u4 Z990 4),Z4729,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2032,(R (R Z5486 u91 91) u109 109),Z2032,Z2032⟩,⟨(R Z2911 u128 128),Z6374,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4190 u87 87),(R Z7458 u47 47),(R u68 Z173 68)⟩,⟨(R u57 Z1248 57),(R (R Z4852 u78 78) u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2233,(R Z5654 u103 103),Z2233,Z2233⟩,⟨Z3066,(R (R (R Z6686 u64 64) u108 108) u128 128),Z3066,Z3066⟩⟩,⟨⟨Z436,(R Z4346 u91 91),(R (R (R Z7696 u64 64) u94 94) u128 128),Z436⟩,⟨Z1473,(R Z5223 u87 87),Z1473,Z1473⟩,⟨Z2602,(R Z5824 u109 109),Z2602,Z2602⟩,⟨Z3380,Z6892,Z3380,Z3380⟩⟩,⟨⟨(R Z676 u46 46),Z4604,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1790,Z5361,Z1790,Z1790⟩,⟨(R u53 Z2731 53),Z6106,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3639,Z7038,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3876,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u53 Z1043 53),(R (R Z4784 u78 78) u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2067,(R Z5504 u91 91),Z2067,Z2067⟩,⟨(R u121 Z2934 121),(R Z6454 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4229 u87 87),(R Z7518 u46 46),(R Z249 u22 22)⟩,⟨Z1312,(R (R Z4877 u78 78) u109 109),Z1312,Z1312⟩,⟨(R (R Z2316 u46 46) u47 47),Z5689,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6734,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4368 u91 91),(R (R Z7755 u46 46) u94 94),(R Z541 u79 79)⟩,⟨(R u15 Z1565 15),(R (R Z5265 u87 87) u103 103),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2660,Z5848,Z2660,Z2660⟩,⟨Z3467,Z6923,Z3467,Z3467⟩⟩,⟨⟨Z758,(R Z4637 u109 109),Z758,Z758⟩,⟨(R u4 Z1836 4),Z5401,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2751 117),Z6170,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3686,Z7086,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3966,(R (R Z7342 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R u86 Z1126 86) u94 94),(R (R Z4804 u78 78) u91 91),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u57 Z2099 57),(R Z5535 u103 103),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2951 57),(R Z6538 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4266,Z7586,(R u4 Z339 4)⟩,⟨Z1349,(R Z4893 u78 78),Z1349,Z1349⟩,⟨(R (R (R Z2453 u79 79) u103 103) u109 109),(R (R Z5728 u103 103) u109 109),(R (R (R Z2453 u79 79) u103 103) u109 109),(R (R (R Z2453 u79 79) u103 103) u109 109)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z6778 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4470 u103 103),(R (R Z7807 u64 64) u128 128),(R u68 Z577 68)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5299 u87 87),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2681,Z5865,Z2681,Z2681⟩,⟨Z3546,Z6962,Z3546,Z3546⟩⟩,⟨⟨Z864,Z4680,Z864,Z864⟩,⟨(R (R Z1919 u103 103) u109 109),(R (R Z5420 u91 91) u103 103),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u117 Z2787 117),Z6250,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3735,(R Z7135 u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4020 u78 78) u109 109),(R (R Z7392 u46 46) u47 47),(R u4 Z155 4)⟩,⟨Z1182,(R Z4822 u78 78),Z1182,Z1182⟩,⟨(R (R u106 Z2184 106) u108 108),Z5569,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u57 Z3002 57),Z6630,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4303,(R Z7639 u46 46),(R u68 Z377 68)⟩,⟨(R Z1419 u32 32),(R Z5204 u87 87),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5794 u109 109),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3331,(R Z6829 u94 94),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4529 u103 103),(R (R Z7842 u64 64) u128 128),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u106 Z1743 106),(R Z5321 u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2707,(R Z5990 u94 94),Z2707,Z2707⟩,⟨Z3586,Z7001,Z3586,Z3586⟩⟩,⟨⟨Z940,Z4700,Z940,Z940⟩,⟨Z1966,(R (R Z5457 u91 91) u103 103),Z1966,Z1966⟩,⟨(R (R Z2857 u87 87) u103 103),Z6302,(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩,⟨Z3784,(R Z7185 u47 47),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3839,(R (R Z7254 u47 47) u94 94),(R u1 Z14 1)⟩,⟨(R u68 Z1006 68),(R (R Z4770 u78 78) u87 87),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2036,(R Z5491 u91 91),Z2036,Z2036⟩,⟨(R u57 Z2918 57),Z6402,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4198 u87 87),(R (R (R Z7482 u64 64) u108 108) u128 128),(R u1 Z180 1)⟩,⟨(R u121 Z1271 121),(R (R Z4856 u78 78) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2237 u108 108),(R Z5662 u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3074 u64 64),(R (R (R Z6700 u46 46) u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4354 u91 91),(R (R Z7717 u64 64) u128 128),(R Z464 u42 42)⟩,⟨(R Z1496 u94 94),(R Z5228 u87 87),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2610,(R Z5831 u109 109),Z2610,Z2610⟩,⟨Z3415,(R (R Z6900 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z708 15),Z4610,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1814 u103 103),(R Z5370 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2737 117),Z6116,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3645,(R (R Z7052 u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,Z7294,(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),(R Z4790 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2072,(R Z5508 u91 91),Z2072,Z2072⟩,⟨(R u121 Z2938 121),(R Z6474 u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4238 u87 87),(R (R Z7527 u46 46) u94 94),(R u86 Z270 86)⟩,⟨Z1322,(R (R Z4881 u78 78) u109 109),Z1322,Z1322⟩,⟨(R Z2321 u47 47),Z5699,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6746,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z546,(R Z4390 u109 109),(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),Z546⟩,⟨(R u15 Z1569 15),(R Z5283 u87 87),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2665,Z5852,Z2665,Z2665⟩,⟨Z3489,(R (R Z6931 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z765 15),(R Z4643 u109 109),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u68 Z1851 68),Z5407,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2755 53),Z6190,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3718,Z7098,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z3982 u78 78) u87 87),(R Z7356 u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1131,(R (R Z4808 u78 78) u91 91),Z1131,Z1131⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5540 u103 103),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2974 121),(R (R Z6558 u47 47) u94 94),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4278,(R Z7595 u94 94),(R u4 Z346 4)⟩,⟨Z1363,(R Z4897 u78 78),Z1363,Z1363⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z5734 u103 103),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R Z3237 u47 47),Z6787,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u68 Z589 68),Z4489,(R (R Z7817 u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5304 u87 87),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2692,Z5869,Z2692,Z2692⟩,⟨Z3563,Z6975,Z3563,Z3563⟩⟩,⟨⟨(R u86 Z895 86),Z4684,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1937,(R Z5427 u91 91),Z1937,Z1937⟩,⟨(R u53 Z2808 53),Z6270,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3741,(R (R Z7151 u64 64) u128 128),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4029 u78 78),(R (R Z7397 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R Z1207 u32 32),(R (R Z4838 u78 78) u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R u106 Z2188 106) u108 108),Z5573,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u57 Z3012 57),(R (R Z6650 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z387,Z4309,(R (R (R Z7651 u64 64) u94 94) u128 128),Z387⟩,⟨(R u96 Z1433 96),(R (R Z5208 u87 87) u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5802,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3341,(R (R Z6844 u46 46) u94 94),Z3341,Z3341⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4537 u103 103),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R (R Z651 u79 79) u109 109)⟩,⟨Z1750,(R Z5326 u91 91),Z1750,Z1750⟩,⟨Z2714,(R Z6018 u47 47),Z2714,Z2714⟩,⟨Z3594,(R Z7013 u47 47),Z3594,Z3594⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),Z4705,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1970,(R (R Z5462 u91 91) u103 103),Z1970,Z1970⟩,⟨(R Z2880 u64 64),Z6322,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3791,Z7196,Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R Z7262 u47 47),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z4776 u78 78) u87 87) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2042,(R Z5495 u91 91),Z2042,Z2042⟩,⟨(R u57 Z2926 57),Z6418,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4209 u87 87) u103 103),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1288,(R Z4869 u78 78),Z1288,Z1288⟩,⟨Z2247,Z5676,Z2247,Z2247⟩,⟨(R (R Z3099 u108 108) u128 128),Z6716,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4358 u91 91),(R (R (R Z7726 u64 64) u108 108) u128 128),(R Z487 u78 78)⟩,⟨Z1506,(R Z5232 u87 87),Z1506,Z1506⟩,⟨Z2634,(R Z5835 u109 109),Z2634,Z2634⟩,⟨Z3422,(R Z6907 u94 94),Z3422,Z3422⟩⟩,⟨⟨(R u15 Z716 15),Z4620,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1818,Z5387,Z1818,Z1818⟩,⟨(R u117 Z2741 117),(R Z6130 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3672,(R Z7065 u47 47),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3884,Z7301,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1108 86),(R Z4794 u78 78),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2078 u103 103),Z5525,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2942 121),(R Z6494 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4246 u87 87),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u15 Z301 15)⟩,⟨(R Z1336 u94 94),(R Z4885 u78 78),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u106 Z2391 106),Z5704,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6761 u47 47),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4406,(R (R (R Z7790 u64 64) u108 108) u128 128),(R u4 Z555 4)⟩,⟨(R u15 Z1573 15),(R (R Z5288 u87 87) u109 109),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2671,Z5856,Z2671,Z2671⟩,⟨Z3501,Z6937,Z3501,Z3501⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4658,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1863 68),Z5411,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2761 53),(R Z6218 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3724,(R Z7114 u46 46),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z3996 u78 78),Z7364,(R u4 Z147 4)⟩,⟨Z1137,(R (R Z4812 u78 78) u91 91),Z1137,Z1137⟩,⟨(R u106 Z2167 106),(R Z5559 u109 109),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4290,(R (R Z7604 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1367,(R Z4901 u78 78),Z1367,Z1367⟩,⟨Z2495,(R Z5745 u103 103),Z2495,Z2495⟩,⟨(R Z3258 u128 128),(R Z6796 u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u15 Z603 15),Z4498,(R Z7825 u108 108),(R u15 Z603 15)⟩,⟨(R u65 Z1692 65),(R Z5308 u87 87),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2696,Z5954,Z2696,Z2696⟩,⟨Z3570,(R Z6989 u47 47),Z3570,Z3570⟩⟩,⟨⟨(R u86 Z903 86),Z4690,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z1949 u46 46),(R Z5445 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2818 53),(R Z6280 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3762,(R (R Z7167 u46 46) u47 47),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4038 u78 78),(R (R Z7422 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z4843 u78 78),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R Z2210 u47 47),Z5577,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3026 121),(R Z6662 u47 47),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4321 u91 91),(R (R Z7677 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1447,(R (R (R Z5214 u87 87) u91 91) u109 109),Z1447,Z1447⟩,⟨Z2581,Z5811,Z2581,Z2581⟩,⟨Z3355,(R (R Z6873 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z657,(R Z4545 u103 103),Z657,Z657⟩,⟨Z1765,Z5333,Z1765,Z1765⟩,⟨Z2718,Z6042,Z2718,Z2718⟩,⟨Z3601,(R (R Z7026 u64 64) u128 128),Z3601,Z3601⟩⟩,⟨⟨(R u4 Z976 4),Z4717,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1975,(R Z5477 u91 91),Z1975,Z1975⟩,⟨Z2897,(R Z6340 u47 47),Z2897,Z2897⟩,⟨Z3803,(R (R Z7201 u64 64) u128 128),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R (R Z7282 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1023,(R (R Z4780 u78 78) u87 87),Z1023,Z1023⟩,⟨Z2050,(R Z5499 u91 91),Z2050,Z2050⟩,⟨(R u121 Z2930 121),Z6442,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4220 u87 87),Z7501,(R u65 Z218 65)⟩,⟨Z1300,(R Z4873 u78 78),Z1300,Z1300⟩,⟨(R Z2266 u42 42),(R Z5683 u109 109),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6725,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z505 15),(R Z4362 u91 91),(R (R Z7738 u47 47) u94 94),(R u15 Z505 15)⟩,⟨(R (R Z1521 u22 22) u32 32),(R Z5257 u87 87),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨Z2646,Z5843,Z2646,Z2646⟩,⟨Z3456,(R Z6914 u47 47),Z3456,Z3456⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4629 u109 109),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u4 Z1828 4),(R Z5395 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2745 117),Z6146,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3680,Z7073,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3938,(R (R Z7319 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1121 86),(R Z4798 u78 78),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2082,Z5529,Z2082,Z2082⟩,⟨Z2946,(R Z6514 u108 108),Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R Z4252 u87 87),Z7576,(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R Z1340 u94 94),(R Z4889 u78 78),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),(R Z5721 u103 103),(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,⟨(R (R Z3206 u94 94) u128 128),Z6770,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4413,(R Z7800 u47 47),(R u4 Z563 4)⟩,⟨(R u96 Z1638 96),(R Z5295 u87 87),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2675,Z5861,Z2675,Z2675⟩,⟨Z3539,(R (R Z6945 u64 64) u128 128),Z3539,Z3539⟩⟩,⟨⟨(R u65 Z843 65),Z4673,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1879 53),Z5415,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z6230 u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,⟨Z3729,(R Z7124 u46 46),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4013 u78 78),(R (R Z7376 u64 64) u128 128),(R u4 Z151 4)⟩,⟨Z1151,(R (R Z4818 u78 78) u109 109),Z1151,Z1151⟩,⟨(R u106 Z2180 106),(R Z5564 u109 109),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z6598 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4297,(R (R (R Z7626 u64 64) u108 108) u128 128),(R u68 Z367 68)⟩,⟨Z1403,(R Z5194 u87 87),Z1403,Z1403⟩,⟨(R (R Z2506 u108 108) u128 128),(R Z5750 u103 103),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3263,(R (R Z6817 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u15 Z615 15),Z4506,(R Z7835 u108 108),(R u15 Z615 15)⟩,⟨Z1712,(R Z5312 u87 87),Z1712,Z1712⟩,⟨Z2701,Z5970,Z2701,Z2701⟩,⟨Z3579,(R (R Z6997 u46 46) u94 94),Z3579,Z3579⟩⟩,⟨⟨Z924,Z4696,Z924,Z924⟩,⟨Z1961,(R Z5451 u91 91),Z1961,Z1961⟩,⟨(R u53 Z2822 53),(R (R Z6290 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3778,Z7173,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4043 u78 78),(R Z7444 u94 94),(R u68 Z169 68)⟩,⟨(R u96 Z1228 96),(R Z4847 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2226,Z5583,Z2226,Z2226⟩,⟨(R u121 Z3037 121),(R (R Z6672 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4334 u91 91),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1469,(R (R Z5218 u87 87) u91 91),Z1469,Z1469⟩,⟨Z2585,Z5815,Z2585,Z2585⟩,⟨Z3373,(R (R Z6883 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z664,(R Z4552 u103 103),Z664,Z664⟩,⟨Z1782,Z5339,Z1782,Z1782⟩,⟨(R u53 Z2725 53),(R Z6082 u108 108),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3620,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨(R u4 Z984 4),Z4722,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2001 u47 47),(R (R Z5482 u91 91) u109 109),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2907 u128 128),Z6350,(R Z2907 u128 128),(R Z2907 u128 128)⟩,⟨Z3827,(R Z7224 u47 47),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3832,(R Z7245 u47 47),(R u1 Z9 1)⟩,⟨(R u68 Z999 68),Z4730,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2033,(R (R Z5487 u91 91) u109 109),Z2033,Z2033⟩,⟨(R u57 Z2914 57),(R Z6382 u108 108),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4194 u87 87) u91 91),(R (R Z7460 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R u57 Z1250 57),(R (R Z4853 u78 78) u103 103),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2234,(R Z5659 u103 103),Z2234,Z2234⟩,⟨Z3068,(R (R (R Z6688 u64 64) u108 108) u128 128),Z3068,Z3068⟩⟩,⟨⟨Z440,(R Z4349 u91 91),(R (R Z7704 u64 64) u128 128),Z440⟩,⟨Z1485,(R (R Z5224 u87 87) u103 103),Z1485,Z1485⟩,⟨Z2607,(R Z5825 u109 109),Z2607,Z2607⟩,⟨Z3382,(R Z6897 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R Z677 u46 46),Z4605,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1799,Z5362,Z1799,Z1799⟩,⟨(R u53 Z2732 53),Z6108,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3641,(R Z7043 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R Z7290 u47 47),(R u65 Z31 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4785 u78 78),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2068,(R Z5505 u91 91),Z2068,Z2068⟩,⟨(R u121 Z2935 121),Z6458,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z250,(R Z4230 u87 87),Z7520,Z250⟩,⟨Z1313,(R (R Z4878 u78 78) u109 109),Z1313,Z1313⟩,⟨(R (R Z2318 u46 46) u47 47),Z5690,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6737,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4374,(R (R (R Z7758 u64 64) u94 94) u128 128),(R Z543 u91 91)⟩,⟨Z1566,(R (R Z5266 u87 87) u103 103),Z1566,Z1566⟩,⟨Z2661,Z5849,Z2661,Z2661⟩,⟨Z3470,Z6926,Z3470,Z3470⟩⟩,⟨⟨(R u15 Z759 15),(R Z4638 u109 109),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u4 Z1837 4),Z5403,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2752 117),Z6174,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3690,Z7087,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3967,(R Z7343 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R u86 Z1127 86) u94 94),(R (R (R Z4805 u78 78) u91 91) u109 109),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u57 Z2100 57),(R Z5537 u103 103),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2953 57),(R Z6542 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4269 u103 103),(R (R Z7587 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1352,(R Z4894 u78 78),Z1352,Z1352⟩,⟨Z2454,(R (R Z5729 u103 103) u109 109),Z2454,Z2454⟩,⟨(R Z3233 u64 64),Z6781,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4478,(R Z7810 u108 108),(R u68 Z580 68)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5300 u87 87),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2683,Z5866,Z2683,Z2683⟩,⟨Z3547,Z6963,Z3547,Z3547⟩⟩,⟨⟨Z879,Z4681,Z879,Z879⟩,⟨Z1924,(R (R Z5423 u91 91) u109 109),Z1924,Z1924⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6254 u94 94),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,⟨Z3737,(R (R (R Z7136 u64 64) u94 94) u128 128),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4024 u78 78),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1189,(R Z4823 u78 78),Z1189,Z1189⟩,⟨(R (R u106 Z2185 106) u108 108),Z5570,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u57 Z3003 57),(R Z6634 u108 108),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4304,Z7641,(R u68 Z378 68)⟩,⟨(R Z1420 u32 32),(R Z5205 u87 87),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5795 u109 109),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3335,(R Z6836 u47 47),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4530 u103 103),(R (R (R (R Z7845 u46 46) u64 64) u108 108) u128 128),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1744,(R Z5322 u91 91),Z1744,Z1744⟩,⟨Z2709,Z6002,Z2709,Z2709⟩,⟨Z3589,(R Z7005 u46 46),Z3589,Z3589⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z4701,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1967,(R (R Z5458 u91 91) u103 103),Z1967,Z1967⟩,⟨Z2859,Z6306,Z2859,Z2859⟩,⟨Z3786,(R (R Z7187 u64 64) u128 128),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3840,(R (R (R Z7256 u64 64) u94 94) u128 128),(R u1 Z16 1)⟩,⟨(R u68 Z1008 68),(R (R Z4772 u78 78) u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2038,(R Z5492 u91 91),Z2038,Z2038⟩,⟨(R u57 Z2920 57),Z6406,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4199 u87 87),(R (R Z7483 u46 46) u47 47),(R u65 Z202 65)⟩,⟨(R u121 Z1279 121),(R (R Z4857 u78 78) u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2238 u108 108),(R Z5672 u109 109),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3075 u64 64),(R (R (R Z6706 u47 47) u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4355 u91 91),(R Z7720 u47 47),(R Z466 u42 42)⟩,⟨(R Z1497 u94 94),(R Z5229 u87 87),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2611,(R Z5832 u109 109),Z2611,Z2611⟩,⟨Z3417,Z6901,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z710 15),Z4613,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1815,(R Z5371 u103 103),Z1815,Z1815⟩,⟨(R u117 Z2738 117),Z6118,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3647,Z7057,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z35,Z3881,Z7296,Z35⟩,⟨(R u117 Z1069 117),(R (R Z4791 u78 78) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2073,(R Z5521 u103 103),Z2073,Z2073⟩,⟨(R u121 Z2939 121),Z6486,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4241 u87 87),(R (R (R Z7530 u64 64) u94 94) u128 128),(R Z276 u78 78)⟩,⟨Z1328,(R (R Z4882 u78 78) u109 109),Z1328,Z1328⟩,⟨(R u106 Z2385 106),Z5700,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3158,(R (R Z6747 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z548 4),Z4394,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u4 Z548 4)⟩,⟨(R u15 Z1570 15),(R Z5284 u87 87),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2666,Z5853,Z2666,Z2666⟩,⟨Z3491,Z6933,Z3491,Z3491⟩⟩,⟨⟨(R Z784 u32 32),(R Z4646 u109 109),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1854 68),Z5408,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2756 53),(R Z6194 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3719,(R Z7103 u46 46),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z3984 u78 78) u87 87),(R (R Z7358 u46 46) u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1132,(R (R Z4809 u78 78) u91 91),Z1132,Z1132⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5555,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z6560 u47 47) u94 94),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4281 u109 109),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u4 Z347 4)⟩,⟨Z1364,(R Z4898 u78 78),Z1364,Z1364⟩,⟨Z2482,(R Z5735 u103 103),Z2482,Z2482⟩,⟨Z3255,(R Z6789 u46 46),Z3255,Z3255⟩⟩,⟨⟨(R Z595 u108 108),Z4490,(R Z7818 u108 108),(R Z595 u108 108)⟩,⟨Z1659,(R Z5305 u87 87),Z1659,Z1659⟩,⟨Z2693,Z5870,Z2693,Z2693⟩,⟨Z3564,(R (R Z6981 u64 64) u128 128),Z3564,Z3564⟩⟩,⟨⟨(R u86 Z897 86),Z4685,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1945 u46 46),(R Z5428 u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2809 53),Z6272,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3756,(R (R Z7157 u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4032 u78 78),(R (R Z7410 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z4840 u78 78),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2189,Z5574,Z2189,Z2189⟩,⟨(R u57 Z3013 57),(R (R Z6652 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4310,(R (R Z7659 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R u96 Z1438 96),(R (R Z5210 u87 87) u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2560,Z5804,Z2560,Z2560⟩,⟨Z3351,(R (R (R Z6847 u64 64) u94 94) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z653,(R Z4538 u103 103),(R (R (R Z7851 u46 46) u64 64) u128 128),Z653⟩,⟨(R u106 Z1752 106),Z5328,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2715,Z6022,Z2715,Z2715⟩,⟨Z3595,(R (R Z7015 u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z4708,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1971,(R (R Z5473 u91 91) u109 109),Z1971,Z1971⟩,⟨(R Z2881 u64 64),Z6326,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3792,(R Z7197 u108 108),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R (R Z7264 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z1015 68),(R (R Z4777 u78 78) u87 87),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2044,(R Z5496 u91 91),Z2044,Z2044⟩,⟨(R u57 Z2927 57),Z6422,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4210 u87 87) u103 103),(R (R Z7488 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1293,(R Z4870 u78 78),Z1293,Z1293⟩,⟨Z2248,Z5677,Z2248,Z2248⟩,⟨(R Z3100 u128 128),Z6718,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z493,(R Z4359 u91 91),(R (R (R Z7729 u46 46) u64 64) u128 128),Z493⟩,⟨Z1507,(R Z5233 u87 87),Z1507,Z1507⟩,⟨Z2635,(R Z5837 u109 109),Z2635,Z2635⟩,⟨Z3424,Z6908,Z3424,Z3424⟩⟩,⟨⟨(R u15 Z717 15),(R Z4622 u109 109),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1822 4),(R Z5392 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2742 117),Z6138,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3674,Z7066,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3885,(R Z7303 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1114 86),(R Z4795 u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z2079 u103 103),Z5526,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2943 121),Z6498,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z304,(R Z4248 u87 87),(R (R Z7566 u64 64) u128 128),Z304⟩,⟨(R Z1337 u94 94),(R Z4886 u78 78),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2398 u78 78) u109 109),Z5705,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z6763 u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4409,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u4 Z557 4)⟩,⟨(R u96 Z1583 96),(R (R Z5290 u87 87) u109 109),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2672,Z5858,Z2672,Z2672⟩,⟨Z3505,Z6940,Z3505,Z3505⟩⟩,⟨⟨Z811,Z4662,Z811,Z811⟩,⟨(R Z1865 u108 108),Z5412,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u117 Z2780 117),(R Z6222 u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3725,(R (R Z7117 u64 64) u128 128),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4002 u78 78),(R Z7366 u46 46),(R u4 Z148 4)⟩,⟨Z1141,(R Z4814 u78 78),Z1141,Z1141⟩,⟨(R u106 Z2169 106),(R Z5561 u109 109),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2979 121),(R Z6582 u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4293,(R (R Z7617 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1394,(R Z4902 u78 78),Z1394,Z1394⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z5747 u103 103),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨(R Z3259 u128 128),Z6798,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z609,Z4501,(R (R (R Z7826 u64 64) u108 108) u128 128),Z609⟩,⟨(R u65 Z1698 65),(R Z5309 u87 87),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2697,Z5958,Z2697,Z2697⟩,⟨Z3574,Z6990,Z3574,Z3574⟩⟩,⟨⟨(R u86 Z908 86),Z4692,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1954,(R (R Z5446 u91 91) u109 109),Z1954,Z1954⟩,⟨(R u53 Z2819 53),(R Z6282 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3763,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4039 u78 78),Z7428,(R u68 Z166 68)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z4844 u78 78),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R Z2212 u47 47),Z5579,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3027 121),Z6666,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4325 u91 91) u103 103),(R (R Z7679 u47 47) u108 108),(R u65 Z421 65)⟩,⟨Z1449,(R (R Z5215 u87 87) u91 91),Z1449,Z1449⟩,⟨Z2582,Z5812,Z2582,Z2582⟩,⟨Z3357,(R (R Z6878 u46 46) u47 47),Z3357,Z3357⟩⟩,⟨⟨Z658,(R Z4546 u103 103),Z658,Z658⟩,⟨Z1771,Z5335,Z1771,Z1771⟩,⟨(R u53 Z2721 53),Z6054,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3602,(R (R Z7028 u47 47) u108 108),Z3602,Z3602⟩⟩,⟨⟨(R u4 Z978 4),Z4718,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1984,(R Z5478 u91 91),Z1984,Z1984⟩,⟨Z2901,Z6342,Z2901,Z2901⟩,⟨Z3806,(R (R Z7214 u64 64) u128 128),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R (R Z7284 u47 47) u108 108),(R u65 Z26 65)⟩,⟨(R u53 Z1036 53),(R (R Z4781 u78 78) u87 87),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2052,(R Z5500 u91 91),Z2052,Z2052⟩,⟨(R u121 Z2931 121),(R (R Z6446 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4221 u87 87) u109 109),Z7510,(R u65 Z219 65)⟩,⟨Z1302,(R Z4874 u78 78),Z1302,Z1302⟩,⟨Z2267,(R Z5684 u109 109),Z2267,Z2267⟩,⟨(R (R Z3104 u108 108) u128 128),(R Z6728 u47 47),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4364 u91 91),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u15 Z512 15)⟩,⟨(R (R Z1526 u22 22) u32 32),(R (R Z5261 u87 87) u103 103),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨Z2647,Z5844,Z2647,Z2647⟩,⟨Z3460,(R (R Z6916 u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4633 u109 109),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u4 Z1831 4),(R Z5396 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2747 117),(R Z6150 u108 108),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3682,(R Z7077 u108 108),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3943 u109 109),Z7323,(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R u86 Z1123 86) u94 94),(R (R Z4799 u78 78) u91 91),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z2083,Z5530,Z2083,Z2083⟩,⟨(R u57 Z2947 57),Z6526,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R Z4254 u91 91),(R (R Z7577 u64 64) u128 128),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1343,(R Z4890 u78 78),Z1343,Z1343⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z5722 u103 103),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z6775 u46 46),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4414,(R Z7803 u108 108),(R u4 Z564 4)⟩,⟨(R u96 Z1640 96),(R Z5296 u87 87),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2677,Z5862,Z2677,Z2677⟩,⟨Z3540,Z6953,Z3540,Z3540⟩⟩,⟨⟨(R u65 Z845 65),Z4674,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1885 53),Z5416,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2784 117),(R (R Z6232 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3730,(R (R Z7127 u64 64) u128 128),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4016 u78 78),(R (R Z7382 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1153,(R Z4819 u78 78),Z1153,Z1153⟩,⟨(R u106 Z2181 106),(R Z5565 u109 109),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2999,(R (R Z6600 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z371 68),Z4298,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1404,(R (R Z5197 u87 87) u103 103),Z1404,Z1404⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5752 u103 103),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3317,Z6820,Z3317,Z3317⟩⟩,⟨⟨Z618,Z4509,(R (R (R Z7836 u64 64) u108 108) u128 128),Z618⟩,⟨Z1724,(R Z5313 u91 91),Z1724,Z1724⟩,⟨Z2703,Z5974,Z2703,Z2703⟩,⟨Z3582,(R (R Z6998 u47 47) u94 94),Z3582,Z3582⟩⟩,⟨⟨Z926,Z4697,Z926,Z926⟩,⟨Z1962,(R Z5452 u91 91),Z1962,Z1962⟩,⟨(R u117 Z2833 117),(R (R Z6292 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3780,Z7179,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4044 u78 78),(R (R Z7449 u46 46) u94 94),(R u68 Z170 68)⟩,⟨Z1235,(R Z4848 u78 78),Z1235,Z1235⟩,⟨Z2228,Z5584,Z2228,Z2228⟩,⟨(R u121 Z3039 121),(R (R Z6674 u46 46) u108 108),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4337 u91 91) u109 109),(R (R Z7687 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1470,(R (R Z5219 u87 87) u91 91),Z1470,Z1470⟩,⟨Z2598,Z5816,Z2598,Z2598⟩,⟨Z3375,Z6884,Z3375,Z3375⟩⟩,⟨⟨Z666,(R Z4590 u109 109),Z666,Z666⟩,⟨Z1787,Z5354,Z1787,Z1787⟩,⟨(R u53 Z2726 53),(R (R Z6098 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3633,(R Z7034 u47 47),Z3633,Z3633⟩⟩,⟨⟨(R u4 Z986 4),Z4723,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2002 u47 47),(R (R Z5483 u91 91) u109 109),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2908,Z6358,Z2908,Z2908⟩,⟨Z3828,(R (R Z7226 u64 64) u128 128),Z3828,Z3828⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35786 ok35786)
