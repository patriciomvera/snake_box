import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s26300 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008918475643289676) (lf 90117) (lf 90117)) (node (lf 56628540137507) (lf 1135033564967780448) (lf 56628540137507) (lf 56628540137507)) (node (lf 5302231115) (lf 7969930269934786052116) (lf 5302231115) (lf 5302231115)) (lf 15906676941)) (node (node (lf 2885804043) (lf 138553900974087) (lf 2885804043) (lf 2885804043)) (node (lf 130303739076749) (lf 1022424877485293588) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192783) (lf 1153043561135718432) (lf 62128917192783) (lf 62128917192783)) (lf 210015244632158)) (node (node (lf 12147925139) (lf 15436513382) (lf 12147925139) (lf 12147925139)) (node (lf 101717107957927) (lf 1022420480646676518) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890977997) (lf 1153035866567475262) (lf 123709890977997) (lf 123709890977997)) (lf 3211553)) (node (node (lf 14832607373) (lf 1026943874033778764) (lf 14832607373) (lf 14832607373)) (node (lf 17114325175) (lf 1022439175700070488) (lf 17114325175) (lf 17114325175)) (lf 1876195) (lf 3318163))) (node (node (node (lf 1597575) (lf 1035941173053407310) (lf 1597575) (lf 1597575)) (node (lf 3825541159) (lf 1022395190134030348) (lf 3825541159) (lf 3825541159)) (node (lf 44535388921869) (lf 1153040261929697302) (lf 44535388921869) (lf 44535388921869)) (lf 16040911055)) (node (node (lf 11611021453) (lf 12081004588) (lf 11611021453) (lf 11611021453)) (node (lf 11476983951) (lf 1022424877619511318) (lf 11476983951) (lf 11476983951)) (node (lf 132506252353741) (lf 7969822198936891752496) (lf 132506252353741) (lf 132506252353741)) (lf 141304359002337)) (node (node (lf 3825410069) (lf 1135026965079343158) (lf 3825410069) (lf 3825410069)) (node (lf 1515577) (lf 124809335144496) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 1153040265150922822) (lf 69825498701911) (lf 69825498701911)) (lf 3309873)) (node (node (lf 14966841505) (lf 1144027563506188366) (lf 14966841505) (lf 14966841505)) (node (lf 13624713411) (lf 1153009474932572172) (lf 13624713411) (lf 13624713411)) (lf 131407143297191) (lf 3457393))) (node (node (node (lf 1105927) (lf 16912523350) (lf 1105927) (lf 1105927)) (node (lf 15637815465) (lf 1022439170599796748) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898132620) (lf 6789194540624220913696) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 141303419314385)) (node (node (lf 5435957263) (lf 15302230060) (lf 5435957263) (lf 5435957263)) (node (lf 11879686289) (lf 1022431474957811738) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721031) (lf 1153049059767681072) (lf 52232775721031) (lf 52232775721031)) (lf 3178761)) (node (node (lf 50031738707987) (lf 8043708259921224646714) (lf 50031738707987) (lf 50031738707987)) (node (lf 11584834534455803985946) (lf 1022435875286089788) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1843297) (lf 3293509)) (node (node (lf 999903581216882830) (lf 16913121358) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 98530627489893313900199942) (lf 1153011674090078222) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 132506789388457) (lf 981879285827190828))) (node (node (node (lf 1187975) (lf 15033171975) (lf 1187975) (lf 1187975)) (node (lf 26941055131661) (lf 1022431474152505358) (lf 26941055131661) (lf 26941055131661)) (node (lf 131405666967695) (lf 7969840204539308245024) (lf 131405666967695) (lf 131405666967695)) (lf 1728691)) (node (node (lf 1204243) (lf 119858847760470) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 1022439171941974048) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159866572952) (lf 1153025970828460092) (lf 123159866572952) (lf 123159866572952)) (lf 3178773)) (node (node (lf 12684894363) (lf 1135039059975864378) (lf 12684894363) (lf 12684894363)) (node (lf 16980091061) (lf 124809335308356) (lf 16980091061) (lf 16980091061)) (lf 123710025113761) (lf 3244369)) (node (node (lf 8338730055520019054755) (lf 2064470) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028805) (lf 1153049057485979662) (lf 7047028805) (lf 7047028805)) (lf 1941675) (lf 100064618528822)))) (node (node (node (node (lf 286727) (lf 13690830855) (lf 286727) (lf 286727)) (node (lf 10847144912192706764806) (lf 139653010145376) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 6107521035) (lf 1153040261795479572) (lf 6107521035) (lf 6107521035)) (lf 15906480301)) (node (node (lf 13624254603) (lf 1144046255673950320) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 124809334915092) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553310987325458780586000) (lf 8560118002699601379364) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1720444884026638398)) (node (node (lf 10256632912558071889926) (lf 139654889635966) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107859607) (lf 1022431475763118118) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853197) (lf 140752253861950) (lf 14832853197) (lf 14832853197)) (lf 3178789)) (node (node (lf 990895282853200012) (lf 1080989268585611340) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 4228358177) (lf 17181728988) (lf 4228358177) (lf 4228358177)) (lf 128108474179749) (lf 3490145))) (node (node (node (lf 1335443) (lf 138552290615374) (lf 1335443) (lf 1335443)) (node (lf 7046766629) (lf 1022405085738827788) (lf 7046766629) (lf 7046766629)) (node (lf 12249124497688531386380) (lf 1153009475872096282) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1958095)) (node (node (lf 1171471) (lf 102266124582956) (lf 1171471) (lf 1171471)) (node (lf 1071961176731369638) (lf 124809334931478) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8855446076609906966728) (lf 7969840213335401267248) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 141304291885280)) (node (node (lf 5973155865) (lf 15302311990) (lf 5973155865) (lf 5973155865)) (node (lf 101717107974297) (lf 140754334122032) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825364451407) (lf 8191327260602071187536) (lf 69825364451407) (lf 69825364451407)) (lf 3440955)) (node (node (lf 12819062927) (lf 1135026966689955918) (lf 12819062927) (lf 12819062927)) (node (lf 14161633475) (lf 990896381021896716) (lf 14161633475) (lf 14161633475)) (lf 8781695141208057757862) (lf 3449251))) (node (node (node (lf 581639) (lf 1008926172358901850) (lf 581639) (lf 581639)) (node (lf 3959775267) (lf 1022398488803180558) (lf 3959775267) (lf 3959775267)) (node (lf 52232238784583) (lf 7969786161343779700768) (lf 52232238784583) (lf 52232238784583)) (lf 9445818464107210014928)) (node (node (lf 3288604689) (lf 139649520484396) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833297) (lf 140754333941786) (lf 132503030833297) (lf 132503030833297)) (node (lf 1540282755513507910) (lf 7674701319752812838968) (lf 1540282755513507910) (lf 1540282755513507910)) (lf 3293449)) (node (node (lf 1269907) (lf 1135020368277913658) (lf 1269907) (lf 1269907)) (node (lf 9224218816401005428890) (lf 140752723607612) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 53332287299617) (lf 3260743)) (node (node (lf 1297089471455625232) (lf 14630469718) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 927851487757353094) (lf 7969840194643703595022) (lf 927851487757353094) (lf 927851487757353094)) (lf 1049465172316979368) (lf 138550008930348))) (node (node (node (lf 1646725) (lf 138553498591328) (lf 1646725) (lf 1646725)) (node (lf 33538124849165) (lf 1044959917650018318) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609439662223) (lf 990896382364074016) (lf 122609439662223) (lf 122609439662223)) (lf 16577781943)) (node (node (lf 10134659219) (lf 139650057355350) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 1022413883442593828) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558297154224209946) (lf 1153035866433257532) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3293461)) (node (node (lf 14832328853) (lf 8043708269816829296716) (lf 14832328853) (lf 14832328853)) (node (lf 4228341815) (lf 1022431477910601798) (lf 4228341815) (lf 4228341815)) (lf 141302345474257) (lf 3424597)) (node (node (lf 1315073083908046852) (lf 9371954915616207143002) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 13490512069) (lf 1153006176934510612) (lf 13490512069) (lf 13490512069)) (lf 1859787) (lf 918836587625283642)))) (node (node (node (node (lf 286739) (lf 1144026464598868044) (lf 286739) (lf 286739)) (node (lf 127005875314855) (lf 2064612) (lf 127005875314855) (lf 127005875314855)) (node (lf 13758980235) (lf 1153009475603660822) (lf 13758980235) (lf 13758980235)) (lf 8523735143)) (node (node (lf 7453250302387237781643) (lf 17046757502) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819243179) (lf 140754333892628) (lf 12819243179) (lf 12819243179)) (node (lf 114912858317001) (lf 8560081975002093977638) (lf 114912858317001) (lf 114912858317001)) (lf 141304358887647)) (node (node (lf 12282175639) (lf 112162400469046) (lf 12282175639) (lf 12282175639)) (node (lf 135802505322647) (lf 140752723427366) (lf 135802505322647) (lf 135802505322647)) (node (lf 16980386013) (lf 140752253911108) (lf 16980386013) (lf 16980386013)) (lf 3309861)) (node (node (lf 10805797007) (lf 16913104972) (lf 10805797007) (lf 10805797007)) (node (lf 4094107697) (lf 7674485122781442850828) (lf 4094107697) (lf 4094107697)) (lf 1044961022799544484) (lf 3260777))) (node (node (node (lf 106501) (lf 1144027564110495822) (lf 106501) (lf 106501)) (node (lf 11342766245) (lf 1022418279878557708) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301381) (lf 1153025968546758682) (lf 121510062301381) (lf 121510062301381)) (lf 13577312605488510992432)) (node (node (lf 1216014781350232070) (lf 1135019267826745388) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1071961176328683662) (lf 1022407285701640218) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8855446076609906933904) (lf 1153029268558086192) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3195139)) (node (node (lf 14563877015) (lf 16912924726) (lf 14563877015) (lf 14563877015)) (node (lf 833265998702641304) (lf 1022431476971077688) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101321435) (lf 140752254009424) (lf 15101321435) (lf 15101321435)) (lf 3309885)) (node (node (lf 14966513807) (lf 1135030265224888398) (lf 14966513807) (lf 14966513807)) (node (lf 125907840311491) (lf 1153035863212032012) (lf 125907840311491) (lf 125907840311491)) (lf 62129454243913) (lf 3359103))) (node (node (node (lf 1630343) (lf 138553095569413) (lf 1630343) (lf 1630343)) (node (lf 12550774955) (lf 1022407284896333838) (lf 12550774955) (lf 12550774955)) (node (lf 100949364644900102929465414) (lf 7010591498306157215776) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9445818464106941382832)) (node (node (lf 10805715087) (lf 102266661683258) (lf 10805715087) (lf 10805715087)) (node (lf 12148170915) (lf 1022418281220735008) (lf 12148170915) (lf 12148170915)) (node (lf 6510288983) (lf 7969930289725995352120) (lf 6510288983) (lf 6510288983)) (lf 3260685)) (node (node (lf 12550627475) (lf 119859250413626) (lf 12550627475) (lf 12550627475)) (node (lf 173726931304492) (lf 1022431477373730878) (lf 173726931304492) (lf 173726931304492)) (lf 123710025212121) (lf 3391821)) (node (node (lf 15100813465) (lf 138553498271830) (lf 15100813465) (lf 15100813465)) (node (lf 1035941177349128326) (lf 1153029266276384782) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 893003) (lf 131953476034672))) (node (node (node (lf 1384601) (lf 126459139121254) (lf 1384601) (lf 1384601)) (node (lf 97318390292621) (lf 1022401787740766228) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781587041621250719886) (lf 7969885240535582031904) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2056379)) (node (node (lf 10403111059) (lf 138553096306778) (lf 10403111059) (lf 10403111059)) (node (lf 828761849185206420) (lf 1022425978070679588) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610379350219) (lf 140752253845564) (lf 122610379350219) (lf 122610379350219)) (lf 3277079)) (node (node (lf 10805747853) (lf 113263388508236) (lf 10805747853) (lf 10805747853)) (node (lf 12819325111) (lf 1044959921408114758) (lf 12819325111) (lf 12819325111)) (lf 123709622460577) (lf 3227993)) (node (node (lf 99517413531813) (lf 1135033564565127258) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399365) (lf 8191075026037589147668) (lf 14027399365) (lf 14027399365)) (lf 7584194637) (lf 1008908580172857402)))) (node (node (node (node (lf 1597573) (lf 981897977524863054) (lf 1597573) (lf 1597573)) (node (lf 8486322021408760414342) (lf 16913399920) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698504387) (lf 990896381692985366) (lf 14698504387) (lf 14698504387)) (lf 17114734831)) (node (node (lf 9887797121270128132100) (lf 139654889267326) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16040468647) (lf 1022408384944848918) (lf 16040468647) (lf 16040468647)) (node (lf 123709085573321) (lf 1153030367398641702) (lf 123709085573321) (lf 123709085573321)) (lf 9445881521099733975230)) (node (node (lf 2214797335) (lf 1035927976699150390) (lf 2214797335) (lf 2214797335)) (node (lf 9076653869361651925142) (lf 1022424879364341808) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034775) (lf 8560226107782356140102) (lf 53332690034775) (lf 53332690034775)) (lf 3309863)) (node (node (lf 12819112087) (lf 1008919572671807566) (lf 12819112087) (lf 12819112087)) (node (lf 1441185969646010416) (lf 1153003977374351372) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 1612349146718330950) (lf 3457387))) (node (node (node (lf 1155205) (lf 123154362794070) (lf 1155205) (lf 1155205)) (node (lf 11879653541) (lf 1022425976460066828) (lf 11879653541) (lf 11879653541)) (node (lf 121509793800333) (lf 140752253567002) (lf 121509793800333) (lf 121509793800333)) (lf 132507192074449)) (node (node (lf 1187857) (lf 119858310889516) (lf 1187857) (lf 1187857)) (node (lf 7583703085) (lf 1022420479841370138) (lf 7583703085) (lf 7583703085)) (node (lf 119860928987282) (lf 1153040263674527792) (lf 119860928987282) (lf 119860928987282)) (lf 3416479)) (node (node (lf 12416458905) (lf 8265060181606887161914) (lf 12416458905) (lf 12416458905)) (node (lf 34638710399019) (lf 140752723574840) (lf 34638710399019) (lf 34638710399019)) (node (lf 14967070927) (lf 140752254074968) (lf 14967070927) (lf 14967070927)) (lf 3522881)) (node (node (lf 999887088542466190) (lf 126457662455886) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1026932878448541828) (lf 1153003977508569102) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 132506789404901) (lf 3473791))) (node (node (node (lf 598033) (lf 1144034161046044762) (lf 598033) (lf 598033)) (node (lf 1400971) (lf 1022420479036063758) (lf 1400971) (lf 1400971)) (node (lf 122609573945543) (lf 8560118000500578123808) (lf 122609573945543) (lf 122609573945543)) (lf 2023603)) (node (node (lf 14026940557) (lf 138552156782668) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 1022425977802244128) (lf 12282388627) (lf 12282388627)) (node (lf 123159866572952) (lf 1153040264211398712) (lf 123159866572952) (lf 123159866572952)) (lf 3211535)) (node (node (lf 14698111115) (lf 1135030263882711098) (lf 14698111115) (lf 14698111115)) (node (lf 12685107373) (lf 140754334236734) (lf 12685107373) (lf 12685107373)) (lf 123710025179345) (lf 3440975)) (node (node (lf 2886000675) (lf 16913301590) (lf 2886000675) (lf 2886000675)) (node (lf 5973286983) (lf 8191327224318187470862) (lf 5973286983) (lf 5973286983)) (lf 1630363545496010794) (lf 139650057429118))) (node (node (node (lf 1138699) (lf 1867911) (lf 1138699) (lf 1138699)) (node (lf 130304007577765) (lf 1022413882368851988) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 1153035864554209312) (lf 1712209) (lf 1712209)) (lf 1153060609606779068)) (node (node (lf 14161240211) (lf 138553498959968) (lf 14161240211) (lf 14161240211)) (node (lf 34638441930791) (lf 1044959919126413348) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956933029675162) (lf 1153030369009254462) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195163)) (node (node (lf 14832607393) (lf 8265123241897275113548) (lf 14832607393) (lf 14832607393)) (node (lf 17114325179) (lf 1044959922079203408) (lf 17114325179) (lf 17114325179)) (lf 9445746397716005191840) (lf 3440987)) (node (node (lf 8412526037914533249156) (lf 1144052858447970394) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638077641) (lf 1153024868632461332) (lf 15638077641) (lf 15638077641)) (lf 16980517101) (lf 927853682350473292))))) (node (node (node (node (node (lf 155653) (lf 1008918475777507404) (lf 155653) (lf 155653)) (node (lf 10846928731713944436742) (lf 131956428636256) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 6107537483) (lf 8191291198819703324692) (lf 6107537483) (lf 6107537483)) (lf 15906676909)) (node (node (lf 9597722763) (lf 138553901244518) (lf 9597722763) (lf 9597722763)) (node (lf 6936768500368374268044) (lf 1022425976996937748) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750395977) (lf 6789194542823244169252) (lf 53331750395977) (lf 53331750395977)) (lf 210015244632126)) (node (node (lf 12147957909) (lf 16107602032) (lf 12147957909) (lf 12147957909)) (node (lf 101717107957911) (lf 1022421580158320678) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218715) (lf 8191327250706466537534) (lf 139103322218715) (lf 139103322218715)) (lf 3244321)) (node (node (lf 846764701211852940) (lf 8855446073854818779212) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 2089151) (lf 1044959922616074328) (lf 2089151) (lf 2089151)) (lf 1892579) (lf 3375457))) (node (node (node (lf 1204363) (lf 1080977169192976462) (lf 1204363) (lf 1204363)) (node (lf 7046766631) (lf 1022398488668962828) (lf 7046766631) (lf 7046766631)) (node (lf 44535388872717) (lf 140752253534230) (lf 44535388872717) (lf 44535388872717)) (lf 1958119)) (node (node (lf 112711552868493) (lf 138550546104364) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819161231) (lf 1022425977131155478) (lf 12819161231) (lf 12819161231)) (node (lf 132505178579089) (lf 8560118009296671146032) (lf 132505178579089) (lf 132505178579089)) (lf 141304358904033)) (node (node (lf 5972893717) (lf 123157516910646) (lf 5972893717) (lf 5972893717)) (node (lf 3825655833) (lf 1022439173015715888) (lf 3825655833) (lf 3825655833)) (node (lf 69825498701903) (lf 140752253927494) (lf 69825498701903) (lf 69825498701903)) (lf 3178809)) (node (node (lf 10403111055) (lf 8265123242996786741326) (lf 10403111055) (lf 10403111055)) (node (lf 14161584323) (lf 1153011673955860492) (lf 14161584323) (lf 14161584323)) (lf 135805189808295) (lf 3482023))) (node (node (node (lf 122887) (lf 16912539734) (lf 122887) (lf 122887)) (node (lf 15637881001) (lf 1044959917515800588) (lf 15637881001) (lf 15637881001)) (node (lf 8707854107422429315212) (lf 6936768493214165762080) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 141303419314353)) (node (node (lf 2214731789) (lf 1135033561478119468) (lf 2214731789) (lf 2214731789)) (node (lf 16174686381) (lf 1022435873004388378) (lf 16174686381) (lf 16174686381)) (node (lf 52232775720983) (lf 7010609525898806263864) (lf 52232775720983) (lf 52232775720983)) (lf 3211529)) (node (node (lf 50031738707979) (lf 8265069188806141919290) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227824150620029098) (lf 124809335242812) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 53332690018385) (lf 3342661)) (node (node (lf 1318945) (lf 139651802185806) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 1153012773601722382) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1080992019110461640) (lf 1008900883591462956))) (node (node (node (lf 1253511) (lf 15033491552) (lf 1253511) (lf 1253511)) (node (lf 33538393350181) (lf 1022435872199081998) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609439695047) (lf 1153024869437767712) (lf 122609439695047) (lf 122609439695047)) (lf 1126035161941164210)) (node (node (lf 1543675923) (lf 123157382692950) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 1044959918857977888) (lf 99517816152213) (lf 99517816152213)) (node (lf 1794139) (lf 1153029269363392572) (lf 1794139) (lf 1794139)) (lf 3195157)) (node (node (lf 14832378011) (lf 16912957498) (lf 14832378011) (lf 14832378011)) (node (lf 16980091053) (lf 1022439174357893188) (lf 16980091053) (lf 16980091053)) (lf 123709890961617) (lf 3260753)) (node (node (lf 1351717) (lf 17046683734) (lf 1351717) (lf 1351717)) (node (lf 5973352521) (lf 5903633724897170210836) (lf 5973352521) (lf 5973352521)) (lf 1958115) (lf 981884783385329718)))) (node (node (node (node (lf 155659) (lf 13691314252) (lf 155659) (lf 155659)) (node (lf 10847144912192639614982) (lf 1144052858850623584) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893214411) (lf 140752253517844) (lf 13893214411) (lf 13893214411)) (lf 7584211047)) (node (node (lf 10403045515) (lf 1144046255808168048) (lf 10403045515) (lf 10403045515)) (node (lf 8707709974640019669132) (lf 1022439171136667668) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553901283135817486237712) (lf 1153024869706203172) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 141304358953199)) (node (node (lf 10256777027746147745798) (lf 837769592020877366) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 135802102669463) (lf 1022435873809694758) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980353243) (lf 1153043563148984382) (lf 16980353243) (lf 16980353243)) (lf 3195173)) (node (node (lf 990895282450497676) (lf 15302492236) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 4228325425) (lf 140752723886174) (lf 4228325425) (lf 4228325425)) (lf 1062977070778040516) (lf 3514795))) (node (node (node (lf 1597587) (lf 138552290164743) (lf 1597587) (lf 1597587)) (node (lf 3825606697) (lf 1022407284762116108) (lf 3825606697) (lf 3825606697)) (node (lf 114912724082885) (lf 1153018271965249562) (lf 114912724082885) (lf 114912724082885)) (lf 1974385)) (node (node (lf 1215980696489771014) (lf 1135009372221947948) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1071953479747289230) (lf 1022439171270885398) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8265082710607389065360) (lf 1153024870511509552) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1157564759124345056)) (node (node (lf 10268893333) (lf 126456051843126) (lf 10268893333) (lf 10268893333)) (node (lf 833265998702641304) (lf 1022420481854636088) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 69825364418639) (lf 8560262142076933308496) (lf 69825364418639) (lf 69825364418639)) (lf 3473723)) (node (node (lf 14966546575) (lf 9371927887421373104206) (lf 14966546575) (lf 14966546575)) (node (lf 1613893) (lf 1153025967607234572) (lf 1613893) (lf 1613893)) (lf 9076843046387410583718) (lf 3187075))) (node (node (node (lf 1171591) (lf 125358956388442) (lf 1171591) (lf 1171591)) (node (lf 10994520700901422022666) (lf 1022399588314824718) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 44535523106831) (lf 990888685782564896) (lf 44535523106831) (lf 44535523106831)) (lf 9445818464107210014896)) (node (node (lf 5436088337) (lf 1144052855360962604) (lf 5436088337) (lf 5436088337)) (node (lf 1080961228892078224) (lf 1022407286104293408) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1540282755513507862) (lf 7969849224932702535736) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 3326217)) (node (node (lf 1269899) (lf 9371873833230728282170) (lf 1269899) (lf 1269899)) (node (lf 9224227823600260169882) (lf 140754334220348) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1585320401457315920) (lf 3293511)) (node (node (lf 1319065) (lf 138553095569494) (lf 1319065) (lf 1319065)) (node (lf 8486430125394151096454) (lf 1153024868229808142) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1080992019110232232) (lf 1144008872412823596))) (node (node (node (lf 1253521) (lf 1144037459580928096) (lf 1253521) (lf 1253521)) (node (lf 90673421238059478307651620) (lf 140752723230734) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131406606491791) (lf 8191210140623480274976) (lf 131406606491791) (lf 131406606491791)) (lf 2072827)) (node (node (lf 10403094675) (lf 1008926175378800730) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 1022420480512458788) (lf 103915996881045) (lf 103915996881045)) (node (lf 190221619118106) (lf 990910677894496316) (lf 190221619118106) (lf 190221619118106)) (lf 3162391)) (node (node (lf 12684845197) (lf 8265069198701746569292) (lf 12684845197) (lf 12684845197)) (node (lf 8523341883) (lf 1022435875957178438) (lf 8523341883) (lf 8523341883)) (lf 123709890896033) (lf 3408215)) (node (node (lf 99517413499043) (lf 1035953273251348570) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399367) (lf 6789122476433113088020) (lf 14027399367) (lf 14027399367)) (lf 1859755) (lf 927843786880041018)))) (node (node (node (node (lf 77978150488493595035746308) (lf 113258623844430) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282290339) (lf 17047519358) (lf 12282290339) (lf 12282290339)) (node (lf 13893198019) (lf 1153018271696814102) (lf 13893198019) (lf 13893198019)) (lf 7449927759)) (node (node (lf 1155085) (lf 139654889193477) (lf 1155085) (lf 1155085)) (node (lf 11879669903) (lf 1022401787874983958) (lf 11879669903) (lf 11879669903)) (node (lf 123709085573325) (lf 1153018272770555942) (lf 123709085573325) (lf 123709085573325)) (lf 141304358756543)) (node (node (lf 12282159251) (lf 1135019268497834038) (lf 12282159251) (lf 12282159251)) (node (lf 135801968320663) (lf 1022418282294476848) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353229) (lf 7969930297422576746566) (lf 16980353229) (lf 16980353229)) (lf 3162407)) (node (node (lf 12819112091) (lf 139651667968076) (lf 12819112091) (lf 12819112091)) (node (lf 4094107681) (lf 7969633027961332547596) (lf 4094107681) (lf 4094107681)) (lf 1062975421309026468) (lf 3342697))) (node (node (node (lf 172037) (lf 119855693643862) (lf 172037) (lf 172037)) (node (lf 11879653543) (lf 1022420478901846028) (lf 11879653543) (lf 11879653543)) (node (lf 114912724033677) (lf 1153035864151556122) (lf 114912724033677) (lf 114912724033677)) (lf 13577312605488510795824)) (node (node (lf 1171595) (lf 1135020367338389548) (lf 1171595) (lf 1171595)) (node (lf 1450033) (lf 1022408385213284378) (lf 1450033) (lf 1450033)) (node (lf 8855446076609772716176) (lf 1153030368069730352) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3227907)) (node (node (lf 10805780629) (lf 139650191573046) (lf 10805780629) (lf 10805780629)) (node (lf 101717040758936) (lf 1022435875017654328) (lf 101717040758936) (lf 101717040758936)) (node (lf 140202833862863) (lf 1153043564356943952) (lf 140202833862863) (lf 140202833862863)) (lf 3350935)) (node (node (lf 14966841495) (lf 9371954909019137376334) (lf 14966841495) (lf 14966841495)) (node (lf 918844288368394372) (lf 1153040261258608652) (lf 918844288368394372) (lf 918844288368394372)) (lf 62129454243881) (lf 3383707))) (node (node (node (lf 139271) (lf 138553095921754) (lf 139271) (lf 139271)) (node (lf 11611234443) (lf 1022408384407977998) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929465358) (lf 7674674284960909033504) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9445818463007429755056)) (node (node (lf 11879456911) (lf 12483723322) (lf 11879456911) (lf 11879456911)) (node (lf 12148170899) (lf 1022420480244023328) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348809) (lf 8191291218610912624696) (lf 53332287348809) (lf 53332287348809)) (lf 3293453)) (node (node (lf 12550627467) (lf 1135026965347778618) (lf 12550627467) (lf 12550627467)) (node (lf 103916399665325) (lf 1022435875420307518) (lf 103916399665325) (lf 103916399665325)) (lf 123710025212113) (lf 3457357)) (node (node (lf 15100813457) (lf 1144037459110920278) (lf 15100813457) (lf 15100813457)) (node (lf 1646665) (lf 1153030365788028942) (lf 1646665) (lf 1646665)) (lf 892971) (lf 1474695))) (node (node (node (lf 1646745) (lf 131956697260144) (lf 1646745) (lf 1646745)) (node (lf 95119232770189) (lf 1022405086275698708) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297806) (lf 1153030366995988512) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 141304224522429)) (node (node (lf 12013723795) (lf 1144034164200161370) (lf 12013723795) (lf 12013723795)) (node (lf 846776247694688404) (lf 1022431475628900388) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122610379350171) (lf 1153043563014766652) (lf 122610379350171) (lf 122610379350171)) (lf 3293463)) (node (node (lf 14832378005) (lf 1135020369485873228) (lf 14832378005) (lf 14832378005)) (node (lf 12819325111) (lf 1022435876628267088) (lf 12819325111) (lf 12819325111)) (lf 141302345441441) (lf 3342681)) (node (node (lf 125906229502117) (lf 131956025983066) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564270277) (lf 1153009475469443092) (lf 14564270277) (lf 14564270277)) (lf 7584194605) (lf 12483354682)))) (node (node (node (node (lf 1138823) (lf 1008919575154917454) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 139654083887216) (lf 1384489) (lf 1384489)) (node (lf 14698504331) (lf 1153025968278323222) (lf 14698504331) (lf 14698504331)) (lf 16175194319)) (node (node (lf 9887797121270329483268) (lf 918833291573428268) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12819243151) (lf 1022413882503069718) (lf 12819243151) (lf 12819243151)) (node (lf 132506252353743) (lf 1153035864956862502) (lf 132506252353743) (lf 132506252353743)) (lf 9445881521099197104318)) (node (node (lf 3825410071) (lf 12214517814) (lf 3825410071) (lf 3825410071)) (node (lf 9076626847213796245654) (lf 1022425978875985968) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034767) (lf 1153035867104346182) (lf 53332690034767) (lf 53332690034767)) (lf 3244331)) (node (node (lf 14966595735) (lf 125358150697038) (lf 14966595735) (lf 14966595735)) (node (lf 1441185969645944864) (lf 7674566187574735667212) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 1612349146718330918) (lf 3285391))) (node (node (node (lf 1220741) (lf 15301910614) (lf 1220741) (lf 1220741)) (node (lf 12416524453) (lf 1022431474018287628) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898132676) (lf 6789149504627947126816) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507191877809)) (node (node (lf 1140973581) (lf 1135026964408254508) (lf 1140973581) (lf 1140973581)) (node (lf 7583703057) (lf 1022421579353014298) (lf 7583703057) (lf 7583703057)) (node (lf 5973254165) (lf 999920075367235632) (lf 5973254165) (lf 5973254165)) (lf 3514795)) (node (node (lf 14563942553) (lf 8855355991966666555450) (lf 14563942553) (lf 14563942553)) (node (lf 34638710399003) (lf 1022421581634715708) (lf 34638710399003) (lf 34638710399003)) (node (lf 17114587355) (lf 1153043564893814872) (lf 17114587355) (lf 17114587355)) (lf 3547567)) (node (node (lf 999903581619568790) (lf 9371981930616901648462) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1026932878649892996) (lf 1153006176531857422) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 128108608659625) (lf 3506559))) (node (node (node (lf 335897) (lf 1144034161180262490) (lf 335897) (lf 335897)) (node (lf 12550758563) (lf 1022421578547707918) (lf 12550758563) (lf 12550758563)) (node (lf 114912858267791) (lf 1153022670414479392) (lf 114912858267791) (lf 114912858267791)) (lf 2056419)) (node (node (lf 11879587985) (lf 125358151467086) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 1022431475360464928) (lf 12550824099) (lf 12550824099)) (node (lf 15034163352) (lf 140752253812792) (lf 15034163352) (lf 15034163352)) (lf 3244303)) (node (node (lf 14698373275) (lf 15302344762) (lf 14698373275) (lf 14698373275)) (node (lf 16980091067) (lf 1022425980218163268) (lf 16980091067) (lf 16980091067)) (lf 141302345490649) (lf 3457359)) (node (node (lf 11208532131) (lf 15435874390) (lf 11208532131) (lf 11208532131)) (node (lf 7047028807) (lf 1153040261392826382) (lf 7047028807) (lf 7047028807)) (lf 1958125) (lf 837769595309211702))) (node (node (node (lf 1006739467) (lf 139653278638206) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511117) (lf 1022418280415428628) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523156041) (lf 1153040262600785952) (lf 44535523156041) (lf 44535523156041)) (lf 9445872513899808129212)) (node (node (lf 7748434236364146507923) (lf 1144037462735044704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930775) (lf 140752723410980) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224371956933029609626) (lf 7969930293024530235454) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244315)) (node (node (lf 12684796045) (lf 1026940575498846284) (lf 12684796045) (lf 12684796045)) (node (lf 17114325179) (lf 140752723771472) (lf 17114325179) (lf 17114325179)) (lf 9445746397716005126304) (lf 3473755)) (node (node (lf 8412526040113556504708) (lf 15302656096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638143177) (lf 990896381558767636) (lf 15638143177) (lf 15638143177)) (lf 16175177933) (lf 927853682484691020))))) (node (node (node (node (node (lf 548869) (lf 1035940073541779532) (lf 548869) (lf 548869)) (node (lf 10847144904496058220550) (lf 1135039062526001248) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6107553867) (lf 1153035863748902932) (lf 6107553867) (lf 6107553867)) (lf 16980484301)) (node (node (lf 10403029131) (lf 1144040758115811430) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488486564) (lf 1022431474555158548) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843418185) (lf 8560081973902582349860) (lf 62127843418185) (lf 62127843418185)) (lf 210015244501054)) (node (node (lf 810731505810817156) (lf 2064564) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091751) (lf 1022424878693253158) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305051) (lf 1153040264614051902) (lf 15101305051) (lf 15101305051)) (lf 3277089)) (node (node (lf 990879889287708812) (lf 123158993305676) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4228358201) (lf 140752723837016) (lf 4228358201) (lf 4228358201)) (lf 1859779) (lf 3408225))) (node (node (node (lf 1335435) (lf 1080977169327194190) (lf 1335435) (lf 1335435)) (node (lf 3288670245) (lf 1022399588180606988) (lf 3288670245) (lf 3288670245)) (node (lf 59928551661581) (lf 1153043560464629782) (lf 59928551661581) (lf 59928551661581)) (lf 17114718415)) (node (node (lf 13758734477) (lf 1144013272942362668) (lf 13758734477) (lf 13758734477)) (node (lf 16040386703) (lf 1022431474689376278) (lf 16040386703) (lf 16040386703)) (node (lf 132506252353737) (lf 1153022671488221232) (lf 132506252353737) (lf 132506252353737)) (lf 141304224686305)) (node (node (lf 3825475609) (lf 1135030263614275638) (lf 3825475609) (lf 3825475609)) (node (lf 1405154423445192728) (lf 1044959919931719728) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 52232909938767) (lf 1153043563685855302) (lf 52232909938767) (lf 52232909938767)) (lf 3359035)) (node (node (lf 12819062935) (lf 8855419053356566134862) (lf 12819062935) (lf 12819062935)) (node (lf 13624729795) (lf 1153018271025725452) (lf 13624729795) (lf 13624729795)) (lf 9076870068535266394310) (lf 3506545))) (node (node (node (lf 188423) (lf 139646903238742) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 140752723214348) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 7010555469509138186272) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132506789224625)) (node (node (lf 3288473613) (lf 131952938975276) (lf 3288473613) (lf 3288473613)) (node (lf 16174686377) (lf 124809334964250) (lf 16174686377) (lf 16174686377)) (node (lf 48934106488855) (lf 7674692312553558081592) (lf 48934106488855) (lf 48934106488855)) (lf 3227913)) (node (node (lf 1270046982567772170) (lf 8855364999165921312826) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9224227824150620029082) (lf 1022439173821022268) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 53332690018337) (lf 3162439)) (node (node (lf 6509830169) (lf 1144052857642664014) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821732469624815622) (lf 1153018271159943182) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1080992019110461608) (lf 1080958476085460999))) (node (node (node (lf 1384583) (lf 138553498271749) (lf 1384583) (lf 1384583)) (node (lf 26941055082509) (lf 124809334865934) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813078204559) (lf 7674701306558673305632) (lf 113813078204559) (lf 113813078204559)) (lf 17114783975)) (node (node (lf 1812111379) (lf 1474646) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447589) (lf 140752723378208) (lf 103916265447589) (lf 103916265447589)) (node (lf 190221820584010) (lf 1153030368875036732) (lf 190221820584010) (lf 190221820584010)) (lf 3227925)) (node (node (lf 10403094669) (lf 139650460008506) (lf 10403094669) (lf 10403094669)) (node (lf 1135011022429913260) (lf 1044959921273897028) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 141302345474265) (lf 3342673)) (node (node (lf 10773096719422698307588) (lf 123159932829786) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7047094345) (lf 7969669061156398088212) (lf 7047094345) (lf 7047094345)) (lf 1958091) (lf 1008906381149601846)))) (node (node (node (node (lf 286731) (lf 138552156414028) (lf 286731) (lf 286731)) (node (lf 12282306727) (lf 15436906598) (lf 12282306727) (lf 12282306727)) (node (lf 13758980291) (lf 1153006177068728342) (lf 13758980291) (lf 13758980291)) (lf 8523751535)) (node (node (lf 11476885643) (lf 2064517) (lf 11476885643) (lf 11476885643)) (node (lf 8707709976289488437388) (lf 1044959918052671508) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553901350691461298454544) (lf 1153035864822644772) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 141304358953183)) (node (node (lf 84023517546404981246148614) (lf 102266795671606) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 100617327796375) (lf 1022439172344627238) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218701) (lf 1153030369411907652) (lf 139103322218701) (lf 139103322218701)) (lf 3227941)) (node (node (lf 990895282853150860) (lf 131955086458956) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 4228325409) (lf 140753059471464) (lf 4228325409) (lf 4228325409)) (lf 1062977070778040484) (lf 3424615))) (node (node (node (lf 1597603) (lf 138552290631758) (lf 1597603) (lf 1597603)) (node (lf 7046832169) (lf 1022408384273760268) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082829) (lf 7969840201240773361690) (lf 114912724082829) (lf 114912724082829)) (lf 62129454063665)) (node (node (lf 9961593089371192508422) (lf 8855355984270085161004) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1071961176731369614) (lf 1044959918186889238) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8855378520966094717072) (lf 7969849220534656024624) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 141304291786976)) (node (node (lf 10805780631) (lf 131953610063926) (lf 10805780631) (lf 10805780631)) (node (lf 101717040857256) (lf 1022421581366280248) (lf 101717040857256) (lf 101717040857256)) (node (lf 123710025195727) (lf 1153040265822011472) (lf 123710025195727) (lf 123710025195727)) (lf 3506491)) (node (node (lf 14966841499) (lf 1026943874167996494) (lf 14966841499) (lf 14966841499)) (node (lf 5167980613) (lf 1153030365653811212) (lf 5167980613) (lf 5167980613)) (lf 9076870067985174806694) (lf 3219847))) (node (node (node (lf 1237127) (lf 1035947770123173978) (lf 1237127) (lf 1237127)) (node (lf 1417387) (lf 1022401787338113038) (lf 1417387) (lf 1417387)) (node (lf 52232238784527) (lf 1153018272367902752) (lf 52232238784527) (lf 52232238784527)) (lf 8892402629997261095088)) (node (node (lf 5436219409) (lf 1035927981933772854) (lf 5436219409) (lf 5436219409)) (node (lf 12282405043) (lf 1022408385615937568) (lf 12282405043) (lf 12282405043)) (node (lf 1540279456911376406) (lf 1153025970560024632) (lf 1540279456911376406) (lf 1540279456911376406)) (lf 3195149)) (node (node (lf 1532059) (lf 12482953274) (lf 1532059) (lf 1532059)) (node (lf 1548349) (lf 1022424880303865918) (lf 1548349) (lf 1548349)) (lf 1585320401457315872) (lf 3342663)) (node (node (lf 1319057) (lf 1144034160575987798) (lf 1319057) (lf 1319057)) (node (lf 1035937878814244998) (lf 990896381156114446) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1080992018976014504) (lf 119858848129114))) (node (node (node (lf 1384593) (lf 1144037459715145824) (lf 1384593) (lf 1384593)) (node (lf 90673421238059478307651596) (lf 140754333843470) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8781650092566125297862) (lf 1153025968949411872) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2089211)) (node (node (lf 12013707411) (lf 125358956773466) (lf 12013707411) (lf 12013707411)) (node (lf 846777897163571364) (lf 1022421580024102948) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1558297154224209946) (lf 8191327249606954909756) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3211543)) (node (node (lf 14832328845) (lf 1026933978428981324) (lf 14832328845) (lf 14832328845)) (node (lf 8523341879) (lf 124809335324742) (lf 8523341879) (lf 8523341879)) (lf 141302345474209) (lf 3424599)) (node (node (lf 125905692565667) (lf 15302606938) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270279) (lf 7674566191972782178324) (lf 14564270279) (lf 14564270279)) (lf 1663147) (lf 102263641784378)))) (node (node (node (node (lf 1138821) (lf 113258758062158) (lf 1138821) (lf 1138821)) (node (lf 15503515811) (lf 139654890029182) (lf 15503515811) (lf 15503515811)) (node (lf 14698537163) (lf 7969840199041750106134) (lf 14698537163) (lf 14698537163)) (lf 8523735119)) (node (node (lf 9887652990688889487364) (lf 139654889250942) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819243175) (lf 1022405086409916438) (lf 12819243175) (lf 12819243175)) (node (lf 132505178595533) (lf 8560118003799113007142) (lf 132505178595533) (lf 132505178595533)) (lf 9445881521099734106334)) (node (node (lf 819738705199775878) (lf 1135020368009478198) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 7010591510958326464662) (lf 1022420481317765168) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135030266232520908) (lf 990906280519008326) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3211559)) (node (node (lf 14966595739) (lf 1144052857508446284) (lf 14966595739) (lf 14966595739)) (node (lf 4094042145) (lf 1152999579327774732) (lf 4094042145) (lf 4094042145)) (lf 1892455) (lf 3359083))) (node (node (node (lf 303109) (lf 119855827861590) (lf 303109) (lf 303109)) (node (lf 12416524455) (lf 1022421578413490188) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301325) (lf 8191327230915257237530) (lf 121510062301325) (lf 121510062301325)) (lf 13577312605488242360368)) (node (node (lf 13892706443) (lf 11543429164) (lf 13892706443) (lf 13892706443)) (node (lf 3288703017) (lf 1022413882771505178) (lf 3288703017) (lf 3288703017)) (node (lf 14698569923) (lf 1153035865627951152) (lf 14698569923) (lf 14698569923)) (lf 3260675)) (node (node (lf 12416393365) (lf 1144052856032051254) (lf 12416393365) (lf 12416393365)) (node (lf 101716906541208) (lf 1022439173552586808) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101321423) (lf 1153049061915164752) (lf 15101321423) (lf 15101321423)) (lf 3375425)) (node (node (lf 14966841487) (lf 15302508622) (lf 14966841487) (lf 14966841487)) (node (lf 8412634141899923931268) (lf 140752253452300) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13282160193960348811304) (lf 3408255))) (node (node (node (lf 204817) (lf 138553095569415) (lf 204817) (lf 204817)) (node (lf 1400995) (lf 1022413881966198798) (lf 1400995) (lf 1400995)) (node (lf 100949364644899552838074382) (lf 7969822190140798730272) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2023651)) (node (node (lf 14026940559) (lf 138550948823098) (lf 14026940559) (lf 14026940559)) (node (lf 12550856883) (lf 1022421579755667488) (lf 12550856883) (lf 12550856883)) (node (lf 12691792317210438467608) (lf 1153035866164822072) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3326221)) (node (node (lf 14698373275) (lf 8855446063959214129210) (lf 14698373275) (lf 14698373275)) (node (lf 12685107381) (lf 1022439173955239998) (lf 12685107381) (lf 12685107381)) (lf 141302345490653) (lf 3490125)) (node (node (lf 1335331) (lf 126459138850902) (lf 1335331) (lf 1335331)) (node (lf 4899528773) (lf 7969930266636251168782) (lf 4899528773) (lf 4899528773)) (lf 909387) (lf 16912908293))) (node (node (node (lf 1646761) (lf 1867909) (lf 1646761) (lf 1646761)) (node (lf 103915728511141) (lf 1022407285298987028) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781650092566125265038) (lf 7969930276531855818784) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1153060609606910172)) (node (node (lf 14161207443) (lf 125359359426656) (lf 14161207443) (lf 14161207443)) (node (lf 846777897163456660) (lf 1022435873675477028) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 122610245066907) (lf 1153049060572987452) (lf 122610245066907) (lf 122610245066907)) (lf 3326231)) (node (node (lf 12684894349) (lf 13690912844) (lf 12684894349) (lf 12684894349)) (node (lf 140200551866551) (lf 124809335406672) (lf 140200551866551) (lf 140200551866551)) (lf 141302345375905) (lf 3359067)) (node (node (lf 6641602578041397330052) (lf 16913219674) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638012101) (lf 1153018271562596372) (lf 15638012101) (lf 15638012101)) (lf 7315497005) (lf 138550947823621)))) (node (node (node (node (lf 1204359) (lf 1008919575289135182) (lf 1204359) (lf 1204359)) (node (lf 2751782949) (lf 1144052859924365424) (lf 2751782949) (lf 2751782949)) (node (lf 8043708269824413548682) (lf 1153030366324899862) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1974511)) (node (node (lf 11610988683) (lf 981883686356729900) (lf 11610988683) (lf 11610988683)) (node (lf 16040583345) (lf 1022418280549646358) (lf 16040583345) (lf 16040583345)) (node (lf 123709085573265) (lf 7010591507102250238000) (lf 123709085573265) (lf 123709085573265)) (lf 9408965512754617893054)) (node (node (lf 5972893719) (lf 138550679617590) (lf 5972893719) (lf 5972893719)) (node (lf 9076653869361651826838) (lf 1022431476434206768) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701915) (lf 8191327255104513048646) (lf 69825498701915) (lf 69825498701915)) (lf 3375405)) (node (node (lf 12819112079) (lf 13825130574) (lf 12819112079) (lf 12819112079)) (node (lf 4765294659) (lf 7969714092754625363980) (lf 4765294659) (lf 4765294659)) (lf 1612349146650951718) (lf 3375473))) (node (node (node (lf 1351813) (lf 15301926998) (lf 1351813) (lf 1351813)) (node (lf 15637749925) (lf 1022435872064864268) (lf 15637749925) (lf 15637749925)) (node (lf 8117504253868195217548) (lf 7305658338692754096160) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 141303419347153)) (node (node (lf 2214731791) (lf 123156845821996) (lf 2214731791) (lf 2214731791)) (node (lf 11216124826914660876304) (lf 1022424877887946778) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 729109) (lf 140752253747248) (lf 729109) (lf 729109)) (lf 3547567)) (node (node (lf 14564139161) (lf 112162668904506) (lf 14564139161) (lf 14564139161)) (node (lf 34638576050203) (lf 1022424880169648188) (lf 34638576050203) (lf 34638576050203)) (node (lf 17114587343) (lf 140752388325470) (lf 17114587343) (lf 17114587343)) (lf 3195205)) (node (node (lf 999903581619568782) (lf 131955220676686) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 1630279) (lf 7674566188674247294990) (lf 1630279) (lf 1630279)) (lf 132506789404841) (lf 3539327))) (node (node (node (lf 598057) (lf 1035951068658057312) (lf 598057) (lf 598057)) (node (lf 12550758539) (lf 1022424877082640398) (lf 12550758539) (lf 12550758539)) (node (lf 131406606508239) (lf 7010609512704666730528) (lf 131406606508239) (lf 131406606508239)) (lf 1859795)) (node (node (lf 14027071633) (lf 13825900622) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 1022435873407041568) (lf 12550824083) (lf 12550824083)) (node (lf 14564262040) (lf 7674701321951836094524) (lf 14564262040) (lf 14564262040)) (lf 3260687)) (node (node (lf 10805797013) (lf 126456320278586) (lf 10805797013) (lf 10805797013)) (node (lf 12685058221) (lf 1022431477776384068) (lf 12685058221) (lf 12685058221)) (lf 123710025179297) (lf 3178833)) (node (node (lf 12013838499) (lf 138553900974166) (lf 12013838499) (lf 12013838499)) (node (lf 5436416069) (lf 140752253468686) (lf 5436416069) (lf 5436416069)) (lf 1941731) (lf 918834388602028086))) (node (node (node (lf 1812045835) (lf 139653278654590) (lf 1812045835) (lf 1812045835)) (node (lf 130304007577741) (lf 1022420479438716948) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412365) (lf 1044956070567280672) (lf 53331750412365) (lf 53331750412365)) (lf 1139548160517701820)) (node (node (lf 1220629) (lf 1867956) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 1022413883576811558) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224362949183415074970) (lf 990906279982137406) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3277083)) (node (node (lf 14832279693) (lf 8855419052257054507084) (lf 14832279693) (lf 14832279693)) (node (lf 1564855) (lf 140754334384208) (lf 1564855) (lf 1564855)) (lf 9445746397715736690848) (lf 3490139)) (node (node (lf 8412526040113757855876) (lf 138553767755872) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8560262142083443769540) (lf 1153025968144105492) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16175177901) (lf 112159112216652))))) (node (node (node (node (node (lf 90119) (lf 13690830853) (lf 90119) (lf 90119)) (node (lf 88859811120682653817520134) (lf 16913268832) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107521091) (lf 8191327227616722354196) (lf 6107521091) (lf 6107521091)) (lf 16980484269)) (node (node (lf 11476770955) (lf 138554572333168) (lf 11476770955) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 1022435872601735188) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192781) (lf 1153018272636338212) (lf 62128917192781) (lf 62128917192781)) (lf 1720444884026638398)) (node (node (lf 1237015) (lf 17047126142) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 1022425978204897318) (lf 105015777091735) (lf 105015777091735)) (node (lf 139103053766861) (lf 999920076306759742) (lf 139103053766861) (lf 139103053766861)) (lf 3326241)) (node (node (lf 990895282853200020) (lf 1135030265090670668) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 4228358193) (lf 124809469722718) (lf 4228358193) (lf 4228358193)) (lf 1859747) (lf 3473761))) (node (node (node (lf 1597579) (lf 13825531982) (lf 1597579) (lf 1597579)) (node (lf 3825541157) (lf 1022401787203895308) (lf 3825541157) (lf 3825541157)) (node (lf 12249124497688531386436) (lf 7969714100451206758426) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2089199)) (node (node (lf 7527046280383705464964) (lf 100067101294636) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 855780697633505422) (lf 1022435872735952918) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 132506252353681) (lf 7674692308155511570480) (lf 132506252353681) (lf 132506252353681)) (lf 141304291885296)) (node (node (lf 5972959257) (lf 1035953270835429430) (lf 5972959257) (lf 5972959257)) (node (lf 101717107974313) (lf 140752723509296) (lf 101717107974313) (lf 101717107974313)) (node (lf 69825364451415) (lf 990910679236673616) (lf 69825364451415) (lf 69825364451415)) (lf 3391803)) (node (node (lf 14966546583) (lf 119860592590926) (lf 14966546583) (lf 14966546583)) (node (lf 14161600707) (lf 1153024868095590412) (lf 14161600707) (lf 14161600707)) (lf 9076870068535266394278) (lf 3252619))) (node (node (node (lf 319495) (lf 139647037456470) (lf 319495) (lf 319495)) (node (lf 3959791659) (lf 140754333827084) (lf 3959791659) (lf 3959791659)) (node (lf 1695823) (lf 7674638256163890004000) (lf 1695823) (lf 1695823)) (lf 141303419117745)) (node (node (lf 5435957261) (lf 16912842796) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833321) (lf 1044959918455324698) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232641372183) (lf 1153024871048380472) (lf 52232641372183) (lf 52232641372183)) (lf 3260681)) (node (node (lf 1270064574753816586) (lf 113262180548666) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9224227824150619963546) (lf 1044959920737026108) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 53332689952801) (lf 3227975)) (node (node (lf 6509830161) (lf 1008926169741606998) (lf 6509830161) (lf 6509830161)) (node (lf 127007486173379) (lf 1153022669206519822) (lf 127007486173379) (lf 127007486173379)) (lf 8855486620552901755048) (lf 11543830572))) (node (node (node (lf 1646727) (lf 138553498271751) (lf 1646727) (lf 1646727)) (node (lf 33538393350157) (lf 1022439170734014478) (lf 33538393350157) (lf 33538393350157)) (node (lf 122609439694991) (lf 7969849211738563002400) (lf 122609439694991) (lf 122609439694991)) (lf 17114783927)) (node (node (lf 1812127763) (lf 16912908374) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447573) (lf 1022408385884373028) (lf 103916265447573) (lf 103916265447573)) (node (lf 190221820583962) (lf 7969930291925018607676) (lf 190221820583962) (lf 190221820583962)) (lf 3277077)) (node (node (lf 12684845205) (lf 1144052856300486714) (lf 12684845205) (lf 12684845205)) (node (lf 1564735) (lf 140752723673156) (lf 1564735) (lf 1564735)) (lf 123709890961569) (lf 3375445)) (node (node (lf 10773096719422698307588) (lf 1135030266030194778) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7047159881) (lf 1153003977911222292) (lf 7047159881) (lf 7047159881)) (lf 1958059) (lf 138550680018998)))) (node (node (node (node (lf 548875) (lf 1144026464464650316) (lf 548875) (lf 548875)) (node (lf 15503532199) (lf 16107995248) (lf 15503532199) (lf 15503532199)) (node (lf 14698520779) (lf 7969714098252183502870) (lf 14698520779) (lf 14698520779)) (lf 7584211023)) (node (node (lf 13624369291) (lf 2064519) (lf 13624369291) (lf 13624369291)) (node (lf 11879669927) (lf 140752723279892) (lf 11879669927) (lf 11879669927)) (node (lf 101553901350691461164236816) (lf 6789194543922755797030) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 141304358953151)) (node (node (lf 10256777044238889312262) (lf 1135009372893036598) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 105015642742935) (lf 1044959919260631078) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305037) (lf 1153040265016705092) (lf 15101305037) (lf 15101305037)) (lf 3260709)) (node (node (lf 10805797015) (lf 1135039061183823948) (lf 10805797015) (lf 10805797015)) (node (lf 4228259873) (lf 5903597691702104670220) (lf 4228259873) (lf 4228259873)) (lf 8707908163813707907236) (lf 3457383))) (node (node (node (lf 7158066364012550996100) (lf 1144027563976278094) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046897705) (lf 1022413881831981068) (lf 7046897705) (lf 7046897705)) (node (lf 112713566560397) (lf 1153024869035114522) (lf 112713566560397) (lf 112713566560397)) (lf 13577312605488510992464)) (node (node (lf 1216014781417381894) (lf 112161729380396) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 1071961176731336846) (lf 1022405086678351898) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8855446076609906966672) (lf 1153025970023153712) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 141304157569248)) (node (node (lf 12416393367) (lf 1135039059707428918) (lf 12416393367) (lf 12416393367)) (node (lf 101717040857240) (lf 1022424879901212728) (lf 101717040857240) (lf 101717040857240)) (node (lf 140202833862875) (lf 999920077514719312) (lf 140202833862875) (lf 140202833862875)) (lf 3522875)) (node (node (lf 12819030159) (lf 123159127523406) (lf 12819030159) (lf 12819030159)) (node (lf 11953832472922519257092) (lf 7969930265536739541004) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1908841) (lf 3416479))) (node (node (node (lf 1368199) (lf 14630838362) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 1022405085873045518) (lf 11611234467) (lf 11611234467)) (node (lf 52232104501263) (lf 6936804522011184791584) (lf 52232104501263) (lf 52232104501263)) (lf 9445818464107209818288)) (node (node (lf 9731956877) (lf 12215287862) (lf 9731956877) (lf 9731956877)) (node (lf 12550840499) (lf 1022413883174158368) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 1153030368606601272) (lf 1777753) (lf 1777753)) (lf 3244301)) (node (node (lf 1794203) (lf 138550948053050) (lf 1794203) (lf 1794203)) (node (lf 4094124077) (lf 1022425979815510078) (lf 4094124077) (lf 4094124077)) (lf 1585320401457250336) (lf 3375437)) (node (node (lf 1843361) (lf 15033172054) (lf 1843361) (lf 1843361)) (node (lf 1035941177416278150) (lf 1153025967741452302) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 909421) (lf 126455917895782))) (node (node (node (lf 1646737) (lf 126459139104870) (lf 1646737) (lf 1646737)) (node (lf 97318390292645) (lf 1022399588717477908) (lf 97318390292645) (lf 97318390292645)) (node (lf 8191291231262545068174) (lf 7674737335355692335136) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2056411)) (node (node (lf 14161191059) (lf 14631207002) (lf 14161191059) (lf 14161191059)) (node (lf 846777897163571348) (lf 1022424878559035428) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 122610379350227) (lf 1153040264479834172) (lf 122610379350227) (lf 122610379350227)) (lf 3227927)) (node (node (lf 14832607387) (lf 8855365009061525962828) (lf 14832607387) (lf 14832607387)) (node (lf 69823216705591) (lf 1022439174492110918) (lf 69823216705591) (lf 69823216705591)) (lf 141302345441489) (lf 3178841)) (node (node (lf 125906229436579) (lf 138553767706714) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638012103) (lf 7969714097152671875092) (lf 15638012103) (lf 15638012103)) (lf 9224444023323630321834) (lf 981886982408585274)))) (node (node (node (node (lf 1204357) (lf 981897977390645326) (lf 1204357) (lf 1204357)) (node (lf 15503646887) (lf 16913317990) (lf 15503646887) (lf 15503646887)) (node (lf 13893197963) (lf 1153024868766679062) (lf 13893197963) (lf 13893197963)) (lf 16175194343)) (node (node (lf 9887797105876965343236) (lf 139654889193479) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879637135) (lf 1022407285433204758) (lf 11879637135) (lf 11879637135)) (node (lf 114912858316945) (lf 1153024869840420902) (lf 114912858316945) (lf 114912858316945)) (lf 9445881521099734106302)) (node (node (lf 1677910037) (lf 9371873831031705026614) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925158) (lf 1022421580829409328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 8191291226307494019142) (lf 1826911) (lf 1826911)) (lf 3227943)) (node (node (lf 10805764239) (lf 981897974504931406) (lf 10805764239) (lf 10805764239)) (node (lf 3825606689) (lf 1153002877862707212) (lf 3825606689) (lf 3825606689)) (lf 57731273252903) (lf 3391851))) (node (node (node (lf 565253) (lf 123154228576342) (lf 565253) (lf 565253)) (node (lf 15637749927) (lf 1022424876948422668) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323533) (lf 1153040262198132762) (lf 130306155323533) (lf 130306155323533)) (lf 13577312604388730732592)) (node (node (lf 1695887) (lf 138550008528940) (lf 1695887) (lf 1695887)) (node (lf 62125695672361) (lf 1022418280818081818) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569875) (lf 8191327243009885143088) (lf 14698569875) (lf 14698569875)) (lf 3326211)) (node (node (lf 14563877013) (lf 7600977394952135344186) (lf 14563877013) (lf 14563877013)) (node (lf 1531963) (lf 1044959920468590648) (lf 1531963) (lf 1531963)) (node (lf 17114603743) (lf 999920078051590232) (lf 17114603743) (lf 17114603743)) (lf 3408193)) (node (node (lf 855771900466610318) (lf 138553767608398) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1026930679425286276) (lf 1153002877996924942) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1621353597059530792) (lf 3441023))) (node (node (node (lf 335889) (lf 138553095938138) (lf 335889) (lf 335889)) (node (lf 1532075) (lf 1022418280012775438) (lf 1532075) (lf 1532075)) (node (lf 114912858300559) (lf 8191183119025716002848) (lf 114912858300559) (lf 114912858300559)) (lf 2023635)) (node (node (lf 11879456909) (lf 13691682892) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 1022424878290599968) (lf 12282388643) (lf 12282388643)) (node (lf 15034163400) (lf 8191327247407931654200) (lf 15034163400) (lf 15034163400)) (lf 3162383)) (node (node (lf 14698111123) (lf 123157785346106) (lf 14698111123) (lf 14698111123)) (node (lf 139100906021045) (lf 1044959920871243838) (lf 139100906021045) (lf 139100906021045)) (lf 123710025212065) (lf 3359055)) (node (node (lf 2617548835) (lf 1867862) (lf 2617548835) (lf 2617548835)) (node (lf 5436416071) (lf 1153035863346249742) (lf 5436416071) (lf 5436416071)) (lf 614443) (lf 16912908295))) (node (node (node (lf 7379454317793767374980) (lf 1867783) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 1022408384810631188) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092016033906830) (lf 990906277968871456) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1153060609606910140)) (node (node (lf 12013756563) (lf 15033860192) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 1022439172210409508) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 990900782423916606) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162395)) (node (node (lf 14832377997) (lf 138552156012620) (lf 14832377997) (lf 14832377997)) (node (lf 1564859) (lf 1022439175163199568) (lf 1564859) (lf 1564859)) (lf 8302034753247350751392) (lf 3391835)) (node (node (lf 8412490009117514285188) (lf 139652607492186) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564335817) (lf 7969822183543728963604) (lf 14564335817) (lf 14564335817)) (lf 16175177957) (lf 138550947823623)))) (node (node (node (node (lf 1335431) (lf 125358151082062) (lf 1335431) (lf 1335431)) (node (lf 3288670247) (lf 17047715966) (lf 3288670247) (lf 3288670247)) (node (lf 1679437) (lf 1153035863883120662) (lf 1679437) (lf 1679437)) (lf 17114718439)) (node (node (lf 13758472331) (lf 1008905284121002028) (lf 13758472331) (lf 13758472331)) (node (lf 16040468623) (lf 1022420479572934678) (lf 16040468623) (lf 16040468623)) (node (lf 132505178579145) (lf 7674674293757002055728) (lf 132505178579145) (lf 132505178579145)) (lf 141304359002353)) (node (node (lf 2214797333) (lf 119858981978166) (lf 2214797333) (lf 2214797333)) (node (lf 9076653868811560468630) (lf 1022435874480783408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690001999) (lf 8560262136579375169606) (lf 53332690001999) (lf 53332690001999)) (lf 3457325)) (node (node (lf 14966595727) (lf 138552290230350) (lf 14966595727) (lf 14966595727)) (node (lf 13356277955) (lf 8191075021639542636556) (lf 13356277955) (lf 13356277955)) (lf 128108608413863) (lf 3408241))) (node (node (node (lf 1613957) (lf 1106006) (lf 1613957) (lf 1613957)) (node (lf 12416589993) (lf 124809334849548) (lf 12416589993) (lf 12416589993)) (node (lf 8707800064226900869260) (lf 8560036935707285307424) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507057660081)) (node (node (lf 3288473615) (lf 1135030262943186988) (lf 3288473615) (lf 3288473615)) (node (lf 11879686313) (lf 1022425977399590938) (lf 11879686313) (lf 11879686313)) (node (lf 186922882859028) (lf 1153043562209460272) (lf 186922882859028) (lf 186922882859028)) (lf 3383707)) (node (node (lf 1269787) (lf 1135019268766269498) (lf 1269787) (lf 1269787)) (node (lf 1414164371881812010) (lf 1022431477239513148) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 1144037465621479630) (lf 3260741)) (node (node (lf 999903581619536014) (lf 1135039061318041678) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 56630687948871) (lf 1153009475066789902) (lf 56630687948871) (lf 56630687948871)) (lf 132506789388489) (lf 927836090298646572))) (node (node (node (lf 79791760605869320014184452) (lf 15033475168) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1417261) (lf 1022425976594284558) (lf 1417261) (lf 1417261)) (node (lf 122609573945487) (lf 7674692299359418548256) (lf 122609573945487) (lf 122609573945487)) (lf 1859763)) (node (node (lf 14027202705) (lf 138552291000398) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740197) (lf 124809335013408) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159866572952) (lf 7969849227131725791292) (lf 123159866572952) (lf 123159866572952)) (lf 3326223)) (node (node (lf 10805797005) (lf 131953878499386) (lf 10805797005) (lf 10805797005)) (node (lf 139100905971885) (lf 1022435875822960708) (lf 139100905971885) (lf 139100905971885)) (lf 141302345490641) (lf 3211601)) (node (node (lf 12013854883) (lf 16107044950) (lf 12013854883) (lf 12013854883)) (node (lf 5973286981) (lf 1153043559927758862) (lf 5973286981) (lf 5973286981)) (lf 1941707) (lf 927841587856785462))) (node (node (node (lf 1812062219) (lf 15436144742) (lf 1812062219) (lf 1812062219)) (node (lf 103915460010125) (lf 1022421578950361108) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434573) (lf 140752253616160) (lf 62127843434573) (lf 62127843434573)) (lf 2089087)) (node (node (lf 1243006692703223812) (lf 16913301684) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 34638307581975) (lf 1022418281623388198) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956382669815962) (lf 8191291221909447508030) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178785)) (node (node (lf 14832607381) (lf 119860458373196) (lf 14832607381) (lf 14832607381)) (node (lf 17114325175) (lf 124809335472216) (lf 17114325175) (lf 17114325175)) (lf 9445746396616225063072) (lf 3539291)) (node (node (lf 1368103) (lf 126458870415456) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1153030366190682132) (lf 1663051) (lf 1663051)) (lf 16980484325) (lf 981896877879017548))))))
set_option maxRecDepth 524288 in
private def p26300 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3512231c05108c535fe1188d7e9af308dc6bc428181b20a0210cc04f04310f3602883cc87a301441e843cb80a20f2a1e4c05107910f3e02883ce9a8701446a146998cda1a6234bc66d0d2d1a6e336869a8d2b19b434a469d8cda1a726a0c66d1a8107de01e81f689f719bc27d44f98cde13e21a5c671069513fe33784fe89ef19bc27b44fd8cde13f233cc66b0cf107862c381e08b5b160c2d64115809a0452053c039014d041601d81048b1b16042c645918b0216422d5c5830b5516a62c185a88b4f160c2d345a58b0616920fac03d03e907f601e81fc83f300f40fc41fb807a07ea1dac03f07690ece01f83b2877300fc1dc43b7807e0eda1ddc03f07750d0e3388342868b19c41a243498ce20d222c7c5810b1d164e2c085928cfb19ac33e467b8cd619ea33bc66b0ced19d633586749c8300f47204ded8cde37b25d1c26704c62e8a2aec55d09b1394e1e68585074e198a728c66301f63932727cc6319d215246774e4d8bd617a40488da49c97318c6638397195539261d4841d004612e22cdc6110b35391e200847d08a539167238e449c57009c20b8e2a9c8f148c28e89a89c8b26c429489e69c87105c05a80909c83019400f81f89c7f0134027831e8e4b186c24a864e8d7f1afc392471f8f461c7a71ec40509c938ee30d849b08e938e637b81449c6f149c273475b8f461d6a71ac5270d0137ee123834f1bf538ce10e8b0e936726cc02f4e3185260a6c1a54e2f80be26cc04d4e2d8c2e169a3d9cd5f0e691dd63ba87b30f06152a3c6c78d0f521d62711c5350af902be02180ae8d8b1e9c362805e8e0f1d940e487330e0d386e09780768edf1dbc375c7ab0dd5360e09c8e1a93a7131440a49cd8392271e71186ee8dc71eb437149b39c3e1b0a4d0c0e3021526664cc85190a3614744d04999933226cc29289d29333149c29489989347268c29589c69357273428f89aa932f148429189968d9b360c3664e2b879a11da714c4a700ed1dc63d387709c4f1bfc36bc7ab0dad38960e487711c471e9c3814e0b9c46382c4e54e238a4e14ac4d44e2186d60db4487475f8ebe387e3d686cc9c3b04ec70dc0db00ed386606e80769c2f1b343d686ec9337149c294899a83cf017c0f3870b0d85385616480769c27012c158470d8f4e1c32708c87b10fa01da707c0d500ed383609e80769c1714a44cf4e098586381e30e82ac9bfb19bc27d84f90bca37f2702cded09fa17bc25b84b504a6093c0174d4d829a1cee1ac8d4c8e5f1cbc39d877e9c0719b4332861f0d2d1ae635c87748493091c12481e48edb1ea43b64e018e761cba3c7c7a30f1d37fe1b7833e9be737cc4824dfd8cae1a726fdc369067d37e628c84e49bef037c2598df580ea0b2a6f9c5ff11f91d5e3d987569be318443404def9bd624126f6c5e90cba13f22ccc3bf0b3137ae1ad8347829a095c3388377068d37a62e28de7847e0cd26f2c49508e1378e205843a9a9317e435646f78f561bda363c6c700bd097633885ed04b609746a446bf8d7e1c726f0c5fb0c911e6630686808bb31e642ec4ddf8c321a526eec61d0551376e33884f90cc20d2a6ecc47f0c65375e25784e49bab160447e4dd384ae17ba6e8c40309c9370e12b8dc29b9f102c6e6c0b708e5136e0a684da9b9719c412b83790c4e0d0c32c869c9b93182405282889b8f1ecc3ba4dc58c2a1a1a3c4c6190d351aee35d87889b870534338837b069619646dd4dc189a2132a26dc67105aa0dcc1a244d789ae01cc26d4dbf8ce20dec34e4dbd8ce20ddc1a54dbb8ce20dec313869c9b731dd435f879d0c6536de30d85ee9b6b105c209802e9b6718443414db18d3e1a5a6d7c37f0d2d1e5635f87950bb11df635d877c9b5b1ebc3bb4dab882210340174da98d0212be25787769b4f0ae43184d999b321eda6d2c5850b0e00ba6d1c52b0d011d4e3d187529b431ec43ce4d9f8c1a1a0a6cec2b90c65366e2c085ff0b1936663d4878c865f0cbc2ec4d97877e16726cac5d90ef61e8c3cc4d93814a0a2a3a7c4e508521dd43d9874e9b23188c10c4d8f81d204126c6c6231ad91b1e3cd86c69b170b6433180f5063136261cf83ca9b0f00f411881db03f13616183832a9b071eb438040ed81de03b43314d45859e0d0a638c6691a8931be6378c7107ae31d2637c3d907c631ba6c0c03b026a01da6bcc59f07de35e26bfc1db03ed35f611982310509118e23183a5079135ce1268d72850300e41408437014d35e60278d789af7013c11a80769af3086401683cc9aef0fac22c84b09aeb19042594d738c460aaa6b8c05107de01da6b7c15d02c20bca385c7ad0e1535b6118804f03b60862003c00f000e000402f83c10d821d163d587449ad719ac2ff86769ad30fe403b4d6780d613626b2c4d10991358e31484769ac3055c0ac802e9abf1ecc3924d5d9aa6152a35cc7b30f0512be35c87b4895312a403784ae9ab711f420084289a8f351c27f4d5989a2152a2c5c5810b15355e37787a70db535560f182b304d51ce633586050cf91af635e87389aa71ec43c14d518f6a1c9e3d787269a9f0fd42e54d4d84a20d1a3cbc5d90f6a0cbe3d78796865b0cbc038832c8f631ecc3d84d4b89fa19841a44d4989fa351e25a84b7005d35162c18623042e16b26a1c3a507a13506333869c9a7f147c20083bf08a1171603580710595170e2e180750b89) (q (ReplayFast.packedGroup 6 0x167c6b68d790b2221da2cfc04d06260c343318e53074e0fac71183d088c708d410c428f808e2f0c0248bd314da29ac2a085490a8a2f5c5ef83eb08b23c0423183cf00560e9c2cf85a10b46198c186811500d635dc25585fb0c960a3c7ae4d8f8256363a7b1c1db03e93d862c9823d0b150ec630083b10b253d7e06b80df087d3d7631f863b0bdd3d6e026804b03813d66207850109f50dd61ba8d409eaf090c09c83348ca71b7437e46518ca6176c32844f58cc213bc27a825d069536fe312853d1b7d3d563ba8e3c9ea738043de86829ea30db43414f4f85a603b41794f4d857209aa6d3c5f31b4d3d2e29786949e9318341b58ef09e8f19b43338f45859a198a7a1c5af056618c26f1c4931bc53d0632c82ec9e7f07cc30182849e7b0b4c08082ee9e7736843404ea78c063a9a79ccda10c5d03ce08a80f501e6198a79bc40b0c523c7a797c7210dbd111679786b6887b11142ef843c8e0f032c38384889e6b0b6c12d83489e67165c1024f31825e08d418483309e5f1bac0844f2d8062031c35b471985d2041223ac7210de911be23784748d87187c34e42bd8d861c6415e4f2b8a9234ea2d8c223008e075c2d882050d921c240f247338e661b52764c0751d913ca606f84b29e4f10d42594f2581b212c2791c54109ad3a662848e989e43134445a4f1f8c123aca78ec13b09bd3c6e65e817317e938161c18e048b6300d42d881e69e330f6c3624f178cd2188c10b85a69e2b181c33e431d885a10dc2f74315863a196418a4f138246038c262810c9e2318a42394edd819e3b7207bc0f70cc507760ee81f89e1f158c26c4f0d81fe002c04a4f0b80560f32784c30b0606198a388c7110da53c1e1e984e09e0b16241db4f0388620eca780c45907913bfe36487088dd31c443744efd85fa075c1034ef780f63bda77dce1f0db13af607f8ebd02153bde0568ef70db13be6073814702161bbc37d4ef79c3e025a77ac7351de71ec4341431b8cbe195418d4ef18bb21ee43414eef8d063bb66a8833e9dd7105429c84fe9dd308e40fc4ee785de0bcc772c23b03ed3b8e08c8ed501ce3b8636d86ef02153b7e2c483ba914723541a788a29dbb020c0534edb8816143c7404ed981ce042276bc13505ce0cd276ac07f01593b4e37781089da30f8c5bc4ecf826a0bca766c1b508d93b2e183812f06653b2603983329a8f0fa46a34ec783ae0792762c0ad00fe2a4a761c27703ed3b062c283cc9d730b5475c4ebf81fe3af637186ec9d5f095c7574ebb84521b1a75cc3711d57095c1a5435985aa0dc41ac4945842e0c7a1acc2571d550d0e1288359068524ee4a2847d12751e8633386270f413ade12682889d6b09341564eb3849a17ba758c1f305e53a461aa82cf1d213abe1aa8d449d5b36d42f74eab869605bc1a14ea9810600ba753c1f30b193a9636286da9d4701d403884e09d4317b41444e9f82720cca732c3591cc93a7637186c09d3707cc30185929d33103c7404e978c0e3a561b1867c86830d3c12383409aa713443428d530a993a4e207850909f93a4612b83489d1f1df4746c7bb0d093a2e289867c9d131ae47154e8784a23512742c1eb05093a0e1d183b29d03182405284409cff1ec427285d50d0139f62d783bd0b4939ee31185a49cf30e7c1e44e778c3e19941f683fb0b4939d630f86650b5a169411b85cc9ce731e4639844b177d39c62ff86749cdf31ec63984c5182139b612b82b09cd717fc2c54e69827a1382733c2430b8d399612883489cc71b0c38982029cc30ab415782550431397e264876d0ef1397611186c49cb7095c1a14e5983e60bb272bc7b51b5a374272ac6b10db138c608686eb0d6d38be249840b08d938ae2018df89c0b189c34d46b98d7215323d1c47d0f4536c63ad877a9b5f181428986749b2708e40fe4d858482171a6c1c2410b951d663ac8d4b8eda1322237c5e508dd351e1cf83cc9a7f1df427249a1806238ba3d7c66f1c091eb611d83308f57006c71547a98cde351a3d3c6711a951e8e3098d3e8f4319b46d7479b8ce238c23c9c04513411e4611f8d82849300d4124478b825e36123c0c6091b251dce3368db081ff00cc07f41e9806a07a20f2c03503c90ebe01b83ae813300c404c40958062025204bc031012d026e018809a821b0114086410b808a042a087c045021d042602281088157010c05540ad808602b2058c043016108160238204840f011c1034203808e080a105c047041508260238208878701241e143c580920f121e0c04907811d463d787508d6b1e6c35a473f8f361cfa387c79b0e1d1b463cd86d08ed31e6c3c846dd8f361b723b1c79b0ec51d263cd87488d671e9c35947178f4e1c5a377c7a70ddd1b963d386e48e8f1e9c3a347558f161d522ecc7a30bb11d963d187a08e871ea43b447338e661d0a3a6c7330f251cf639987728e631ccc3b247218e661d3238dc7810e611c663c087208e271e0438c47118f021c42358c7ad0d611be63d6873c8d971eb437c46c98f561c4a125c71b0495017e365805e8d871b2402f46c18d86017a35bc6c100bd004e35b80128d6b1ad400946b38d66004a358c6b100251dde3da87af0eee13b2716c5831c591c962fd87248e7719c439d4d4d8ce23532704c24d1c111e2633687889bbf19b46ef4d91809e36426c7c03b1b1d36260288d889b4718546d14d458ce2) (ReplayFast.packedGroup 6 0xa2c14482391f1a058c0b98e3f08493e36557816914e6052c7d980ff022e3e3454a4fb381c2038c6d2804d15291c6e0b68177155d0d4636786e50082181c1b1867d1f9605dc04e817d14e603941a88ad10da7048407f4351827e17ac7e083511ed63ecc142435194e6039456986d30e361b3c372865f04be0bcc0f8835101fe0cec08b8ad51d962a527e5cfcb027e010430383630cfa14442f58fc10cee19542f1865d0cbe19ac14582891452109411c81731c7d3f2e09f860706c619f428885eb1f8219dc32a85e30cba197c335809305160a2411c8ee9084a0ba40c18e3f9d3e0b0c1be86ad1c7e1a740cd819f1ca12a7e08b80e3021129fe32a865f063e38fc0898e4c94df195432f819d032e0c7a212c6070bd60d8c144828b1dd2197c020867d1f820bbc79e817315a22b4c1c28ad50b020a6c43c8e4c8083160430383630cfa144c2c283b90a22142c2f58fc10cee160c12f8a9f1f863f2c14582391dd210940b482e9020229bc5a38ab9167a28cc595803707c2030c7df8125045e1b3c362804700822c0414b8e4c94df181c1b185eb1f960a2c54f8ee90cee19f4289850b0a2208e421282e90b0216141dc8a6f07262cba537c38904be0d8c54f85830b02181c33b8fc30bd63f2c14582391dd219f4289850b0a2210940b482e914de29fa7e7c6cf038a1b1253fc393166d29be01b858107c20e4c5188ab7165a030c03e8295012a2bfc367804704461b140e289fa884b160c2c08fc3038616141dc865f04be060c7d482ef027e3f3c16186ad1fa6109451b83e1071228d414a8fd1017a0a6c51044258d5a16042c283b91f5210945408a6f071229fa537c3e101861ab476582950d2629bc53b8a8b008a046411186c513421c0c21181c9150a151479483f7150d109609f82b30b0216141dc811f1faa1b3c37280ff01c60e242128b4d1d962a827eac0c3027e0acc2c085850772025403d83891faa10947ebc29b14b93f5632a85e30d3a06ac52d4fd38caa178c5218b65151a030c7e9809b012a108c03d8b7914d212a422f829b0d393f4e08f86cf0dca03fc0718389155a3b2c5ab4fd1944628b408f804704461b1c37380ff0712038c51a8ecb14493f3e51982c30b0216141dc8b3d056610926dcc3f709c110962c08583141a27b44c58a0f0c16100c2758423084a36e27e6c7650ef53f2e3038363153e19f432f817d04ee3f261798dd49f67197432f823f066a018c09780fb1b493ebe7d78b6507ba2de2719cfb31c662be27e1c6430b852a7e2c0860706c619f42898585077214442f58fc10bc6197432f858305120a140b6809d02fa3f1454f8f7d047a0bbc2e4806700e6369419980fb060e0aa258bc127023e2a1a54fcfc3153e2c5c093811f09ae2a1a58bcb17072a29e258bcb1700ea01c411d84e1165e3f1e25d8b32962f197432f85810b0e07e41778b1701f636940318fc701ca038c5494fc781fe1b84375839506662a6c17b8108962f0e541c48ecb162d3f162f58fc10cba197c2c085830b0e013c6be82191b0e3694177830901f52a7e7d485830b0e2d1c58a8b2b157229f459e822d019208ec08f80e507c203fc37386c7008e01145808a9f061208627e1c65f0b02161c19082ef03f201d403884e1072629f459e84bb16813f0601e803905153efe0618fbd80fa0252774c5810b0e3ba27ddc0cd017e29827dcc58113ad3ede0cf82b09f6b2cfc2a48b409d9f0cb476783329f6708a41118ae69f6300dc01a8aee9f5f0f941f08b5c83cf075c0f34fad8186032c51d4f0d8dc63c327d5c43907713ea6019803715013de67bc8a729f4f0ba47b54fa596f215245c14fa3808e010c5294fa18c5a0af257ecafd164a087c5874afd845a088c57e4f9f87da3b027cecf9b15ba2b842a18ada9f373e6c5b9854516ed3e6e2a4854717013e66543854915093e5e1f684e09f2b1bc40854f938c8a399a7c8c06d00d60cd27c7c07300ea0cd27c6c04d01e236927c5c0bb0d8d3e26061807d012a1b3636681c89f0f16042c182430b9201cc19a4f6b8b02161c7b54f858232042a7c1c049008a2a8a7c0c6930d593dfe5ba854916fd3df62c08587047a07e27bdcb6709762e127bccad709762b727bbc5810b0a0eda760c5831d813dd65c28b7b0a922b927b9c4311ee30fc41da42c7858e090c3254f6f85fa2a527b6c3f101b210cc2594f2781b23c9a0acc0d90955055e0ac81571b493dae11d81f8934719fc4cc89a29ed32b9459c8397164d2aae5b78b81098a2aaa7b3c2c30c95377e34f8dde9ecb0fe432280df09613cc6312853d1a811ece1b48dfb0f660e6a147c045051e2ee2780c5db0bc20ab26c5cd871ec62186301858a8b4704c408a45a1873e0eda147c04917a60a3c2cfc13106270fb426e430d882a11ca147c28f177e04b40238bc300922f4c5368a6b061a0c4c2d180f28627011c5e1804917a60c3c0158029043201d41e6430f825a0452186c28f177e011c5e1804917a601345368a6b061e0c4c1868309179e362c3318bc7074e12e41c5819b178a167c72983d107d6105414c84728b3f011c10b8bc2851f2f6c0238bc303860a3c430859f0b420c3c1848bcf071a2f1a2d0c04917a629ac53680471786168c2d08bc7072e0e345e28295179d35e63808d778dc603fa2d0c12f1e62045416980f50cc5167e0238bc300922f4c5368a6b1a8e))) (q (q (ReplayFast.packedGroup 6 0xe841d94d4586ee3512866c05f0e621222865c5e509fd32861ad86a6928b19a44a24c4999420e2c1c68c48a19301bc6fa4ca199420e3c62a50c7809a012c0df50c581be0b2a25cc3a90971376e6ed85ed09f5430e4fb89c30a4a278a860c51120a9384e0278e12a17f172c2c650bd9ec201d41fa81f50b1942ee6548389189142e62f9826c9a9f16346a785929b070fd46c150b78a6e370a85ac2b101a60b2a1b9c14d06e542ce29a80b703793d862c98f6103e93ae60a68eb886e70b541b9834a9b9b18a46e650b186da367a6dec2571b79375e71a85271bad42be6d387398f2a1e72286c50d0e713a161278e849a8b095c6a250ad814a073c0c450ab84aa084c0f050a98a62429e28290a71ac213e427d84b7083600ba853c4b5083213da852c40f014a182422150a39d9e0bb2850c1eb03c1427e0a68e65859e399284ec5f90ced426e12185cca13309342fe85eea12f31c478b909587de0f2276dc4931db538a62528e288133087404c4005809200127e2c5dd1f89354e2908d529ca70144729474f88061d3a1d8c35d076141ae1f3906aa01b039c806472f81ce1cba849c1190391424609890768d2f013434b508f82423f9a7f5c0c11fd53fb60608fec88c30f842304fe9823a3fa2163c5fd058d2cee1908b3aa11b02ec77b4f3384463cca83ec0d720f907e611e81f8a1170d84745505386ae414a7f7c5591fdd3fde2b88ff69d8f08747634e958bfe3a5271fc5dd1c7d1c6609a87188b33184c2cc4ec384723b0a3c9c1170f251dce30c8772851f010c14745a187d21682798c3811e61418e1f98f768d8719943614e7987d239e26c4c3e91b1135fe01e8d7e9ea718a405b82b09bff0dbc7a98dfe9e3f091c6ff47978f2e36ca169c2d320c510be78f842f050d42261618eb6a10f0d8c33d4781839a072c03b43b183e61e041d88253049e00bc169810105e54216207850909f50d7e1af86769ddf12bc34445d38b9e174c77750838cd216b2840c3fb09c1383611f8e0ca0ff0ed401380a6a0fb08e413b82caa0f70fe432290798482173283bc309022941d61fb84dca0e7011408e86c4a0e3162c0fb506f84463b1a399c05d00ae026c39983ae801f0f0400780aca0db18a42384edf87ea3b7a0fcc58903f141ae117906982521b12833c5fd0c9941962f385ed08ed411e01083b29ad30364823408f848235a2046c08f011a17ba831c2d1005d418601681f6a0bf0e7c781505d88be386606a84aa8d2f04b470c41538c4e0e0c34b415182a605446d2505b8802109a82cc3eb0795355e76a80e71aad0abe36b86eb015a002c08442a7855e179c1535057942641562ff867ca0a73514828c5e10cf93476129809097b32f64694844b1a39413e30b85a4a09b051c37b86e0a0070f741ce84492005412e1d99019074211b2824ce1f2021411e21980a69fe31b1436d80aa81f30f247f883cc81ef03e407b504580f602ec04b500f873a403a821c1d70405410601b83dd0d8d40fe2238ed4802f007400b813707ee01da81ec3ed00ed40d62a481c89fd701fc7f5472f80fa00c40658119008a1adc36090350dd61bdc70f8109028e05147df80971bf61cbc6e8503b86120cca366c6cd012d40e638081c8a06f107c04b50358196151c02290338d8e1c140e450318c5612a2817c597041115761f6813b0ab940b620f83b2936701f406389b3202540ae1268284851b159c78e428385061784146502980560f22813c07b00b2387c1d68096a04b0434811c4750789355e6ab81089af335e40e4502187ea0eda430c1f510c207e280fc3f309b9407609e83fb09b9406e03d80aaa0330e7c1f483b2a02f10cc255501587e61362809c0c70846025a808c07d012d403e1eb83c0a01b04644e6810aa01701ec05d80aca01317dc3255007827a0cca802c3ed0791400e26383c0a00308f46b84fff8cce1a627fec6250d353fee1fb857109bd3c660248f18802b005400d80769ff30b7c3314f0d9c3e3c327fbc3f701ba12aa7fac3a1076935d61fc85691ae93fce12185c89fe318842d34089810e02242f74fef87ee04c426c4fed889a02b2782c3f51e093d8e1188f629fd7112c0564461873a165c1e1445788ae11842f74f158c4a1a72779c36b1de50a7e1af8f1485270a4c14f85ee9fd31314085471181b210b404480a6813302643888ec69fcf039407f42078e26081a7f2c11901ce27340844d6780de359a7f1c21d03ae07a27f0c24304761632002c7490d8e00141e04fdf87d211a473c4d6981be35a2781c3f11e053f7603f80aa96773f641c68b3a9fb713145564b1396262c541cb8b2a96270e4c1ca8b129fb30e4c1c48b2c9fab022c6d24ee3817a3b8a7e9cac30a922b0271fc5eb1c7d3f465988fcb8a922cca7dcc0bd14c138fe1458ee9051110963168ada86a329cc0918adc8083181c1b186770cfa17ac2c0858504be144c28883b900820d442128ad71c7e05a40be8aaf051228a403e8f8d012a2b6c05d86471e5212a452783f707d6117c56e8ad915c23ece2608fb89f1b108c063809a9c7f10941b180410b02181c33e85130b0a0ee428884d71ef11c6e033806309c1109630383630cfa14442f58fc10cee19542f1865d0cbe19ac0b1817702e60a2c14482391dd238fc17743518082181c1b1867d0a2217ac7e086770caa178c32e865f0cd61b3c37283510e36) (ReplayFast.packedGroup 6 0x43ca84ec50521ed42462fd91309d6719ac7594f4b8a7243ea3d3c69f213903d607a909089ef1a8427b41558a160d6c0aa91b10f4d111602384448a5f01b425945038bf6192a27bc5030cea14bc2ed85df1e96195c27b442f8c3a0b0c21751c187ee12aa843c607210d169633285a4a37f125423651bd88f211028ddc3610a2219e28dccdad1bf113360248045099946de2ff90d8a36b01ac25551b3816e358a8d8c5df0cf946be30784810c5d46b603f8ef8a3570eac2d78e6aa353045c75ec0e31d79469e29b8e049bb317c46ec513d829e44f233dc5f90d4a144433d51a5873e0ed213cc1cf04f13ede0d08fb69ecf17f430e8f66a347186c23851a1890218ca8cfc4870be218ca8cec481131d3ab630d8eac9e873a9c7a18f3ea337091c2f985d892db1204243896ca30719ac8c14e57893614d42bd46899cae1a228a2d18f0a5245121afc60706bd46663148eb4a32f0f9c3625195849a187416182a8a32717b415551918a3a37428c7c6150a521a228c6c6150a561a2213cc50504f1462e12682aa84f314c40a782790af204dc0c351898bbe179432542798af241d42bd426f84de09e42f751878c2e16a2208c09f082211028c2c12b0229460e3148eb2a30300748c051698c2e45a289ec5092279460603181049b0308fc6c0517f848e37fa73ec4010c5e39f4228517d829e456a8b4c5f722d145ee1fc84aaa2f335b41545177849a3cfa6a6c247080235328bac60d1c6945ce1b0867ca2e302dc3148dcd22df17b4156516d81520ac28b5c3610ced45a62dc864aa2cf187433785fb2265459605b81be9a97352c3db458b8bee162a85fc5fd050d1676308859ca14b142485250bd83ea42f485f4a05930e26c423f8a0485b302fc7ee42d785ae0b628b1c0bd03914586285829ea2bf14ec702515d9de61c728adc4150a7213ea665cc49199507be86c81eea2af13dc0b784fe8d331a648ab869ca2b3142c6a451578c321aba8aac53b21bd454e72b86848e7705341bb873a9a9319e46a4867c9b5336a46e851518efa37428a7c23f1d3d45366058d3909763442745c6051d15452e2948e3ca293186c24a864c9b3b17cc6ce4e8f8a4e3a3c71b50fd9bda43f427e5147881612546e64e2d8cd238b28a2c4af1c79374e30e8dd2a28733bc67184bb17f145061fa8f76a133187484c513f98fe336c1cb8cbca27b02940c4513b869e22fa89cc53b21b944de0aa825c9d5714ec1bd815b1d5544d629d9085829e4212899c40f0a123a4c6f690fd896a12dc87e85ee9b9f186429e84951b9d44c624a840b087d44be24a840b1d01440e0718117220544b61c1853d1e2944861ab9120a2570d6c26d5129859a040c19482ee8b4b187c2d24eb38c0e01047594ce799ce19cc69343bb87e60eea3c3c7650f0d449e1c191258a7a1b0a891c47d0a361dd46e850d9807e00f42c941ef83de4362890c2cf06f6396a88fc37b1d5d44760e18182a223146c71e50578c4e415a87cc28302fa0bd227cc5050a6213e432b8661039e44441be8f5b21f20c5a6aac5b91e2d16362fb864d1aaa163288dc12f1bcd445e2f48662875b0eb488b50ad8a1e0d748564ca18a6a328288cc1271f11445e2428426a22b105427d51138a4a38f21b8c3e506e1444601c803b03091d7e1f2903286e3031c3af809686870b541b883429943124c650510f86ee42ca886c39907360f9411780cb024a40ca885cf311379436e1c190daa213013c02885aca20f100c214475f8ebe1222882c0ad1c4f389c0e446cd80fa030c36651039d7e04226bcc0e5023e35e282bc3830d3909ae13590570d4a287a880c12507ca1c1a82bc26b20ae241a855c2d7215543fe20a852d09f543f612c8255005d416e23f905aa1f710546e6505784d643f413590fb06c2415a87ec5110d4d43ee13586a6a1f3084c854494586fa251287bc14f0a6213e287ac6130bb13f8630987949cb3073c2bb40a186ba3a6c75381f31d6239647f083f5050602846c042d985b200ba2d5c6690b5543b630790eca1e718a420a85eea117181484550f186fa0ac2877c0cb201943b623f862ea1d709346e44f598a62053c7ac4d839dba061250ac5c5218109ae50a86a10d46360c1358904a1d30e0c361426b8a6e286486f88c70572258c12385f3069e24c41b48dfb0f661cac6af81c30e3e1cd4135839903c60c8431383830d3a19647a082f102ce040408181150375360e35089050d461a8429b866d0c4e0e0c3618a111d363a9c6c1842ea1b7053c86d50e78a1e42b2850c2d12141169e30f86650b4d43961f983b2a1c70ec41d04e8786ba07440818e86a143093c85050e18bbe17b414550db8a5e14146fe442f849a0e84304824d0b023a6c0f9842e874316043018e9b0742436a86fc62721bb0dfc6a04421884218ca86cc59321b2163286dce9b1d4e43661fa83b2a1af0d3c45d4a15942a1a943518a1ea16f0ddc75740d781ae029a6a6c5f50bb107ae0f5828a942b42dc50a437986f23532743c50f014a06321a9c3531d0d435620284ec9bb3183c6ec50d380da01ac1994eab8696179c2f6869d0cae13fa661c3791d5513ae20184ea993b01ec04a8efb201531466618c9d072a3142650c40b1b9928566f58ca114290e861d085eea1a30e841dc50c1847e0cca828d0510691328665090c10d4d07be0f7802e9ec33d8485e83b2a19f)) (q (ReplayFast.packedGroup 6 0x36403b4e158b02161c01e82391c2a07da0a8c151069544161f88f76a1ff195432f865b0b060fac72950cb82a20d2218dc6550cbe0c6414a831aa15f05c40ae8e4ca0b73ed45694d618b0e16146b049bb8c16183c4dd503d94f212ec58c50298bba05d40bb867c80d301a403386550cba197c32d817302c63942800c17708753f5657d8b2704ca291279fc6550cba197c32d819903263942788c5830b0a47e26b0cd611bd93ae62c08a129d5718b459343178caa197c14d8297062d383e5898ad315a20e4456742758b02161c13a8de5847207da212cae3084a2b3a6e3cb491b332ce41c98ae49a5317a42c085dd0b0a0fc461ac441077130960788fd497bf0fe44314a1b8bc2179c3254a1987ee383a507cc7f1a62151c69e4a0998fe34e42a48d308f1b0b9c19545998f461e342cc4a0797ae113c68d4a039a6634942258bde93ff1894205847693f737c44ae49f38c360144025840b1bc9279630f86652211277e031806709b9217e6e6885f2365273e01e9000904b0fb481485a290472094411802e937b141487f498d8a8631924abc15b1d56196433090ca925b13042628c24920701ec88248c5872a0e3c670450780a240f21afca19118a27cc285895706be26344ab854112061abc496813f118a27cc20785070a7613ea4c6c8c513e614ec4c689df12ae1504481892d027e23144f984d709a226bc4de8415139e13ea4d7c541088e147c23e84a91a5124b649689ae939f255c46289f30a8227924d7c903118a27cc4ab8541139e26bc4de841509f6279628586ae935f255c4d7851f13bd273e462853b13e526be4ab854113be135c2688c3492bf0da4681492d918a053c4f94903918a457c4f948f783fe45b2462c9571432231450d851d1206144c4c68dd10efa1eec47b86849207255c4628a1906bf15041af8902918b28644628deb12bd23164e789af131a37446e38783118a24b44ab89df1ab2442a4d7c9af1431231650c89af12ae273c50c866b131a37443bc877f1b8e1db4700878313be134426483bd141e37ec4628d590a9626f423c86250a7a11b42f683a11205273e4ab851913bd23de47b836b12bd1a6e31286af0d35255e05089571436261629b826b1c09255e0508a19130a257c1b58957135f422c4814957939e1ed46d6895713e626344d78dd08f2f184412385f50f2d273e4ab89f30d0a26be29389de930b42dc48149578a0a14c40a784fb0bbe286433e83611205248e20291131b62115247bc36d1d7224b245ec40b1e21166e6d98d990b35217e1f583cc8f2b19bc88b84fe8143281c05089e50a1623dc1b0905513f507be25a84b70bbe07ba33cc3610cf11c766a8918c8143273c9038957014228241b58527140e23dc84591531309028650380a10bfe27ea0f1c53d1c09028650389231e7e1a7c50189850be2100c50380a10eaa1df490389571ba223dc4fd85170e3a078c45e8e9b1d4e217c1fa842720b611e44d786252095078e123834f03c51c76307860b135e449c4ff41e38f2a42bc38e85af03c63d3279fd16b11ed248e9028a0690c7160c2c085c890bf0eac74d89fa86bf0d846a440a1940e028479f86ad240e255c42f824706bd217e0508a090e5a481c4ab836b067e0d3c1afc8f706be22f2050c8f70c4e0284491872d240e255c6fd88bd049a481c4ab8dfb117a19ac431885f21c627ea050cf3f14061e94396920712ae028445e8247069e0cfc90489af239a4802050c607059a3cfc50187a510c6422c4c28f31135e376415980a113f5480684589849e7f48044fd8f3f11ed480645e920b117a1cb490389571bf6248c3d08a0906d64802906c5f922d5482e396920712ae37ec49187bb2416282434f8a06a417481c4ab836b0d0a36cc34189ff0c2a3c5c4d78641139e149c7a589e4a3eb1df43dd91f4a413481c4ab83691e62248a16dc23d03ed096e16d825b0695481e0a68dbd059e23da902d08b11ed3a7e17982ef04763a7a6cbc6131b2d480e042802ea403091c1a7833ea3ff18ac35651fd89a2278a4d5c999135507be20d840f03dd33ee2a38cfaa3f7146428f89a8a37f102c8df4009801207920f3c04703cd432e865869ca3f30fbc1e550898bfa4222280d1f9087512862fd84a1081e140421d51f9830210fa83ac13120e939fe6e38e7e9ddf12bc7775195842e46528fbc36d0d0947d61b586849bc7102c30d84a10bf611b428785a11bc547ce2f68465056147c629d9056a3df053c7494ebf81c6045c75f51ed89363d2a8f5c52b139147a626889e0a3cf183434344ed827e13b28f2c4d11971478e13586aea3c30e0c15451df87de08f42e6459d8092011c2ce51dd89ae3412777c6150a521a0271bc5271dde38da8e9c40523a5476e33f826aa3b30fb41e651d781b60b2a8eac44b183d474e30a8dd6a3a318346eb51cf882a46ca6d1cda30f761aec6ac51cd857237626acc47d0a3e35628e5c47d0a3e111c20f854109a234dc6978d67238147262898d368f3314843cc4eeb829e3baa7ffc3811ffd471e28e8da89b3704ec03b83ed07ee11ba0f1c1e31b35471605b847083cf08740f349c78392271c54f51c387e600fc02580d31c1946c665c8bf5097632c289bc38f199944c62058495087505560aa850b226d378624a861b1bc13cfe12682c306ba3cfa6e9c6711ba543ee1b18e8aa1ef0f841d750f38cde) (ReplayFast.packedGroup 6 0x3b7455e8fdd14b93ebe3c58b1905921c2c1a98b051cce387c7d78a3702ee2d827d7ce631f7a2af4772c16316c1398e2c0858704be09947728aee8f170b243858353160a399c70f8e6314ba1e2c51b807b1fe22b5c04a825f1bca3ebc5774ff19cc629743c58a3700f60b243858353160a399c023855d16ba387c019811f24662bbc822821d0d8a1c0c36d80ad08fa07223c5ce6314ba0b243858353160a399c023855d006616042c38ec315de08743c5816b157a01fc0ba8ad7023e3fc23c5c5870b023b0c5778e63047e0d4c58282c90e161b8c07e85e30bd6197c1798ec704be42bc0428abd01ca03fc08b8aa10f160ac2857c5e90bba035c21d816d02ee2af456b902f81ca48d2788c5e90bba09ec0c0843b1db9398e1a98b0505921c2c7338fb10aba3c4456b811f1cc540060b78b609cc72bbc10e829b169a398c17b82ff154204bc8604fb1809608fc1648e1f0b02161c01e81f71d86097c51b8f0d1f7a045c55e8c2515413c46164870b06a62c145778f11146e3ebe7d7922d16793ebe0bc8b609e23171c8004e6796ba16042c380cd0182031c0658b1914ba28dc56b8ec320022bbc2e3c25f1d8d0d4e2ae8b5d06a603340608b19052e29722aec3d30ab90d4e1a9846306122a8408b85c705ee00cc36386f1153d0d4e2c0858706a61bc436e8e6716320a5c52e901b015e28dc223844b1d862d6c5778f1104522d92733c463060a2d342c0822515de361c172838716790b2637682c906a73ec423142c980662c1402382c906a62a8408b8e671f5e1b04817910b16b940be1a98aa101c640bc37683f707d642bc5af510b819a032c58c914f15ad40be1a98aa10dda038c32a865f0cb6160c8178b5f1ca642be7f48b5aa05f0d4c55086ed027a1e4c7eb8b630ab213627d7c5830b0a0f4c2ae920b16ca0f6c70ac3cd16b515762c085831c290d4e2ae835316313ea605d901a8abb15745a685e30bd60acc0d782aa9c2b3fcc7d7455d86ce178c2f58353055111a62c085830c5618b42e18b6486a704bc86082c9960a011c38a80330caa178c2c085dd0b0e0bdc7d4804d060e04bc1a9869d16ce11a45b2923b044608242cb8b5b0406075c577803d1ed608ec0fb82e500821a9c35482c91c520fb45ae864d16be3b0c0918a37018e1b02234c5e316ce17ac2c085831f860aa21a9c2f70e2a16042c1835300b6047c0918ad716be15745ad902f16ca0fec7f94353860e2d3417b8715006616042c38e671c2a2d9491d8ea50406075c577803d1ed608ec0fb82e506a62cf42348a5d017e02ec8854469809a160c2c28c25157a0cec4ae859716b611a41e84e159c2a04bc02682f7008e1c5485782430b02161c01e807717be0f4c5ae86c1018e0334885ca371d862c62733c21f04462c6491b8b649c2b04bc02685810b0601bc885821d043e088c5778b1916ca3854733510b817201bc02385810b061b0491d8ff316c942be8218aee9f530bdc3768fa89faf160c2c284c3098e2d7c8ec8b5a9f630c2417b8fa9953e2a82752c04704461b022e3c047008a2c141848aa0864b3ea4192812502362b5c550804d01d2065c8574325864a3a942e38221008e16042c38e631bca3b0c12f8a3700621b0435b8e1f0d92080c00680949cc7011c5778fb103ae398a752c5c71f5200ec11080470bd217ac2c0858705fa0be45508b4d009a03a46d29241035e06940488ad714ba2af476181251fae3f747d88ea48b8f171c5b34fd7817a3f5a7d4c3211dd22a040908fa9044207fc023832516ce171c88586c08b8f16042c183d32476171c5b2523b87a60f6c91ccec116b53ba632f827505de3ba2885c70b221548de2c085831f862d9a391c3d310c63eba192c221246e2bbc0eb923b163248f41928ad70d92490410143258e4648f456b923f14ba02ec51b83252471490617e82f9154206645a64325a47a2b5c02a8221070a0c945a682fd03322a8291fc72300aa088414d8b4d05f20c9291ec38d017a3f5c5a65237a46e2c6491dc0c9018a0e4456b8a37247305d459e52378b02161c13a8ec3167a28dc1c9838501762b5c5a6819d14b940062f485dd20023b722e3c2410c86171a91ac11f01fd48ce6f2825f012948c62319223165e48be1cb8b18a45b09a4763516d84420bf41014fd9817a032452a4b3b8bd617748b64b2b9fb22cec59550af807642ba53cca9b01d229e2915c5e30bd6384a914c2ff1539489e59b82f9161d489653d839714f1488e2c18587046608627b7cf6f15a1488601d85870b0a022c075802ea43f05f4726521d95322ab42cb8aa29edf3dbc566521b8296369290cd21916d1485690a8ad89da33b441f383e516e53b467688b829ee716042c28f72a4332de42cb8b08a42f16042c2850907714856566859715c5484e20f83b8a2172bbc7f18b048f1b04d43c644638b06161c2315067946e3f0651e84bb14450b262ee85eb1f82178c03b82c920ce442c1425211847e431281ed03d163d432e2f5865f21953e4e2c0858307f23e4a907c3fb10c5482e1218bde90c709044314de58b02161c6f25209872a2cf2903ca33167a108c59f52058b0216147bb83b90a1e34a2900c29b063d3dee2bf80a0951f3dec54751f994522b3c1328acaa36707dc1728288a31b2ac455a8265144d45b604e828aa24f232c1a78966a22f0d2c1b2510b807a17ac2ee828903e2)))) (q (q (ReplayFast.packedGroup 6 0x28e42278a409633160c2238d8915b2112c5b0417583ca16040ba8b190b422b6258cc1e5220a2c625adc14924352c660f280a90bc617a42c08ad708e22c625a6c5810b422da20bac1e516b62d84882817511b705c40b98b4c82eb45048828b7907b60ef42f180a90bd62a140ba88db02722d9c06d82b1007e35ec91183f305ee0c245b98aa51e261bb470f8b6496cf02a42f185eb0559236e5a885e9077a178c05484711662236c1c58b1c91b7197c2c08ee905e2236a0baca850bd2178c054847116ce0a5490c8583104200fc0ba8f3e96cf00cc5bc804301522c747dd822d20c62dcc09186c50d9e2d962c0858507722dd420f8439208a28ea5afc5810b062d7a5b1c3d920d12d868828ada96bf19146c24b5d8612118a5adc1e516b62b7c06085810b0a0ee420f84391dee28a25adc1e50bd20ef42f180a908f211c42c08b198b0a05d41dc80a9169a485c831850f1eee01a420f86550bc606640cd869d211a2c6475c41758bd2197c2c0858702ee40a40ba8171167a3a0477388de969b17a42c085dd0b0a30d259ec5810b0a0ee2597cb8d1d562dea58cca3d147629042a189a295af16042d047e185fa1f824cbc99713452af65bb844b16dd2aae5bd8b8b0a862e12540caab150213042618aa295032dac2638aa6946f01340788e62859311342278b68857b3bec04a41e596c20af40f28a8102e62b5c164812716be15945b342c983ca2a040b98ad702fa28dc0b48abd02fe2cf41648fbf1c3e1c0406182bd0a820722577c0c320192a86073810a857b0af40f28a81007617a42f58aa1009a03a40cd81a7036606c46d28ad7169a02440bd838916792a865508b1915de2af258cc2bd03ca2a0401d80eb029606b49158da495df07945408aef02e62d82577cad715de2d82582c04b1d512bbe08c80e703ca2a040bf817d167a28dc1648fbf0d9e1bbc386810905ee0e4c9188b2f160a3e9c7638aee8f1725744a683bf128d0c960748da485b319042e142bd96c20af40f28a8106a60b645b181e515022d7c2a2832485b30794540878b16be05a40bf817302fa2af459e8ad7146e049c16c4a5d809648823c5c2bd03ca2a041a9c1371b710af65b18b5d06a61e2c56b80cb057a2af452e8aa11fae403252ec78b15ae07945408a5d02fe2cf41ca83891d822c6252ec1e5150203a401d804d057a487a3c5c1e502e62a021a9cb5d16c607945408547064b05cc56b42d99f120b2612f826904ce2bbc6f28b18857b07940b48a8083cb079415e8b2f01fa08ac1138b191dd22bba0f2c2c916ba0af4597812103ca2a8407180ff0dce0b6438780cd1cce2c64582831b24450b660228b5d057a2cbc09080330b06161437386c707a60f5c70a41e585922d7415e8b2f024200cc02682d906a61b9c1928b5b14ba010c360870b16ca2bbc84780ff157a038400881e51cc628dc134878a9cc7161c2c2803924052d961648b5d064a0b6415e8b2f02422d6c52e83530dce03f432f8b6505de03fc072900115792d9615e80fd1dd22c640218b2f024200cc2c085871efa07ec5b2825f1f412d6e1a986e7057a2cbc84781a315790c9615e8b2f019a030458c8a5d064a2d6a1a9c2c916ba1c3c1a980cd0182399c58c8a5d16b70a5c582435385922d7416c82bd165e048401985e30bba1b1c024804700862d6c5828a5d06a60fbc5b2829716321934316835e86a700cc1648b5d05b20af459781210d8e012491c42d987a60f5c91c42c9857a2cbc09080fd0cbe0d4c55e80e505920bc407f8ee90dc22c6436b8e6305b22972731c2bd01fa197c16482f11dd22c64597839707162b5c0ce8b4c85930af459782c915ae48bc1648ad7057a2cbc7728e6314b93b961c68ec185362d32731c2c915ae0d4c55e80e5057a2cbc09080ff1adf1b8436b8317817a3f72164c353157a039415e8b2f024203fc37086f70bc617a42c185851ade0c94582922306360b2418b8a5d0336437403f814716c6217c4cc4d6f9cc62bbc1a98abd01ca0af4597812101fe1b9c3688b191ade28dc13284689adf2c6415e8b2f02ea35ba731c353157a039415e8b2f024203fc37386d101fa16042c38ee903f62c6412f8469146e09fc6b7c391167911a603e80c501290d4e1a98ee515ad0d4e15e8b2f071a0e5c5a68b19052a0c9458242bd857a11a456b835316c22c640b792088f17400459e469780f602522aec28706c911a67728352859315d45b342bd86a60b2437182bd146e00e4042815f15ae047c07f80e101c636940268aa0857b0af41648e1f0aba1a5c52e807b08d2025234bc55d06a60b243718fb10d2e2b5c08f80ff01c6068c55046978cbe04e46b78de68abb0d4c06180bb15ae064452e446984be11a21a9c55d15ae0b2470f8abd06a628dc07282bd0dc6178c2f480ff00aa048c08b901116be2a847f7841f07ee3fdc76080b708ed157655e8353146e0af41648e1f1f7e097c7318b1908d308fc06f82cb0c8e2d9a1a9cabd01ca0b243718353246a2b5a1a9c353163211a40728d77059111a609c82bd01b200e4164870b0246045c5af8aa107ee35ec34b8b0504762bbc0ba8b3d04c63b1a1a9c2bd0072039416486e3047e03fc091811716be2a841fb8696857b0b24385803306a62c140238e670f162c6410f8faf15ae047c5ae84690aba1b1436d82bd072a097c7318b3d146e17a42ee850102d6) (q (ReplayFast.packedGroup 6 0x30d605781e51ee63b440058ad716f201a409380330d8a122638184888b6f01a40938a3909aa0efc2db4489839201a2003cb7900d2049c19081e51ee600fc2c085851eee0ee403384391f5a2b14360805f1c3e1cc42448b69147640445608097208a001c53084c5184a2a92562c033006a00c45628a2296f32cf45ae8f8296cb3eac7d64b4d83ca16042d0806903ca02bc7b98b7901963e940938ed116e2012458d8a43006240ca58dc1e5015e2c662c085851f55002e0f280af001601a47b985810b0a0ee421c8a3d1476152428780a096272a140b48ac08017002c04989db83ca05d690280a0801701a458981e5015e3dcc76885811f4a2c647cc81751666002c2d08b6a801708bc03480c3006207940248f190d9e00c436086e30b0216141dc841f012e002c07f417580d207940578f731f4a030c0188b13007e160c2a48b31045e109456b8b691e321b3c2688b651eee29840338075184a05d490c89da95af2b5c0f2442580d207940578f7301863f4c5a6807d006216042c28f190d9e109258cc069018600c458981e5015e3dcc2c085850772168420f81691fa601f404b86cf16323c645b5854916d12c66533822f1f952b1e2c185871f4e38cc5788219098a0c2454b4ac594563e9c5184a67845e08a45988fa715e50c960268324815f07942c085852042079488280ae882303240618a2e8633049c08c8aa6815f01a40f28f7f1da235dc6948319157a02bc2088a6314a230d409380350452017c3988a611aee2c642c085851eee01bc1f483b9083e123c244862b05962c6a208c06903ca00fc2c085dd0b0e16145338127162e046455380e9009a00bc20883b894cf02bc03481e51aee34a418c8abd1da23dfc01f8ac514ce38cc114804f16b62ac2533c1e51aee34a4533804300d23dfc8194a67806a299c5638165156102be0348319157a07947bf8a691706049c0e486ff0dae3ddc05783e91b092c6e3168a5508962c6a59ec049008e2c1a3cbc40306d61e5a53acb3d03c90c66034831903ca29d47bb80731aee3dfc05081c30aee177432a85e30cbe37b4326829721820a6c0d8831e9bdb177419a91731bab476c3534a759efe070c7bd431983ca35dc694831914e935de03a8f769a5317a42c085870b0a07dc74083b894eb01a455e8b131da23dfc0f28a7514d2295c528822f006a40cc61ac04915ae297a53ac06914ea2c4e0938aab824a2cca53aca7500d22af47688f7f03ca17a42c085dd0b0a2b14555816518692b1e01a803114552b1657180689557010c5638ab7156208bc01a903294eb01a455e8ed11efe07942f485810b0e2cf458b8e811eee1684033807503ee29940218ae3158a299c32f82f10bba079459e8411007e369407085e9088201a455e816b0cfa2aac6bb8a7495c7389c7ee4abd81963ee2555c6c11c662cac14a8b1294eb17a42f1847114922a0c542844b11bd299e019803514e90c6618c81e5167a197c2c385811eee01d42f48e8103ee296e1788dd492830a6c595431983ca01a47bf81c30bd216042ee8585077211040bd8b2b036a15dc050409f958e2de4556809f21dd05d632a865f0b06161c10c82a30631027e5c18fdb16e1022e57f9229165901a60f2808b00d2027c7bb817502e234a246dc575088b191c3574175807e3ddc55e8d28813f022c0f2806902e6012c01f85870b0a2aac059802e80d3022c46d809f03ca19542f185e90bd6197c5328f730ada29840b1817702f205d47bb8ad7149a29641a4806914be11c40cc819b14b6299c34e833b133211244a0408b813e07942c08585149e40848828e1515b616042c2808b018e399c514409986d62572045cded15960a5c566808b20c62b7452e8ae315b60f941148035009600fc2c38585013228a4041802f01c203a454a811d088902665668047155e2b8c56d83e5159608a401a85810b0a01f404c86c11c3e109681b83b881332abc03e8acd20c62b74094811d15a22a5459e841f1b1e0b9c04c826915a5022e5718adb07ca29cc7548a29018e1094045812102462b448e18adc811737b45658297159a011c5718229006a00fc2c085850d82387c0458aaf24264042045c297159a012c2c38585011630940178a9501c2111622287c585fe0a6c56a442595b63aa451480c714e62b8c1f28ded159608a401a804b007e178c2f585dd084a19348fc82870f8a398c6128a95022e16042c292131341398e3e28a2914e62abc7de86cf0d8a048c7314ea98b0a1604733c3b908722b7a731d06315b937b65718ded15a208bc8828adb07ca16042c3858520c62b740948e151d863794514825f07721684063841f15b201244d04e158bc61774212864d06bd37b6571910515b616042c3858504763dac7d381f705ca29cc8318add02462c647d5803304be0f942f585dd14520a240638f0d1d4a0a5c5664b198bd23a0459e48db813e236c5724abd8b0e161402580831579236e0f2906311b52af6017865d0cbe065c0c880fa9557012c32e865f16b6065c07d48db91b629ac0cf81cf1556028246dd10503c90b262f185810bba160c2e188630c9d05d690b8dec813f07940ba8b1903ca3ddc1f88583088e36241648abd0b0a160403383b90152079446d803f0caa197432f865b16b6066c72880fb013e36926c2cb7908962dc25b7c36f1d712d9e1ae81f69347111c29189a296c3) (ReplayFast.packedGroup 6 0x4c5128079144e039c01d8053078a11d47c24053802e28e426384c5148228f42ac8352807700340618013144a01647d680bd144201bc14b8a2d02ea290c00b8a390b2e00ec003839d009602e432f85831446014c2628a3d07ee38347748a3105e20c6c17e88cc80f3001c00b8a39073a29740d58a231482131c029d0230f25004e061800d00de3eb40ba8a43017a288414b8a2d002e28e42cb803b00963094009403b8b02160c4374013802600ec192800d018602f40598a208027030c0068a2700de02f45108297145a3eb40ba8a43002e28e42cb804b0caa178c2f5865f0b02160c88e8275002621bc14d8da5146a0d2c4ae81b102261a745b7892680270034061806f017a288414b8a2d1456075c0038fad02ea290c51180e5002e28e42cb839d00a6016401b807900261ad439086fd036211841e281470a4a2902006c0cb001a01bc0038abd07563c4459f829b07122d420f2c4c3021500362c080bd001a43fc52f81e5078226d41df89d6878316042c18a0c87730bf449341e5817a003487f806f0b0e16047618a510072178c2f4847703ca3fbc05e800d14c6001c25d8a4902fa29920f2c447017a297c037817514d2070c2c085831496079403383f714c613144ea859714a60a545ad81b683cb02f4525800700de05d453480b90b02160c0f28a63098a275441e859714a6488c11984bb063601dc09a8a4883cb02f4525800700de015c05c85810b06027c52984610b2e1d2c43887131c1a3bf452b409f809e488c706831a8133015402c809e802f116c0f4400d801a012c01c808302923692006c04b0072020c6d2806f052e05d42c385811d86014c32a865f0b06005c05b829b0f360ee40f481e50362003482b8ae715e22bb475c85970131079607080070bd2197432f8583152603ec54b8a99154648740be81d7073a3ccc4ae84fd03ca1c520f4c5830b0a4162006c3b9010602dc0378039052e195432e865f0b02160c19281b10f2a415c87f8eb9001a2a2c53b81e915050036041865520ae3ae402580391b4a038414b800c83d3266c2cb89ea801b015402b858101fe1b8437386f70e1e3f8c0f48ab3161a00344cd8146877301bc041829b002e012c01c8da501c20a5c0ba85870b023b0c02a8057155a2c3c57c8b57064a2a345c6864701fe1b8437386c90e1e410c763922704be484216cc7131e65079600380370b02160c0eb86b1028627aa0bac3f916bd027e04f810a815f0e741e0401780de020c02580391b4a197432f810701f60a6c05780e100de0a5c02580550172042487f801705fe0bf45a78b2d1fd208fc09a8a1916a5005e0708b03160e0bec7f48aff161608fc00b40af80de0a6c0bd804b052e161c2c08ec300ae1bcc38980af02ea2c0c1c48b0082eb161c2c08ec30072015c05c82ff05fa2bb459681d7047e3e4c09a820500ee2d5c1f58597169d02be38980af07122bb48218b02815f2c048218aea813f1bc43a483c080df0324065865d0cbe3f642088b1d0096020c01c8da500de041c590816d02fa03ea037ca9b146e197c32a865d03621e5402580390106369453c80fd000e0eac81e8b21086a158c76e80410a2901a62c0858305b1016e1eb86c680170f6c363400783ca418c0f2914103ca02bc7b98069038616042c3800b000e086c02d8b8300de08b47b581f7163e0b940208ec302ea42242a086af1ee9016e0f280af0b0216147d58069000e016c114800b043608b404f81e5015e3dcc0e185810b0e276c2a08f750a922bcc0fb827500824224357409f8bd616042ee858715d246cc7b5405b813e001c02d80570436002c0f280af1ee601a42c085871f4a2a341dc81f704be10945218f0d2071109604f8a8d00d202bc005800703ca3dcc7d283b91ed60b945a385810b0e3b0c1ca8b248773016c02b80691c66118c17b8309138e2ab204fc007001607940578f7300d216047d385a11c6605a4231830900de0ee47d2809e87733e9c71984630612015c10d822914ce2b1c54b8ab10a924032037cb8304522bd2003c00b03ca02bc7b98ed100d200fc2c08585000e2dcc5c180cb084a12247d58fa71eee0ee451e816900de01d420f8ac30e5e404455386d5064a1cc40bf8b3b091e18ac31682cb163d12260038ad716d6109403481e5015e3dcc5b980cb17062c5c54380331e321222212c1e50b021684005832116362b140038a3d00d207940578f7316e6032c7688b7914ea107c7bb842515863f3c808442583ca02bc7b98ed1000e2c6c51e800b06422b145bc8a75083e01a45b980cb0b02161c03a8169162e1b0470f809b04be07dc57a826902de3ed2003c069000e071c0348007001607940578f731da22b5c5bc8b4d024e16042c285b700661b0470f83b903ca02bc7b980690a923e6c093841f087228ec2129045035629822dbc069000e152400581e5015e3dcc7688ad716f2049c19085810b0a3eac1dc8b13158a28ec20f805fa0921b02003c1e50b02161490981e5015e3dcc03485810b0a2d9405781e51ee63b440058b4d15ae001c5bc8069024e0c8461a8b19158a16dc360805f1c3e1cc4808874d150605a455f474d9ee61d347d38f77162605a40378075091e112c5588a4d0c5618b455a82cb052e097c2d88ab28e9b2a14538844b089229240d58a8a8b6f2de4034812706422b1402f873d0e9a16da58ccb1903c9))) (q (q (ReplayFast.packedGroup 6 0x404238ac60f0eca1d6c23f8e7c86ff0dfc8ca46e98802183c22846d58daa31b41c58c5a8dab0e5c89b46b5806a3aea358c0a10c0313444a645cb823a042a2dbc48708fe250a2d0c123098613543b787928b1f04e40268e1a8ae73c2c2d1456b85f62a7a2b0c16f197912866558ba504d2321a247c34f22fd1226290868088db2fc46018549180d10963068630879718346d343c58a2213821e0c0451c610ee60928bf6864b02dc8328f52857b19940a94207877e348209cc88d236e21d2058c4d1007f0efc264403d87fe460a01cc07b01760af480d4019816201dc01c803f0a2e437c09c803d077200641039091064a0f0441788590a3e128443543c1807200fc84885210a56205c250881a840f203c29085270a5620043ff91ed0ff100660588077027200f41dc80190a2e437c103880f0a4e14ac3ff87f9239e0f141e64207816201dc09c803d0772145c86f83c1040e38421e0c37d016201dc00c8517016e102c42f821708d90ee628b90df0ffa0ee41e083c58b9a3c5a1e0c0190a2e0f04205885e8783145c192908510650ee64228039007e424419288131066148c2508836807b02c403b91b7108202c403b813906fa006428b83c10a4214ac01e8f17042e425c2dc8f53016e109201ec3cb007a00fc05085cb0772163c30087f88783145c86f880f0c02436209cc37d016201dc00c851702720f041e280b7082a217c78b82170b7211b67a98425854e104612682ca878b46dc42080190792425c20f851721be0f1441788850a3e0efc43583cb095a222423f85051a290f2e2fb90d8878b46dc2958828864b0c942938525105d0c961928844878346dc42091b70a2e437c44a91b70a4e214a1dcc0b7003200f401f83cd10be38ec2ef85cb0b1d04e605880770a2e437c43d81391076149c42543258a52204a09cc517016201dc09c8019079a473c41d851721be02c403b887b040f14ac40f413986fa006428b8f170c4631c410b909723e602dc7a98dcd054e093432282ca8163145c86f804b00a202c409c88311ac60df405f41398a2e437c058804b009a0df40df88470a3e073c43640bf809e012c2f685e5056102c6025804d0a2e02c41be81bf1eb602fc40a8527029e206205fc5230a56073c41c40b180a2013c02585170c524194878408b81aa022a04fc3e92349022e1f5845b095900ee01880431f150046006801100762a540bb8aa880f3001c1d58a8e80ab11640f4403b8022003401d817102fa2b7a01dc011001a00ec0af816d15bd00ee03c80110072003402a80b90cba197c2c0858701f600ec0458a73149e038c06080bf15b62b3c1fb8ec3013e2b2c56680ff0dd23f8a045c65d0cbe03ec03c8011027605dc04580c11ff62dd2045c03b02ee299203cc01100f205dc009cb7f00262a2203cc00d00a5015e56e84bb14e5014e56e801314e500ee01c85870b0a2c12009c4bb000d004600680070756004c062803b00222b3c59081732079004603c8053002602ec006808b00220bdc9118139152a293c3e28acc802300ec00980bb001a001c0088297149e298c25d8a4902e62992008c08b00f205d401d90ff00a6004c05d800d00aa016402b8007016204e456e8acd242a2b641ce84c5078a40943a58011040d04e609c8325218229bc53543258caa178c2f58647242201047db90570d5502c603c8175007643fc00980bb001a195432f8583152a292c90e819d063e067c5408918811701e401d801301760034045831b0b0224a2045c31b244605d487f8f6f011616042c180b1243a2832058c3250161022e18d922314ae067404543258b020bf458384c513ad02c659982fd161501e601d8013018a02ec063800d15b6298458e829716122dcc55286550bc617ac32f819d16a20c7c0cf819105fe2ddc34e834b0986242c1b58eb880773e7c03c80130176031c01d8a61001a2b6c2f185e9033e11b203cc03b0026031c0628b1d0176298414b800d15b6014c05c86550cbe01e403a83fb07da4864058819d063e401a058c013018e031458e80bb14c20a5c5848aa50b02160c598831b077101e614b8b09009604ec55285810b0616141e580791c1a01dc598831b04820bf490c892680f32da455286550bc619742f5865f1f6e415c0c88b771d721e5426389a3102500ee029803b07ee014c00980c50176003405c8a4f159e01e422f84b10c8e2b9203cc017001a05d414b921515b22a542c0858315c2131c4ea40538026003402980790ae2158c56f4079818e003456d857316f5014e009800d00f2014c19280b1152a15ac554432595ba15ac5bf40b1818a02ec00685810b0602c45278acf15b205d414b84c5242a2752058c5750ad62e22029c013018e003402940798026031c00690ff00a7073c56d4013802628e40068a2900a6067c51080c121fe28ea029c01300a628e2037c07f0161014e2f485830b0a43fc6e683d0802728940098a2301c6014c03784c70a2e001c1ce83bd001a28a432a85e30cba197c04c8b61144206740c8869d0f2a268c75c406f898e288c0718007073a003451483ab0132112451d857120cd014e0068a291482014c0cf8a2080a7004c51280531446015475e4053818228ec520800d145215842628a3d007704ec6dc4013801a28a40b98a3e801b016400380c3017a01bc0068fad144205d414b8a43145a005c51c839d0b2e) (ReplayFast.packedGroup 6 0x2e8e1c6839319b92e460388f96971f3194629838518bd2d865b48b60971347e44604ae9850628bc58a893715d1242e205847081f703ec4854099898e039c04c462d989618b463e4b5f96be33141ca8c9e9627311c5898c52970718945bbc47308de104c1e64b6f8d86189c86f8e6096d308b4112822b16c632225b0cb6316c12d962c3866296c7086c6c58b0096c3089c1178c8496bf0e4c1cb8ca696b7011c4d04a87890e12043fd4939950e24e22f0c5e104aa09348384af9818e02ec5eb43b9954a0ee231ac0cb0c692bc657c8af096af2ca459386628d2f2ec434b8bd6969b3e3404a807b17a102e605c8b4d009601da5a9cc2b174a21046584015802a029a5a8c04f00ed2d3e6268cab072632925a6cb4d169e031c0608b8e969f2e6c05d8bbc969b030c06580bd17212c661c181be8c6f012c06780768c6b02f45eb4239847208fc17841d387e22c620e8c1d103a601da2e7c6370b9e18d25a3cca5189a0e346574b1981b22c62599c2b316652cee31191089667392c1ca839118b52c7e08f8b1e96630f5c68f4b2d84760bca592c12f20ed2c8613288c0821b038c0864b1f8246045c6074b1b8232049c5f24b19802a35a2005c04900152c4e1c88c5e961b03c408a48e98bf644c2470c8e111d129b65368039148d26ce1ee89b296171a4c354443f8bba17a421f43118622168a584c44b1fd63cbc0574b07818e1adc36286d70d9e402c23e809685c70b8c3314b0584ee035a581c049008e30f2580cb01160608b410f8c9496072c04647822319452c06110822f0456324257cc223045e30ea578cc3f04423162576c1310a0d2b8e1af8ae1890e12044b8496f92de260c888897c907b0f5c224883c95bf34c45da84231a212b665d984231a1d2b5e5e2844b19652b1e501844d08922f4a562cb9508962eb255fcbb708962ffa446c2270456321a250c4a11746223235fc247069e37ec35f8852957b0fc42594ab19cbe444a317c5f10eca1d4c21391ab0c5d2ab62c186691e892aa63118eb2954f121c20187398e7218ca50cc04b14311dbe07383e30edd2a96091812702522faa551c5e90bc611c2000c045055e02b400086b6953703641f8901687eb152488c429981be19141fc84ac84df076c14c804f07ea16246bf826f12323fd254bc0e31f092a4e1b58d52951b13443cc85211ab92a2631491c492ab13cc0db48e38c52238a0efc1df043124ee2ee867491f7152461948f38a923012475c04f046e01da471c0b71cc1127630686888933127424c807691c3238c28e852111c1238e475852711c523a647d88f30a3223a249ccf2b1a6524de13488c08b6f16dc49d89548b6f16dc49c8481126d2a1e2a385451a5927a62f085db1c25265e2b191c090df26644cb886f13d12a16167835720a10c3630d830c85a30b440fb488b9022222c243886c950717c424386368843183412382b906d60d3c77985bd1de21e74210430f847a090c17841c1837a0c3c0e04a8190be0df42f6892304263d4a53fc5b90b15261e4f38dd1130d0b5e10b82d694f3116429f4a7585ca07d21d1c3a3076d03be27e80ef020929c603e814494d708fc11d828294d302ec7de4a6780620314363476f823a13543b785ca94bf0d2479a865f05ba27aa52ec50b1d2d295e20191d094a7039c0a34945949a14748a841e581ce07921e3c0bb1c4e3ea216bc62121060f1c05b837d0562096412a82d7005e044c4a2445b87d6116c70c4a518a3a1a12526c51d1d19136e4ae84db125516f6123860d0572457485c40898112029a108c2110b7a38b20a5c253013a052c7214a4b87f212ca069c40b1ebe034c6a38470902f143c40b4a4387e212b251ec36d228928e68c9906c946f039c0a247599d8e1c3c373871088a30efc3098525080a1d64228413982722d6a50cc139143128b609c8f3e944f04e48654a25827235823c0c1390f01141e09c8506944304e46cd4155827205524f5c1391d590b5e09c82d693b704e487e49d58272459a4e3c139226526be09c90a6935704e487149a3827242a24cdc1391c510ec609c83b085a704e4169495782723832047c139011d055e09c8156928704e453f44f5827213d2494c1391ca1249e09c8e4c8f2304e43c8425d827209723d7c1390f5d248e09c8db4923304e46d5490b827236923d4c1390f51233609c8d7a912b04e46b8402f827200ba03bc13900ed22365d382651915222608d8108910b107c4d7405b8092016a2d0c3e30b4121ee0248b6290eb149449141e7806a079a437c54113551ba623f86e88e23045c38840af87aa02ba2b9c3ed0ae521ae10e904290b30dec4ab44f9829e13e2429c5f31e991ece1a787b2909704e41fd82411c3921167f685471c4d1c4607180fe80b7032c02d408781b2035c38882cb010e3d72420c4230e9520f608b80e3098e003c7ca45a18a86168241dcc63071a331a0a8c1390bd6054241bc41520d920ce1ad9054905f102c83648298bb6177c238481f8bfe45ca40dce2b1b621e8a40bc4950bf6102c21d83ab000e374a40ac1311f2d11ae23584670bdd204e71284d488d3099c234480f898e403202fc03100bd200605e8ae2801f1b743a4800e85c308d409a82e106551ffe1ee80370196049436047fd806202ec35b47f9826e407a3e2c13720291e6e09c808f0c8a17123a6c0b70c520ddc736474b8186)) (q (ReplayFast.packedGroup 6 0x6c011825313d52f8e7378be29b6b134448d4d8d886a12a269ec43502b12dae1ea83df16d52cc61f283e3166131ce4c58487014131be50d90be97c731bc5f98bbf182239cc0078c72958f088c00540b5816a2b1a5d0c1b30da92c7e0659040954b2a9465a4b1b97422eca552ccb3178a32c45848c2a914b2c6c58f8d3d023a2f8a44fceb51b1a0a9a1dcc3b9154a3154090812517dd2276452889f0a3a22726c8c2351b2136c62a4876e83d307a421f4dab999633aa642c3f1190926964be847d1349369629d86af1c091a6e29e869a9ad314fc6b44d9786fa337a3c3c7870a9d339e6738d2c9b2b091c7f04b3b89022a3247bc47d2339126605b8e0888e712642394455877e1d6c3c7845511ee365a0ffc5250c2607fa344c60d0d112c367a4863301260ffc8de46898a4e1a2210ac25504290b3616682f090eb06fc58681bc8cd304bc07942d78cd22cec16b41ff877e38f443a8d950ef602a4122878f03fe0ac26cac4051b2a444a6d0ccef182e130c67947158be21c52540c2d71501366e8bd8f6683ff07fc6cb446588ca350a5d6c5fd058609345d682869aef20ec67041578cba19540ab4d6990de33ca0abc65f02ae1e5223bc5e321fe11da6a4c0bb1aad33661c68cd89a7b2c6c58f8bee9a2700cc74e908e89fb249405d8bbe89eb00c436386e71fcd10fe00383ab087d0b4627a84fc83fb0b447fc81fc81f301d403880f899bb197c6f282f299b713444ba406b80e601ac2584ccb89a22392620c2e9066924e649c8cca91f723ec6144ba1974215245d8493992723102665c93918f516fe2e085bf00ed32b61f88e8299030fc486740f9919a03e22efc5df0bca193262ec4950c3640247b84c4f859a0bba525cccb1892319c1cb8cac8c8b037c3228a4a988332042a18c7897ff03948268fe697ef310462e8bff189d23164628cab071232ba5c9c66f082a2fdc6b442fb85f62222301c07f00fa2e4a0f6c4c107b21352001c60303d9000615780010d6e1b6c0018ed2996f34e461184c51a452d0e0738fe894f30fc42214a2587b6344a10ac2150555021e05080870bba19f45128a79168528965128086994f0e5465b40879a92021a628c14f09f9271e2438a8c810f028404386ab19e2282469e8d770cde14e40a784a90312103c21b8c7f18a20e546538cbc810f021c05045e7829e4452043c0870d522822043ccdd0bce35dc33786a918fe0e541c98cbd19b618fc31d823f029e271c043818894a7128c24f80768f5f01cc8da46538ca6294a2f3ccdd1aee138c3548c511a7a06b40d981b50a72179c2078a09031205641f58c7f1a7230e46118bdd1a4607143d745e78bce34f23d7c4c52359179e29c85fd0cde053c0c4913d09fa1ebc04e84b7096a179c0178c7f1a7215246988f5d02b23a147c7913e9a7b31fc69c85451a79314663f8c4587123422620cc45070e0e146204c4598a20e446224d8b871234126c2c0d901111dde2028777231d35ee715877d149935de0508a7919bb1aa46784a798d5231fc69c83890a9215146848d311a7a29e429f8d23035a06cc0da84471846131466e4d71817a389c76a4d698bfa36da44dcafb1fc62c42132c26511350b262f185dd0592192218ac37d0629358609e8de69a53186c23b4b71800e0f841ea8b709a3f012c028846e9a3b336c1c68d089a2b47d48a54d118bf64522281c61d0a051e0e73f87829a1f411477d8fa899bb2f746118c391dc631fa664c8611b0533162e28d671bea1382653c291053a17ba651c5010a29327e6bf835d1b0d325628d8f54801f1e4c00786f09923039c7c2484581962112516c19d1459240e08f89028773047c1dc41e5824e0792210c5f108411ff602187fc821b045c0864b1b823e2c6a647c61b237d29d611d8a7482a3197c0a848598a76216202fc0c300bd240e0618902938f19bc4e34c8986c63b72642c0dd09612d8e6578c1305f632925a3c1a50dab1b545a34b5f96c62d7a641c6dd1f51294e03f8a5298fb18a48b7906c93b745bc4ed4c77a186319663285290a4e2672632d1eb134d317e6cf8da108490b0616082bf00ed2b1e20b8d1c940f3cec3194a038be62302168c2d103f912b61fb84ac8f573b743d580a68b272b1c5038a0283db07b42c94c59818203345e24c07818a031c65a4beb97d6301c7024c4b839e135a256c0d50959311e08f811917cd310e28a8184987f0b4c1794c3d8a1e135a61dc3931999249605e80c31729110601c8bd6887b380c3d08924881b10f43028e71088210341db4c0f981e330261ac65f0cba24a2612c6090511303e649859719652d3e365814696672ccc5a74c078a6e135a602c3f70965300e3138eb2810b021405344f389e614520efcd6d03be0bc221dc5dd0bd210ea5ffc38b18850b4617782d105e903ee32f865d01f52fde12787a897e303a48c24b6980ea2da25f5d1db09ad2da603884dc96c304c45864b5f96c22da46418229194518b63168c7695473e7c5514b1396be2c4a5c7cb65171d08ce11981de935b17742f5828a930309c413e85ee92db25b44d6896d08fe26025f2c5dd0bd60a225decf911e8e434a5dac5df1d412eb6361862721be45e25d1c609088126ee30689ba924b189c7304915924a120448a4ae395c602823c3c7870c652d965d18cc907123312130c261007121860c2827b030d077643081dd16c9) (ReplayFast.packedGroup 6 0x111c000816d1c2500061a483510bd6381c17b8307060a004457e800114aa293a066c0570012010403c82630a2602542ee85e30c9a2c742f580cd1f023b741564263808224a2004c0571c1e002402b85eb0bba098c0b68289163a2d0456542638012015c03c80950306178c2ee86a90d5e193421a853b0a2900261a8807900ae025400383ab0cbe01a427984a305de3df402980a100123ed457982632079128e03c809500ae16042c18ff30bd61aa44948ec91b92455428a446382c605dc5684057812a01e452d8a7300aa0d240c08179018a0d440b78673000e00dc2f5865f0b022c2c357834b148a145420f849f09460ca45248c9f16022cf43608e1f146a015c0038c4909764892194c0c506a217ac2c085dd05ca15741438b89159e086c57e80770652118a524c5eb0cbe17741438a4894e719cc2f185dd0c9a1aba51aca3520222aea52dc0790ce602540348a59948a2b02524c2f10bd6197c5859116948b14ec35440ff9f3229ca04ac0ff012a15a42ee8677145f160450840ff82fe02542b1856900f1025607f843f012a1594003858116f62914431c423131503fe0be818101fe159e2c085871d860c6632f8fc881ff02542b281810ace296207dc65f14b5025604a856d02e601e204aca2f012a05a40bf80fb0a222dcc2a0800710c62924555831904be38fc0808927052e2ae407f8adb14522b34063842316b503fe2a0851101f602540bf8169145e292407f83198cbe379417683189493161c2c280b3826a02cc6f348638a8216042c18fc310c62aac6cc8ab490c7218c2c3858501663e3a517c09502fe03ec2f585dd051205a428885410b0e161418c80b3820200bc059892694473e9c70740cd8bba17ac144858115d22e241ca8ad4812b144407d80cd144e001c32f809505de38fc51140958a2203ec0668a27030628bc2a080790aaa0254844800719ba288e4518a7c812b0d4400383ab0caa178c353869d034a0a6c0088f792072025466e8de8812b097c56e8095144601ec52440959c3e2b7404a8a22945f17ac2ee82890cbe16042c38a2f05de07ec4518264945f17ac2ee828912522c7454a8ad49253197c2c0858705b621de1798f86819b033413a85110a82197c2c0858300f23f0c49482f11baa0b0c1b28151052a2ae443b8a2f00a521de2c08876945f00341a88e18928336ec1b249298b06160406680fb02de01e47e1827506a22dcc2a08b171c66014c0068929008e29dc6bc8ab29253003470a464f847e195432e865f0cb63b2c14d8928819b05bc07d85110c9e15540668053000e0eac70e903c819b193c57b85e30bba161c53a89410a8216042c18ff307de3b240668b5d060a06ea066cb79000e0eac7bc80cd06a22dcc01b81c9145e40ca57bc5e30bd617741ae82871efa25063268dd491ff0b944a040fb8a2206040be80fb0cbe16042c38ec305e623fa07dc511030205f40b68a270cbe16042c380fb164e2a5445182db15d72c7417740fb8bd6177404e828501f63f1470785e30bd608ec76582a8859301cc16485c495ab10fc00383ab0b022906903898a946708fc76b464f8bc616042ee85830c9e170c597835e926f24dc5a248ff8b0223fa132c65f05de38fc21f800707562c545758a33240e099249bc581148224dc57b4ad3887e14521c5cb23166a0e2c5aa4ad18caa196c0cf819b1869298e003803700222a743608e1f14c621041c98a3095732ae4117822315fd2ae659b8221161d21060038b3f1466210455c438596562b54568838515a5389e51388a29c4b3e9c0be8afb935a16045a48a45126e2bea6fac58111e9296652c8ae49457098c1338a2a96cf001c1d586550cba196c2c0858716ce077253dc11f024a29ea4a0c5eb0bba0a1c2c08df481ff38fc0808941124d00265b98007006e00347cc8fd315e6039407f86e70dc61c3c00482271fa1002600486c09c3b001c1cb8e1b9f8e29ea709cae916420e545654af5847e191c8624acb935a16045654af395ea152457942e5800e0eac32a865d0cb6160411d82e503b92c862c08a3316422baa5a0c16d0b022ba41ca8b27800e29f65a084bb14f929667098b2694ab00340008a55072a2962709c3951691328e006800707562de41a48b819342419a567c007006e2de41a486c11c3e2b3c04d805f23192b3e7e08006818b003456780c5145113ce279816d087d2b0600383ab0bd217746514a63800e3ef47c68ac08003010c00380370d6e1b5c0008ec494c3293c530854914c52dae6e48514963b001c1d585dd0b0e08ec83840cd801a2b6c0668ace8abb17ac2ee8f6b0ab92b9e17391809517001c5c084bb15150d265b58006863317ac32f83491b1e228c18c8ab5800e0eac569920714661b3455c4a2f8e022b9c70f8a2f163a210455a4add800e0eac7869066952b197c17985eb0bba0a14451431986322a52555ce1315562b7270ccb731c2b001c01b903296e7001c1ee83df16e52c5e32a865b009e0a5c5ae8c3486a32c5c1a84ca38ce6328a51dca3b15e624dc59f4acb95962b4c49b8a289c2704a40938ad0952b2b7408e8a949533011c0228a9895cf089410f8ae6947318a451c4e1180ce01842594e0d89ae021a6facfd511812a7654e8ad102362a5254ec119024a2a726f6cd010a9234126e9c93306d225926dcc45f095136de268899c91f723ec61b49eb804a))))) (q (q (q (ReplayFast.packedGroup 6 0x400384d680030004003858101422dfc26889d6800f0004517893b000e157c2b790ff0019001e5178009000224ec2ad8007075610ec2ee867d16ea2e1c0088423147e32245328aa3089a16044da4009800228bc2ee867d0002001c1d5843b16ea0024008842302f628fa008c581131500360008b8716fe3ecc5b6400980260006000858110f100062ee809500020024006817d02fe05cc00880410cee379456581fb008224dc2c080a10a8e28ea008c001001205cc006809500220d4c2228052802300240be801080a70384050401780ea14ba006c00902e60024006817f144617ac2ee82890b02384a008c65f0cba000432a800902d21e5404a8ad2801b05f4004c001012a19542f18009002e00340208de502ee142c0bc8cdd145a1a744708936801b005c004805302f2058c51380551dd2003446d801080ab1e4458b8ec9145a29bc4a140178012160400b8057008205dc034805515d22c8451588c080d30254004801700ae05dc02080010caa197c2c085830b0e170c16d82631bbe0bcc516815711c20e2a02bc0170bd6197c2c085dd00a60a2402b805515d20bcc7138b2080af005c2f585dd00a60a24004865f0b02161c16d82f300ae01a47ab8e2704c9015e00b865f0bd6177402982890b0e160416d82f30012000404a86550cba058c3ca80b280a705dc004401782f20022008c43f08c500260298009027100367748afa8013025400080090caa178c2f4865d0cbe160413a805705e2455c00686730d2a2e2c75c88f50a3a23b2006c5e9000219748ab800904ea197c02b82f10022025400b836502a20a5400681fb15810036003803715ca2e34588889b001a29ec1f0870b1d49015e0088009012a000402980170caa197c0b7864f162e015c1b0832d22360c7a02bc6550bc61a7435484a300ae01e2008c00904ea03ec020825f001209d40298001012a19542f4865d0cbe196c2c180c522ae05bc1ae8b171ac2446c7c78e3306a2004454c85151ca6107c5b889a1194628a2070cb8b15ca15145c240c586ba3e1a029c0090302159a00bd20f02ea3e7405040098bd616042ee80e1002e002414480551c25002600b8e0f002e038400080950caa19742f5865f02da1e54004830f00a900262f585dd002e0a142f180e10012193421a80d90cbe0bcc00080950b063e3c3d58d3c8013002400b865f05e6000404a86ad21be0cb200bc0c50b02038464f8afd16ce005c0c0816f0bd2000432e9157012a002433986af0a2a3a8c20f8d11155607a45b88b3d00a6001c1d58a8b0142419c2a2805f1585031600480950ce61aa406280170002195432f82f11281031600b81810bd2000432e91570bba038404a80090ce61abc00383ab0caa17ac32d858104be0d7414381dd1b0e2d7c062800707561454751841f1a222aac0f48b71167a2e0200bc181018a05bc2ee85e301c2025400080090ce61abc32686550bd217ac2c0858505ca0a1c5c486a90d32005c5ae8ecb15fa01d403681af01f211dc75184ab06a2107c56740178caa000432e85dd0bc6038404a80090ce61abc326816f0302196c61a801701aa17ac17282870d5203fc1aa85e922ae145426b841f093e0ca207fc5e306ca0dd419640e181c20b242c385810bd6177414482db01fd0b260708001012a195432e85eb0cbe16042c3816d0f2a0b2416d830f80822daa164c0e101ff383c32f887681c300240348001012a17a432e91571581002600080950bc6177400480e101fe192c18c805517ca036421a8c0500f103fe32a865d0cbe482c5ab8b4907222ce2070c0e1030223fc7b440e1812a000400485e90cba197c5ef830f047a455c0c080b38bd6177414385e30caa1a545c58fd5113900260508b8b16f6151c5724001816603840008009012a07ec07f817f1b8d07ee32384450082144c6fb40ff812a135c03c40e18002002404a80ff03f6111471280e083f717740fd40e18002002402b809501c103fe0048001012a05fc0c0816f01fe0d841a440ff80ae038600383ab088a2a3a004c009016705dc0b9816315a100260008a2f0082379432f82c901660bb42c185810bba19dc7e1800707561c8c004817d02d2363c565831b24462ae454c83850022001c01b8a9d0d82387c42086b70dee06d44938a63072603841a78ab714e228c2004c001145e01046f282c90166160c2c085dd0cee3f0c289800707561c8c04a8385052a04e455c865f05da37d40b68edd1f46135c555800901fe416c2798a610726344c0608ada816700042c385850aba05f40b480b28abb0b2451780010082379432f823f1d9e144c66e911b0aba04e609c81828abb05b476e837d036d118e00383ab0cbe160417689ad11462902164c001012a178c2ee8463008219cc16480a11eea42043248cc488c70004231817f04ea03ea231c16f030200040bf8095162e0d241ae864f08c6296425144f39fa62aba251c23f0bc617ac2ee86492169118e2c08583241e3f0c03c4349962e195432f865b065a446c9008c3483f7010457a867680af037c1fb8956800300040b980571c1e000402b817d0bd6177414485811f4e384a066c2431dad015e0bf800080ab197c2c0858715d607ea000c001012a135a000c4630001002670d80068003015c707800900ae025413180cd00aa197c0208b1d05e6144c2c0832d1f223e3c25984ab20ba) (q (ReplayFast.packedGroup 6 0x4b4657818f033630ac65f80e500fe07342c18cab0676051437d86fd0dca1b748478ca500de11342278cb519660fac46682a68b0705e465e443382e632f204bccbd012e073c626431b818602f45d28edd1789025e04b8c130a820c6c0d18c2b08662fd42c18181174a030c6bc4583812e304c18d81af118910ce04b8c13063606bc1fac17f11890c6e0e18097182601345e2831b185610cc0bf83f5196a154c0de8375060e2cca1fac17d174a025c6098d8f02fe01fc1fa8551197e21142268125018a161c65243f588f22e940e18097182601342a08cb9041a049c1fa86510d9a160c2504433978a0c6c61580bd0a1e15045fa811f03921bfc36b8ed5086632d42268ad7197e40642a891b08867111c2a98563197e46c4227859a8637025c609816f0865025e0e78cbd012e32d42b18cb90aa632fc2618c4d0a820c6c8d48bf4863705a40be831b1855025e2f78cbd02fa2e942f781cf189a032c08c8cbd0a82072437f87010dd6387c3249013012e32c420f90191966192c65f880f0c45192e65e81690aa230ac5a18cb88c9332f403e862382d230aa2f7c1cf189a032c08c854117ea17ae0e487010dc61c422f1c4cf0196424c37f900d0dae13148d885e3196517a60bc8caa8bc73f7c73c8bc518b240fa2eed019196117460ae8bf48b7b05ec46245a59966116473c459b9cf232ca2c3c2e90941161606580bd196a28645e24583883e108c76f8cb08b030a8c649456f87ae0f746598fdf196110ce0d288c4811310cc1f890cf1652036421983f104c602242fb907e8acf2be434b8af9169915764798c088a9b152466b452f8a8e151466844fd807a2642279c5f90d3e45aa273c067208d1336065875e80b301640e444a3867628da02ac07b0086030c01880552065127e5e182fd1771122e1ba857888ef116482c44739e520fe41f585a488d70dd42bb4463884211aa22bc17f05e111166df837b0cb20d6c72d44078d42469a100c2b9007a22c20a1c5110c5602844ba84d10a1625fc1008519007a264c26b814284032b8c64a89708287235c79889110a7a447c49e83690706340a01ecdeb0079050601e897508ae0d7c0a085110142148426886850f761aec2a681c70a961ed46d687b70eda142c19b8dc11aca0f5c4bf852109ce474c6fc80e70916102471c875c82830d6c2fc867c807b24f446b803d08e611dc46b845712ea118c2fc916b0d4a028429084d10d0a1eec35d8445038e07144bf85210d0a1eec35d854b0f6a36b43db876d09ce474c2658df9099a13240a18141080e0f5c24587610e8e1bbc1e181090b36080440386b288c7235c231881f1311118e22b897512fa149c34287bb0d761ed46d687b70eda1444272898312de0ffc2688d650a960ef4231447791ae115c4ba85af08ee127c753898a893f16bc24f85f922d61a94050852109a21a143db87b50e861db43938dc11316162c1d588af097e37ec881449f92fa22b4293834f048e3bb434244978e4e0cfa23bc8d708e7142c8b9881f0bf226221d0cd57179100f649e83a111ae115c4ba803d115e367c3de86bd0f6a1c9c3dc87650e3e2024235442b86c245621d0c97508ae367c3dc876511ae0f2c457803d9b3e0d8414f91610a221ed46d683a112f2149c8e984e5007a25aa1d0c24d0f6a36b43dc87650c1a18ac3358a8d074237e42e883ff1e86460c4b643a1849a10ac4bd8629074111ae30685f3069e091c05982b90682214c1cc86330736089c1f2812500bd118e23c8a8888af0dac6f5893c888b336c2a6443f829e26f221dc481192910ae4d28487090225a21e6ce350a4e352a1dfd12507990e461148c8a8717186c5bb4385877e001a1bac20d06ea1a8c8d343758a22287c1948385216e14442878374870b144448243759c4226448a9852713c10d560a6910e841b08341a8c67f1309083610683298a0a14444fa420d86be0ca4282850f0a220d441a9860d06fa083449f897706d638dc8e9813f216625ca106c37d14ae253c210836b116e127412685171c163d4c05b862921664594106821302920444491847286a7144450f4351865214442878a1f1322388434485f10c1a24744a790b108421ee445b8765049a239c1ae8f4313b10d264bb91d312e50ca628285110652053474888f0865314441948359143a05344978a3d221e26fa194c359029a1414288850f143e443c1948913147a25ca194ce0b1ba21df43dd917523ee247218fc7a10aaa437a05ac09d01690c7624d8e2286372bbc5d243198a6a104c540430f9c920542180ccad1cd5095e12b81dc800300044f542e5800219a2171c001172507f600081fc85c3000417142db80022602168c0011b090b260008f4481e70004079429380022ef2137c00104dd0226000808885130004235428780023c22046c001011909d60008f3684cb000487942638002426210ac00108ad07ee000829281ef000407b41e980023fe20eec0011eb905d60008f4e82af000418e40ed800203b20a8c0010bdd04e6000866281ff14a47778e3c804f009c01684190f5103ee4a3847f127903e61688dda81c3317432840d3812613f2062c0bb193902ce1a785bc812b158c1a940798c460852034c30105c1015e2158c8080ab010c58340539e02276a020c5f1154d004e0938812802300cc4d9400d892e034a004c67114bd001e2928ab08003) (ReplayFast.packedGroup 6 0x1f40188097051e2f144228cb50956111c80586db0db21b1465e905f204e32c2008c2af002232f2157c0e1174a00ec626800b0436025c22d81b1196a304c2b7872e802300ec62680e1174a00c4042812500160c841478bc5002219545d08c1280232f141478c4d166605fc5fa8011088e11648468903090632d2008c21b00da01d404b84ab196a00441f28cb11982027c2dd8d8881c3021401d8c4d055e32f201dc08500de166c609803b178a067465782fb0dda1b8c3658055174a05c48478bf480ab32bc0378c1300fa128c2c3403b810a01bc609811b0b360c8410d806d00ea025c3248ba500aa32fc0d08caf16c60bec6a486ed0de2111c70f803b0956411423d8cb480ab01bc6098cbd02e62fd403f811b211e1b848d48bff0dae188a005c055189a002c04cc6491749002e65e80e1185601f4018808519660154626806f1826039c16c86f10dda1b2c08d8099001602ec5e2819d195e128c2f4400b8092086c0368075012e002c3638cc107b20f541eb8cb9196232d41dd85c109650b660378c1302360bec0858caf098e02ae0d08cbe80ab0384615809919660214190821b00e201b403a81c305b22e9402a8bc505f232d41eb872f0156304a17cc07500ca01b4038821b010a32cc04c80e118560b645d28cbd00aa2f1406180310092025c259905d197e0be466085bf060e0f641ea8cb9077632c2183c0c3006204940e183210d8e2ccc373908f0bdd0be6024864c80ab030c018812500aa0be465a405587ae015217cc049012e12ac2238ed50db61b1443d82f8855f070c15742d9997a070c04282af8642060459940e1997a0abc6598071012e05b45d282d9189a03841ec82f987aa32e480a8cb085b32e9417c8cbf035a0b6217ccc13098e0b640d48bc5089e402c36d86ef152e05a45fa42d983860b1e04283210da90abe042832100de2d1a104cba1197d080e024803707aa40ca055c1af0da9026665e8cb30092021410d8099174a00c40558c4d00de304c08d8203196a301c1eb86c70d6e038437886d718563fac0738bc505f6067465742038156313404b84311d4605cc8d840e1810a01bc609811b0642086c0c88193032a2f145b18cbf01761ff422782ae815702645d2841f19660124042821b00e201d404b8125015632d42188cb107aa017c615816909c246c2055c0c3006232cc02483d700be3cb461586d70156433480585470b462f12055ccb315ae11242d14099883e32cc02480850642086c21a8439196a32c41ee80370132313409280cb0156038435b8c8715ae1124364823d046232fc6498c0f036a06c45b18208813332cc1ce808500de304c08d815901c231640cf8191197e0264615415999662b5c224819f197d02ae659839d006e0f740248085043601c40368075024a032c3ff86b70df21b2487b8cc111d6324c0eb80e101562b5a070c04907ba00dc10d86b70e8a01c403a8097201e433426c91e48157021410d916d0406304c17c81af195d0216038806d00ea3294466823b0486324c6438cc103ae10cc62680ab01c202140ac8cb3058e107c65e843919620e741d782d90e810b1e65a824301c208ec643806d00ea01c44668c93197a086c0b68c2b058e047c0be8bf4858f032c01a80470d821adc38586d71fd62f142e38edc82b3329412180ab01c208ec643803500da01d403888cd1926011c2198c4d010a32d4065821b02b2025c81985491cd232e20acc0970232049c1834085994a090c0558075012e02140ac85031e49021665280ab011201d404b8433189a02147938cbc82cb05946154085888e08ec1218cb101c2321c01a806d00ea01c44668c93008e330410d80970e4a186c163808506363b746158bc51daa1b6c3a386c508c204640938cb3060f304c40a8cb88113025c54d8f6d0c360222070ccc1012e0f941f083db196a32c46598a9b1eda0e7c07040ab994a10cc626823b190e00d4036807500e223346498047048633045d280ab060e194465f81b3035a06d46098c2b178a19541f283e107b632d42d28cb08cab030c10d806d00ea025c35b872f00be1b5c65a841f2016111c2554651994a10cc6268ba5018608ec643803500da01d403888cd1926011c1218cc10c9b086c3268cb90c9f025c7514307989a046408f8c1317ea0c1c5f8464d824e0f9c2a290328c97130c61585a3835632fa055ccaf086631345d280c30476321c01a806d00ea01c44668c9303ae011c1218cc10436025c0558c1302320bfc10186c90e261adc37983e707c22a7c65c8cb1040b1f145fa40ab843601b403a8071119a090c11d8c871926075c01a8433189a2e9465780ab178a068c6158205024e047c65c8bf501d2192c367871704060bdc2d1464b974a3efc250858382fe32f2102c21b00da01d403888cd048608ec6438c9303ae00d42198c4d195e02ac5e281a3185606c465f80c31982025c10287030d9e07243a585450a8e107c65c8cb5016e4702102c0470e2e1b1478c8203040a0f9c65982f70b2a15cc65c40ab8186324c0238cc100f602ac36d87170406081417b82ff0b2a303c60985731972049c8cb44338b0601bc609823b190e01b403a8071119a324c2198bf50eb21284324c1771979188e292900a8bdf05fc5fa459b80de304c07380e30ba230aa0ccc3f707e246c2037c19900dd161e2c18caa80df065c5e2843317ea))) (q (q (ReplayFast.packedGroup 6 0x2ae65e80ab02fa02ac70f803b178a01d40078c4d013232d42a38cbf0356025c3e28b5281571b8c01d8bc500ea003c6268099196a151c65f81ab015630aa068c00f189a00ec5e28075013232d42a38cbf036a32f40c088c48133003c01d8bc50016286409b813d0daa2fd401d8bc5001e313404b81a9036a30ac65f8cbd0132116c20f8435174a1d2c02a86ce813301a46098cb3098e46a203ac069182600ec5e2800b00ea32d450c8137027a2fd465280990ad62a7c65782fd0b0102660348c1317ea038c65286ed0dc61b4a03ac00f189a01a46098119019602645fa807500d2304c0078c4d00762f1406881a9195e0e34652813d021632fc04b84c71f2e32ca068c09917ea003c62680cb01a1042e04c8bf5001e3134065803b178a06ac068cd79185502660078c4d019601a4609811900762f1404b8099197e06ac0da87c503921c0470f85bd16a5026601d8bc5001e313404c8c2b0352042a04cc137001e31340348c130232025c04c8ba50d9a108c3e28cb0813301a4609803b178a003c626800b019e18dc28383f3196632c4263900308ea3242034c03b178a003c0d7806917ea32f41fa8c4c80d3003c62680fd00d2032c0618cb5174a02248d8800f189a002c098858480d301a401d8bc5001e313408f81b1197e06bc00581c90daa15142a3812f1972286465a4069801e313408f80fd00762f140d88cbf034630ac381877100d232e48d88545197a07b46599019083e10e43668ba480d300ec5e2800f189a06c465f800b012e04c450c8cb50a8e028201dc03b185615840078c4d007630ac06881a5182604640d68cbf0132025c65e816d174a01ec4228cb507ee39a4034410b82ce2312068c03b1856003c62685611189026601d8c2b001e313465e8099197e06b40b788c48133003c6268cb9024e151401d8c2b197a05b41e38ba480d3003c5994055801e03446264043823e1b947f3403b801e313418b86db0dca0154609811900763f9c5fa403b807632940078c4d062e1b6470f8099072632ac07a888d190e015460986db0dde324409f80a9036e0d9c0dc851701ce0464365807f017a010c4008069028903d61758f6304be09fc7df8ba480d31c3404b803504921b1419f84d30e5232e43b687c509920f54658403b801e313418b86db0dde0154609802d05ee0264005806900760ba417390a280ab02640078c4d062e1b5c37f8b29021604a40d98cbf00aa329403480f51972049c09d40f581d203d41888138827715148b141298216026400786d501d22c92085c00f189a0c5c36d80d18dca02aa04cc00f189a0c5c36d86e5013202ae8178bf4813302a4153837d001601546528135066501be1ec801280ab003c62683930b0632aa01dc13500160caa016c1191db1003e01d8cbf033e0684153800f00de304c01d8cbf032a30ac07381a1033e2f14022800b012e026401681d500f2084c0ed88e3190e0f4401a8cb3098a32e402a8f1c8133013c0058781001e01bc609803b197e065461580e7033e2f140d0804500160f4c04c8cb9023a131465983eb07de0fa465a8cc11962316401b8fdd0db61bbc83590730212329411482f71b22321c2f082ac813300ec65f81a1033e002c21e819518562f1403f806f1826039c04b83f707da32d46598c7d1fd614fc36c84e3169d015603f83f707e632d46588feb073a3952008c04f054d003e0378c13007632fc0ca8c2b01ce003c65c85cb0de21b740cf8bc51f520262007c03b197e06540d0819f001604ec085800f01ba0042007c03b197e06540cf810b0016003c0288780801f00ec65f819f196a31640378c13032a2f1404b8cb3154a05641eb800f040900ee0378c13001600ec65c813b00aa2f1402580d11432141c03b8cb519660fcc2638cb120061c8437a87931e35015601d8cb900de304c0058055098e32cc02883ed0f0101560548055007632e4055810b87ee0fcc1f68aa48157002c3c0805500de304c61580e7007632e404b80511966113c05586f105b239a465240ab8dba1d248058feb015e2e9465a8089196101562e88191178a015465a8c59007632e409d806f1826002c04b883d1966359c28340558326064401d8cb90276002c06e83f7002100ee02a8c2b02ba072c01d405580de304c26180e70b961bb470f86cb0c922e9403e8055028a06745e28cbd14d205e41a78caa810b130c2a1876e8077064c0c8806f1826002c5fa85a1196a03740cc801196a20a9a005c00b00de0042005c2c700762fd4042864f197204a40058c2b032606940d681a9189a304c65f8bc50986151405e8075939a2a5a01dc00b185605a465e40119826002c61580850642064c0ae8b6322062fd2005c64f0022107c0428321197204a40058c1300ea2e9401d8cbc80eb01bc62686cd0a8a082201dc43902fa46c2005c011083e021465c803b189a02ac70f874b174a002c04b80a100ea038621a8cbc81570214008841f0076313407380450252086c37681e505f6222465f8caf05fa06d46498bc5046e08c405e8cc1190e0f9c01a86c08077039c09480ab0dda042c17d84c3007502ae70f86cb0c922e948228bc5033a015203accb5012e15245c88cb880db10d421c8cb5163e32c201dc0ab195d00460058085043601b403a80970076313409280e1174a004465f82af08b632d42a386cd08461772157cc4d0186) (ReplayFast.packedGroup 6 0x1664828df30fa6142c0aa88d300d21a7c352890701420dac0a788e522b6148446e86850c2a1ee403688d700b219f2036c7d3029e2752034c7d302aa234c285835f00da028427b890700d2235c210806e80db1504356806d226a235a036c50b029e14ec472915b23962372034c06d00d101be74b88a080db1a9448240698cfe1a9c02dc05b1142143c6f986a50d420d7c483805d11a60d6c286405d8c1a17cc15c82471de602cc3ce8b0c80b7143c74b890480b30d8c6a688a080ab08342bb4047845608bc318403b8c1a0dac2318da6806b03a408a4015802a2f2c0238bc7006a2b9c5db4035809a2ee401a82f7220500d60238bc700c601941994015802a2efc01a817717b900d600a8bbf010a2e540238bc700a22f4c0278bc3009a2ee4031801f176e00ec5e0803500aa07e45f085970f5a16ac3e740558042019c1db8bb7009a2ee438886e70ed2013c5e1803b1782011c5e382df022e00545df834d00a22f4c032828f1d6216245f082230b2e0f6c53385b5001618ac8eb403b84d21d6201acbd1002a2efc03384bb17ba0a345ed4015869a01445e9804f178601345dc801f00ca070c08c803b002a2f040fa8e4104be00d45ca892523022edc0c6805917a20e7402d8223043e1ccc5f0800b083e108c5eb80550c8a158c5ed405b80a22f4c5e883d504be01345dc811900c6019c14789a1084612ec5eb8f0f17b501660288bd3009e2f0c147858917c2088c1ed89a1083e139a01ac03b002a2f04032801f03ea09dc1ca800a802b00ec0268bb9023201445e9804f1786018c0328035043a00545e8805923022edc3ac871104be1b9c0e9805b17ad01660278bc3007601345dc8b9504d21d640344015809e2f0c10e8035009a2ee408c805117a60a3c1ea8015172a249413486c10eb2387c5db8bdd1f7e05a45dd4015802a2edc01d9180802b013c5e1821d006a01345dc811900a22f4c031806100ca019c3ac871104be1b9c00a805b00ba2f5a01dc04f178601345dc806300c201940338059176e00ec49280c90c6a002c0368bc10eb2097c02e801480db006c582805d886a2f7201dc04d177201645db87110dce1cfc36886e3006604641a68047178e01445e9804f1786018c030802100ca019c1478ac717c201745e082df00da1b047828bd1073a01bc75883af0076107c5eb801508462e52037c04f1786087c005801f00ca07dc761825f172a41ec2b3406d80a22f4c01083d500dd01760268bb900b22edc38886e70e1e013c7f18bc280b301345dc8119008e2f1c0288bd3009e2f0c010806705d22f0402e8059172a09a491681e70e1a0f543678bd1205a026a02ec92500b305f45ee4047809e01345dc849f00da011c02c8bb6808f01d45ca803100a22f4c0108085177e034c02383db07aa2f845e88f0500ba2f02023c06d009e01345e18bb90236011c07383931776059c5e5408582e62f7203ac17102f62efc1c98bca80df3c145e8406d809a2ee40288bd3098a277c5ed4069a3022eda02ec04f1786075c0268bb91fc61c24364916c80b33afc0864055843a2f0425d8bd117ba10c476f404784420bf41e0403b89762f6c5ee813d0ac64202016c2ef189e196473d81de8027011c72e400f8dea1bac39e86ff00b21352005c097001e313401d8bc500d2304c03a8cb9005a2e940618055196a002c61581ab197a32fc2a284c300ba116c2188cb107be004a02ec075197201a4609803b178a002c61581ab197e130c0078c4d0a8a00b45d280c300de32ca005c03b178a015465a80d5001e31340168ba5018600c40058e1f00ea32e40348c130232011404b80e70e96107c22d8cb307b213147f48aef0de215143638cbf036a117c82e88c522f60fc46608cb109761ad41118bf5190e03d46494055805a002c70f8075197201a4609803b178a003c626805518562d4c6d88085098a32fc7ef8cb280ab01d465c83e3001e31342a4802d174a030c0348c1300762f140d58cbf0986004a016c0751972003c626802d196a152402a402d80762f140168075197201a460984c51966025c070845a80ab00b401d8bc500ea32e40348c13098632fc0da81ab1856003c62685bd0bc500b603a8cb9001e31340348c13023200b437586ff015600ec5e280551dba00b43788749019e025c044845b196232cc0578447197a366c6c6405580ea32e40078c4d00d2304c02a8c2b1b62038465a4055805a1bd439e86f100ea32e40078c4d00d2304c08c804500762f140d58cbd197e01b42a2805d09a900b60348c13001e0154626400b80d2304c0078c4d0dda002c01680558f2632440b28bf4805b1bb402a8caf00d2304c01682ff1926002c38080751972003c626811900762f1404b8b29098a32cc15082a5013202ae65a80cb206902660ab845a805b01d465c800f189a01a4609811900762f14016864b021d015603a8cb900d2304c01d8bc5001e31340d481b51856079465f400b8e02003c6268ba50186002c03a8cb9001e31340348c13023200ec5e281c90daa15140da8cbe8017003c6268ba501861bb43808075197201a4609811900762f1400581c90a8a32fc0d581b5185632bc462802d00fa0bdc1b4878d00a901d60078c4d00d2304c08c803b178a01d404c8cb50a8e32f465f81ab036a30ac65780e701561bb408480d1174a01f4462836902fe015651b80550df5)) (q (ReplayFast.packedGroup 6 0x19c16580a7033a002c15c82010f92144473883b515bd06f64168d0f02e106a60ce908711310676030806505961f2c15c800a83330184028804b00ca0b2c00582b9105e1efa0b8c05100962b145d8416d8a1e02c40e789df0afd05ae2968d1e803b221c00e91bb0fa10076443805100960074414815910e500764438051003a006c00f80210096208c2c9853f0a1619e43e840bf80a2012c05f906c81730434058817102d6066470280b917d6014402681a10a7a306c67c89d31a0902e65f5819d0172012c0268383036d02e649c8a0900c60144025804d00ca019c0b68169035a02e46f68be282e302c4086819900a2012c00a838302e1067640e853d1a3d06661b3866d00c2013c0258065054e02fc4f48627082205420c6c04b002a014402691d5183905c6680844b19f105ae03180670a6e073c26e857c82bf012c00a8051009e32642258c9a821b02c40af810c82cb215c4348df91085057e447804b00a220a48b5815911f904364478827016217e48b5815900ce00841db801d00c60414025801500a204342258abf1a1a12ec69083c51a450436086815e82b345ac00f80211ad639c41b185131ec10436025801500c60144032806702160cc426e810d02b234b20afc0511a36012c00a804f00ca019c2e48d3502ae21c20acc051009e013468d8c1f193613143f041578896165c64d41399fc63bfc435410d99aa112c66740b18162043409c4129895e4442086c10d02521ab405089e510fe14ec29e884f107e209c40d880b0a2618140ab8878827302c4094810d110e21a409c89e50d22220c29d885702b202bc416884309a211420acc05100961204243882d1216203209cc1290d5502c64478051009e02c443f91870b7221e2058c69f112204a4050810d0a2e37c43db876d0272209c058883e82731a7c448861102520284028804b13e6468c4058415238e213a094c12906be1a944474129821a04a42aa888f0272207c43c41398c56165400f806510f217fc09c4157a2e6007c03281388253043409481558a6a209a09dc03d101904a6094887e82733a5485e4129821a27942aa8051009e224430a888f0d4a04a42d485db22e60162094c35f00ca019c2d785cd1d2a20cc3e387f302373bcc3ce83ca821b223c086804b00a211bc41380a10252018c03380510096138408d41298a3e20fa08dcbd9021f134441f410d80c6019c26e85111cb1042e028804f0c2e420a055c60f234101ce00b8383093101c63368275002d01062dc85a6802f005c6e780af0082078c33980170c0a14f42058f31225a0e0c05b88bd1ac619942488d47077e042c2214041815e3a2c00bc0410a7a44b470284070cca1a7c00b8df70219016e1b080588083010402d853d015e02ac7988625225a0e0c702866500e2070c3d988c680e302dc43a807300e20e2c3238e6080b7016c4b140ab8236231c08783830236016c4b1853d1e2a195c7fe86a3008237ec396877d13c226440508e2b0155046e087869f03c5043e29e8e05015e0acc35080178a7a0e0c05b8b6f002e45c206cc0d9014d043605b83830a7a45c48648b82821700ac0b581c08213422c02c4041821218ac057853d225a19941c18f310c4a111408580411219042e05b8eb5049a181c1b18e97057e0ac46b68219051600a40b681c0808314f4084862b015e03d4085912d0cca3cc448f892b114e0ae430582470082244484588ce8217042431580af080e0282084cf31126214f4702869f06bd03d628585e681c336d405040d58cfe478a069c2d30271034602580511a3e27fc70840af8a7a19fc8f18e0481573bac4fa405b81560d541bd805b0a7a3cc442c8379029a06ec0de8bf11dba310a02dcdbf0cb20dec892853d081602bc02d869b092a323c2fd8d47029a14041a2405b86f614f48638ffd224a189479886a31c5e016c2b9814d037502be29e837b1ffa373c0e786ae815736fc32c853d1b9605846de409b9d46401a04cc45705d9025e028802707a100062fe866f00020b8a044c415029e14e43d440858a72421203ac60f080211fc229406f8072391a034cc6902be2ea202cc06f11de01a4482805900de23bc2018daf11ad01be48280591be6142c33a4069920a01646f98069114201b61b1867680d301a4050806f00ea241c28e8d3f00d901d602c8e0480df01a405080591bde234c28b84e50ef21dfc3be876d1c0201b4483853d11ca332c46e803f1202380c1c08dfb119d01b603480a11bde234c1b58a4c80d3241402c85111ce223f202cc069120a01641ad88d280d301641a388d280b714cc249805480b3241403480a100b2016c46b4059920a01a405086a1120e1a941af860d00b223bc2018dd711c901a6482805911de01a446b806d06be1a7c483836b128901b603488d7120a01bc3bd806d11f901be03488d700b223bc2018df911c901b624385f100b223bc2018df30ea61d94883842701260eac73585af15060acc15c88a106c63ada034c069120a0d34745406980b223bc034851911c901a648285130cd6016447780691142091c036869f06be17cc15c806f11ba101430784810e7101be450835f057237cc29e8f310c4a102c65d88cf02a20a441b48d0680db01a4450824700b223bc483836b1dda2942034c9050a260d8c02c88ef00d20d7c34f912f120e345446e40698a8218ac3568beb1b55) (ReplayFast.packedGroup 6 0x6361b58945031a150426b89c90a42354c67682c3194d05961af854114ba058c1b186070cd614fc0b58141001205941b5894511de10bc4f6416592a205944a24009829a0944004418d928a13444e441718a1645f20b6c24d05860df405b8e0682d7144c897416586ce12620b1c3630f4d03b607681048237183408d415f8806121c317415586fa073c24d8535216637340a4815480d30934034407380e602ba0aec3571a89034e1f183e71a3101562aa85690ada159402a40118022034a000c01100010226008808880ab004402a4159802211aa0abc01109150556008831882770044106410f80220dd2013c011004d04360088e0c81f3004407c410b80223602043c011010d038e0088a5281a3004416040538022014a05fc011187d02e600881d08013004400440b18022212a056c0110f35023e0088780810300440f7407b8022288203bc01113a901b600889ae80d300444d540678022268a032c0111335018e00883b080c30044047405180221e42027c01104b9013600889228097004448c402f802200ba010c01100ed007e297854d19a5007600e8d030a9233fa00ec54519f5006e71584870ee900663068a06802b14743c1854a802320fc00c801b002215642af85530039004600a804b009a06e4008801f0a56006c00c85710aea01440268d3b125a349200fc01b003e00540e7804b009a06e200fc155003702840088063111e006c289850b00c2006403384ab009e007c1b784fd128a213a00fc01100c6223c00d85130a16018400c80670956013c1b6801f0fe21fa44a287ee803f223c00c801b0a2638442fc802100ce0ecc031801500c2007c032835b1bde45ac1678e65214635d4838404f809e1f943ee87e3128a0dac3a687da8037223c00d805880bb181402e4063803201a44478011225601b442e895d06d6018c00d908b0a1620144a2884c80db223c008801908f21844031801b0a160284087806d1aba1a02036c5210a3a20d2034c06100a2013c033908302161884258406380ca018c19a804f009a0c5200dc0190cf2422c8b9863d1c21005600d80690a62006c00c80690aa604fc008806d0a6a053440c87ef106a0dac38e801480db006400d80690aa6157c29a81ad029a0044036801106d63422034c14d029e04fc008806910921fc441c836b1d1d01a600d8517002201a48fb8df1029e04fc33f801908f20144027853f08ba043c2a587851b5a1a042ea84e9109a420c3f140698036145c00c84790f761aec087854a8037006c0e1815d02c602040c98051009601340348bfb1a0e306467b8bcd00f602ec0718117098e113c77080ac810300440a7814d06ce0144027836b0fde0c94036c7eb23a61fb200dc14f027e431c1b38011109e3a3c41f401586821f343e0829f10ad004644880150032012c02680110abe15d458c401180220064030806709620344312869300d9004600c86470706012c0084015802a469c00d406d809e012c03282a705620934862401b802a22648dd87d8802b006c030801900ce078c255806d0a1234f44f280630142138404080610032019c255841f0096005423c810f192a42345d9408180a2213441a881909a2081a036c0a10e36043c69c401d80a2013465b401b9132006400d85131c2217e40ac887c803719e43ec40198162043405c801d02ae0064436801b106212040288d1b031a018c0338847098a137c696401b817202c4086801d00320674126825f02ae012c00a80511052347c41782650a2e222c408885b0be200e43a740198096014400c882f02be055c058810d0172007400d80a5033214fc2c9401b8096014400c882f083e02c400a806702d606f200cc15f02ae02c408680b9003a006c03680bf0032020409d40bf80a2012c4148d1f20da02fc28b83ff06ce479c3dc87b50eca36b409d85f105661834319816502b231ca00cc0190ff501b6058801b009e012c8c585db00da014451c880d010220b20b5c5130819057e058810d01720144025801d02be05ac2c9815700c2013c032816d0a123a64165800b054e1c6c15c81a114121f0a0b6c0b1021a02e400e815f02d6111c0ab8803150e34c4285880c82d70144025816b106e1fea0b5ce990331057e0ab80b1021a02e400e80510096107c00d8081106e00662f8860d00c60184028804f00ca019c40e84871936346c0af82b30c661e743d890b10fbe00646388df11041057e306804f009635cc153882106ce36cc2cb8f388103107c00d825f0162043405c801d0be2012c00a80510b26057c2008517010205ac6ec40818c1a1e7c3ce832f0f6202040ec90b123ce37c4105836b0e2e092a0b5c0b1021a02e4028804b0b26145c00e847f02be063420f801b04be17c400a804f05660aec15383670342479c73987b9007204641ca876502e233a4876827f014f16c4646401b8162043405c801d009600540308051009e006c03282cb014e002c15c8a390f7e00e40b841578162043405c816d003a055c28885051132203442b81a9056605aa0d4c051009e012c51c80ff1059055e0e0801d00960054028804f0352421c40685f102d60acc6b98a39054e220c41683671b6611fc3dc8d1b0eca055c876416b8c1a0144025816b105a164c6ec85170f3a1ec47a88df10fce31c4441416b9a3e05ac05f851710ae0d9c24e41c1803a018400d802100ca)))) (q (q (q (ReplayFast.packedGroup 6 0x33cc218809f08b211dc32291690951022e09d85788107023c05b8edd0bfa022c67280eb0016020c1408c8b044a033c52184ad095203dc671408f9dba0934075800b019e2d2c142821501ea338c0478cf51ece08b404584ad0952339407bccef0a82073c63180c9024e080a047c0eb00160fe411e808f0c6e318c1cb8cc7027a04d48a140f587e2290c7b382630b123fd2075cedd04be020c5a58b0504e209f4645821505320b0c14b8cf50116325c67281d720de3bfc79940e1885a10dc0fd40a7998e2d2c110822b045e325c65580a719e9036e0b98cf0815b02b432282751ec903461ec83df19ca0e7c67140b1875602c48a180b119de036c09980e901d6273c0308c17185e33946748297098a2c245e540bf847a16248308f04814f3c14015826e814708fc1f880df0b1d01be16184a900121cec050806f0d56029c05f896100120b0c12f8a1d137e148c23e836b1a66340414a829b034206b464d8bd7014631e46198277062e323436d870d1d8d02fe004898e814f02fc39d80090586097c159893f016a26544b9836b0a4623dc68086871a660a5414d81a10f72326c0518c790eca09dc0e281c7014e173a05fc73b001203443cf879d0eae02fc4a48751090e17c412f80e117ae00e46ad40e18e76002405480750a46259a05fc00901a21e7c05a84870be2097c05f8d0101c210041978339067a33a4619827b02de058405181ab141d03861b589c481a3121c39d82b31bb2467c541860d137616bc4a58f17017e245c1b48d00817f121c5be800904be0acc14d829d17ae028c01c82db07fe02fc3cf80b5233d02fe24385f10ea210a205ac60d0c1e2712037c0a100120b0c12f8da513222704159835f08fa17c430780ab0f3e1e743d287510eae1aec05a851b00de441a05acd591395028e2208bb0813b03441268609184a0a1405181f10041024e200860f0be21d4c3ad87650bb210a47238261015501ce5568f1718e20b5c1d3909480a312dc0174023813a01cc011894f00a213445f5894f110a02bc4a44051816a0142011c073013a008c4a685190a3e254407a89468047014434f8073013a024c20f80230b6e12a4874895d129a251c3c585991a2e16bc4ad8e791cd5008e011801680e70144039835f016b1a7c4b1407380e6014434691f080e70274039800912a222a44a68e2b0ef61d9429e91cd128d01ce4a9894f013a17c402886930d1a145c3138e2b0ef601cc4a4871503fe257204ec0a10127476c028408d8aae043a028c05103c6251a028c447234e457c4a38951129a028440d82bd12b9013630990f5048a1152016c24f03d50026011860700b245cc288916b23fe0022011c60700b245cc1b1802d0cb2008c0f88f4105e605f4535402380b2181c1b18023005a199c04e90a122e6144405080092116050c24384d722d61a2c347865922c218ac85181f30b86093475982a905620ffc868907d08ca01341778051027e27b4275877b141a182c0b1404d82060404068804d09520ff2016c627005901a60be82f2805b0d8c01180090c5619ac02c908b0c0e00b404e824d059245840a8808d00d212e40148f3d02ea024c182907d23320a2486f409d9ada09341428d7d0466428a046c2c9049a0c3a016c60706c600243158059004600b405a908b22e6144404e808d22c219ac601838321c207c4868862b0b8612a426b8d431c920ff40f4818c816b3a9c0f98d4f04820a0a04ec059214200b48b083630c0e422c335862500d2460c049c62521c22ed4209804d017e3cf407b869d07020142034c25300d10236303805922e61444050908b0012121c0a14069882e0542016c0090c5600b4139907d0c4e4782016c60700b245cc04990a1004614441b180a1211600243358175005a0acc3138eb307fe01340a185f1090e10a43aa87a51bb2467c30589b8805b181c1b1902a80470d8c303805922e6422c004862b0cca187c01185a70b5a40641f78e9b213641e48ef90f880470664361861f0c0e01648b9836322c2422c004862b04be19ac12680691552083c10b80e1052e0274145802d017e008c04680b5033a023c0e1862b0a2211cc1598517014239dc0a185f1090e1e1c3078db702810676332818309720b82028c2e91d9201440c140bf8a7a1072016c62b0a22422c23982b3041e1b0c28b86650cd60ea41d282e103d200b42d785110142050c2438a830f4a1aec5b2854e813b02740be907d017e0bd41d28ec91ce90386554824d03321b0c332860700b245cc28883630142458484580090c5619ac75b8285113e02740bb8db908ce10741d484d703d203820ccc6650c0e01648b9851122d600243158f8120ad064e26b89c909a2339a0c6c08f171d05ae289814282cb44447e680aa82bf057c3bd41638eca1d4c2f884290c66024c1598eb6801300241af83630cf602820a0cbd5018a2eba094c2430b1d007e00f8c5518a6150c62b40e19626292c2a48bf680130d7c0b180091426058c335842f120d00261b1835f0a82135c0b2860714ba04a4070816b12a2272487d80090282368c4d3416b8a3a33b469b8513028225146e883890d7103862a084d10d6227241a1800901c228f46db412986be150452e816306d605ac437818d1b6e13446e281291391063652e835f02c615040b5886f02ca135c1b1818d239200f20b5c16506be29741b1816b0282) (ReplayFast.packedGroup 6 0x26e02b8deb12a100f602c80bd211600f41b085ff22d60234290867f0012015c02a86ad09ae13446d1809b117205744a8836b15260d3c66f81c5038e33b404f81ad036606d461683a11829026e26885211cfe026c4a28da90ece132c1b5836d2206184425f84db075629fa05ec08d00b2422c01e805713da25141b3836b1d5e256a04dc76b0eda36b43db8df90baa1222030d0bb071e018202bc0570cfe0154215805880af0154050814f00ae01dc28580570c0a19d404d80bc80af026c0b889c30136278c04d8a130136015c23e899280af026c2858e71017a015426b805718a20304320830080af015426b8e710182190402b8e6a8183134469340bd80aa1ab205dcd2f0d2633f2058c247069e183c2408d9d092e1e7a057c13101e5029e1b591fc81471eec4fd409f86de3c7c6a88684813714ec0a7850b011f0e0c6fe408d8142015602a91bb00b1015602a826a80b70ae430687b90f7a1d9435e8d9d221a0f2a02ac05b00a901761cd83990c62011e3198125008e133202ac0090d4a0d7c30680550a824154501808d05720174047836b048e025608d8ef308420d3c77a8f490f3a0e6c1cc840522023672047c6a500aa0d1c82a895a80bb1a9402a805d029a2a1402c405d8d4a0d7c04682b90012015482a8a0300ba25447ac817101f6251c4a6852b00310176210805d0079023600486a500aa4154460408381aa1a9a03dc60f1b3901ae4f191fd1c5614643ba406588f211b42a3854317dd01861c38c6080bf125441740538c5601aa00ec01d18ce2634635404b827615fa024c4d10a3a35941e6876b0baa46e2022c08d063e0d4c19480450aae15542a8831d02750116288850f011a145c1a489e123a6454c1ac836b129100de1b288a3000900ae052802a806b0f6406940338c5602ba018c66f00a500ae304804b14f23a02009ce21143d003e0c282e7031100160028cef001e12f45fc4005800a305c0078bf9022e135c2a08c4b18c601942f5400f81b6003c0028c1718c6004c617802b0a8201947f282f7011a33c2015cc630066004c6178cf1000a305c6778119008a05f45d38031018601f40508e4f011e00ac6488ef90dda1bc42718e1f0d8e1d2c7df821b083e097c15a8515195635ac8628645241a33d46c983908057318c0078033002630bc678817d174e02846778e4f011e001460b8119008a1314672845907d60f24015803501be042c7b284ab198e33d420f822f00bd00d60058397198e1c6425082831e4100ce00784d70aa233c2007cc6319e601ec007803319e6001460b84c719ca04dc1894033800a305c6318065201a00ca007c0051b4233bc6318005182e04640078c91006730bc009c16919e100160308c63002633cc00285470a8a026c674400581420014677859f00c2318c032800519de04c4041801319ca012404f8ce90af60f5c01b8bf116c2045401a8bf9185e00ac0e48707006635c437f8705083e40cc5e587450ec6439410d848d19c60e7421183c3174e16cc31b83fb19e900de67283d70092018463180650262137480f83fb19c633d401b80952066049408f8cc717f203a4287817d0e322e9c2c88862812b08bc1118094813f001404dd07519dd02566638309192d0196065809b19d10016041806118c6004c67984cf024e02842be81570af204ec04d84a7094a126c032811103920f3c010870519ca086c1ec84c1000900d6098806118c6047c01a8bf88107027c0308447002633cc04181a3179611342278ce919ca0fac1e780650ac633c2032c1570af204ec088821100c9020e04f8061012a111c0098cf30146029c2b191430306143c73c808319ca113c5e540a780c2061a051c061013e004c6798ce90afa11242cf8ce4813f02542238061002633cc04f8183030e028c6748449089a33945e58e79019e450c7518aec81472a6c69e83f72285027e223801319e6069407881a3029e2f2c6b4844d1ffe1e24674806b0229026e5a580c9018602f46558ba7179603840414095812a111c03080130136027c0ab80a0813f004c6798fff014209e463b409b9b1e04ac030801319e6167c6728449089e33a45e581af143235dc1938034812b0184631801319e601ee2a3854519d233c404a8cee80c3063c617806119de004c6798197051e2f2c06d8bf90066048c67881cf00f633a406e914300ae0fc42188abd09564064694407b8a860f8c060844d1daa05dc36d86df174e1b1439880c50436123412f82b70c56475c6554061839e04b4009818f00c204540cb807b01b62fe203dc09f185e039407e8bcb00fe3ffc6798ba7039a062c03d89991ad2051c84280270dfa265c80286dd0b26402a03dcea300f501860c78c2f013e2e9c0748bf9025a065c089828f179602ec0518ed50db6018404d8cc68147004c6798447089e2094672409f82ee33c2030c033064204840308f070d89004e0cd801280c3331c110822b045e089c0538c97195633d464580b119c5004e63180d101d6150407a8cef1c9e33c4047809f034e06cc6178ce1036204bc0938bcb071e32ac11f80a300c2338c67a80371fba1b6c009903b192d03d679180eb834e30bc0758bf918c603446bc40eb81d206cc5f88ce105ee20ec5928d8f192e0ba409c8c8a814f331c11380a71915034605e81b11795027e0d98d76811f0f7c1f383d901a215146718cf519ca)) (q (ReplayFast.packedGroup 6 0x194c18b409581e60324068894501a5017615c815c8013057415c815d048e17cc2a0833707060d9c04a81bf0326062c1be81131bf61afc3d9872b1abe1d4c38f87650e6a09b41cc80c30646089c00480f52066121431985d503ad00262a08f59194203ac0c58193001203dc12385f3080a0cbc39b879f00b902560ae854106ce092c127860d048e17cc04a424f8c1a091c0308dff06fa05c2125c60d048e17cc2988505029e13ec1ff8ef0808f18342e9839b0732011c62f4249839e053c2988f5903723b742828188848b00e488340ed81da06120cbc19706bd0536315814c82a718ac0a941eb83d60d7a0edc1db06bd001e003835e811718ac045405f80be0d7a025c62b009505b60b6835e82ab05541af400180020d7a020c04106bd090e12b835e847b31bc1af423b975a0d7a11bd14706bd08d6186835e8467177c1af42319c0e0d7a071c0e306bd071e31581c6845f23a41af422d991e0d7a115d18906bd08a61bf835e844b286c1af42238b160d7a110c62b1109087e6f1835e843b37841af421b9cae0d7a03bc07706bd08666aa835e842b44bc1af42138c562852108c26306bd07760ee835e841f1c941af420d9c120d7a105c78906bd020e31580828413190c1af42078c7e0d7a102c63b06bd080e31c835e840318741af41ff8c360d7a0fdc61906bd07e62fd835e83ef17dc1af41f58c5617120f9c64706bd07c624a835e83df126c1af41e7858a0d7a0cbc817225e00da0c8c5290eed04d609a81e682a718245d18c85088505360a6808302a501962368065180215145f640218042020c7024021837618646a0869d17e2196432b8191025e0a4c1968ec9165a00820c8c1bb0c32350434e865917e20bbc02c403d82d200f206ac0e101ba127406a411d801607bc5d58267069a23146368c4b1a0a07cc68581f1032e064460d8c31098604742348e17154107ce5d5819f03e300e45e741ef869a231463681771a1107b65cf8b9b0a862e720f5cecd2345056e85b8058805f056c01741e9825e08d481d41e7847631020f2c1c90141078e2828f591b05077e06d8d3680a3095412c805083b7053c282853109f617942f6909d096e019c84281cf09f2084c855837d1bba0ac438c8cc883b30d4405040bb817634c2037ce991e9601ba021cc7b1a5a28240b7817f030223ec6048bb303b2010c3a541d9883e406456c404380861b3a0ebc5f10759023628e85210245001e1a880a109ae07240a181470a3e001c09388590a76257c02a4007870a001c08583bd0cca413c2dc815e806b2cc404680351a55053632c814d198507563b2871f0572175c2ea8405081242e46ce83711b4d074e01f895c83a30b541a241cd8346001205ac4d10875003e0a7800e80a319bc028801081230964048406b80d60442004c009016900ce0048032839700248fd41c9801247a20e3c009140907160048914838300244c341bf8012449a0dec0091c8906be0048e208357002441541a980121f520d2c0090fad068e00486a881070024041419d801227f20ccc0091101064e0048896831f002442a418d801221420c5c009112505d6004890e82e30024490416b801225220b1c009133d058600488de82bf0024508415d8012231a0abc0091321051e00489c0828700244f041418012279a09dc00910cd04e60048864826f00244a7413380122352098c0090fed04b600487f4824f00244fa41258012254a091c0091395048600489f08237002447c41198012280208ac0091415044e0048934822300244ac410f80122742085c009142d04260048930820300244d840fb8012277207cc00912cd03de00489c481eb00244ca40f38012232a078c009135103ae00489f881d300241b240e18012242206fc00911cd037600488f081b7002428a40d580122362069c0091161034600488ba819f002445b40cb801222ca064c009117d031600488aa8183002446140bd801227ba051c009136d013e00489d8805f013c12d80f90696106420d82dd005d027e4aa81be811b0f941f38a2480d7002489d40618012435a009c009002500de004803680af002450f40558012258a01ecbf1036d002601e8009116a042402a803d00ae272202ac055225601aa02ac061011a027c02a8945007a0dac468405580aa02f204fc08d00aa01ac030803d13c619ac4a2851d23220dac3be80730145026e02d8db280ab0154050806b0cce018401e80090702005c3b9899d06be146c71e860f02be275a035c061011a0164035803d0012026c04f80bd09e625341af80b1002e267205ec03d13c5027e01e912113c5026e030808d00b201ac01e83671d5e374c0118369123501ae01e894506da246a030c975007b0164046803d01361344084851900120d8403087a700d6027c1af801b02d622bc6758d37069e1a4c829893c813f023401e809b00c20d843d3867906be05ac00dc4d10a32006a035c05509ad018602a84d706c202342688109007a026c02a809f132638ac3bd877f142638046b586ad00d6448c23c89c30c3601841a3896480c301546b586ad0e3e002446489930bea37ec1a782471266163432180611b2d027e046803d013604240e184d10a323a244c9409b8136015c4f6409b8212026c04f800900ae015426888b913ee01644bf84d7069e1a7c1b0835f090e0ae40c98df71951027e2ff916b00b1) (ReplayFast.packedGroup 6 0x49c084852706da454a00cc35100ad00260018154800b04f426e83f300064074111815e80070014001801b0012045400c802506ba007c8738609014a3a1c2878149005a00ac04e401980360384004c0050e76007400280030036002408d81a5035204cc06f802106d603746cf85270f721ef406a87650d7a3b6c0b08191027e439c1a6804680130074002800300120dac00c810f0046138c52b80270066055a011c0031b3e1ee43b2801d003647fc005860d000a050401181570be218cc23c806e80330dac01a803902ae018c00c40398be2317c2d78ea7003100d61b5860d006a3b6c0ab8a570d0617c43dc8765084a16bc753804e806b00d40108c65093a055c03180a280131834088813700420494004852714ae1ed40ab8dad215a3b6c09f90d502d500d62028529231e12743da81571b5a13b48564027828206f424e815700c6067200ec059000a0d74159917702bd00660ce80210179001604180048013049471a8136800b000c00280a1039e022c0048517003a057423c82b90be60062004c1cf00950016267801d00120cdc1b58037000a2d6401380352162042201ac36b066e000c01a813902760324035805a806b1ee43068003004200e40ae834f084207548cd402786d60cdc3068073006a009c341802100730dac001818d031e0344030805a806b000c09c813b019201ac04d8118804f0dac30686830f721edc3da87bd0e3e1e3c3b2876d0e4e1af4013859d0076033c52b8527007e055c65080ca804f1ef435e87b50e4e1ee43b2871f033200ec06040098c1a000c00d805d022200240108125026e295c2938e35079a055c3db83bd19421db463881d302d5000e001801d8036015a001c0350a820dac0018027037a479c3da8dad003a051c88880390be2055c05e806301b900e601a836b0a82000c01381bd23ce1ed46d687b9003a051c888876501560acc01c90eb009100e61ae80dc803b0dac2a081bd23ce1ef435e87b50e4e36b43dc87650e3e00e415c85f3007600740d54039819644440684027800600d41b5801b0a8247fc0138005016e2f3c059809501a600e46848d01086a2eaa013c033000600d41b58157128a271c0914003806a053c026853922b6021401381570842271c067814b01123d2c0ab89c71e06000c027404d828e00d41b5860d0902148c6e287b90eca36742918b3b0092008c06740498902024c0ab40358036017407c804900a601740928035009a05aa01ac05d024a012400d80f90066055c20180348093006c02e80f9018a01243ce87b10f3204da024c5f3057218346ce919f015611e40ab816b1e96102c31480b7024a11c41de8049026d0176012805880a7008c0ab89c7026d013605a8136803b059405880d08037053400d9135003900d609291d1026d00ce12f80b7006632848ff8034804b427c0124035814a29b413a4025800a3aba011ce99214a0fc4052840f0a1219bc0a7802123de021432b83a302a6014c03180ec803f015c00dc06506a2055c019838121be145c29d801b003e043c0ab805d0cce189c011877b0381008e2f8804d0e2a046200fc15706a2019401980250036437c29d805d0a2e008c03381570be246bc2d78f171bb20acc313853b0a2e00cc818802500f601b4126803501b6007c1c7862c80db0344067881b0181019e2f8879f0f3a36b43a887570dd201d41de8c7100ce03ec0918d950489019e71587a30241006e86f853b006604040b1801b01e101961a880a106a201945f58157006614ec0a181e50442051a032c35100ca0504091806d02ae121c0b88067024901b601981ca80cb0d44032806d0a4a1464019810080db043c28d803302c5019e1b48033003d0196084815700460d441b48033004a007a02ec401080603c2022c04501b500d60cf81a1055900a605f82cc804b2b840e340218a62073c0368255005200840a7909d037606e433082a303c2009402e80350209017685082eb049100d60818058804b053c2828185030e09fc0f140218cde4214282909d0cae00d4010857700ba02ba010d09d0cae19840338025029e1414337805d17e20b9401082f100b1017604181da806b15ec83a8578804306140c3827f01b1007e06d90310175007609381d90066051c05a81428023436c29d8011029e135c0fd8dc3227201741c1869d0d8637f40dd8657012e13fc749801d21a63b24094858f0956079c119401d8042060405086c303f61a7432c820b003a08ec074401d83762fc41dc8181013235b40e48a4b041207cc01a801f003a01941c68b0318ea07b46138af1018e13d202ec001002d00460a7808f02f200440b980d70cc201641c08e9e8023053c013866d09fe106c0b9805d0022016202ec6590cce017206bc14f03f61a746a08dfd0cb205cc0bc805d9d3e0162021c18510c2035a004c541000a03e4062812d026205d430681af05723d440e7805b0106002c636839304263332002c37700aa0e0c1b38337001247fc1be805d001607d414d80eb08f2062c0df80f3022a044c0588005090e1ecc07b80f5038615244178f970085062e23c828f01a6064c7a5818b01b62f74059c4211a1e02ca0c9c60d091e07120c5c60d117a145c34387b90f6a1ef438f87650e4e1af401d40d388f2032424084870196034c7a5882f01a20ef402480ce81d7015c0ae860d0be618cc779879c8187))) (q (q (ReplayFast.packedGroup 5 0x3362011c007034600640d984d718da31ec5f98023003705fc0d981b10032028401e81d10035008e00381a3003206cc26b8c7b18da028429f802f0035007e00381a30032135c00f8bf302f605f4011401f800e068c00c84d7003e008c0bd8c0a8047001c043401f800e068c0d9817d0302007c5fe4017802e008c00381a30362135c0f28bda8047001c0d1801c802f001c00c81a3002e06b40d38c111836308c0b7801f8712073200bc00701fa006400b81cd003e008c26b853f000e060405081a31412000c01380770f5d009e003866f0142068c50480a90006009c05682030061009e003802f0cde02840d18a090152000c0138c510cc200a411282308053000c4308205040e0b4401b823901c5009e20d840f008608aa011c4d7000e00640d18023004b079463d4023800e03f400c8185034602840118c31159223ec0058c368047001c0d180190142008c5238bab17662c6c005c38f001614fc00180a109e2090c00d402380fe047c01184e317fd008e022841f1a1d007e00381a30366007626b81e51841005e00380fd0032068c00b81b3182230346238d6f1fcd005e00380fd00320d340c381830152068c0db801718520e246184017800e0d3407e8019034600746368393199a005c08e401d800e039403f834d015203f400c81a30676051437d86e5211e00741c48c5a803b07a41538017800e04bc00190c11bce08fc181830b05e614fc13b866f09de005c0fe4019800e068c0d0819f032a066c00c817902e605dc0e6801d18362ee45f38c0d17320cec072801e803b001c00c8179039a05dc0b98195033e06840d1801d176e2ff45f48b970676039c00fca7119061bf200ec007022e00640bb8195033e068c00e84e309ae079461b860317fd0076003853e8037001c05386008033001c26b81a303ca34e200bc66f04020b2425a8051002319bc0fb808102a100060a78539000100266a38500800f001c7988003028607640e480110012049c0a383850452042a003c109002e000c1c18006802f07640a180030022049c28c81c906a2135c29e807103bd00260a180030022049c0048f31028e076400481c9070a042c10b80030082057a004c109002e002400c877f1c02057402c8dfb223e015200cc1d92222051a004c0030022049a002c00309ae2da400483f301720014287821b0816000c26b81ef0ab63732002c009000a135c21f801902ad00161f984d70ff2000c0f781ff000a14d482540058006001400d855b045a087c10c8d468037000c2878215043a00a40cb400989ae10fc0018009187a055c0aa801986a2006c02b400989ae10fc001822f02ae0064004801b8286) (ReplayFast.packedGroup 4 0x760ae812700aa1e5c085401b830201a2009c36b02d500262058009105d001e00380128033001c0d1400f800e015a005c143001e001c00581a30142135c0e48d3a801f001c050851f0a4203da005c007001e006c0bf81cd0346135c0b4800b0032028429f84e3039231ec61b801f1b15006e003801b09ae003c00581070032068c00180a10a7e138c337814f0a1213c400e834d0392060c61b801f013e084476e401f800e068c0da80c317b50076003800f0a7e053c271800b020e006426b88a5034602840e68181039230dc6048bb300fa2ffa00dc00709ae00640d18024801f001c29f8007001e00640d180a1029e061426b8a0915364532007c0070032003c0d18c7e802f083401b400f800e003c0bd80190219003e00381a3001e00640c4801b002e2f740da8d1c8037000c17380cd065a28cc00d822506e5006e00182e7019a04d4519823d006d005e003800f0016068c29f84e3018630e2007c007034606b40b38c450399002e00381a3002e002c0d38be702d2308a005c007002e068c00e80070032068c0d9801f0046002c0c2812b0a7e34740c481850006003c0668a33045603ba005c0070046007c0d181b309ae028400d817f17fa2a44604800b0ab9006e00381a3036200640d984d7039a060c29f803d0cde13bc1438c3b0036)) (q (ReplayFast.packedGroup 3 0x4050800f001a35ec00380dc801b002c003800980060d9c0ad80b7002d001e0018001001e42dc0058011000e02dc0b682d7001200740ab4009800607fc0fc820f043a07c402f8009001a0904894889480230284000800b0022049c007808d0d0a1ed46d687b70eda135c0a181e51c561324682801502ae0ef40da8479105d0046001800f024e1474526877d046e37440ab40018016000c000815b006e000c77584b50cae198429c814f22b6105400081ff0cde02dc11a805110be07740088079055602246bf801b01210016093800f02b6001400f80ff0025001600181cf03de14d40aa800502b1007e0079145028d) (ReplayFast.packedGroup 1 0x8021000a000600c81e50002001c06f4001800e002c0048003001600040ab840b03e207fc00780a10a421a143db876d09920ef40f591dc8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26300 : (runProg 6 (evenMask 217) (s26300,get4 s26300 0) p26300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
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
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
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
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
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
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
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
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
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
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h46 h58 h64 h78 h79 h87 h96 h106 h107 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u60 := (R u58 (R u57 (R u42 Z2949 42) 57) 58)
  have u62 := (R u58 (R u57 (R u42 Z2952 42) 57) 58)
  have u50 := (R u58 (R u57 (R u42 Z2954 42) 57) 58)
  have u26 := (R u58 (R u57 (R u42 Z2956 42) 57) 58)
  have good : Claims4 f s26300 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4486,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z932,(R Z5845 u62 62),Z932,Z932⟩,⟨(R u53 Z1874 53),Z7158,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2785 117)⟩,⟨⟨(R u1 Z187 1),(R Z4703 u62 62),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1121,Z6138,Z1121,Z1121⟩,⟨Z2038,(R Z7487 u64 64),Z2038,Z2038⟩,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u78 Z472 78),(R (R (R Z5409 u26 26) u60 60) u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1369,Z6410,Z1369,Z1369⟩,⟨Z2376,(R Z7786 u64 64),Z2376,Z2376⟩,Z3470⟩,⟨⟨(R u78 Z698 78),(R Z5687 u50 50),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u79 Z1598 79),Z6678,(R u79 Z1598 79),(R u79 Z1598 79)⟩,(R u121 (R u117 Z2538 117) 121),Z3756⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4536,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z978 4),Z5954,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1928,(R Z7286 u64 64),Z1928,Z1928⟩,(R u117 Z2844 117)⟩,⟨⟨(R u78 Z268 78),(R (R (R Z5085 u26 26) u60 60) u124 124),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u87 Z1167 87),Z6202,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2070,Z7638,Z2070,Z2070⟩,Z3293⟩,⟨⟨(R u4 Z560 4),(R Z5486 u62 62),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1394,(R Z6478 u46 46),Z1394,Z1394⟩,⟨Z2407,(R Z7826 u64 64),Z2407,Z2407⟩,Z3550⟩,⟨⟨(R u79 Z741 79),(R Z5724 u107 107),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u65 Z1692 65),(R Z6792 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2658,Z3829⟩⟩,⟨⟨⟨Z88,(R (R Z4614 u62 62) u107 107),Z88,Z88⟩,⟨(R u68 Z1015 68),Z6018,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1974,Z7423,Z1974,Z1974⟩,Z2902⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5180 u50 50) u60 60) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u87 Z1211 87),Z6270,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2194,(R Z7687 u64 64),Z2194,Z2194⟩,Z3351⟩,⟨⟨Z618,Z5534,Z618,Z618⟩,⟨(R Z1471 u61 61),Z6550,(R Z1471 u61 61),(R Z1471 u61 61)⟩,Z2454,Z3639⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5750 u60 60) u62 62) u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1787,(R Z6958 u64 64),Z1787,Z1787⟩,Z2705,Z4160⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4663 u60 60) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1079,Z6078,Z1079,Z1079⟩,⟨Z2013,Z7448,Z2013,Z2013⟩,(R u121 Z2944 121)⟩,⟨⟨Z387,(R (R Z5382 u26 26) u107 107),Z387,Z387⟩,⟨Z1317,Z6338,Z1317,Z1317⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7740 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3412⟩,⟨⟨(R u78 Z681 78),(R Z5582 u62 62),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u78 Z1545 78),(R Z6614 u46 46),(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2489,Z3691⟩,⟨⟨Z859,(R (R (R (R Z5814 u60 60) u62 62) u107 107) u124 124),Z859,Z859⟩,⟨(R u4 Z1834 4),(R Z7036 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2741 117),(R Z4336 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4503 u60 60) u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z942 u23 23),(R (R Z5851 u60 60) u124 124),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u53 Z1891 53),(R Z7166 u64 64),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u117 Z2789 117)⟩,⟨⟨(R u65 Z208 65),Z4718,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1126,(R Z6154 u46 46),Z1126,Z1126⟩,⟨Z2052,Z7520,Z2052,Z2052⟩,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z514 u15 15),(R (R Z5417 u26 26) u62 62),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1375,Z6426,Z1375,Z1375⟩,⟨(R u78 Z2383 78),(R (R Z7793 u46 46) u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3488⟩,⟨⟨(R u78 Z702 78),(R Z5694 u50 50),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 Z1609 32),(R (R Z6698 u46 46) u64 64),(R u32 Z1609 32),(R u32 Z1609 32)⟩,Z2602,Z3762⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4546 u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z986 4),Z5970,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1948 u46 46),(R Z7306 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u117 (R u87 Z2848 87) 117)⟩,⟨⟨Z281,(R (R Z5112 u60 60) u124 124),Z281,Z281⟩,⟨(R u87 Z1177 87),(R Z6218 u46 46),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2077,Z7647,Z2077,Z2077⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5496 u50 50) u60 60) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1423,(R Z6492 u64 64),Z1423,Z1423⟩,⟨Z2415,Z7834,Z2415,Z2415⟩,Z3593⟩,⟨⟨(R u79 Z745 79),(R Z5730 u62 62),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u65 Z1703 65),(R Z6852 u46 46),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2662,Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4624,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1041 53),Z6030,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1982,Z7429,Z1982,Z1982⟩,Z2906⟩,⟨⟨(R u4 Z351 4),(R (R Z5191 u60 60) u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1224,(R Z6292 u64 64),Z1224,Z1224⟩,⟨(R (R Z2210 u41 41) u59 59),Z7699,(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,Z3357⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z5540 u62 62),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1498,(R Z6566 u64 64),Z1498,Z1498⟩,Z2472,Z3647⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R (R Z5793 u60 60) u107 107) u124 124),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z1813 u107 107),Z6996,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R Z2716 u124 124),(R Z4184 u62 62)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4668 u62 62),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1093,Z6094,Z1093,Z1093⟩,⟨Z2021,(R Z7457 u46 46),Z2021,Z2021⟩,(R u121 Z3040 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z5389 u26 26) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1328,Z6354,Z1328,Z1328⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7758 u64 64),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3418⟩,⟨⟨(R u78 Z685 78),Z5655,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1554 32),Z6630,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2494,Z3710⟩,⟨⟨(R (R Z888 u26 26) u50 50),Z5822,(R (R Z888 u26 26) u50 50),(R (R Z888 u26 26) u50 50)⟩,⟨(R u68 Z1848 68),(R Z7067 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2747 117),Z4376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4512,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z952,(R (R (R (R Z5860 u50 50) u60 60) u62 62) u124 124),Z952,Z952⟩,⟨(R u117 Z1907 117),(R Z7201 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2817 53)⟩,⟨⟨Z225,(R (R Z4728 u60 60) u124 124),Z225,Z225⟩,⟨(R u87 Z1157 87),(R Z6168 u64 64),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2057,Z7576,Z2057,Z2057⟩,Z3245⟩,⟨⟨(R u79 Z525 79),(R (R Z5451 u60 60) u124 124),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1386,(R Z6446 u64 64),Z1386,Z1386⟩,⟨(R u78 Z2390 78),(R (R Z7814 u46 46) u64 64),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3495⟩,⟨⟨(R u79 Z733 79),(R (R (R Z5705 u60 60) u62 62) u124 124),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 Z1617 32),Z6725,(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R Z2610 u122 122),Z3797⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4552,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),Z5986,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1961,(R Z7369 u64 64),Z1961,Z1961⟩,(R Z2881 u64 64)⟩,⟨⟨(R (R Z307 u15 15) u23 23),(R Z5136 u62 62),(R (R Z307 u15 15) u23 23),(R (R Z307 u15 15) u23 23)⟩,⟨(R u87 Z1181 87),Z6238,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2081,(R Z7666 u64 64),Z2081,Z2081⟩,Z3319⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5506 u60 60) u62 62) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1444 u124 124),Z6510,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u79 Z2431 79),(R (R Z7839 u46 46) u64 64),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3603⟩,⟨⟨(R u79 Z749 79),(R Z5736 u62 62),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1744,(R Z6873 u64 64),Z1744,Z1744⟩,Z2672,Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4641 u62 62),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),Z6046,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1998,Z7435,Z1998,Z1998⟩,Z2910⟩,⟨⟨(R u68 Z365 68),(R (R Z5331 u26 26) u107 107),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1270 121),Z6306,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u42 Z2243 42),Z7718,(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3376⟩,⟨⟨(R u78 Z631 78),(R (R Z5563 u60 60) u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R (R Z1525 u14 14) u26 26) u62 62),Z6578,(R (R (R Z1525 u14 14) u26 26) u62 62),(R (R (R Z1525 u14 14) u26 26) u62 62)⟩,Z2481,Z3672⟩,⟨⟨(R u78 Z797 78),(R (R Z5800 u62 62) u107 107),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1817 u107 107),(R Z7015 u64 64),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u53 Z2724 53),(R Z4300 u26 26)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4676 u50 50),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1105,Z6106,Z1105,Z1105⟩,⟨Z2026,Z7469,Z2026,Z2026⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z5395 u26 26) u62 62),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1338 u122 122),Z6374,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2323,(R (R Z7765 u46 46) u64 64),Z2323,Z2323⟩,Z3427⟩,⟨⟨(R u78 Z689 78),(R (R Z5660 u60 60) u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u87 Z1590 87),Z6646,(R u87 Z1590 87),(R u87 Z1590 87)⟩,Z2498,Z3727⟩,⟨⟨Z901,(R Z5830 u62 62),Z901,Z901⟩,⟨(R u68 Z1857 68),Z7079,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2756 53),Z4396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4524,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z967,(R (R (R Z5869 u60 60) u62 62) u124 124),Z967,Z967⟩,⟨(R u117 Z1914 117),(R Z7261 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2834 117)⟩,⟨⟨(R Z253 u14 14),(R Z4732 u62 62),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u87 Z1162 87),Z6182,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2061,(R Z7617 u64 64),Z2061,Z2061⟩,Z3260⟩,⟨⟨(R u4 Z551 4),(R Z5476 u107 107),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1390,Z6462,Z1390,Z1390⟩,⟨Z2402,Z7821,Z2402,Z2402⟩,Z3505⟩,⟨⟨(R u79 Z737 79),(R Z5718 u107 107),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z6763 u64 64),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R (R Z2634 u49 49) u59 59),Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4596 u107 107),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1008 68),Z6002,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1968,(R (R Z7394 u46 46) u64 64),Z1968,Z1968⟩,Z2891⟩,⟨⟨Z334,(R (R Z5169 u60 60) u124 124),Z334,Z334⟩,⟨(R u32 Z1197 32),Z6254,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7681 u64 64),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3331⟩,⟨⟨(R u68 Z589 68),Z5525,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1449,(R Z6530 u64 64),Z1449,Z1449⟩,⟨(R u79 Z2442 79),(R (R Z7845 u46 46) u64 64),(R u79 Z2442 79),(R u79 Z2442 79)⟩,Z3619⟩,⟨⟨(R u79 Z753 79),(R (R Z5744 u60 60) u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1763 u106 106),(R Z6916 u64 64),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2693,Z3884⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4646,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z6062,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2008,Z7442,Z2008,Z2008⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z373 68),(R (R Z5361 u26 26) u62 62),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1277 121),Z6322,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2290 u106 106) u107 107),(R Z7726 u64 64),(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,Z3384⟩,⟨⟨(R u79 Z640 79),(R Z5570 u62 62),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u78 Z1534 78),(R Z6600 u64 64),(R u78 Z1534 78),(R u78 Z1534 78)⟩,Z2485,Z3683⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5805 u50 50) u62 62) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1827 4),Z7028,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R (R u53 (R Z2736 u49 49) 53) u61 61),(R Z4312 u26 26)⟩⟩,⟨⟨⟨Z175,(R (R (R Z4684 u50 50) u60 60) u124 124),Z175,Z175⟩,⟨Z1115,Z6122,Z1115,Z1115⟩,⟨Z2030,(R Z7478 u64 64),Z2030,Z2030⟩,(R Z3207 u122 122)⟩,⟨⟨(R u65 Z431 65),(R (R Z5401 u26 26) u62 62),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1346,Z6394,Z1346,Z1346⟩,⟨Z2344,(R Z7781 u64 64),Z2344,Z2344⟩,Z3443⟩,⟨⟨(R u78 Z694 78),Z5680,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u87 Z1594 87),Z6666,(R u87 Z1594 87),(R u87 Z1594 87)⟩,Z2503,Z3737⟩,⟨⟨Z914,(R Z5837 u62 62),Z914,Z914⟩,⟨(R u68 Z1863 68),(R Z7136 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2781 117),Z4470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4488,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z938 u23 23),(R (R Z5847 u60 60) u124 124),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u53 Z1879 53),Z7160,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2786 117)⟩,⟨⟨(R u65 Z202 65),(R Z4704 u62 62),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1123,Z6142,Z1123,Z1123⟩,⟨Z2041,Z7501,Z2041,Z2041⟩,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u78 Z478 78),(R (R (R Z5412 u26 26) u60 60) u124 124),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1370,Z6414,Z1370,Z1370⟩,⟨Z2377,Z7788,Z2377,Z2377⟩,Z3471⟩,⟨⟨(R u78 Z699 78),Z5689,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z6682,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,(R u121 (R u117 Z2544 117) 121),Z3758⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4538,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z980 4),Z5958,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1937,(R (R Z7289 u46 46) u64 64),Z1937,Z1937⟩,(R u117 (R u87 Z2845 87) 117)⟩,⟨⟨Z270,(R (R Z5086 u26 26) u62 62),Z270,Z270⟩,⟨(R u87 Z1172 87),Z6206,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2072,Z7641,Z2072,Z2072⟩,Z3298⟩,⟨⟨(R u4 Z561 4),(R (R Z5491 u60 60) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1400 32),Z6482,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2409,(R (R Z7829 u46 46) u64 64),Z2409,Z2409⟩,Z3581⟩,⟨⟨(R u79 Z742 79),Z5725,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u65 Z1694 65),(R Z6805 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2659,Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4616 u62 62) u107 107),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1016 68),Z6022,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1975,Z7424,Z1975,Z1975⟩,Z2903⟩,⟨⟨(R u4 Z345 4),(R Z5185 u62 62),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u87 Z1212 87),Z6274,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2196,Z7688,Z2196,Z2196⟩,Z3352⟩,⟨⟨Z619,Z5535,Z619,Z619⟩,⟨Z1495,(R Z6554 u46 46),Z1495,Z1495⟩,Z2459,Z3641⟩,⟨⟨Z758,(R (R Z5751 u60 60) u124 124),Z758,Z758⟩,⟨Z1788,(R Z6970 u64 64),Z1788,Z1788⟩,(R Z2713 u124 124),Z4164⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4664 u60 60) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1087,Z6082,Z1087,Z1087⟩,⟨Z2014,(R Z7452 u64 64),Z2014,Z2014⟩,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u1 Z389 1),(R (R Z5383 u26 26) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1322,Z6342,Z1322,Z1322⟩,⟨Z2295,(R Z7747 u64 64),Z2295,Z2295⟩,Z3413⟩,⟨⟨(R u78 Z682 78),(R (R (R Z5584 u60 60) u62 62) u124 124),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u78 Z1546 78),Z6618,(R u78 Z1546 78),(R u78 Z1546 78)⟩,Z2491,Z3692⟩,⟨⟨Z864,(R (R (R Z5815 u60 60) u107 107) u124 124),Z864,Z864⟩,⟨(R u4 Z1836 4),Z7038,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2742 117),Z4340⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4504 u60 60) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z943 u23 23),(R Z5852 u62 62),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u117 Z1900 117),(R (R Z7169 u46 46) u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2807 53)⟩,⟨⟨(R u65 Z212 65),Z4720,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1127,Z6158,Z1127,Z1127⟩,⟨Z2053,(R Z7530 u64 64),Z2053,Z2053⟩,Z3242⟩,⟨⟨(R Z515 u15 15),(R Z5422 u107 107),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1377,Z6430,Z1377,Z1377⟩,⟨(R u78 Z2384 78),(R Z7795 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3489⟩,⟨⟨(R u78 Z703 78),(R (R (R Z5695 u50 50) u60 60) u124 124),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u32 Z1611 32),(R Z6706 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R Z2607 u122 122),Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4547 u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z987 4),Z5974,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1951,(R Z7342 u64 64),Z1951,Z1951⟩,Z2859⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R Z5113 u62 62),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u87 Z1178 87),Z6222,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2078,(R Z7651 u64 64),Z2078,Z2078⟩,(R Z3314 u96 96)⟩,⟨⟨(R u68 Z574 68),(R (R Z5500 u60 60) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1441 u96 96),Z6494,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2418,Z7835,Z2418,Z2418⟩,Z3594⟩,⟨⟨(R u79 Z746 79),Z5731,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1712,(R Z6855 u64 64),Z1712,Z1712⟩,Z2663,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4626 u50 50),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1044 u23 23),Z6034,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1984,(R Z7430 u46 46),Z1984,Z1984⟩,Z2907⟩,⟨⟨(R u4 Z352 4),(R Z5192 u62 62),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1234 u96 96),Z6294,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2212 u41 41) u59 59),Z7700,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,Z3359⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z5541,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1499,(R Z6568 u64 64),Z1499,Z1499⟩,(R (R Z2475 u46 46) u64 64),Z3649⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R (R Z5794 u62 62) u107 107),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1814,(R Z7000 u64 64),Z1814,Z1814⟩,(R Z2717 u124 124),Z4188⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4670,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1098,(R Z6098 u64 64),Z1098,Z1098⟩,⟨Z2023,Z7458,Z2023,Z2023⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z418 65),(R Z5390 u26 26),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1331,Z6362,Z1331,Z1331⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),(R Z7759 u46 46),(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩,Z3422⟩,⟨⟨(R u78 Z686 78),Z5656,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1557 32),Z6634,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2495,Z3718⟩,⟨⟨Z895,(R Z5823 u50 50),Z895,Z895⟩,⟨(R u68 Z1851 68),Z7071,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2748 117),Z4380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4518 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z954 87),(R (R (R Z5861 u50 50) u60 60) u124 124),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u117 Z1909 117),(R Z7237 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2818 53)⟩,⟨⟨Z228,(R Z4729 u62 62),Z228,Z228⟩,⟨(R u87 Z1158 87),Z6170,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2058,(R Z7577 u64 64),Z2058,Z2058⟩,Z3247⟩,⟨⟨(R u79 Z531 79),(R Z5452 u62 62),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1387,Z6450,Z1387,Z1387⟩,⟨(R u78 Z2394 78),Z7818,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3498⟩,⟨⟨(R u79 Z734 79),(R (R Z5706 u60 60) u124 124),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u32 Z1618 32),Z6726,(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R Z2611 u122 122),Z3800⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4590 u107 107),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),Z5990,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1963,(R Z7387 u64 64),Z1963,Z1963⟩,(R Z2883 u64 64)⟩,⟨⟨(R u87 (R u79 Z321 79) 87),(R Z5146 u62 62),(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨Z1182,Z6242,Z1182,Z1182⟩,⟨Z2082,(R Z7672 u64 64),Z2082,Z2082⟩,Z3321⟩,⟨⟨(R u68 Z583 68),(R (R Z5507 u60 60) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1445 u96 96) u124 124),Z6514,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2435,(R Z7841 u64 64),Z2435,Z2435⟩,Z3613⟩,⟨⟨(R u79 Z750 79),Z5737,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1760 u106 106),(R Z6877 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2673,Z3881⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4642 u62 62),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1059 117),Z6050,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2001,Z7438,Z2001,Z2001⟩,Z2911⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5337 u26 26) u60 60) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1271 121),Z6310,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2247,Z7720,Z2247,Z2247⟩,Z3378⟩,⟨⟨(R u78 Z633 78),(R Z5564 u62 62),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1531,Z6582,Z1531,Z1531⟩,Z2482,Z3675⟩,⟨⟨(R u78 Z799 78),(R Z5801 u107 107),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1818,(R Z7021 u64 64),Z1818,Z1818⟩,(R u53 Z2725 53),(R (R (R Z4304 u26 26) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4680 u50 50),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1108,Z6110,Z1108,Z1108⟩,⟨Z2027,(R Z7473 u64 64),Z2027,Z2027⟩,Z3200⟩,⟨⟨(R u65 Z427 65),(R Z5396 u26 26),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1339 u122 122),Z6378,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2325,(R Z7767 u64 64),Z2325,Z2325⟩,Z3428⟩,⟨⟨(R u78 Z691 78),(R Z5661 u62 62),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u79 Z1591 79),Z6654,(R u79 Z1591 79),(R u79 Z1591 79)⟩,Z2499,Z3732⟩,⟨⟨Z908,(R (R Z5832 u60 60) u124 124),Z908,Z908⟩,⟨(R u68 Z1859 68),(R Z7081 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2757 53),(R (R Z4412 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4526,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,(R (R Z5870 u60 60) u124 124),Z970,Z970⟩,⟨(R u117 Z1917 117),(R Z7264 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2835 117)⟩,⟨⟨(R Z254 u14 14),(R Z5076 u26 26),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u87 Z1163 87),Z6186,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2064,(R Z7622 u64 64),Z2064,Z2064⟩,Z3261⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5478 u60 60) u107 107) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1391,Z6466,Z1391,Z1391⟩,⟨Z2403,(R Z7822 u64 64),Z2403,Z2403⟩,Z3521⟩,⟨⟨(R u79 Z738 79),(R (R Z5719 u50 50) u107 107),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6787,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R (R Z2635 u49 49) u59 59),Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4598 u50 50) u107 107),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1010 68),Z6006,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1971,Z7412,Z1971,Z1971⟩,Z2895⟩,⟨⟨(R u4 Z335 4),(R Z5170 u62 62),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1202 32),Z6258,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u42 Z2151 42),(R Z7682 u46 46),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3337⟩,⟨⟨(R u68 Z590 68),Z5528,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1450,Z6534,Z1450,Z1450⟩,⟨(R u79 Z2443 79),(R Z7847 u64 64),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3620⟩,⟨⟨(R u79 Z754 79),Z5746,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1764 u106 106),(R Z6931 u64 64),(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2696,Z3885⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4648,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1067 117),Z6066,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2010,(R Z7443 u64 64),Z2010,Z2010⟩,(R u121 Z2939 121)⟩,⟨⟨(R u68 Z377 68),(R (R Z5367 u26 26) u50 50),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),Z6326,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2291 u106 106) u107 107) u124 124),(R (R Z7729 u46 46) u64 64),(R (R (R Z2291 u106 106) u107 107) u124 124),(R (R (R Z2291 u106 106) u107 107) u124 124)⟩,Z3385⟩,⟨⟨(R u79 Z641 79),(R (R (R Z5574 u50 50) u60 60) u124 124),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u78 Z1536 78),Z6602,(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2486,Z3684⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5808 u60 60) u107 107) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1828 4),(R Z7030 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2737 117),Z4316⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4690 u50 50),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1116,Z6126,Z1116,Z1116⟩,⟨Z2031,(R Z7482 u64 64),Z2031,Z2031⟩,Z3208⟩,⟨⟨Z436,(R Z5402 u26 26),Z436,Z436⟩,⟨Z1347,(R Z6398 u64 64),Z1347,Z1347⟩,⟨Z2345,Z7782,Z2345,Z2345⟩,Z3445⟩,⟨⟨(R u78 Z695 78),(R Z5681 u50 50),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u79 Z1595 79),(R Z6670 u64 64),(R u79 Z1595 79),(R u79 Z1595 79)⟩,Z2504,Z3738⟩,⟨⟨Z915,(R (R (R Z5840 u50 50) u60 60) u124 124),Z915,Z915⟩,⟨(R u68 Z1864 68),(R Z7141 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2782 117),Z4472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4496,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z940 u23 23),(R Z5848 u62 62),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u53 Z1885 53),(R Z7162 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2787 117)⟩,⟨⟨(R u65 Z206 65),Z4706,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1124,Z6146,Z1124,Z1124⟩,⟨Z2042,Z7510,Z2042,Z2042⟩,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z490 u106 106),(R (R (R (R Z5415 u26 26) u60 60) u62 62) u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1372,Z6418,Z1372,Z1372⟩,⟨(R u78 Z2378 78),(R Z7790 u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3472⟩,⟨⟨(R u78 Z700 78),(R (R Z5690 u60 60) u124 124),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u32 Z1607 32),(R Z6686 u64 64),(R u32 Z1607 32),(R u32 Z1607 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3759⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4540,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z982 4),Z5962,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1943,(R Z7291 u64 64),Z1943,Z1943⟩,(R u117 Z2846 117)⟩,⟨⟨(R u78 Z274 78),(R Z5087 u26 26),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u87 Z1174 87),Z6210,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2073,(R Z7642 u64 64),Z2073,Z2073⟩,Z3304⟩,⟨⟨(R u4 Z563 4),(R Z5492 u62 62),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1418 u26 26) u60 60),Z6486,(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨Z2412,(R Z7831 u64 64),Z2412,Z2412⟩,Z3589⟩,⟨⟨(R u79 Z743 79),Z5728,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u65 Z1698 65),(R Z6828 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2660,Z3831⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4618 u107 107),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,(R Z6026 u64 64),Z1023,Z1023⟩,⟨Z1976,Z7425,Z1976,Z1976⟩,Z2904⟩,⟨⟨(R u4 Z346 4),(R (R Z5187 u60 60) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u87 Z1215 87),(R Z6278 u46 46),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2198,Z7691,Z2198,Z2198⟩,Z3353⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5538,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1496,Z6558,Z1496,Z1496⟩,Z2461,Z3642⟩,⟨⟨(R u32 Z777 32),(R Z5752 u62 62),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1789,(R Z6981 u64 64),Z1789,Z1789⟩,(R Z2714 u124 124),Z4175⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4665 u62 62),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1088,(R Z6086 u46 46),Z1088,Z1088⟩,⟨Z2016,Z7455,Z2016,Z2016⟩,(R u121 Z3036 121)⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z5387 u26 26) u60 60) u107 107) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1325,(R Z6346 u64 64),Z1325,Z1325⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),(R Z7753 u64 64),(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,Z3415⟩,⟨⟨(R u78 Z683 78),(R (R Z5585 u60 60) u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1548 u96 96),Z6622,(R Z1548 u96 96),(R Z1548 u96 96)⟩,Z2492,Z3696⟩,⟨⟨(R Z885 u26 26),(R (R Z5820 u60 60) u124 124),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u4 Z1837 4),Z7048,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2744 117),Z4344⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4508 u62 62),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 Z948 87),(R (R (R Z5854 u50 50) u60 60) u124 124),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u117 Z1903 117),(R Z7187 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2808 53)⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4722 u60 60) u62 62) u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1128,Z6162,Z1128,Z1128⟩,⟨Z2055,(R Z7556 u64 64),Z2055,Z2055⟩,Z3243⟩,⟨⟨Z517,(R (R Z5428 u60 60) u124 124),Z517,Z517⟩,⟨Z1381,Z6438,Z1381,Z1381⟩,⟨Z2388,(R Z7802 u64 64),Z2388,Z2388⟩,Z3491⟩,⟨⟨(R u78 Z704 78),(R (R Z5702 u60 60) u124 124),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u32 Z1612 32),(R Z6710 u64 64),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R Z2608 u122 122),Z3787⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4548 u62 62),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z989 4),Z5978,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1954,Z7357,Z1954,Z1954⟩,Z2878⟩,⟨⟨(R Z303 u15 15),Z5134,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u87 Z1179 87),Z6226,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2079,Z7655,Z2079,Z2079⟩,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨(R u68 Z577 68),(R (R Z5503 u60 60) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1442 u96 96) u124 124),Z6498,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2429,(R Z7836 u64 64),Z2429,Z2429⟩,Z3595⟩,⟨⟨(R u79 Z747 79),(R Z5732 u50 50),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u42 Z1723 42),(R Z6868 u64 64),(R u42 Z1723 42),(R u42 Z1723 42)⟩,Z2665,Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4632,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z6038,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1986,(R Z7433 u64 64),Z1986,Z1986⟩,Z2908⟩,⟨⟨(R u4 Z353 4),(R Z5322 u26 26),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1265 121),Z6298,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2213 u41 41) u59 59),(R Z7704 u64 64),(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,Z3373⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R (R (R Z5556 u60 60) u107 107) u124 124),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1500,Z6570,Z1500,Z1500⟩,(R (R Z2477 u46 46) u64 64),Z3651⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5795 u107 107),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R Z1815 u107 107),(R Z7005 u46 46),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R Z2718 u124 124),(R Z4284 u26 26)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4672,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1100,(R Z6100 u64 64),Z1100,Z1100⟩,⟨Z2024,(R Z7460 u64 64),Z2024,Z2024⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z5391 u26 26) u50 50),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1336 u122 122),Z6366,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2321 u41 41) u61 61),Z7760,(R (R Z2321 u41 41) u61 61),(R (R Z2321 u41 41) u61 61)⟩,Z3424⟩,⟨⟨(R u78 Z687 78),(R Z5657 u50 50),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1560 32),(R Z6638 u46 46),(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2496,Z3719⟩,⟨⟨Z897,(R (R (R Z5825 u50 50) u60 60) u124 124),Z897,Z897⟩,⟨(R u68 Z1853 68),Z7076,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2751 117),(R Z4388 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4520 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z956 87),(R (R Z5862 u50 50) u62 62),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u117 Z1911 117),Z7252,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u53 Z2820 53)⟩,⟨⟨(R Z249 u14 14),(R Z4730 u62 62),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u87 Z1160 87),Z6174,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2059,Z7586,Z2059,Z2059⟩,Z3258⟩,⟨⟨(R Z543 u107 107),(R Z5462 u62 62),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1388,Z6454,Z1388,Z1388⟩,⟨(R Z2395 u106 106),(R Z7819 u46 46),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3500⟩,⟨⟨(R u79 Z735 79),(R Z5707 u62 62),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u32 Z1620 32),(R Z6730 u64 64),(R u32 Z1620 32),(R u32 Z1620 32)⟩,Z2613,Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4592 u107 107),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1004 68),Z5994,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1965,Z7389,Z1965,Z1965⟩,(R Z2884 u64 64)⟩,⟨⟨(R u79 Z322 79),(R (R (R Z5162 u60 60) u107 107) u124 124),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u32 Z1193 32),Z6246,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 Z2126 121),(R Z7677 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3323⟩,⟨⟨(R u68 Z586 68),(R Z5508 u62 62),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6522,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u79 Z2436 79),(R Z7842 u64 64),(R u79 Z2436 79),(R u79 Z2436 79)⟩,Z3614⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5740 u50 50) u60 60) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1761,(R (R Z6880 u46 46) u64 64),Z1761,Z1761⟩,(R Z2689 u50 50),Z3882⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4643 u62 62),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z6054,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2003,Z7439,Z2003,Z2003⟩,(R u121 Z2936 121)⟩,⟨⟨(R u68 Z367 68),(R (R Z5338 u26 26) u62 62),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1274 121),Z6314,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2267 u60 60),(R Z7722 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3380⟩,⟨⟨(R u78 Z635 78),Z5568,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u78 Z1532 78),Z6590,(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2483,Z3677⟩,⟨⟨Z811,(R (R Z5802 u50 50) u107 107),Z811,Z811⟩,⟨(R u4 Z1822 4),Z7022,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2728 53),(R (R Z4305 u26 26) u62 62)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4682 u50 50) u60 60) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1113,Z6114,Z1113,Z1113⟩,⟨Z2028,Z7474,Z2028,Z2028⟩,(R Z3205 u122 122)⟩,⟨⟨(R u65 Z428 65),(R (R Z5397 u26 26) u50 50),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1340 u122 122),Z6382,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2334,(R Z7768 u64 64),Z2334,Z2334⟩,Z3430⟩,⟨⟨(R u78 Z692 78),(R (R (R Z5677 u60 60) u107 107) u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1592,(R Z6658 u46 46),Z1592,Z1592⟩,Z2500,Z3733⟩,⟨⟨Z911,(R (R (R Z5835 u60 60) u62 62) u124 124),Z911,Z911⟩,⟨(R u68 Z1860 68),(R Z7117 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2763 53),(R Z4413 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4528,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z973 4),(R Z5871 u62 62),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1919,(R Z7277 u64 64),Z1919,Z1919⟩,(R u117 (R u87 Z2836 87) 117)⟩,⟨⟨(R u78 Z262 78),(R Z5080 u26 26),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u87 Z1164 87),Z6190,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2065,Z7634,Z2065,Z2065⟩,Z3263⟩,⟨⟨(R u4 Z555 4),(R (R Z5479 u62 62) u107 107),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1392,Z6470,Z1392,Z1392⟩,⟨Z2404,Z7824,Z2404,Z2404⟩,Z3527⟩,⟨⟨(R u79 Z739 79),(R (R (R Z5722 u60 60) u107 107) u124 124),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u1 Z1663 1),Z6788,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2639 u49 49) u59 59),Z3826⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4600 u50 50) u107 107),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1012 68),Z6010,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1972,Z7416,Z1972,Z1972⟩,Z2899⟩,⟨⟨(R u4 Z339 4),(R (R Z5175 u60 60) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1205 u23 23),Z6262,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u58 (R u42 Z2152 42) 58),(R (R Z7684 u46 46) u64 64),(R u58 (R u42 Z2152 42) 58),(R u58 (R u42 Z2152 42) 58)⟩,Z3339⟩,⟨⟨(R u68 Z592 68),(R (R Z5529 u60 60) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1461,Z6538,Z1461,Z1461⟩,⟨(R u79 Z2447 79),(R (R Z7850 u46 46) u64 64),(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3633⟩,⟨⟨(R u79 Z755 79),(R (R Z5747 u60 60) u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1765,Z6940,Z1765,Z1765⟩,Z2699,Z3886⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4656,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1069 117),Z6070,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2011,Z7444,Z2011,Z2011⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z378 68),(R (R (R Z5370 u26 26) u60 60) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),Z6330,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),Z7735,(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,Z3386⟩,⟨⟨(R u78 Z679 78),(R (R Z5578 u60 60) u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u78 Z1543 78),Z6606,(R u78 Z1543 78),(R u78 Z1543 78)⟩,Z2487,Z3689⟩,⟨⟨(R u65 Z845 65),(R (R Z5809 u62 62) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1831 4),(R (R Z7033 u46 46) u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2738 117),Z4324⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4692 u50 50),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1118,Z6130,Z1118,Z1118⟩,⟨Z2032,(R Z7484 u46 46),Z2032,Z2032⟩,(R Z3209 u122 122)⟩,⟨⟨Z440,(R (R (R (R Z5405 u26 26) u50 50) u60 60) u124 124),Z440,Z440⟩,⟨Z1349,Z6402,Z1349,Z1349⟩,⟨Z2346,(R Z7783 u46 46),Z2346,Z2346⟩,Z3446⟩,⟨⟨(R u78 Z696 78),Z5683,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u87 (R u79 Z1596 79) 87),(R Z6672 u64 64),(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,Z2505,Z3739⟩,⟨⟨Z916,(R (R Z5841 u50 50) u62 62),Z916,Z916⟩,⟨Z1865,(R Z7144 u64 64),Z1865,Z1865⟩,(R u117 Z2783 117),(R Z4478 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4501 u60 60) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z941,(R (R (R Z5850 u60 60) u62 62) u124 124),Z941,Z941⟩,⟨(R u53 Z1888 53),Z7164,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u117 Z2788 117)⟩,⟨⟨(R u65 Z207 65),(R Z4716 u62 62),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1125,Z6150,Z1125,Z1125⟩,⟨Z2044,(R Z7511 u64 64),Z2044,Z2044⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z493,(R (R (R Z5416 u26 26) u60 60) u124 124),Z493,Z493⟩,⟨Z1373,Z6422,Z1373,Z1373⟩,⟨Z2382,(R Z7791 u46 46),Z2382,Z2382⟩,Z3475⟩,⟨⟨(R u78 Z701 78),(R Z5691 u62 62),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u32 Z1608 32),(R Z6690 u46 46),(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R u121 (R u117 Z2551 117) 121),Z3761⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4544 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z984 4),Z5966,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1945 u46 46),Z7302,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u117 (R u87 Z2847 87) 117)⟩,⟨⟨Z277,(R (R Z5099 u60 60) u124 124),Z277,Z277⟩,⟨(R u87 Z1176 87),Z6214,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2076,Z7646,Z2076,Z2076⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u4 Z564 4),(R Z5494 u50 50),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1422,(R Z6490 u64 64),Z1422,Z1422⟩,⟨Z2413,(R Z7833 u46 46),Z2413,Z2413⟩,Z3591⟩,⟨⟨(R u79 Z744 79),(R (R Z5729 u60 60) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u65 Z1700 65),(R Z6847 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2661,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4620 u107 107),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),(R Z6028 u64 64),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1977,Z7428,Z1977,Z1977⟩,Z2905⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5190 u60 60) u62 62) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1221,Z6286,Z1221,Z1221⟩,⟨Z2207,(R Z7696 u64 64),Z2207,Z2207⟩,Z3355⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z5539 u60 60) u124 124),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1497,Z6562,Z1497,Z1497⟩,Z2463,Z3645⟩,⟨⟨(R u32 Z778 32),(R Z5789 u107 107),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1803,(R Z6991 u64 64),Z1803,Z1803⟩,Z2715,(R (R Z4180 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4667 u62 62),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1090,Z6090,Z1090,Z1090⟩,⟨Z2018,Z7456,Z2018,Z2018⟩,(R u121 Z3038 121)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5388 u26 26) u62 62) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1326,Z6350,Z1326,Z1326⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),Z7754,(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,Z3417⟩,⟨⟨(R u78 Z684 78),(R Z5586 u62 62),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1553,(R Z6626 u64 64),Z1553,Z1553⟩,Z2493,Z3707⟩,⟨⟨(R Z887 u50 50),(R Z5821 u62 62),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u4 Z1838 4),(R Z7052 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2745 117),(R Z4364 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4510,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z950 87),(R (R (R Z5857 u50 50) u60 60) u124 124),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u117 Z1905 117),Z7197,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2809 53)⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4724 u60 60) u62 62) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1156 87),(R Z6166 u64 64),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2056,Z7567,Z2056,Z2056⟩,Z3244⟩,⟨⟨(R Z518 u15 15),(R Z5429 u62 62),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1384,Z6442,Z1384,Z1384⟩,⟨(R u78 Z2389 78),(R Z7811 u64 64),(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3493⟩,⟨⟨(R u79 Z732 79),(R Z5703 u62 62),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u32 Z1614 32),Z6716,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2609,Z3789⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4550,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z990 4),Z5982,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1957,(R Z7361 u64 64),Z1957,Z1957⟩,(R Z2880 u64 64)⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R (R Z5135 u60 60) u124 124),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R u87 Z1180 87),Z6234,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2080,(R Z7659 u64 64),Z2080,Z2080⟩,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨(R u68 Z580 68),(R Z5504 u62 62),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1443 u96 96) u124 124),Z6502,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2430,(R Z7837 u46 46),Z2430,Z2430⟩,Z3596⟩,⟨⟨(R u79 Z748 79),(R (R Z5735 u60 60) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1735 u50 50),Z6869,(R Z1735 u50 50),(R Z1735 u50 50)⟩,Z2666,Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4640 u60 60) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),Z6042,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1995,Z7434,Z1995,Z1995⟩,Z2909⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5324 u26 26) u60 60) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),Z6302,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,(R Z7717 u64 64),Z2242,Z2242⟩,Z3375⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R (R Z5557 u62 62) u107 107),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u32 Z1502 32),Z6574,(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R (R Z2478 u46 46) u64 64),Z3671⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R (R (R Z5799 u60 60) u107 107) u124 124),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R Z1816 u107 107),(R Z7008 u64 64),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u53 Z2721 53),(R Z4296 u26 26)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4674 u50 50),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1103,Z6102,Z1103,Z1103⟩,⟨Z2025,Z7468,Z2025,Z2025⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5394 u26 26) u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1337 u122 122),Z6370,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2322,(R Z7762 u64 64),Z2322,Z2322⟩,Z3425⟩,⟨⟨(R u78 Z688 78),Z5659,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1566,Z6642,Z1566,Z1566⟩,Z2497,Z3725⟩,⟨⟨Z899,(R (R Z5826 u50 50) u62 62),Z899,Z899⟩,⟨(R u68 Z1854 68),Z7077,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2752 117),Z4392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4522,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z961 87),(R (R (R Z5866 u60 60) u62 62) u124 124),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u117 Z1913 117),(R Z7256 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2833 117)⟩,⟨⟨(R Z250 u14 14),(R Z4731 u62 62),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u87 Z1161 87),Z6178,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2060,(R Z7596 u64 64),Z2060,Z2060⟩,Z3259⟩,⟨⟨(R u4 Z548 4),Z5463,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1389,Z6458,Z1389,Z1389⟩,⟨Z2401,Z7820,Z2401,Z2401⟩,Z3501⟩,⟨⟨(R u79 Z736 79),(R Z5717 u107 107),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 Z1623 32),(R Z6747 u64 64),(R u32 Z1623 32),(R u32 Z1623 32)⟩,Z2623,Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4594 u107 107),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1006 68),Z5998,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1966,(R Z7391 u64 64),Z1966,Z1966⟩,(R Z2885 u64 64)⟩,⟨⟨(R u87 (R u79 Z327 79) 87),(R (R Z5163 u62 62) u107 107),(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨Z1195,Z6250,Z1195,Z1195⟩,⟨(R u121 Z2128 121),Z7679,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3327⟩,⟨⟨(R u68 Z587 68),Z5521,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1447,Z6526,Z1447,Z1447⟩,⟨(R u79 Z2437 79),(R Z7843 u46 46),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3615⟩,⟨⟨(R u79 Z752 79),(R (R Z5741 u50 50) u62 62),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1762 u106 106),(R Z6900 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R (R Z2690 u50 50) u60 60),Z3883⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4644 u62 62),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z6058,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2007,Z7441,Z2007,Z2007⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5360 u26 26) u60 60) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1276 121),Z6318,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2289 u106 106) u107 107) u124 124),Z7724,(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R (R Z2289 u106 106) u107 107) u124 124)⟩,Z3382⟩,⟨⟨(R u79 Z638 79),(R (R Z5569 u60 60) u124 124),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1533,Z6594,Z1533,Z1533⟩,Z2484,Z3680⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z5804 u50 50) u60 60) u107 107) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1825 4),(R Z7026 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2735 53),(R (R Z4307 u26 26) u62 62)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4683 u50 50) u60 60) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1114,Z6118,Z1114,Z1114⟩,⟨Z2029,(R Z7475 u46 46),Z2029,Z2029⟩,(R Z3206 u122 122)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5400 u26 26) u60 60) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,Z6390,Z1341,Z1341⟩,⟨Z2342,(R Z7778 u46 46),Z2342,Z2342⟩,Z3441⟩,⟨⟨(R u78 Z693 78),(R (R Z5678 u62 62) u107 107),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u87 (R u79 Z1593 79) 87),Z6662,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,Z2502,Z3735⟩,⟨⟨Z913,(R (R Z5836 u60 60) u124 124),Z913,Z913⟩,⟨(R u68 Z1862 68),Z7123,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2780 117),(R Z4415 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4530 u50 50),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z976 4),(R (R (R Z5872 u60 60) u62 62) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1924,(R Z7282 u64 64),Z1924,Z1924⟩,(R u117 Z2843 117)⟩,⟨⟨(R u78 Z263 78),(R Z5081 u26 26),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u87 Z1165 87),Z6194,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2068,Z7637,Z2068,Z2068⟩,Z3292⟩,⟨⟨(R u4 Z557 4),(R (R Z5485 u60 60) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1393,Z6474,Z1393,Z1393⟩,⟨Z2406,Z7825,Z2406,Z2406⟩,Z3531⟩,⟨⟨(R u79 Z740 79),(R (R Z5723 u62 62) u107 107),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u65 Z1689 65),Z6790,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2649,Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4612 u60 60) u107 107) u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1013 68),(R Z6014 u46 46),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1973,Z7421,Z1973,Z1973⟩,Z2901⟩,⟨⟨(R u4 Z340 4),(R Z5176 u62 62),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u87 Z1209 87),Z6266,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R (R u42 (R Z2158 u41 41) 42) u46 46),(R Z7686 u64 64),(R (R u42 (R Z2158 u41 41) 42) u46 46),(R (R u42 (R Z2158 u41 41) 42) u46 46)⟩,Z3341⟩,⟨⟨Z599,(R Z5530 u62 62),Z599,Z599⟩,⟨(R (R Z1469 u25 25) u61 61),Z6546,(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,(R Z2448 u107 107),Z3637⟩,⟨⟨(R u79 Z756 79),(R Z5748 u62 62),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1782,(R Z6945 u64 64),Z1782,Z1782⟩,Z2704,Z4148⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4662 u60 60) u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1076,Z6074,Z1076,Z1076⟩,⟨Z2012,Z7447,Z2012,Z2012⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z379 68),(R (R Z5371 u26 26) u62 62),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1316,(R Z6334 u46 46),Z1316,Z1316⟩,⟨(R (R Z2293 u107 107) u124 124),Z7736,(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,Z3390⟩,⟨⟨(R u78 Z680 78),(R (R Z5581 u60 60) u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1544,Z6610,Z1544,Z1544⟩,Z2488,Z3690⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5811 u60 60) u107 107) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1833 4),(R Z7035 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2740 117),Z4328⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4700 u60 60) u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1119,Z6134,Z1119,Z1119⟩,⟨Z2033,(R (R Z7485 u46 46) u64 64),Z2033,Z2033⟩,Z3211⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R (R Z5406 u26 26) u50 50) u62 62),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1358,Z6406,Z1358,Z1358⟩,⟨Z2347,Z7784,Z2347,Z2347⟩,Z3469⟩,⟨⟨(R u78 Z697 78),(R (R Z5684 u60 60) u124 124),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u87 Z1597 87),(R Z6674 u46 46),(R u87 Z1597 87),(R u87 Z1597 87)⟩,Z2506,Z3741⟩,⟨⟨Z917,(R (R Z5844 u60 60) u124 124),Z917,Z917⟩,⟨Z1871,(R Z7157 u64 64),Z1871,Z1871⟩,(R u117 Z2784 117),Z4482⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26300 ok26300)
