import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s18588 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 125358016593996) (lf 155659) (lf 155659)) (lf 12819243151) (lf 981902380672499858) (lf 14093884496544365527102)) (node (node (lf 3288604689) (lf 1022439171136667668) (lf 3288604689) (lf 3288604689)) (lf 9076626847213796245654) (lf 123710025195727) (lf 3473717)) (node (node (lf 14698111123) (lf 140754334122032) (lf 14698111123) (lf 14698111123)) (lf 1026932878649893058) (lf 1044962122311188646) (lf 3539315)) (node (node (lf 11342766243) (lf 846777895082197014) (lf 11342766243) (lf 11342766243)) (lf 121510062301381) (lf 974947) (lf 123159664394326))) (node (node (node (lf 335897) (lf 125358956118106) (lf 335897) (lf 335897)) (lf 11879686289) (lf 1108007568553951382) (lf 3416479)) (node (node (lf 1812127763) (lf 1022413882771505178) (lf 1812127763) (lf 1812127763)) (lf 11585104751532957909034) (lf 6510338129) (lf 3227975)) (node (node (lf 12684894357) (lf 1022431477373730878) (lf 12684894357) (lf 12684894357)) (lf 1035941177416278210) (lf 892971) (lf 3473791)) (node (node (lf 7046832169) (lf 1153035864554209312) (lf 7046832169) (lf 7046832169)) (lf 52232238784527) (lf 2056371) (lf 2064508))) (node (node (node (lf 13624254603) (lf 1022413881831981068) (lf 13624254603) (lf 13624254603)) (lf 1482805) (lf 121510733373595) (lf 3244303)) (node (node (lf 1252030384833749010) (lf 1022425977802244128) (lf 1252030384833749010) (lf 1252030384833749010)) (lf 16980091053) (lf 1013431976714698912) (lf 3227993)) (node (node (lf 6509830161) (lf 127558584336488) (lf 6509830161) (lf 6509830161)) (lf 15638012103) (lf 8389501029) (lf 139650057355316)) (node (node (lf 3959775243) (lf 1153043562209460272) (lf 3959775243) (lf 3959775243)) (lf 999913480378728590) (lf 17114783975) (lf 102266661453876))) (node (node (node (lf 918828891648401546) (lf 124809334865934) (lf 918828891648401546) (lf 918828891648401546)) (lf 31339772698647) (lf 16980386013) (lf 3293467)) (node (node (lf 3825410069) (lf 1044959919126413348) (lf 3825410069) (lf 3825410069)) (lf 175926021652528) (lf 13134568226422340206628) (lf 3506533)) (node (node (lf 99517145063587) (lf 1153030365788028942) (lf 99517145063587) (lf 99517145063587)) (lf 14698537163) (lf 8523735143) (lf 1523770)) (node (node (lf 103915728511141) (lf 1044957171957956702) (lf 103915728511141) (lf 103915728511141)) (lf 14027432137) (lf 208915598884972) (lf 139650191573046)))) (node (node (node (node (lf 548899) (lf 119860592590926) (lf 548899) (lf 548899)) (lf 104465417191590) (lf 6376054855) (lf 140204310257855)) (node (node (lf 10805715087) (lf 1022405086409916438) (lf 10805715087) (lf 10805715087)) (lf 3825655833) (lf 140202833862863) (lf 3359035)) (node (node (lf 981886983751221386) (lf 124809335210040) (lf 981886983751221386) (lf 981886983751221386)) (lf 1630279) (lf 13282128667113555558440) (lf 3219847)) (node (node (lf 127005875298467) (lf 140752253534230) (lf 127005875298467) (lf 127005875298467)) (lf 130306960629957) (lf 679987) (lf 123159932829786))) (node (node (node (lf 1646737) (lf 126459138850916) (lf 1646737) (lf 1646737)) (lf 3557187619) (lf 712729) (lf 3178761)) (node (node (lf 12013723795) (lf 1022425977399590938) (lf 12013723795) (lf 12013723795)) (lf 9224227824150620029098) (lf 1585320401457250336) (lf 3375437)) (node (node (lf 14832607393) (lf 1022439174357893188) (lf 14832607393) (lf 14832607393)) (lf 4899528773) (lf 811083) (lf 100067101294636)) (node (node (lf 12416524455) (lf 120958896865316) (lf 12416524455) (lf 12416524455)) (lf 114912858300615) (lf 9224480056518695862450) (lf 8043591158634331406380))) (node (node (node (lf 11476885643) (lf 1022431474018287628) (lf 11476885643) (lf 11476885643)) (lf 103916265447589) (lf 9224371956933029675210) (lf 3195157)) (node (node (lf 118207768879251) (lf 1044959918857977888) (lf 118207768879251) (lf 118207768879251)) (lf 8523341883) (lf 1153045214430625952) (lf 3391835)) (node (node (lf 1335331) (lf 140752723886174) (lf 1335331) (lf 1335331)) (lf 1044949476249747652) (lf 8389500973) (lf 117659958689846)) (node (node (lf 11611234443) (lf 140750106329144) (lf 11611234443) (lf 11611234443)) (lf 53331750395977) (lf 16577781943) (lf 123157382692916))) (node (node (node (lf 148439304372239) (lf 1022401787740766228) (lf 148439304372239) (lf 148439304372239)) (lf 101717107957911) (lf 53332690034775) (lf 3277089)) (node (node (lf 466969) (lf 124807187578918) (lf 466969) (lf 466969)) (lf 4765294659) (lf 9003074085041039229124) (lf 3457383)) (node (node (lf 99517413531813) (lf 6789122476433113088020) (lf 99517413531813) (lf 99517413531813)) (lf 8043708269824413548682) (lf 17248919761) (lf 119860458373196)) (node (node (lf 103915460010125) (lf 1153030369411907652) (lf 103915460010125) (lf 103915460010125)) (lf 15101206673) (lf 25502392428) (lf 117660227125306)))) (node (node (node (node (lf 1597579) (lf 138552290541646) (lf 1597579) (lf 1597579)) (lf 104465014505614) (lf 52232641372183) (lf 1153061709118423230)) (node (node (lf 14026940557) (lf 1022424877619511318) (lf 14026940557) (lf 14026940557)) (lf 101717107974313) (lf 140202699579599) (lf 3506491)) (node (node (lf 14832378011) (lf 124807724630084) (lf 14832378011) (lf 14832378011)) (lf 12027736550504451858498) (lf 15638257893) (lf 3441021)) (node (node (lf 2751782949) (lf 1153018272367902752) (lf 2751782949) (lf 2751782949)) (lf 8707800064226900869260) (lf 2007267) (lf 139652607492186))) (node (node (node (lf 109962438312080) (lf 139653412798566) (lf 109962438312080) (lf 109962438312080)) (lf 12550840499) (lf 1794139) (lf 3293449)) (node (node (lf 7748434236364146507923) (lf 140754333941786) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685107381) (lf 141302345490641) (lf 3178833)) (node (node (lf 14832607373) (lf 124809335324742) (lf 14832607373) (lf 14832607373)) (lf 5436416069) (lf 1941731) (lf 1409068)) (node (node (lf 15637749925) (lf 1153022671488221232) (lf 15637749925) (lf 15637749925)) (lf 114912858267791) (lf 138554908639412) (lf 112161729380396))) (node (node (node (lf 42334217707533) (lf 140754333827084) (lf 42334217707533) (lf 42334217707533)) (lf 103915996881045) (lf 9224371956382669815962) (lf 3162391)) (node (node (lf 117657945956498) (lf 1022413883442593828) (lf 117657945956498) (lf 117657945956498)) (lf 140200551866551) (lf 811075) (lf 3539291)) (node (node (lf 12013838499) (lf 1153022669072302092) (lf 12013838499) (lf 12013838499)) (lf 6107553867) (lf 1941709) (lf 1490998)) (node (node (lf 12550758563) (lf 120959433932868) (lf 12550758563) (lf 12550758563)) (lf 12396644407632368042000) (lf 1007707) (lf 112162400469046))) (node (node (node (lf 1187857) (lf 1022413882368851988) (lf 1187857) (lf 1187857)) (lf 101717107859607) (lf 69825498701911) (lf 3162407)) (node (node (lf 10805780629) (lf 1044959919260631078) (lf 10805780629) (lf 10805780629)) (lf 14161584323) (lf 1892455) (lf 3457387)) (node (node (lf 1026919682362613922) (lf 999902481302142996) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 12249124497688531386436) (lf 15638077617) (lf 139651667968076)) (node (node (lf 8707655931444491223180) (lf 999920077514719312) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 6107619411) (lf 9445872513900345131196) (lf 125356808634426)))) (node (node (node (node (lf 106663500726410) (lf 125358687682646) (lf 106663500726410) (lf 106663500726410)) (lf 1450157) (lf 135804653068439) (lf 17249050849)) (node (node (lf 7674638256168252850316) (lf 1022439171270885398) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 833265998702641304) (lf 1144037465621479630) (lf 3522881)) (node (node (lf 12684845197) (lf 127558584074344) (lf 12684845197) (lf 12684845197)) (lf 127007486173379) (lf 1049465172316979368) (lf 3359103)) (node (node (lf 3288670245) (lf 999902482107449376) (lf 3288670245) (lf 3288670245)) (lf 1695823) (lf 2023651) (lf 1867876))) (node (node (node (lf 1812062219) (lf 1022401787203895308) (lf 1812062219) (lf 1812062219)) (lf 12282388643) (lf 12765696388194831515674) (lf 3244301)) (node (node (lf 12147925139) (lf 1022418281220735008) (lf 12147925139) (lf 12147925139)) (lf 16980091067) (lf 123709890896033) (lf 3342673)) (node (node (lf 990895282450497676) (lf 1022439175163199568) (lf 990895282450497676) (lf 990895282450497676)) (lf 7047094345) (lf 1859755) (lf 113261777895476)) (node (node (lf 1400875) (lf 1153029268558086192) (lf 1400875) (lf 1400875)) (lf 122609439694991) (lf 8523800631) (lf 123156845821996))) (node (node (node (lf 11610988683) (lf 1022418280012775438) (lf 11610988683) (lf 11610988683)) (lf 9002857884217955877012) (lf 139103053766861) (lf 3326231)) (node (node (lf 2214797335) (lf 1022425978070679588) (lf 2214797335) (lf 2214797335)) (lf 4228325425) (lf 1859747) (lf 3514795)) (node (node (lf 55528894308389) (lf 1153043559793541132) (lf 55528894308389) (lf 55528894308389)) (lf 13758980291) (lf 15906676909) (lf 117660227125306)) (node (node (lf 26941055082509) (lf 999913479102775376) (lf 26941055082509) (lf 26941055082509)) (lf 14027448521) (lf 2056411) (lf 123157516910646))) (node (node (node (lf 5435957263) (lf 1022424877485293588) (lf 5435957263) (lf 5435957263)) (lf 135802505322663) (lf 69825364451407) (lf 3440941)) (node (node (lf 1269787) (lf 124809335144496) (lf 1269787) (lf 1269787)) (lf 8338874188302428700867) (lf 135805324288167) (lf 3359091)) (node (node (lf 1324087979945549858) (lf 6789122477532624715798) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 121510062301387) (lf 129757943038128) (lf 1687630)) (node (lf 11879669927) (lf 14430134467) (lf 2089087) (lf 8486466156383682871372))))) (node (node (node (node (node (lf 286731) (lf 139651667968076) (lf 286731) (lf 286731)) (lf 11476983951) (lf 565269) (lf 115457101795695841518534718)) (node (node (lf 5436088337) (lf 1044959918052671508) (lf 5436088337) (lf 5436088337)) (lf 9076653868811560468630) (lf 140202833862875) (lf 3522869)) (node (node (lf 12550627467) (lf 124807187726392) (lf 12550627467) (lf 12550627467)) (lf 125357748953282) (lf 1108012517094375590) (lf 3252619)) (node (node (lf 12282306727) (lf 140750106050582) (lf 12282306727) (lf 12282306727)) (lf 114912724033677) (lf 974931) (lf 125358687682646))) (node (node (node (lf 1188989886728962064) (lf 126458467762266) (lf 1188989886728962064) (lf 1188989886728962064)) (lf 1466419) (lf 1108003719927611542) (lf 3514795)) (node (node (lf 10134659219) (lf 1022418280818081818) (lf 10134659219) (lf 10134659219)) (lf 11585104751532957909018) (lf 6510338081) (lf 3260743)) (node (node (lf 14832378005) (lf 1022425980218163268) (lf 14832378005) (lf 14832378005)) (lf 1035945575462789314) (lf 909411) (lf 3506559)) (node (node (lf 7046897705) (lf 999920074293493792) (lf 7046897705) (lf 7046897705)) (lf 52232104501263) (lf 1859795) (lf 2080894))) (node (node (node (lf 10403045515) (lf 124807187365900) (lf 10403045515) (lf 10403045515)) (lf 31339638464533) (lf 122610245066955) (lf 3260687)) (node (node (lf 1252047977019793426) (lf 1022431475360464928) (lf 1252047977019793426) (lf 1252047977019793426)) (lf 1135011022429913260) (lf 1153045214564941984) (lf 3277145)) (node (node (lf 1297089471455625232) (lf 17181728988) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 14027399365) (lf 7315693645) (lf 102266795671606)) (node (node (lf 1417387) (lf 855787295641944120) (lf 1417387) (lf 1417387)) (lf 999912930287337614) (lf 17114783959) (lf 8486430114392524308532))) (node (node (node (lf 1171471) (lf 1044959917650018318) (lf 1171471) (lf 1171471)) (lf 65424767508519) (lf 16980353229) (lf 3178785)) (node (node (lf 204821) (lf 140752723410980) (lf 204821) (lf 204821)) (lf 175926021652512) (lf 13134568224772871192612) (lf 3539301)) (node (node (lf 125905424130211) (lf 140752253468686) (lf 125905424130211) (lf 125905424130211)) (lf 13893197963) (lf 7449927759) (lf 139650460008506)) (node (node (lf 97318390243469) (lf 140752388063326) (lf 97318390243469) (lf 97318390243469)) (lf 15101206733) (lf 25502392442) (lf 9372080996614564446262)))) (node (node (node (node (lf 1161964990027153418) (lf 9298140911126400680014) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 96768433111182) (lf 7986733143) (lf 1153061709118619870)) (node (node (lf 11879456911) (lf 1022407285433204758) (lf 11879456911) (lf 11879456911)) (lf 3825639465) (lf 122610245099727) (lf 3391803)) (node (node (lf 10805797013) (lf 1044959920468590648) (lf 10805797013) (lf 10805797013)) (lf 56630687948871) (lf 13282128667113555558440) (lf 3375485)) (node (node (lf 15503646887) (lf 1153018271965249562) (lf 15503646887) (lf 15503646887)) (lf 121509793800333) (lf 13651140118577370775602) (lf 125358956118106))) (node (node (node (lf 1384601) (lf 138553766936676) (lf 1384601) (lf 1384601)) (lf 3557187603) (lf 794697) (lf 3211529)) (node (node (lf 14161207443) (lf 1022431474957811738) (lf 14161207443) (lf 14161207443)) (lf 9224218816401005428890) (lf 123710025212113) (lf 3457357)) (node (node (lf 12684796045) (lf 1044959921273897028) (lf 12684796045) (lf 12684796045)) (lf 5436416071) (lf 811051) (lf 102266124582956)) (node (node (lf 15637749927) (lf 999902482375884836) (lf 15637749927) (lf 15637749927)) (lf 122609573945547) (lf 16980549861) (lf 8264952087519248678956))) (node (node (node (lf 13624369291) (lf 124809334849548) (lf 13624369291) (lf 13624369291)) (lf 103916265447573) (lf 9224371956933029675162) (lf 3227925)) (node (node (lf 118209782161559) (lf 140752723378208) (lf 118209782161559) (lf 118209782161559)) (lf 8523341879) (lf 1859683) (lf 3440987)) (node (node (lf 2617548835) (lf 140753059471464) (lf 2617548835) (lf 2617548835)) (lf 1663051) (lf 7315497005) (lf 119858981978166)) (node (node (lf 1400995) (lf 1153025970560024632) (lf 1400995) (lf 1400995)) (lf 101553310987325458780586000) (lf 16577650871) (lf 139650057355316))) (node (node (node (lf 13892722831) (lf 1022405086275698708) (lf 13892722831) (lf 13892722831)) (lf 105015777091751) (lf 53332690034767) (lf 3326241)) (node (node (lf 10268893333) (lf 1022424878693253158) (lf 10268893333) (lf 10268893333)) (lf 97322144410151951708749891) (lf 9003074085041039229092) (lf 3309929)) (node (node (lf 125906229502117) (lf 1153018271562596372) (lf 125906229502117) (lf 125906229502117)) (lf 1679437) (lf 15906513073) (lf 125358016593996)) (node (node (lf 130303739076749) (lf 140752253911108) (lf 130303739076749) (lf 130303739076749)) (lf 8265082710607389065360) (lf 141304224719069) (lf 119859250413626)))) (node (node (node (node (lf 1335443) (lf 139651802185806) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 122609976631447) (lf 1148555360443547838)) (node (node (lf 11879587985) (lf 1022425977131155478) (lf 11879587985) (lf 11879587985)) (lf 101717107974297) (lf 9371954918371161194702) (lf 3522875)) (node (node (lf 10403094669) (lf 124808529936464) (lf 10403094669) (lf 10403094669)) (lf 127007486189767) (lf 15638257865) (lf 3473789)) (node (node (lf 3288670247) (lf 1153022670414479392) (lf 3288670247) (lf 3288670247)) (lf 8707854109071898132620) (lf 2007251) (lf 1835104))) (node (node (node (lf 1138699) (lf 124807724097604) (lf 1138699) (lf 1138699)) (lf 12148170915) (lf 12765696389844703002698) (lf 3326217)) (node (node (lf 1220629) (lf 1022407286104293408) (lf 1220629) (lf 1220629)) (lf 139100906021045) (lf 123710025113761) (lf 3211601)) (node (node (lf 846764701211852940) (lf 1022439174492110918) (lf 846764701211852940) (lf 846764701211852940)) (lf 598085) (lf 1941707) (lf 139649520484396)) (node (node (lf 12416589993) (lf 999902483181191216) (lf 12416589993) (lf 12416589993)) (lf 122609573945487) (lf 2023543) (lf 113261241024556))) (node (node (node (lf 1206988890464952330) (lf 1022405085873045518) (lf 1206988890464952330) (lf 1206988890464952330)) (lf 9002857885867424759972) (lf 123709890977997) (lf 3211543)) (node (node (lf 117659959230615) (lf 124807187562532) (lf 117659959230615) (lf 117659959230615)) (lf 17114325179) (lf 1876195) (lf 3162463)) (node (node (lf 12013854883) (lf 999902480765272076) (lf 12013854883) (lf 12013854883)) (lf 6107521091) (lf 1941677) (lf 139650191573046)) (node (node (lf 12550758539) (lf 999906882033008708) (lf 12550758539) (lf 12550758539)) (lf 123709085573325) (lf 1007675) (lf 113261912113206))) (node (node (node (lf 1140973581) (lf 1022418280415428628) (lf 1140973581) (lf 1140973581)) (lf 135802102669463) (lf 69825498701903) (lf 3211559)) (node (node (lf 12416393365) (lf 124807187660848) (lf 12416393365) (lf 12416393365)) (lf 13624729795) (lf 57731273252903) (lf 3539307)) (node (node (lf 1026919682631049378) (lf 140750106034196) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 12249124497688531386380) (lf 17248690353) (lf 119860592590926)) (node (node (lf 8707709976289488486540) (lf 140752254009424) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6107586627) (lf 9445872513900345000124) (lf 139650460008506)))) (node (node (node (node (lf 204817) (lf 126458199326806) (lf 204817) (lf 204817)) (lf 1450153) (lf 135804116066455) (lf 141304291885280)) (node (node (lf 1204243) (lf 1044959918186889238) (lf 1204243) (lf 1204243)) (lf 101717040758936) (lf 1144037465621446862) (lf 3547567)) (node (node (lf 14832328845) (lf 17181728956) (lf 14832328845) (lf 14832328845)) (lf 127008023044291) (lf 909421) (lf 3383707)) (node (node (lf 3825541157) (lf 140750106132512) (lf 3825541157) (lf 3825541157)) (lf 52232238784583) (lf 2023635) (lf 139653278580836))) (node (node (node (lf 9597722763) (lf 1022405085738827788) (lf 9597722763) (lf 9597722763)) (lf 12282388627) (lf 122610379350227) (lf 3260685)) (node (node (lf 12147957909) (lf 124807187529760) (lf 12147957909) (lf 12147957909)) (lf 12685058221) (lf 141302345474209) (lf 3424597)) (node (node (lf 990895282853150860) (lf 1044959922079203408) (lf 990895282853150860) (lf 990895282853150860)) (lf 860233) (lf 2056395) (lf 119858847760436)) (node (node (lf 3020251171) (lf 1153030368069730352) (lf 3020251171) (lf 3020251171)) (lf 122609439662223) (lf 7986798679) (lf 138550008840236))) (node (node (node (lf 13758472331) (lf 1022424877082640398) (lf 13758472331) (lf 13758472331)) (lf 1499191) (lf 14832853197) (lf 3162395)) (node (node (lf 3825410071) (lf 1022431475628900388) (lf 3825410071) (lf 3825410071)) (lf 4228325409) (lf 1876069) (lf 3375461)) (node (node (lf 55528894341157) (lf 1153018271159943182) (lf 55528894341157) (lf 55528894341157)) (lf 14698520779) (lf 16980484301) (lf 119859250413626)) (node (node (lf 11068532859376786292772) (lf 140751448539216) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 15101206735) (lf 2056379) (lf 125356540198966))) (node (node (node (lf 2214731789) (lf 1022425976996937748) (lf 2214731789) (lf 2214731789)) (lf 135802505322647) (lf 69825364418639) (lf 3457325)) (node (node (lf 1270046982567772170) (lf 1044959919931719728) (lf 1270046982567772170) (lf 1270046982567772170)) (lf 1613893) (lf 128108608413863) (lf 3391859)) (node (node (lf 1324114368224616482) (lf 846764700942467094) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 114912724082829) (lf 140753327751344) (lf 138552290541646)) (node (lf 11879669903) (lf 14430134419) (lf 14093884496544902529118) (lf 117661435084876))))) (node (node (node (node (node (lf 548875) (lf 117661569302606) (lf 548875) (lf 548875)) (lf 12819193999) (lf 186922480205844) (lf 141304358953183)) (node (node (lf 5436219409) (lf 140752723279892) (lf 5436219409) (lf 5436219409)) (lf 1515577) (lf 123710025162959) (lf 3178809)) (node (node (lf 14698111115) (lf 1022424879901212728) (lf 14698111115) (lf 14698111115)) (lf 125358017388738) (lf 1908841) (lf 3449251)) (node (node (lf 12282290339) (lf 990900779739562006) (lf 12282290339) (lf 12282290339)) (lf 121510062301325) (lf 974899) (lf 1753174))) (node (node (node (lf 1253521) (lf 126458870415456) (lf 1253521) (lf 1253521)) (lf 3691421747) (lf 1108007568553853078) (lf 3547567)) (node (node (lf 10403094675) (lf 124807187480602) (lf 10403094675) (lf 10403094675)) (lf 11585104751532957843482) (lf 53332689952801) (lf 3293511)) (node (node (lf 12684894349) (lf 1022431477776384068) (lf 12684894349) (lf 12684894349)) (lf 1035945575865442498) (lf 909387) (lf 3539327)) (node (node (lf 11342766245) (lf 140752253616160) (lf 11342766245) (lf 11342766245)) (lf 61028197523471) (lf 1859763) (lf 139654889193596))) (node (node (node (lf 11476787339) (lf 1022424876948422668) (lf 11476787339) (lf 11476787339)) (lf 1387139475112869924) (lf 122610245066907) (lf 3326223)) (node (node (lf 10256777044238889312274) (lf 124809335013408) (lf 10256777044238889312274) (lf 10256777044238889312274)) (lf 1564735) (lf 9445746397716005126304) (lf 3342681)) (node (node (lf 15100813465) (lf 17181925596) (lf 15100813465) (lf 15100813465)) (lf 15638012101) (lf 7315693613) (lf 112162400469046)) (node (node (lf 11611234467) (lf 120958897029176) (lf 11611234467) (lf 11611234467)) (lf 1712209) (lf 17114783927) (lf 113261777895476))) (node (node (node (lf 148435143614474) (lf 140752723230734) (lf 148435143614474) (lf 148435143614474)) (lf 34638307581975) (lf 1135030266232520908) (lf 3211553)) (node (node (lf 3825475609) (lf 1022413883576811558) (lf 3825475609) (lf 3825475609)) (lf 175926021586976) (lf 134705812644005) (lf 3408231)) (node (node (lf 99517413499043) (lf 5903633724897170210836) (lf 99517413499043) (lf 99517413499043)) (lf 14698504387) (lf 8523735119) (lf 113263388508236)) (node (node (lf 130304007577765) (lf 140753059151976) (lf 130304007577765) (lf 130304007577765)) (lf 14027432081) (lf 208915598884972) (lf 112162668904506)))) (node (node (node (node (lf 1204363) (lf 125358150811726) (lf 1204363) (lf 1204363)) (lf 104465417191566) (lf 6376054807) (lf 1153061709118619838)) (node (node (lf 14026940559) (lf 1022408384944848918) (lf 14026940559) (lf 14026940559)) (lf 3825639449) (lf 140202699612375) (lf 3440955)) (node (node (lf 10805797005) (lf 140752723574840) (lf 10805797005) (lf 10805797005)) (lf 12027664488512367419458) (lf 1621353597059530792) (lf 3391869)) (node (node (lf 1035927981128999074) (lf 140750106083354) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 8707854109071898132676) (lf 2023669) (lf 126458467762266))) (node (node (node (lf 1646745) (lf 139653278580836) (lf 1646745) (lf 1646745)) (lf 3959873587) (lf 794649) (lf 3227913)) (node (node (lf 12013756563) (lf 124809334964250) (lf 12013756563) (lf 12013756563)) (lf 9224227823600260169882) (lf 141302345490653) (lf 3490125)) (node (node (lf 14832279693) (lf 140752723673156) (lf 14832279693) (lf 14832279693)) (lf 598087) (lf 614443) (lf 119858310889516)) (node (node (lf 11879653541) (lf 140750106165284) (lf 11879653541) (lf 11879653541)) (lf 114912858300559) (lf 16980549813) (lf 9371756731943835041836))) (node (node (node (lf 7453250302387237781643) (lf 1044959917515800588) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 134702859493557) (lf 9224371956933029609626) (lf 3277077)) (node (node (lf 118209782145171) (lf 140754333990944) (lf 118209782145171) (lf 118209782145171)) (lf 69823216705591) (lf 827491) (lf 3473755)) (node (node (lf 11208532131) (lf 1152999579327774732) (lf 11208532131) (lf 11208532131)) (lf 5302231115) (lf 1941733) (lf 125356540198966)) (node (node (lf 1532075) (lf 140752253812792) (lf 1532075) (lf 1532075)) (lf 12396576851988690042896) (lf 1024123) (lf 7527109351664846848054))) (node (node (node (lf 13892706443) (lf 1022407285298987028) (lf 13892706443) (lf 13892706443)) (lf 105015777091735) (lf 69825498701915) (lf 3195173)) (node (node (lf 10805780631) (lf 1022431475763118118) (lf 10805780631) (lf 10805780631)) (lf 13356277955) (lf 8707908163813707907236) (lf 3359083)) (node (node (lf 810742502202319010) (lf 855787293226024980) (lf 810742502202319010) (lf 810742502202319010)) (lf 44535388872717) (lf 17248886993) (lf 126457528238156)) (node (node (lf 6936768500368374268044) (lf 1153035867104346182) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 712787) (lf 141304224522429) (lf 123157785346106)))) (node (node (node (node (lf 1597587) (lf 9298140915524447191126) (lf 1597587) (lf 1597587)) (lf 3288703017) (lf 118211661586583) (lf 17249067261)) (node (node (lf 14027071633) (lf 1022431474689376278) (lf 14027071633) (lf 14027071633)) (lf 101717040857256) (lf 1008928926708973774) (lf 3350935)) (node (node (lf 12684845205) (lf 15235514556) (lf 12684845205) (lf 12684845205)) (lf 127008023060679) (lf 15638241481) (lf 3506557)) (node (node (lf 3825541159) (lf 936852087324147744) (lf 3825541159) (lf 3825541159)) (lf 8707854107422429315212) (lf 2007219) (lf 139653010145376))) (node (node (node (lf 1006739467) (lf 1022395190134030348) (lf 1006739467) (lf 1006739467)) (lf 12148170899) (lf 12765696389844703002650) (lf 3178765)) (node (node (lf 3556941843) (lf 1022408385615937568) (lf 3556941843) (lf 3556941843)) (lf 12685107373) (lf 141302345490593) (lf 3244369)) (node (node (lf 990879889287708812) (lf 1044959921408114758) (lf 990879889287708812) (lf 990879889287708812)) (lf 7047028805) (lf 1941675) (lf 102266661453876)) (node (node (lf 15637815465) (lf 140750106263600) (lf 15637815465) (lf 15637815465)) (lf 122609439695047) (lf 8523800679) (lf 117659287601196))) (node (node (node (lf 1207006482650996746) (lf 1022407284896333838) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 9002857885867424759956) (lf 139103322218715) (lf 3227927)) (node (node (lf 117659959222418) (lf 1022421580024102948) (lf 117659959222418) (lf 117659959222418)) (lf 17114325175) (lf 1892579) (lf 3318163)) (node (node (lf 8338730055520019054755) (lf 140750105968652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6107521035) (lf 16980484325) (lf 112162668904506)) (node (node (lf 1417261) (lf 140750643232836) (lf 1417261) (lf 1417261)) (lf 14027448525) (lf 2072827) (lf 117659958689846))) (node (node (node (lf 2214731791) (lf 124807187431444) (lf 2214731791) (lf 2214731791)) (lf 105015642841239) (lf 52232909938767) (lf 3227943)) (node (node (lf 12416458905) (lf 1022424879364341808) (lf 12416458905) (lf 12416458905)) (lf 14161600707) (lf 108203214782563847118798918) (lf 3285391)) (node (node (lf 1026919682631073957) (lf 140752253517844) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 12249124496039062568972) (lf 140753327947984) (lf 123159127523406)) (node (node (lf 8707709974640019669132) (lf 1153043564356943952) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6107586579) (lf 9445872513899808129212) (lf 9372080998813587701818)))) (node (node (node (node (lf 335889) (lf 138552827412566) (lf 335889) (lf 335889)) (lf 1450129) (lf 1108007568553951430) (lf 3187075)) (node (node (lf 1543675923) (lf 1022405086678351898) (lf 1543675923) (lf 1543675923)) (lf 101716906541208) (lf 1144036915530088654) (lf 3490115)) (node (node (lf 14832607387) (lf 17181925564) (lf 14832607387) (lf 14832607387)) (lf 127008023109831) (lf 893027) (lf 3408255)) (node (node (lf 7046766629) (lf 1153025968949411872) (lf 7046766629) (lf 7046766629)) (lf 44535523106831) (lf 2023603) (lf 1884262))) (node (node (node (lf 10403029131) (lf 1022407284762116108) (lf 10403029131) (lf 10403029131)) (lf 12550824099) (lf 122610379350171) (lf 3162383)) (node (node (lf 98966248267922) (lf 1022421579755667488) (lf 98966248267922) (lf 98966248267922)) (lf 139100905971885) (lf 141302345375905) (lf 3490133)) (node (node (lf 1318945) (lf 140752723771472) (lf 1318945) (lf 1318945)) (lf 13490512069) (lf 1663147) (lf 126455917625396)) (node (node (lf 3959791659) (lf 1153035865627951152) (lf 3959791659) (lf 3959791659)) (lf 999913480378728646) (lf 7986798647) (lf 139649520484396))) (node (node (node (lf 11611021453) (lf 1022425976594284558) (lf 11611021453) (lf 11611021453)) (lf 31339772796967) (lf 16980353243) (lf 3244315)) (node (node (lf 204823) (lf 124809335046180) (lf 204823) (lf 204823)) (lf 4228259873) (lf 57731139018789) (lf 3424613)) (node (node (lf 10773132750418941878306) (lf 1153022669206519822) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 13758980235) (lf 16980484269) (lf 125356808634426)) (node (node (lf 97318390292645) (lf 122060556173406) (lf 97318390292645) (lf 97318390292645)) (lf 123709085573265) (lf 2072701) (lf 126456051843126))) (node (node (node (lf 3288473613) (lf 1022431474555158548) (lf 3288473613) (lf 3288473613)) (lf 9076653869361651925158) (lf 12913288357932668993614) (lf 3309873)) (node (node (lf 1270064574753816586) (lf 140749300326448) (lf 1270064574753816586) (lf 1270064574753816586)) (lf 6778626117) (lf 1108013067185963206) (lf 3424627)) (node (node (lf 10847144912192706764834) (lf 846773497035620374) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 121509793849541) (lf 140753059315888) (lf 139651802185806)) (node (lf 12819243175) (lf 14698569923) (lf 14093884496544902529086) (lf 119860458373196))))) (node (node (node (node (node (lf 286739) (lf 9298122896727891165262) (lf 286739) (lf 286739)) (lf 12819161231) (lf 1761367) (lf 141304358756543)) (node (node (lf 9731956877) (lf 140754333892628) (lf 9731956877) (lf 9731956877)) (lf 3825655861) (lf 140202833862871) (lf 3277113)) (node (node (lf 14698373275) (lf 1022431476971077688) (lf 14698373275) (lf 14698373275)) (lf 125358017413317) (lf 57731273498697) (lf 3187075)) (node (node (lf 15503515811) (lf 999920073622405142) (lf 15503515811) (lf 15503515811)) (lf 130306155323533) (lf 811059) (lf 139652339056726))) (node (node (node (lf 1384593) (lf 139653010145376) (lf 1384593) (lf 1384593)) (lf 3959857203) (lf 794711) (lf 3383707)) (node (node (lf 10403111059) (lf 1022424877887946778) (lf 10403111059) (lf 10403111059)) (lf 105015911211163) (lf 6510223393) (lf 3342663)) (node (node (lf 14832377997) (lf 124809335308356) (lf 14832377997) (lf 14832377997)) (lf 1646665) (lf 909355) (lf 98967589650476)) (node (node (lf 11879653543) (lf 1153043561135718432) (lf 11879653543) (lf 11879653543)) (lf 100949364644900102929465414) (lf 1728691) (lf 7527082324569524437036))) (node (node (node (lf 13624270987) (lf 1022425976460066828) (lf 13624270987) (lf 13624270987)) (lf 1387139475112869908) (lf 122610245001371) (lf 3178773)) (node (node (lf 100615582834835) (lf 1022439171941974048) (lf 100615582834835) (lf 100615582834835)) (lf 4228341815) (lf 1153045214564843680) (lf 3359067)) (node (node (lf 123156108083344) (lf 1044959923018727518) (lf 123156108083344) (lf 123156108083344)) (lf 15638077641) (lf 8389501005) (lf 113261912113206)) (node (node (lf 12550774955) (lf 999902483718062136) (lf 12550774955) (lf 12550774955)) (lf 53331750412365) (lf 16577781975) (lf 119858847760436))) (node (node (node (lf 1216014781417381898) (lf 1022399588717477908) (lf 1216014781417381898) (lf 1216014781417381898)) (lf 105015777091763) (lf 1826911) (lf 3244321)) (node (node (lf 270361) (lf 1022418281623388198) (lf 270361) (lf 270361)) (lf 1597507) (lf 128108474179749) (lf 3424615)) (node (node (lf 125905692565667) (lf 6789077440436839301140) (lf 125905692565667) (lf 125905692565667)) (lf 14698504331) (lf 15906709713) (lf 117661435084876)) (node (node (lf 103915728511117) (lf 140752253861950) (lf 103915728511117) (lf 103915728511117)) (lf 15101206729) (lf 208915598884972) (lf 113262180548666)))) (node (node (node (node (lf 1335435) (lf 126457662455886) (lf 1335435) (lf 1335435)) (lf 104465417158798) (lf 5839052823) (lf 9445881521099733975230)) (node (node (lf 11879456909) (lf 1022413882503069718) (lf 11879456909) (lf 11879456909)) (lf 11511025036863824265240) (lf 140202699612367) (lf 3473723)) (node (node (lf 12684894363) (lf 124807321976894) (lf 12684894363) (lf 12684894363)) (lf 12027736546106405347394) (lf 1621353596925313064) (lf 3416479)) (node (node (lf 1384489) (lf 1153043560733065242) (lf 1384489) (lf 1384489)) (lf 8117504253868195217548) (lf 2056437) (lf 1785946))) (node (node (node (lf 1646761) (lf 138553901154406) (lf 1646761) (lf 1646761)) (lf 12282405043) (lf 1549291054145536024) (lf 3260681)) (node (node (lf 14161240211) (lf 1044959918455324698) (lf 14161240211) (lf 14161240211)) (lf 103916399665325) (lf 123710025212065) (lf 3457359)) (node (node (lf 14832607381) (lf 1022431477910601798) (lf 14832607381) (lf 14832607381)) (lf 7047028807) (lf 109412288176133264657432618) (lf 125355869110316)) (node (node (lf 12416524453) (lf 140750106181670) (lf 12416524453) (lf 12416524453)) (lf 122609573945543) (lf 16443547829) (lf 102266124582956))) (node (node (node (lf 1155085) (lf 140752723214348) (lf 1155085) (lf 1155085)) (lf 101716973625493) (lf 9224362949183415074970) (lf 3326229)) (node (node (lf 100065759912082) (lf 1022408385884373028) (lf 100065759912082) (lf 100065759912082)) (lf 12819325111) (lf 843875) (lf 3490139)) (node (node (lf 11476967587) (lf 1153018271025725452) (lf 11476967587) (lf 11476967587)) (lf 6107537483) (lf 2072813) (lf 126456051843126)) (node (node (lf 1400971) (lf 140750240579646) (lf 1400971) (lf 1400971)) (lf 12396644407632502259728) (lf 1040507) (lf 102266795671606))) (node (node (node (lf 113259362508938) (lf 1022408384810631188) (lf 113259362508938) (lf 113259362508938)) (lf 135802505339063) (lf 53332690001999) (lf 3260709)) (node (node (lf 12416393367) (lf 1022439172344627238) (lf 12416393367) (lf 12416393367)) (lf 13624713411) (lf 9003074083391570215076) (lf 3391851)) (node (node (lf 1026915284316102818) (lf 120958896734228) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 59928820162573) (lf 17248886961) (lf 1671244)) (node (node (lf 8707709976289488486564) (lf 999920076843630662) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 745555) (lf 9445872513900345131228) (lf 9371954898024021098554)))) (node (node (node (node (lf 1597603) (lf 8486529212276024311894) (lf 1597603) (lf 1597603)) (lf 1369121227708629008) (lf 122609976533143) (lf 17249067233)) (node (node (lf 14027202705) (lf 124809334931478) (lf 14027202705) (lf 14027202705)) (lf 101717040857240) (lf 1144037465621479638) (lf 3408193)) (node (node (lf 14832328853) (lf 124809469460574) (lf 14832328853) (lf 14832328853)) (lf 118211393151171) (lf 15638241449) (lf 3539325)) (node (node (lf 7046766631) (lf 120958896832544) (lf 7046766631) (lf 7046766631)) (lf 8707854109071898083468) (lf 2056439) (lf 126459138850916))) (node (node (node (lf 1812045835) (lf 1022398488668962828) (lf 1812045835) (lf 1812045835)) (lf 12550856883) (lf 12765696389844702937114) (lf 3195149)) (node (node (lf 1243022086067363858) (lf 1022413883174158368) (lf 1243022086067363858) (lf 1243022086067363858)) (lf 139100906021037) (lf 141302345474257) (lf 3260753)) (node (node (lf 990895282853200020) (lf 124809335406672) (lf 990895282853200020) (lf 990895282853200020)) (lf 663625) (lf 1859787) (lf 112162266251316)) (node (node (lf 15637881001) (lf 1153025970023153712) (lf 15637881001) (lf 15637881001)) (lf 113813078204559) (lf 8523800663) (lf 119858310889516))) (node (node (node (lf 1207006484530069517) (lf 1022413881966198798) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 9002839869819446395028) (lf 15101305051) (lf 3277079)) (node (node (lf 1677910037) (lf 1022424878559035428) (lf 1677910037) (lf 1677910037)) (lf 139650796044470) (lf 1859779) (lf 3408225)) (node (node (lf 1351717) (lf 140752253452300) (lf 1351717) (lf 1351717)) (lf 13893214411) (lf 15906676941) (lf 113262180548666)) (node (node (lf 24741897609229) (lf 140750777450566) (lf 24741897609229) (lf 24741897609229)) (lf 123709085573321) (lf 2089211) (lf 119858981978166))) (node (node (node (lf 3288473615) (lf 1022421578950361108) (lf 3288473615) (lf 3288473615)) (lf 100617327796375) (lf 69825364451415) (lf 3309863)) (node (node (lf 828750302635278484) (lf 1022431476434206768) (lf 828750302635278484) (lf 828750302635278484)) (lf 14161633475) (lf 108203214782563297027211302) (lf 3482023)) (node (node (lf 1368103) (lf 1153043560330412052) (lf 1368103) (lf 1368103)) (lf 114912724082885) (lf 140753327947952) (lf 126457662455886)) (node (node (lf 8707709976289488437388) (lf 140752388325470) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14698602707) (lf 9335178535360133824700) (lf 113263388508236)))) (node (node (node (node (lf 598033) (lf 139652339056726) (lf 598033) (lf 598033)) (lf 11879686313) (lf 999917328870719638) (lf 3260675)) (node (node (lf 1812111379) (lf 1022407285701640218) (lf 1812111379) (lf 1812111379)) (lf 1531963) (lf 1843297) (lf 3162439)) (node (node (lf 10805747853) (lf 1022424880303865918) (lf 10805747853) (lf 10805747853)) (lf 963883583378350274) (lf 893003) (lf 3441023)) (node (node (lf 3825606697) (lf 990906277968871456) (lf 3825606697) (lf 3825606697)) (lf 61029271347279) (lf 2056419) (lf 139653412798566))) (node (node (node (lf 11476770955) (lf 1022408384273760268) (lf 11476770955) (lf 11476770955)) (lf 12550824083) (lf 121510733439179) (lf 3211535)) (node (node (lf 1237015) (lf 1022424878290599968) (lf 1237015) (lf 1237015)) (lf 16980091061) (lf 1153045214564942032) (lf 3178841)) (node (node (lf 6509830169) (lf 124809469722718) (lf 6509830169) (lf 6509830169)) (lf 14027399367) (lf 1126029664382959786) (lf 1474612)) (node (node (lf 3020251147) (lf 140752253747248) (lf 3020251147) (lf 3020251147)) (lf 936862535504150670) (lf 7986667575) (lf 7527109350565335220276))) (node (node (node (lf 13758734477) (lf 1022431474152505358) (lf 13758734477) (lf 13758734477)) (lf 34638441930791) (lf 15101305037) (lf 3277083)) (node (node (lf 2214797333) (lf 1022439172210409508) (lf 2214797333) (lf 2214797333)) (lf 3825606689) (lf 13134568226422340206660) (lf 3457381)) (node (node (lf 10773348927599102173218) (lf 140750105985038) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 13893198019) (lf 15906480301) (lf 126456320278586)) (node (node (lf 95119232770189) (lf 17181671612) (lf 95119232770189) (lf 95119232770189)) (lf 14027448465) (lf 208915598884972) (lf 138550679928886))) (node (node (node (lf 5435957261) (lf 124809334915092) (lf 5435957261) (lf 5435957261)) (lf 9076653869361651925142) (lf 123710025195735) (lf 3424565)) (node (node (lf 12550627475) (lf 140752723509296) (lf 12550627475) (lf 12550627475)) (lf 112163609419970) (lf 1108013067185963174) (lf 3473779)) (node (node (lf 1324114369164148775) (lf 1153018271696814102) (lf 1324114369164148775) (lf 1324114369164148775)) (lf 112713566560397) (lf 1007735) (lf 119861129461846)) (node (lf 11879637135) (lf 14698569875) (lf 14093884496544902398014) (lf 123158993305676))))))
set_option maxRecDepth 524288 in
private def p18588 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a5436246a78d2a1a9a369c6d50dd519f636a867c8cef1b5433b469d8e0e1b4a338c7070ce1162e380858a8c671bfc2c546318df2162a297c6f30a5d0bae34e82ea804718cc011462b8c62008a314c62b0045187e31480228017187c0054ae585fa150c1ba804f03ea055c2714a778b9e29da150c5d305410a8e2e982a28c07173c30144378ba210da219c5d1086510d62e884348873174421c44e1899a1382271c4cd09c52a960e18aa49503175c5404a498aca292251dc5d9147528e62ed8a38945f0694517460f8bae183a306c5d70c1918462eb86108c17175c30546138bae184a237c5d708dd11362ec844c8897176422542ad8bb60ab2228c5d908a111262ec8448889f176422745f38baa17ca0aac4d902a90be626b82f88a07135428144eb89a613aa280c4d50a0113fe26a84fe89fb135427e42a98bb60aa2155c5db055517962e685e489db134c27644ef89a613ba2fbc5d50bed17d62ea85f48be317542f845ef8baa17ba52ec5d914b92b8e1cc83ce95c30cac5544adf8646135c17a85a895bb16a40588ad495b714e40e981d10b522b661fc83fb00312b5e4cd84a713b52b5629c8537009a296a569c99b13920b7c4da4ad1827604dc01e8060959f0eac25583ea959b02341d6804695870ea41798320808f011c037470d8a8a056c0ed46938d261a6c56146d78dae1c32344c5cd0d112b2e2a085e18b9a178233dc6f70cf52b261a88a02958f21d446982431205178e2e685e2948b0f6c2bd46898bc2291434446af8dee1aba562c22704892b0e3928a6e8dbf0914340c6df0dee1a0236ec1bd149519e636e87050cf12b060c888f0956f2adc0114abf80462adc02b4aab87b615d235cc6f70dbd18b6381862d004519ae35c81430d2a19aa554c3cf1552008a0aec0231556057255ec6dd0e0a1c4255dc0ef00612abe35f86518e0e1942387c0f5155d1bee38786fb0b15202e0a1870990161952324c7090c912ae60118053156f2ac43154a3d813a030a31bca3d0c6d2ad61f480308dfb1c1437e858a8d831c0c3604ab38cc618f6383863c902b050c360880b8e06199a403c80b100e2052405c47708f6202a558c7090c6d2abe0498030955b18dc3848652955719b43154aa98c5a1c0c35a480788f2201a553c1bd05492a9610c820c8bbf177c5014aa3850609f4550c0a7153f03bc0684a9d847e08f452f4a698bae29a254dc6930d361b4254cc093028d2a26544860c8e331a6c34946e98dee1ba2344c7190d1217f62e785fd0b0a0a8254bca190e15292e2e982c714952a561f8846908651b5e38786d6949f133c5274a938b6a15842fd4a918316082a045c08b00dd297629b85a3089d13d618584f48c4f189c52e4a8f83660a72546c3450061196e383865a8c5f18bc01149fd8bb614f40e881d313f92a2e2ed82d30c2113ee27d85189513167415446f18de214ba543c553150b0d8429f4a8388aa17cc2c984489503170c3054a7f8b9a16dc2ff4a618bb6169c11e823f14c21142310c6210e1929f60e6853e94f7157c02f81f28d8f1c6c3634a5d8ba210dc21a852514b918062e7860094f30c744fc4a778aca1802364c5b90bfd189e2e687190e3a189c310870b0d9210dc2efc51f0bbd035605380d4884b172c141441f884a166c20f4a7586c60d7c00c4a738b9e177c538ca5114df173c2da85610bf913de26784f694db135418e85c70a0517a62a385e894d718543064a6985a61832376c2d50c191b3e31386ed0a5d188e31186ce94cf11e42e785df0e16189c36387190d31299638786c894c70d9c530c3650031297e1ae835900310bde02582f7015e0062373c6e70e3d29762c185fa94b7135c26c8018949316dc23d85fa8d571bdc355461d8c3a18f403343138a66135452484eb0626163427e4a598b9e17f2524c53306ae0d7c5244a5789a616ac2aa84ea94ab07341064a5380be07c2528ca450e311b9e38286e6852f0a5c2974a4f861613da526c52f0d9a1bdc3784a4b845a0a82524c2ff09d917ee2e785fa8d531b1c38d86a8948f1b1c522c71b0e15290e05180bc8c5f1bd43174a4185da0c8251fc1a5029a05c251ec7090cc928ee1fb844a947308c41544a37819e172c0684a35845e09fa4fcc5c913f128ce25a84b30af528c60798030945f05340b74a2d834e06940f743b5876a0bcc18f4a2b8bb6071c29f4a2986ae14fa223c4470a7d289e0e1855f144b0d6c29f4a23868200c2336c7090cd9287e0d28a1e944303d40a34a1f829a063234fc7070d3d28762ea85550b5617c250dc3470061179e50d85e70e16189c34486f9054214ac2c54a1b8a3a14842c582a10dfa1c143464a198e361a224fdc9fb08a1281e2668545140d285e14382e289d3134c2744a158caa1c0c3204a138b9616a2508c5d906b6113a34cc5cf0aca0d442fd8583086518963128698941f17641fb848b06c21122504c5d907ee122c1b08450940b173c507468b8b9e2824313870b140a1a2c310871d141f180428d85e0941b1c74505c70f0d1528262e786890e320a8c2c285fe940f056c2714a05854a14842f046ef8b9e1b1c36486270c421c2c38e85df0a3617ea14bc70f0ddd0a5614b802b0529280e2e883ef0865280638d87188bcb15242f249ff889e169c15549fd889e27ee1fe83ff003127e626a818b0a0511be2e28612874f11bc1a6830b074d) (ReplayFast.packedGroup 6 0x18de31b814298770cac3144c3989a613540db8519005a0a7260bc4d309b2305a434c8a3113e090c4344c3789ba22fa61ac0d9018530ce2cc85a309aa135c2118421075e0c82618c8c5185f129c49b4c2d89a613640d881709857100c4964c29880622fa613c3b3175d309626984d70605308e369862a984324f425388ca983f0e041a18300983b087c0db8576983709844444c19918a242416f88f8982f06bc0b84c159196243416f88fe913324cc2078898982708642bb403d807a296a608c6150c15303e1608c0d8b5617da605c1050202006259ec5af167913ee1a084fa9813156427444fb835613ea20dc2ed0605105620a841b0b51301e3328c058c9202da51bc1a9031909de51b8277019d290e0758a42847b05340b641d1847a07441544c0389de06c4274495392a626ac0ec89b294c315ac29f46f98b4e29820e9c53d03a2074c37c4be585fa2f92600c1b701ea0a720bac1af02e90ace2a782b316c12ffe2a883e30ae913d626784f497fb03b406849fd8b4e10ec22289fd05592fee246861297f303bc0694a6188a20d9c5304bf787ee10725fac31d0b8e1072514c4d514512fce23f8a3a97e3185c3054bef85962962535c47f14d52fb652c852705412fae288857497d3122458a4b33848a089459942f185e20bfc176841c97cf1ae43664be589be0dc45f1c6ad0dc12f86241860a97bf0d141834bdd954e1c6a5edc5d70b8a2f6611785a897af06f41504bd5812a051a5e9c1f703e605940e48018967b156459e4b89802600340648b88815302ac05485a897a30d5c5e14bcd861a19163538644872f2f3430f438f872e14cc1c74bcf847a0744155455786060bfc2ab8a28979b19440604bcb80fe187a5e4c5350a7a0e4a05ec24f01792f1e35386588cfb18ac10bc67d042d2e160178b84978b10343c247b5884e1ed25e1c55f16b1187601c861c97830cbc3164bbf8b92062c27f4bbd8a6614f40f74bbb8b5a17da5cfc0e3013a103c0624087810e2e7a056c0ad0b5105460a88170977313940b84001816e0004029426984e609a42d4427784ee16a25dbc4e706052ed61d78417063d2ece0008054976300d45d8463f956218fa5d8c067176218fa32ac0a101fa030c32a865c97632ac402a4635806e014c07e865b0c692ebe01d808700dd1a3e2d28599050117f62e98bad0d8a1a3c39085fc975b16042c38bab94b228341504ba9835a05c25d3c1af02dd0916112828704892e960498a2097470cdc253808315512e862738306973f00ec0304b9d88be2c4a5cdc51b14b12e662c282a0972f03cc125829c972b00e40334b93866e24ea5c8c0f304b12e3e13680d2971b01e45c5c62b0da6143a5c4cad908412e1e102853e970b00b414d4b8383c605ba5c0c5db046e284a5bcc23716f12dfe07680d296fb06242814b39844a2ce237ac2d30de92d3e0e68b4e96f706743174b538a862d4a5bcc2cf16ef07341564b75869e0dd25b9cadb05512dc611b82cf16d12dbe0c5828296db029c0684b6b8b0614942194b69839a2d0a5b3c1c7056a0aa25b2c55d0be12d8e2e3831d09f913860ad84e096c316b42f846ed8b8a1bb25afc5210bc12d760e181f296b7070c1064b59838614fa5abc15b048910d61f7843496ab0b4c3094b5385fa138a5a8c2b104622c7a5a7c2b114711bd60e68a690dea167408e82ac969b29d429f4b4b8bc229442ff4b4989aa171c2d44b478b5e13a25a2c52908652d0e156811d05512d062a38aa6967f03ac0674b3d82d613aa59dc5c709fd2ce626785bd0df92cde318870a966b14f40f94b338d06162a37ac1cd0de92cc607a829a93df103c4f74b2f8462095257ec2b515f92cb607680ce965705ac2ac84ee965317a45238700964f147c2f04b21820e2c82592c55d058217da591c1c705512c861ad845b089d2c7e0e682aa963b118c2fb4b1b838e28e258cc16503dd1bbe1f786ee94d70d6c5354b17863a0ef2178c2f105fd2c562e0860a9627157c02f83929623178452885fa8ddf177c37784330e3a14942fd4b0f94a21782586c2ed063d2c2e2f082a3952e0a8a584c0a7146d2c1e23084be960b15542d585ee96071bec38e4aed8aaa2bb2580c0a715ff03bc0674afd838e0aaa57dc2b105552be6315867702f12bde106820f0396063257ac1970c592bce0e682a895e3089c15147038a861c0a577c45f0991177e53286210bbd2bb62d584e895d7010c0454ae9808601ba573c5330bdd2b3e52385e2874f0f1c1d349ff86c227fa1f8c54707e22a9e52385e0952b118c2ad85f4951306d401843f187e22a0e1a7843294d7114c2244a038912182a4ffc457089127ee0d681748e370d44219470f814e033a383c41f083a0fec067470588fe0fdc224470385fa137a380c34f14051bfe2e685e68bbf17342ef46f98bb227ea27ac5bb09e91bde2ec8a828deb175c54446f38bb627fa34cc4790d310e9e2b183a68de30de456746ed8bae1bb2375c1b30e1d1b662e98aa68dab174454a46c98bae29aa35bc5cf0d910a962e982a489bf133426f45ff8b9e17fa318c71b0c61002e37a800a8cdf1bd4337463b8dea18ea321c6f50c851a8e37a86b68d431bd435146758e0619d232ac7030ca9192e381864a8d371c0c35046838d361a0a175c6d905d51af636c86bc8d5b1b6435646c58dee1bc233fc7050cfd1aee38286ba8d2b)) (q (ReplayFast.packedGroup 6 0x1a743584d4588ce34d25c3c4cf170d2c2e11c8b0a9a870d84240844c8397073c0e5801896eb2f8c5ba4d4187ee16a269fc5630d9d34f611d80189a77062c13e4d398b92062c1404cd58ab63352696c08310152f0e0e18a7a970f16ec37e4b3d8912184a595c1c3167a157c0e184d3165605ac5e14b3d89a615645958d2d16790f061ab8b87078134de0e5818702a914ee29d80ad0a7e073c08444018802042269ac2d508dd2cf65958b3d068a0bfa699c015021128962a88a24811f023c0304b1b8a961b121e9c0a704d90bbe1778368855f0abc58d43c187a60f02698c59b08a12dde1698b7689c70bf4271843987de0d3c21c4d2f8c621b6a271cbe709c534b6177853e9a570bbc1824d2983660a6a666c2cf1999349e17782fe8f971f2c14387e096df17245b74d2587de10e2691c20901160842690c23d09f213aa37cc0ef05391006008840083a7074c37c82ac9a3f154c2bd4b19838a2c6268ec1cd1471346e05180d0890f121c5404d198b72280450c8a590a4e292a585c1cb030a0552152cacb0e162864500854116160a942c2852714b1345e2d3823514c61142686c4571a2d2e6e5cd85e09723345c0e2823302ca055416a81fd03022ef468684490b262e4268bcd111816112c22683ff1a2b0d9c00c4d1383120552688c3fd06ca1122687cb9104a5343668685a70891343622684490b260ff412981651815342e24083c09a13154c683c1c703dd34162a786c90b1a17c2681c5e10e16286416485b91496149c5874cf9961e1c2c2938cf89a03070c2a9853e94d70fdc53546f78bea14cc37b4b0f961e296255ac3e715692f5e1138bd699fb13545a64b738bb62dca29dc53b19f91ace03f86b28aaf0cf42ab4cff88d62f725d1c0e717452b6e2ed8ada99cb0cec672480b8142202a5d6c523175933ee2a78cfa99df0cb46774c7b81c231ea642c07919090c3e19a830e98ff037463f4c1d8aa63072268c07317610bae26882ea99ab0afc66a4bb983622ee2607c555181d316e2988c5a817b03cc05e44f58ac613d25f5c54d17d52ed619f8bb496fb17245be4b83835a2e0a5c7c0ef171d28f606b8a3c88370cf420d4b2b8b5e2caa586c33d16192b0e19f8ac294830cf45204cfd815a012c0844cdd846a33725e1cbc306fe07c25aec21916b933ee16086150be933e650c82a096c30d6c22d844c857b0af45b04cf7993a13f25d5c51b0a422eaa67ac5c90a0533ce180801100c133c60d6816c99df10241cd830c99db03743164b4782da2d1c0b74ceb861a00140334ce9803206240674ce7811a0ecc5744ba1868a2e82672c1a319c703a43164ce18aa615e266fcab11975260616f8980943706d450d40498096012429f4cdd8466006266dc35719b3154429f4cd78a8e0d3c1b84cd588c62eea669c10301fe296a668c34d06e1333e26b84d50b46166420e8581867e0c822bfc7870efa11d43c8452f8b0215fc2974c0d8aaa3032666c23715e5332e0448ae8999303f432d86469917105c06846b399160e6c359426d81de09b40674cc78c5e3316361842e99870bfc64e82ef0779155e58682ed0aad33065588c96997f15342754cbd8c5a190403240ad815e02b265dc03500e6015265cc1df0a7d32de0a58178990b00e46424cb584e20a6a31bc63700a932ce3328142996312d40a34caf8d4e008a656c01506860e0c17f4cab86d60152654c62f0cd2050a0fbc08d03ed329e1d68bae994b18e402a836b05fd2f1e01b807f156e32620fbc3b100dd07b60f6853503ed03160628bc70621328e27e818c980f301c0a14303868a0c0a604c16d181205c2650c03500c9327e00a82e701a2101c1864c9d85da0cf417f4c9b87060faa64cc07f06da015264bc03700a932362e184910c251ace35a86b30d362ac46468c9586560c32405c0d91016030a649c1b7006109ee01a807300cd09d605480d084df09d413d85a884cf09bc13385a8992306c45114c8f836e0a72646c00500a9322e195839b07950006558800099130bbc1804c87836e1462570c19b01ca020c570403f807e010429f4bb7868a2eda11ec1a5047932161ce8066861f0ba4279830e875b0eb429f4c8389222a02640c1fb0a7d31fe20780c298fb02441bd804100c131ee04f8243016d31e62728a3e82fb19dc0be4c77802e05c2060c0d90142202c0604c75882602ac0684c738772011a0afc1910296057a638c33d07762c3250dc097143531be01c806498db16b42d5817098d70b6c4874c69881e226a633c2dd11e5319647982df1205318e253884898c3010c52d48ab894e22aa62dc53918b5317e3a18763058e1d4a3a1c2c905961d0a62ec07510bd316e0fa8ba903e53166071886a98af035c04e80c0989b086462b4c4b8402216a560cc4b12560cc449d48e1989a2b044704c5789a615742c882c10bee118c26b83050a7207cc09688750806244262ac07b18a700dc0294ba989a613645d44c51810a01dc42f4c4f894e244a5c8c29517220a6a626c19d032e233a625c339066a24920aec14b02b9312603d8083109100063248000988f0e2c1824c29985221aa622c24f182d23ee253893a91cb239447d819311e123960d0819711c9231e62188c70942230a621c4a7094624e243dc4a710f9219e43d840f10cd31060138025053930fe016802f053921de43b8403123d30f603d803700a6) (ReplayFast.packedGroup 6 0x38763c98c8d17c3109c3c24a039c22382c2c6861717c2182c50184670a821de4553878e9c37185c5f04aef87c62bba70cc0290e4b00b40a3440587de0bf420246cb8e321c9453b450d869e0fbc2a182fd0b9e133470087010d9a1b2c35c86ab0d8a1aec381837506e21584202819d067201fc071850c96eb0bf45ba8b529c2f164c2c6841c9c130b241524a678ec238243ce444f8b6e113a2d6ce0b0b5a1e842a08a670ef1385637687509c27164c5904e118b5a1e82225c4570895383e3818abd0bc1383622f89de97bb0fbc2a08bdc978716e45e14e0b8b5e1e62704c2cf199a093469d4e0781f22d065a084389a7716542c68d3a9c0b16542c982b1020e0aac29e84509bab37542a98219030615dc2bd83470a31380e2a88de493ff12044ff4c2385922964528ca510bc5075e0eb83748a1b308c2864e018e022f9c5a94dff88ae283a6fec361091e11226fdc0a71927010c084438f87c60e3a1aac34719250d4e1a983551be537e623b83f08df7089437d4bef8b722fba2bec5790afa153c30d415d83220572384c1430e12315a6fbc96b080626e24e5c2dd139537d638182fd16e937ce005865f01f537c623a83f09bdb15446f64d539aa61b726f7c34f0d89295e52b823d09fd2d7e505862116be292a69fc5d11a7d37962ed8a7c950b17645424a258bb22892685c3db1a1536462a68d909a2708e468944e18a8a1382682c6151a091bce22e82b9020e0aac2ca8de50de51b7e2a284e102b61b7a5a2c54319a12cae5f0859b0891147e10c8b2a8a3b0fbc5a285e10a3a147c6e5435987c60e4c1c7835906062ffa6f6c3e30af537ae1f1845f097d379e15f8de69bd311845824de788c217ca668c2fd078e33426f2c5330bed378e30b848685470a8c2f14de1852a27326efc54f0c3211842fa4ddd843233826edc54f0c3217d2180c2ed0601304e2a98c129637159458d4d518a8e35422f9c5ad0be537662398a7696b317545ac4dd788ae12041ed84be857b157415e46f788aa1bda6eac1c304320822541c46d1505374e1ed84811a86043c2624ae78aca11e4301444d889611342c98ae6978708b41668bc29ba3070c10543158a6615da0f2c5c7062a10720eec1dd03ca14fa1aec05b06ba0e4a6cec5c70841364e31085e28e3f0fbc38f4d31891e0d846988d928e3f1c7c28e8523161d34860d98a30963b156c58e4b37899a2cdc5654317862e0be2657c58d1a4114062a685110a0111661ad84591b3a164c2244c95995e32526b0c58d0d9114066b08500968b1c4438586fd0d8e2d126e2c54d1b89373e1a383ea97db06f42f28a9705412e6e2e981bd16370d3458d471f8b9a1bec37e871d0e222e6a2fdc5d10bf61c7c5f6871c9b9b19e43864d9d8ab636725c0c3f717012eee15f8bba9b971bf436584329b93286436d4dc78b5a0afc2f84dc58a2215da6d9cdb30bc9370e5078111141113a62a684e89b83154c0f84dbf830a09f268acd111a2a1122082c10506ce114267cc1851a452eae2a981f28f0311dc3c04ac9975633e42f04aa7954e2b226dec227166e17826ddc08900dd34f603b8c6e972308e469e4233989a15742ec81c3150a08645ac81ef03e608cc51f8baf041508ce62685d90b56059c2d4823b14c503262e1848d0c26154c24685c307ee0aec0e1821903e607bc02e8b9102d2059408d812d1b6a2824119804714c6082c05880c9143e00c4289831509f91a2e164868a97bf2f7c18383430af136e62a786150bdd36ce54b86d89b3315946cc4587837a152c6d942979416161c14b4db7891a34d26dac3f7091a11426d9c565069a17f26d6c5ad08ba36b26d8c48f0c2536be50c8bd697f7170c5fd4d1b81d6346a6d6c54f0bed36ae2888b6299ef144467b84e89b532f7c18383430ae9369e31187009b4b18542a785f09b4706cc5984da18462041c58f4d9f88f22b226cec4590bed2fb637e8a65168914ae2e7852a97872eac681444f88ee1bba0e5ca5d0396113a5d6c10716f1289e1608bc28b171764513452b8a56162c37e87190e3e2fb2295c52b17591dd63ca878908f21dd26cdc9d5080625ca6ccc549161d365e1a28c249b2b108420f83f9064134fe26783511a7d364e247860a950312345404d918a2215e26c7c2b5178536361f685e69b170aec5e141cb87fa0ffc0e5853e9b1308c46c3c2b11afd2f0e10c8bc29b0b0d0c1834d818ab6118c6c046f98df20a0a6c1c2b91999360615c85f70b2a35fe1698af29afb08bc05d829304a92d662ae8c4d16b135ee1698d1c9af311ac5644d778a0a2d8a6bac6170f452e761f18b9c9ae7070c5ad8d23175e05340f84d7187c615446b7c45306b60e4a6b6c10f098135ae0838b50973b0d6c5ce4d69899e158c1a886c49acf03341fd80b09acb14445df4d6381de2a3a6b0cc9d09d1179e2e682c7045a16fc2f34d5f8466357629b85a88dff08b437f4d178676331a119c2331a2d356e66e85a89ab317345c3c3ed170d161e295858705411bfe1f686fe9aaf11d45644afb84622bea6aac593089d1ac617e8cd08c3b18743584d53952e17926a8c34d0d89353e69a87508dff16fc37f4247850e091a27bc30909ed35361a783729a9703e45bc42d181f210e43b742af85a20aba6a4c2d116cd351e22b810717e52ace55981428c6f00dc03d8636980f027c05b469d813e037c603447d88fa))) (q (q (ReplayFast.packedGroup 6 0x57433686b50ce2057c0bd856f0a8a24ac27989230cde0cfc49284a717461f2466383d107da35d40eb86328cdf135426b8323080e105c49484a3198d141e19d856f12550a26142864f051e0984448887911ae090c0a580e1032a05dc721809b01da02dc323864d0ce219bc0bd815f04be0a243178a1b0a0e24aa327c5a50b22078412a8ba8851f21e4070819511ae052c12181790ce21a1414742898126097c144864e8d0f15bc496464f924a065414786850d0e19c40bc814b0c5e235c560832b035a288c49142898126065413082891c86224404d80a310f202dc326862f064e2a24560425f832a007c00d8e3911ae052c72088f51896097c45f867119a205e4448825b1c8603b405180a7153221e4453849f01a6101c63d864f0d2a10ba12fc25f10b601e471b89249c87096c1308b2d1121097e62588bf0d0a38e446b801b032a080448f825f051e2444121812110f1312e16d80751896247a71cce3911ea3906040807d1c7f22fc71ec8451c7704944884e3983c2244271bc573125938d66a081d500a538ce16f88f499a30654130817890af01d4040885698d731ac481488f83563342438c88f014621c20d3c4d509b2069c0c64c1b983622e2718c4d909ae010c0528018911b223444d84f31125306e60d88b49c5f134c26b8cd5060938b6716892e9c5738ac4604b9386762e4a60fc4d309ae307a716c93b09e623b2715c8b509e62322714c36b0609389e0168c2482bf235c0af88ea946f135426c8a369c4b248c26e88d89c47100c4364e21880620da605cc0b119137262708dc917ad384e0948c158a6215dc2bd8c151c2306dc668496d836a25b2707cc310f25297652e87929c1714c42c885f1026217ba6a0c4d309b235026b5c1e7023235aa702c84312220db44894ddd89a6135c612830508be342a6dbc201050530ae2648792910b30ac4424db5907622dc0ec88b29b3305bc12481f29ad72de41614839913e22840ec88389abf15bc48d4d5d855a0b0a669c8cf09ba23aa627ccd3055930de1a18c248d1f16642d2827f03fa1a3a605cc371165297662788ba80b714dc298805a91ff136426b8a5c8c63089c31848e390e2100c47a484f91c623fc0ec884e921b238c486824311091ee626a84d70f7129766058a5c9ab716642d2820103fe09f26a8cc651175078626984d903c235060d6816e9a77237426e89269a1714dc269853109ae0d0c681c393060931860538c6099a30d1c4b64cc3934a129c4f94bed868a330a509cb9114252efe549875e9733172c11c85a896df041c22b8d4296bb0b744e74b3f81462cfa5a5c78f08da1e8a4e8c55d0bed25be4e8840312dd2cde1648bd696370cfc19147ff8b761ffa57dc0c90bb214dc1b38d5a95cf17646ae845094ff03242ec83f7091a170c6af8db494cf0fb42db852a94a716d43014a4f8b36111430545f3857e17ca02dc05b072914be2978ae694070b042d7496d89aa134c28c4689837a0b2434448278a9e371a412c6230e461b4438c844a853306dc14c4813836205ba3ffc563149d1fb62da8b108b1317646a045838b12160c1648ac88fb3185c306455f8abe294a3dcc341064116be2a98b5c8b1f163c1c645ad86b6114c1c6458f82620e422c5c4570e0916161658d988a0713ec14044df858a2d3a240c0f916a10b461b08d0a83f30b2c35b40c983f2032426f847109020b4226fc78509be0b4670880c91c162b2c3858a0105a22a4c3b08a67169e1d4416286b689bf384470581f901922b2c3858a190b22163c240847308da1de43c78a0906c203e4680873105921b62240ce111c160324565870b1432280422542d185a21d82225c2c905490b4606481f908ce11b4702878e83af1aac1a681d7163507e60fc82d10ec10f061658a6f0ebd0b461e08e110192382c2d68acb0e161b1c0e685910b1e336c1688afa87831e3c0fc8d6b0ec1032606487a2849b0d2c69241f9819207e43c987a31c22382c1648acb0e16280450c82a508ce0932152c6010bfe149c5cc424d9c22382c2a08d030ea238447058acb0e162804363824d0f1e1a643bc424d9c22382c56587130d720b242a08a730b22163c3ce8bbf14f2141470784df049a0a942a883c0854b1ff422787fa849b16545b78d3b1a360934201896c83f338440648e0b0a82164c2c881f9104e0b246818a73054a1f6441280f9177e141470787ff06b6162c22887b908ce2fb42c28b4a83f33844705859303f20b241528acb01f21c2c500844b08ce120423f8a7f14ee20120fcc0c90b5e16442c68d750fda200c2a883e306b6114c5ff8ded144a0e340da81f908360d1428185188fdb03247088e0b0a820bf470785e10a0a1c4c35587ed0a5a06f41b887bd078a37723f6ce0b019238442a08e0f0bc21c4c3858a190a0a1734266859314961f845df883113fe204c2b18d508193280c3c98b3701921e3c6db8be08193384470587ed15961c2c50c8b370f1e1d4416386dd0dfe1cc406487848fdb1fb43b08b370f1e041c2c98cd106c21de2668c451091e1de23f6ca0319a236243f64cd18ec2382c708854115961c4c3558cd1166e1dbc709878e966f2cdc7088a031c1615042f0870b0d8e35e43c94e1f95961c4c35582fd1652128466b4b378ef20fbc70885cd1c16164c70f82d505a61d443b0822d166e179c2de87850f3a12445fa4e1f9406) (ReplayFast.packedGroup 6 0x2e7c3298ab10c65191e0318539041918fe49085370612018c1df89070c7e0b6447b463f920e21f42d285910c9e236c12b82430f8918f643e853700c60efc2d284d50b2218f40fe8e2d0c7e241c32788db04ae090c3e1463f8126134c26b8305126e117c510463d9276018c47b8c510342038c31686390c67134c26b8305126e0dac1c58cbb1091187e07681468a0f0cb467144d1986e230a265c271146d0e36001838d118a01e426984d7060a0dac1c58bb110750e361c6800287a3103c44b438d878a0cac03c84d309ae0e3418283a3864e0444094812309a6135c1b5845f184a0c0c016802f07a20e8c268883687a314e454c8a7a8747134c26c816f114a210c48c88d300720154071819d156d0e36093812512290c9e29b84d30a62135c681432389a6135c182428f89a6106a144c4b51279098649f89310822225a12fc939073a24ca12ec8990812103444941e981da2db201ec0a7007905ee1d083a3125d057e31f80528007249c0018879025e244205bc07b101501a60518a5a8053135426b8b1a8007000c01489050166067c0cd88f50c9e235a001c029120a057c326800311ae31ec0bd88a6800701a44928003066e00a448280e102be193405985a50b2207a41208255016e027c12f88a683d300a4059864f11ea241407084d309b205cc0ea867c800700a4482808500f223d442d800304b9057e034815f03d109760ff88ea83d301a4492833700522414070862e80d300a448280e1016616942c8825d114e027c034824104ae02dc327864711ea18f40f48d3d10b507a601480b30b4a164403482570c9e23d412a890509a6136404682df117e24b425e8147057600ac0b740698052241403488bf1c6601a445f8029120a09840f4885a84c30b6c100891e83d301a445f825d114e027c014890501c2098405b86470c7a01d463740698052241404a81e9000623ac0d3868f01da01a40a341e983d2235c12e88a7013e00a448280e104c202dc326863b11ea38ec42281d9050907a612e88a7013e00a448280e104c202dc326863b0166134c26c864f02e623d40ea8285108a07a44884285806e01f4029426184ba229c014890504c2038405984d309b2090c46b89110c9e30b40b981e911ea24ac0ea884500fa314c31c8263867618b212ec26304ba22fa131c029120a0b6c16f891f11ea07f400188ea84c3068c0cf8262805305ec01441d787320c320bdc25f1221052e0f882c280d312f4496402980d200a4453809f0c9205ea034c0291562229c0a5884503ae01a447a41d780fa075c629406980d222fc12080f5151d01a6453814b108a01a40148ab118aa075c71b88f48297229c04f80690052192471d88bf01be02dc1208c1711ae09840a58199033a098e47a8571125509860348e11067624aa0bdc0e3016d052e03488a7013e00a432488bf01be02dc1208911029623d42b982951c1635aa0a5c8bf01be229c040862d0c82098c45f80df010218b43338069184e24a4251814280d301a4475815f02f623d40c98261117e037c0a5862d0c8219f40ea81d71222211429b85310b1e046404388a704c731bc42d426182f623d4014815f156238f40eb8c53114e0976088892683af134c26c81d503b22e9c46b417b82f6075c45f417b82f6216c12e8845006a00a403488eb02be052c4928ab101be38d446b8cbb032218b4333864100ce0f1c0a1425d82f6216c03488eb02be052c26984d91706235c0c889110232229c01c8125117e037c65e41e78a6e14c40f38131071a021a0bdc06911d6057c12e814b03ae22fc06f817a84bf0474493417b91ae0644100891f02f6096c132889101de34a212ec1b300522ac426984d9182e05bc5c1824103aa21140008c5301ae229c630889083af2444094892682bf249403f80831c7d01a60a5892500d2021403c88f503fe216a0a5c32703ad01a60348a3704e2224406b825b0c5e195c62b406989a613640a586570c86057c47a81ff10b63284034884507320e745c1892311ae1ee40ce892a82bf134c0cc88d704be28fa014c6530052052e0af8a368053194c475814b0052224406b825d04c218a413182891249098e0148891013a0a14329833f04c50a26042808311ea368c45f428580522244329809d0b3216942cf84d50b2230cc56f826398fe248a130c89109aa135c19381d71c2224ac19789230646101c51e41d789a6135413140298052098447a406b80e63282014c0ef029623ac29c84d509ae084c0c9820b01a6033c006828503ae00a40358089011a0c8445f89251246037c61d41d7829603bc29c82130416034c067800d050a23ac0c984d309aa0a2445f80df0c520c9c0eb428981de052c29c82130416033c006806f01a60a1447581930b32051c242870701c60ec4314833712490a162cc8071010a01bc49283b307621c1a131cc87158109860778d29029723ac12d867304ba05e40a588d7182e097e124891084bb064c0cb88f50d0e24aa0ebc33b190e24aa0afc27104b6315c448415d832e18a2001c0e904be05740af819509a613640bd8d411706075442286290c3e2ac433881790006014a0bdc8d702962be20aec15d04b6098459f889082bf24b42b785731581057614488bf050a193c14782611122098c12e887911ae090c0a585a50b22095c070819502ee20cc265825f125a141c314862d0c3e)) (q (ReplayFast.packedGroup 6 0xbec71284f319a5018e01d800500c6022a05fc4d509ae1602031c0050ae2018c2b9894a80c7136400284d3170615c41cc83b30762018c2d285910b32168c57381ff003a000417d853909aa080430982ad0f4602fc66984dd1c4a0c3c46a84f30d4a1d7c33b82cd02fd02fe1d883b30b32168c269878b08ee10743c14063800a07fc00084d309aa23bc46f8933128e1374279879680470ba41864021817e006c00f800107320ecc1d882611262030c17486570d420c32002c0810b46169442b815d0076296c00280bf11f2046c09680b0800b00ec52d88710166000417d88e280070cbc31740018006365c001812b09a6135c623800503ae065c0118207000604ac60f8063004223b425380008043008c00281d7033a081c0c781a1049600742658020849714e4269853109b223446cc8c16804328dc12d81ff004221b441e888b10aa328450a8c568043134c26c816f03c216ba000c021003a063c26984d910de20fc4708c1702de09040ea80011965075e011888300c604ac10380050006307c47d81d7182e092448c41d78042007403188e1146e096c13887091135008e0028207000604ac60f806309a6311420d88e1022e28dc138802311f6092a011cc4511c228dc138801d031e067413f83031116227c253880a800b018c1ae814100c60d74001812b183e2e4c19180e709a6135c314802315621a9c18280030256307c1478063094e24bc621849f01ce16642d1836b071621241848055197610f4002885f18c2109c21181d709291346660862886bb000c0958c1f00c6134c26b835d0256000c60f8b9300c6039c31686670286018a1aecc4718910c8e03180030256307c49d808311f6039c5c98ca8840f000c095820700c6307c26984d7060a0e2c42484a708be1e4a103c207009e000c6ee8792840f018c001812b183e23ec03d859901ce168c26a84a7120e068c184828f125e2f0431c84270c66309442f802f18c2081c2118e2d10350a3e14780028613018c001812b183e01ec4558309006e134c26b8bc10c7218f2181c4d509b2311447088d9031a103c138888a84ff068c0ce8907188a236a095c00309a6135c1818003186e04aa0aec08100f62102095c06301ce018c09e84d109921304001835d064609fc1cb812b1726166429b85a30a82238451b88ff184a09c419e83bf084605722a0c063185e32a2268c063185e1e4a13fc063185e09fc3c943d187a224c213fc0630006097c09e85990a6e134c29884d7098209fc3d184d11a0509fe001835d02563094016827f09aa177c4178063027a13042ef846711fe134c26a882910461504553844f101e121440d45df80c604f4260846711fe134c549871d0c42187456585df10411876095800306ba3094016827f0f4113463038b3d175d09fe717829c825704ac13f435d805e3092191c53709a6136426b816f16260c1213fc063072e039c5c98c2f04fe218c191885884ff018c073827f00c60e5c5c98c2f000614dc269853109ae13441ae81131a0513461d1806286bb22bc4518323834632a213fc063072e2e4c61780030a6e134c29884d90646039c1c98b13184a00bc0b7886107461344456853100060c8c1ae8a5b013614dc1c98063072e046413f8c0510e91346563811910d10e8e5598c6e872f020c62e427f8c52238463581fd18c904ae0318003184a00b40958d0b04fe30bc09e85310f2613045d7848501a6356c2bc427f800614c4191835d14b616946128d0b0b4602c408c80630a6209fa1c6c20118d504ae00180630a6e134c29884d7060a0e4c095827f98d608042bc424b915e24ec44d817b1a59081e2cc85a509aa13640c6820704fd05ee634893482bb185c24e4063800605ec0ae80630496022429b84d31c4e309420d83431a162ebc65883bc849705740bd84bb00060e8c031c15d02f6018c001886109760e320aec0630006134c26b8853060630dc25a88c309a6135c0ae807f09a220ea0aec15d116607fc45a861d1c6223244618339033a136426b824b107600ec00c809b0146222406e83968497227446488c3067222cc0ce84d309ae00dc1258629156218f66558304849703a406e88b91112290c12588ba8c3b2324461833910d6187441d807f096a038c0ae88b31192067426984d70c522ac431e889d1c52325a31ec1ff116a136426b804318c20064444809b072f0e5c132c265040222f230ec4d709a61346182838b11890576464815d1172068c61b88c30672134c26c84d701d212d45c18d4110760754182807f06d62afa25ac5310af105764648c371186134c26c84d7035e305c622816f0482092443580e3096a311c0ea83390a7214c441d81f300fe00040ae81ff116912d629b8b1306450f360db8a3082f7000c6cb817b04bd0e8e04487251849097e298857482f730dc001410d8a6225b42bd40638006134c26a84d700c60e64520810d184a0c14181834302f6097c1d184b517fd0e8e001838d9c323092193c39908e61dd2086c4d507322904460839d09a1018e00184d300c6043420d88c0821b000c61b800309a6135c1818309051e24d4193832306d60434454833900f218741e64327851e24d41918309067201e41d1430989a6106c497406380060e342688c3700c6047c091832680c7365c61b893b065e0c24031853910fa18f431f86470422069c12d8271112a) (q (ReplayFast.packedGroup 6 0x32143228022811f078c04747c3867e13f2338c9f312ae0db44f545fb8ce226d2291c5230bf51f0624486108f7f032426a85c917b11ee607a809506a91ebe0e184d30ab214fa125c5a504951e5e29e848316551e5630a82bc8f130cec0d18cc683bf077c0a7816c8f0714dc1df44e786820f321a2c0910686326a0eec14d068a139c51781dd14be3222386c09d186919e62e68dbc889b056c386867916a5063622a844c82a7054c0c6477f88d21dfc3ca4781835600c2342c9d51b0a276a193c49f064d0f765a282fd0d090f5e1ee83d700611dfe3c087888e2b129c4fa470993a6100c4b8468196ae1a04503470789ba1cba234c7070f2211a43c3470788e211b43bf4327864e11b43b9470189ba0cd45c546fb8f9a08943df46d7840a2b3429f44a986ca2bea18cc4a90dae17820aec22702b90be618c82f8859f0d3c17e8b531c021b8425086ad06e108461138a6682ff0734167818b16f205fc691804304211bce5178a1f09d3144427446e7849205b236fc1b3035e07b235bc07d0c5d1a9e06e842f155e073a352c07f192d1a461558bcf0b4a08fc5a6460388ba2c92291c5250a46372a0e9c10703a50186030846d1b4d18062da879c8a5311b403085ff0c02188c5b54527845e094a28dc073156601aa0d6c1ad04a514362dc80610c4611b42e783ef0866149429486030df61c72030c06108da1c8c38a851a80c311b4391869100c21b7c30085270bfe16dc35b8a770baa0a9435381cd199a1432030c72308da17fc2db86b714ee018434882a505721a9c3af451b8bfe16dc0308a770c021adc28d85e10d491b7e23680610f391a96352882e8d9b2e6c36644e18fe21f0427087ae8d630ae423246a78fd21f9c53c87ce8a1b153c3e987d5145236ac3e8850d0fb51a9640e87df14f22042030c56114a500fe01f806089f313e450f46a18ba237ba349c55304322912343c2cb14dd13d627a86e714911a165f18a06850b01f40c98ab7050919ce2a98bd28ce325540ec89ac86d3012c1b4451d8b9a1472188c0f5062119be0788a988cdb150c35843278bf20c9a333c4d91731138e2a18df486c7150c5ba43298a86138a011c329004501361b1804c82ff0b3c0bf4191832232da18bc3f9062d08ee11d8d668c9303246be464781922cba31fc0c917b5094e064825284b3032412c4255819209522d8c0c90b6118f60648bb88c67003c6b943598aa20d6230ec54d19ed177e1658d1884ef31d413b45a1819231e22c4c27115fd15061b6825c8543188450582270bc21484150442d85aa2d6a20dc28304fa02ac54f4419820e27f40e943a38a72313a1cbc2b918190d762c6859308450cf63808be70e050c8e1dc853e84af032412b43119882051a187c815085d0c365f087928613032452140a981de31d413480cf01a610640544303959a01bc1f5804519b10c061cc83270eea11ac3c842e980ea0e8a166c6430d4233aa147c07f0c550a265618a6084ff10b42138c9484cb172c24c841c84c311ec3bf425d80f6325a0aec1bd02ba1b7c16c8dc88497168454e8a7c846b08d44ce82d9132508d616f89ca840f032411a8258839f0374061404d839e01b402641e78aba07b40f9814f02e1075e1a88a4d1af1069e17e85e5157a281a0bfcb79046e29e40c585c9154505f62a684ee82f70734379415f806a01cc0af8ca082bb3734270412b8b9603241178588818b0bf450340bf8d262f5a045c33d0601018e11d80b08077150c5f2402980020bec442401b875e02fa003c007000a006c08f812d1189006e0038029024e006c43f4029800a0086000801d880621aa00dc4030001001e002800105f600ec03e8007116e23e409188e2800f022c01d8073000a01c4010800704b6069c510888910a6099445a40078042022c01d8073000a01c400381ff1442214a003c02102ba15c403180290116001400d801f003a01c4000812b144222d471588c105d2103c18880c50d4a001c0be412b8042022c002807114422222010c15d0ae2018c014808b007601cc00284d50d1e069c0bf81d7004222343ee40218d1e069c2b880630052008426984d50fb61f743ea812b02f5075e26a8e2b0fb90086327868f00c600a43ea840f04ba21741d9802082ff1a3c0d38c1b02fe2a62031c5990b46018c211417f8ae200b40788c330c9e00a400084d31c46100c441886709ba20620aec08b007601fc00280710002230c0a380f102b9022e01d807f000a16642d1808b0846108424280bf0512230a045c03b000a05fc04581e703ae222425c889683cf000417d85370a620e5425c84b71195075e03e8073000a000426984d503ae214c45b88c10ae207fc2078e2b0ff20bf440b41d7897a12e44a1408b807601fc002800105f614dc29883911186225449b84af011505fe01d807300fe000417d85370a62135426b8029064a0e4444a885f0776022e045893882bb100c43e408b881a0004269878305fa1d9a031c33f186500ee01d803d9c42000201dc0051076048c42540218b32168c259812311fe108c24a4005804201ec421802100f6001403a883503fe20fc6248571109a00ec42384f30002078441e84dd09a613543cb4021810600840028001072e0bec0f389128043001403a80210ae6219201dc3b1017d0086031811b007a00ec52d809b0116008444b408b800a00ec045412b8002) (ReplayFast.packedGroup 6 0x36d418c435f9156023e01b808e866b21ec435402980520cd42b884b70b3212ac30585311556333c22b826112910cd601484b709723052014c029097604a448d402986be00a408b812f10ea21f424f80011abe0cd4437841d03aa316c05c8ad503fe21b41c688c3107601fc1b68abe871b127c43a8029025e045c1af8d5f066a0e3420ec5a51a82094c4344335988a03cc54780b915aa07fc47088bb00020bec702888b06690d7e014812f10ea045c24f886906be12d21d1cc451aa10d7e29c853103e6127c2cc85a30b4a134c26a84d9102615ec12984ad190e0d0420e8d1b108100a641c83a303c2118424f85a5005215bc3e4825704320b0c1af81fd10da0084002887911111f261d18875023a00a42b781e110f221f424f84cb11c200840028ca88747047443a83a30042150600082fb0f92238a1d1c8910a6213641d18579093e134c26a8c87170a000417d8c290a8209ac43b82dd11c5150600082fb1852223443c887d0286150465448918a7214c415d81f1185a15e243ac131025a20e2421c89104a90436016810c8487169412a8c5b0722000417d88f310ea234c4218e050486240a439c39108c9137600088d309ba2462436c86d0346065c473486d9216065447843358002246442188a5066a13421c6cc5b01720e3456a47c980020b7c142c40310e5001e43e886d000e23744a0889712622dec32b8c7e84931f2447941d980022294445884311a623cc474833303b20a12070c00105f616642d1859f09a616440d7824901c11f2600084d31086234c3e4891890730004201887480af319c487403d90fa18a4558803d00ae134441c4895800a22dc03e883a90e3000417d85370a6221c2069c41701a5224e631883a9123000417d853109b206bc5a3488d800a230c04288b6829714e42988c17029522060008403110121a6521884190da000417d88bb1c0a210c31b88a48a8319944348ab1108223dc2a088a09117039c45d487780020bec43b486d81ce21b2444c87d1951220e26984d9185a0aec409487d86660002265c5990b3e07fc265881690f3039c62c48718bda208a437c0e901ce22e2436c0dd111121a60cc8193119d15fe2be809914460efa2bbc5310afe15da3ddc1ab050115fe708857a86331eec3d983190f6109e616b82791ba1111e2ec8446893712642bf849a8fb7100439f43ab8a7e0eac2bd45ef9ac236e2191cd550bdd081610283228f9728740f347ad865a0ccc4f4437f86fe0bba1c9cbc907262a7415647098f5a1c22383c9e11356274c4a98706856f0adc43447c7883e10842e383208f8b16342c984208f5b1f1c3d684790f951eb63ed87c48f57068468b47a98f5a1eac23687a8856f128c250899483a30adc0e8486993b2129c4cc41d196b2074453a486787c615441c947c78f8e0a1c3eb48658a9e18642f74825899e2092431c565184511ee23d8b1085e70bcc1b44861881a10244c2485f930610344f1485d8b92144c3e18ce086f30de4107485b8432347a42cc39d15c11cae395899890af14cc2ba472b938e0b7c4d9414f829e18f21c8c00105f60e42200c2870ea102be05784008e531cac163872882db06bc0b648498b4a350412c47fb884e1fea36fc6df03da093c14e47158e2a212228bc5170a2a00c242ac3431a4d15ae566856b1901214e04a8a208beb153c2fa484d845e0952424c9a709422682047c09f1992301a007c08f03c6003c67846b796ba26d22acc5590d6d0c161838305005e31da423c0a118fd21160648bd88ba713342e982271a5e281a41fc5610d131524344483d932e128c4ee480f907a128c407483d934612844cf483787ca0f840184701833a1c020e2c1c50031203e25389f08fbf269425189f68f4f1764543466b8cd60f3a174c2e912bd0e56299857a8487090c0ec87a6821b14c4086857480bf000417d805f0729148e23683ef0a450c0e0468302841f15a429f40e581ca203c05387de8303083c0c3818115ed20d62dc82cb044a1c7a10ec21b043a00c2419c21f044200c2365c6cb166d0c662a383c7063120962e785b516062a4a2c1c583059211b429488250e3a10cc3108b268d33178c38586c714021a62417c2c9166e2834294450d859614323b5cb290eca2f743b5460f8b86183a411c58f08c90ef653a83bc901328f41668656900b0e2c64e47758cc619943288ab11766030a373c0a1186915fe1fb8a1086030c043ba83270ef9106e2d3841a8a6b17446b443a3835e1b9a1afc5a507450c5e1af831689a301ec26841cb8bb2072a16dc535041508d611a82da88ef14f40aa8a7484c315fc130847908ee2012130c26110111ade0b384ee865f0cbc35b481d823a2b4a40dccdd04b1111603a807b129910062228400902f16442d285a315b9114621e8464808f011c2284815943e054c12b43958a6214dc1ca40b18b4a168c0584811947e0a0206fc5331669036e06f80da8fb70a1c3e941eb829e05ca0a8c1eb1971039600780e481c330240a887da81b703844b280db12d1203e0088d328213302c6da872e81cb004c08440b18162296a06fc0df01c91f7e02480188fb713642d4461f8112187a38ac4a30e29038607080df01ae25e2072c0e501b2259a16dc9b113220b6c4db47cd8b8e287a3e4c1d90e0d09f62e2822f04f90cc61988bc68c0f181c30d43918a6214dc1c84645873a))))) (q (q (q (ReplayFast.packedGroup 6 0x54c1de845f0ea216e438f876f044a2d04240873e82a7115c3c740298b2a16bc10c8553175e00a46e88a3f145a13a40a943bd8ec22f0c3a8418787f6061c1de43e190b60f4612b8acd15490f06165874a875b2c5c5fa831d16fa0fec53a43ab9c0e2d4205bc0b7129d0e8e24484c6872316ac2e4861c871b1de423a878486ff0a0407b878086f3023457440018002111a102c00104090dde000837886db00041d5426f800209ba1afc0010ad5083e000820e869300043d3433580022112072c00101c909d6000827482a300040a8432b80021b5a0eec00103b900fe000803e84ef000413b40a9800202a2144c00105110c960008e02860700041814269800209a2095c00102550c860008a128633000429d430f80022d32142c0011bc909fe0008b8080930004024426780022f42132c0011509097e0008a2484af000468042518002336a124c0010759090e0008c80815b0004056421d8002155a0f9c001194d07c6000826683c3000453041d9800210520b9c0010c7d052e0008a2a821b000429f4109800216a2070c561184503463b988630eb502c62278784813711f41e7408f8ea2023c3bc4099814e2c245fb80d0811f15945f7406d97860f0202fc05f0f4901a63c6817f0e95017e3c8877107e21e1a02dc2c90eb5015e3c28a490ef101361b38ce909fd01062db8784807b166c20d402980820dfa010c37710a90076195827e8037039c18740078bb61a42002c0ed17a9000600e80010052048448a400180020bec00e80050042134c3c98c31009a136446284a3127e006c201887f00be016c52d8069013602e40b98006800b007401084d300ae1e4c61880010b32168c29888c5094624fc00d800500da109c20182fd10fe206401e842280db007401084d30f262314251800105fa20ac59488ff1041001600e80210f2630c446284a3127e006c0738005000216642d187fb0806108c43f870114862374128891480af013400e8940809b0074026856d12850136010801d1c1d008600e859110ca008201ecbbb1485008601086170f46007400082fb0a6e168c46280050666039c01e84b10ada0f6c2b98449127e250466788f9100e306416e81a10bc62454315870b01c21b4c5008d3b14de142201ec01d118a039c0008333093e24dc260803d009a00b40148057112e028c6454057800a007400084d509ae015c1928407101622b4089884b06da1dd40a14057800a0e64335404d8b3216942cf84d509ae164456f8485064100f600e84c1118a00040108617093e0bec2988029007a03ac026857906920872026c01d0ade23e416f8909050a245201ec01d11fe00142cc85a3112e0f44211880b115a38c43c1849c8053000400e840310fd00864a1801d8a621644014801d004200f40978123009a17c445d8573122e1e4c2528912809b00740108123007a00a4026857300ad0136010812d0099015e0848792807b0084091802100ae00f4010801d005214c42c8812f0be215b404c403d8042048c01e802100af21d409783a30a7214c40f98248807b21d4026856d007901362d285910b4600742cc8021022e2b9c0148872807b21d429c8531004204bc0f984d909a6204c08b81d90af5008600e80290042015c036812708ba04a40888c4d174a212400082fb0b322a64076803d0d1e02c4608804d0e1101b602b80210052052c0478129174a193c48d857300d9023e0a580570042007401485990b4616942c8857107220444573846480af043429c8531029607cc047810d0a7214c40a581f30042169426984d91026096402b856d1802090a02bc10d0b4a14e4298814b03e61364269881304b2008400e80290b32168c2c8857702222b9c02b414b824e0082086c129004101b61c8806c8213252425188ca8133231c3c9408f82120922010c01d0052008444084a30f25015e29c853103e216643058949121a213c3d4401d803a015c2b9891b00ae0074097800105f615cc442405780ae04a40938123003a00a45d2864f0722024c0a3810d0ade01b202bc05700522972036c00105f6134c26e8e051001015e01480570bda01b202bc01d0052015c09781e1023a023c2d2825704be08641af408f8ade01b6610879280af0474098801d025e00a402b824100020bec29b8531023a04c40978879104610c43c98893066a023c455889c80af132c2cc85a50b3e0a546b18db7102d007600e8057025a04bc091806d1aa2313418c406d803a04bc02b85310b2217c4091812d08ba00a42b68da51aa2136426b8c39013202e424c806d0031026604c85370b4603cc0db829b09ce15fc132849280af0074091814b1aa200a400e814b025a015c29c853103e60c66622824880af14e4298812d03e6045c26984d91026015c0ecc88f03b1015e298857b0c0e015c45d4285836e2e5a0a5c12f003904262d284d309b2210c0b9403d850a000200ec8390052384c18c84b5026204a408e85ed000214e42d28607055a0e34232836b07c20f9401e8541003900f644a887900020bec29c84d30a6203840a581f1021200f40c788e500620a4c51b438d8c36181c5fd830c8633384c2f680290a721694298856d10e210f40988129110607c418c825706bf14e42d286071ab90c6643c88830ada000417d85370a62163c21884670b3230e4303861b048236c43c98893066a0d7c29c853103e2) (ReplayFast.packedGroup 6 0x2744072c5950a060d72063c5cb08ba049c24c837f062e2e42031c05d181e145c09380f68033172c16087c5083e108458e8b2505ea169c1fd80d105022eac27d812d018d00062b7856d0c2a127c1608311187e31041e6800100c604dc099846300320ada063c3910b9608ec0638d94803301641e682c1092e126411d80190386157426581ee8033126424b8307190e0c5c20481890031018e24f8311187e31041e68001058215740e18bab03de046c4e88c0f101e16842048c868003127c160855d0c0611742c685930b5604dc407830d190e0404000842306360342014c007058200a4301858d0b2608ca014c0270ade127c160802901da051c02e81c3175500a62ea855d004e290c01480e50ade15b430a8007093e0b0409b813308c617ac02e805900c60ada063c55d17da300c2ac817d03be0b0a031c4970932032c209851706422f7c18b40299b06001a013c007004e0d1c42d4027893e00a41608a1d036e009c1e68c871576086401382c116ca164c2ae8a95143a36a415e85f50baa347c3e583eb0236018c0638bbd03de0be406840c7829e06c40a84029804e360c0144027857a0b04013822100ba1f2a014c55d0baa070c08682c116ca164c2fa845d143a2a5415e81d1036220cc014812d0236031a0d8cd1f03de0ea451f81b119ea1462063c21f1066003c28c8d1319fa031c03141d185822a5424f8dcf10b500a62ca858d03ea204407680e5007d001e26985f9093e0b042ae85d503862d642d7820902f608fc25381d10052001c53a811b06ae27441868205076e385a014c17b058208645ac8bbd0b5e070c0148baf082a082c6078a3e83a308645ac8bbd038607440148af284130b042d7805d04322d645de81c3093e15742ea82d704120f445ad8a2d143e05342bc8baf18e6144c16184f900622e2418644d385821e8c30a879519f60a5410c85af024e2b4a265c1670585129e2ae8bbb0462086420a446b852205a429343358b960cd221bc231019233340e685db0aa6106c10c85af1a0e2c6453a82f7175e04243e6820a83570c7424281ab083d10966f98436881b11541914409893229b424b43d78aca1a221d6c46b0e3506ae5b18a6d0356032c1eb83ac874b0a1c39f43838192337408443578aa608646e8814d03dd0b461b082d104862912184c35705090b0e2ea854f061d07660538b2c816f0764212403f861204ca011c02309ae2642011c9b5004604bc4df4023816e253c03d802308ce0b0c48088fd1bee1e4c18689bf094e109c215811d137a262c1c084cb06861dbc17f8c9d060e256c17389bb007e0e946e2879d0706117415c82c10f1e1d8439886cd1af10e0e3b784650f422a042a387ed0f4502de09889be807f2f345ca40238046101c4e0840d12fe346c20489bb094604f401f894f09aa262c550881d137d00fe4e08023080e10244dd840d12fe346c6fb8805137d008e4e084a301ce02dc4dd832d003610bc041807b00ea1afc4de894f12b61a7c01f8baf13720e6401140b79382128c4df80e7027a007c05b897f09a6262c08e838289a7139c26a894f1bee134c64e44d581ce18dc1b58c9d1bed02de05b84d4803f196432886950cc6007c21744d5947a25aa269c38b025a37da181c3b306050b0e4df82c309aa2642001c1a300050b0e24f80e70586262c08d894f09a60b0c4c5813d08ae13644bf8dfb16e20ef2161c0e7093e0b0c61e84dc85870b0c4b584e7825e26d2161c45f03aa139c0738461093e0b0c34e44e780f601d44a7808712b50b0e16184dd929e04c44da42c38286198c32d809f048202cc0ea80f9027a013c01b813301f60a7c16144d989ae26fc26c89bd09562704206899101b2127c05b896b0e1a194433181431bee01ec01f894e816f045c09680b71315136626c89bf025a253c26c84d71322020c06c849f0286198c33286511562137464c805513720dac64e89bb137e045c423898a89bb26fc01b81171315136626b8991010626fc06c849f12d6050c331865118ae096c1de44d7937e135609489b489a7146c4ad44cb876612ac1a1830287072b4c1e986b6807f0e0c1a18d27120202441c1834304ae00fc2a68cf2898b2b3412b8086898312643ef423f847e03fc57e44b58a9e18546e344ad8a922a9a00fc01f028512966988a4f1bf912261ed84890989126e1de84c289270ebc2c0447d877a130222dcb6108b6126a224c6a90cd908461088767089211841c64449857211242fa42118eaa08443b3854f1b8e112630c838d884e1e4a166c2bf1b59084639b82cd04221d9a166c2c905961d546c187448393144452b41c5959e10ca068c1c9038902c603c839d0599017e1c686ed0162119c22b845f071a17745b8805f0bc601043858a010bfe0b243aa875b1bf21d62058c457098e0f6c130845f071a17745b8805f008202c406844479a3604ca0cec19d135910560e382b515fa046c5d543bd871a10521d1c0c91a1d0e361de83a31bc6115c22f878f071a1076594876e8837154c0a54153882a054c1de43a38c2e0f6c1d1415388be054c30b8de30836131c5f883db0b6610743a287491be21d1a20ec6f5071a111a20dc45f08ce107424484ab08ce185c22f86f50c2e378c594876b17d6106c223c51d165208b437d441d96521d1220dc5bf0b7a1fe21dec3bd082b11843d043bd8f460ef41658750877b)) (q (ReplayFast.packedGroup 6 0x68c0cd80a3135e26d44f289ad03122752007c00f006a00fc4aa807f13b612cc0024035806a255401fc1d7001d00d601a803f13ae105c0458d1b139203a46cd8c71014632744af862906d6337a01fc03f131a00dc01a89c901d2003c0768c75123a0cb403285070c5e18ac31c864d0da6314c02a81d506d601dc4b98d9b18f6301c4d6824117420c1411e89e509b626bc279850a80ef346c0618b3e80cb00d44e480a10146366a01ac00f01da24740328035135d019605480c90b1a09c40d4858901a60a640098ca2806b00d44af803f131a00e40078077123a02a406480ed01d60194320814304b62cfc14c897313ca038c1314143806a257c007891d015201ac0eb895480ef01dc03c89b513b612cc5d240eb801e247405480c901da065c64789e480d703240af806b03aa190433a8191135a05d40b684e5029227940cb8178807f06c40074035801e00d425789de806b187c007c99b01d6003c01a8ad713be01f401f8aa1171e26344e78143184e111a0a1c0ef01ce257c16e89b50366286c4f28c6f0c822bd465a89ae807f050c4e4899b006a2b5c4ef807d01ce003c0758d1b02660e1416f803f1369050e01a89df093e003c06a843d0dda125a01ac99b001e00d4550898d0286275c07382e907762ebc22340358286275c045899b001e03ac68d80348287003c68d832d1336003c0758035171e277c196899b01d6039c00781430cd21a8c5fc879304e605c422b89db0fb22b8c24e40359b3600d4051c9c9033605f201ac99b01ce32a2007c99b01d6105c4eb80a3006a272400781a105be26d44ef89c91336366c3c984ab090a04cc4ed8aeb12be0e745d18ae102fb05f44d641a1865a266c0738ad713be2b4c01f811b8702366a01fc9c90ae227940d1862b0da6366c6c284db0a1d003e01a89c90146105c4eb899b01d6003c24f8ad7184e277c4af811b131a0b7c4da857113ca33943208d9b172a0e641a2400f9392266c16f89b513be366c1c589c913361e4c25583bd090a276c4268baf001e257c42c89ac806b00d401f898d0236277a01fc03f006a266c0738793090a2ebc174417189561e4a01fc0350146266c56b803f00460b744e7826d195a366a01fc1711b3500d64aa891d0152068456b803f01de105c4eb832d1336039c07583d31602339c4e7827112be26bc01a806505ba19044da8af5143627920d0c99b014604ec4aa80e702662c0405381a10a36257a0d0c43d199a324a075c08300f601d44ed8955184e257a051c0eb0146104c48e80cf01870cd452140a181d6028c48e81950346066c4d789e5135a168413b408b866e069c5da89da80fb0ccc19d832d034e128c4ea89e513ae278c1c0808b092615c46e24003810e25541d889d70766278c208891d0142030c32b81a113920d7c01181db00fa273c001832b0ace27920edc2d9004506863dc86eb13ca008c0d0832e83af049c4ef408783ae154c04341d7810e070c48e81f283a30dec1c3824282fb272448e8195033e068c4d789b502fa27920dac12313bd06c608889de834f0cb419989d705da27520c4c2fb1b36024c07880a3014a324450d8983131a275c4ed81ff081e19144af41838972277a0becbb7002a07720b8c1b30686025c55d4159836a2a320a7c4491b3d04fe146813f05c504de1648586820b1544184410183d60942029c5d103ad014616c81da801701440ea800b0e821dc409b80010f490146401810507de002c3a0834f0a860bf40a7849f0f7a056c0d380c506c63804370805108ce1ab435e8371020205641e2805282b31fd411385d30d02102c3c4414f8f7a150c0ad82cf01ee1fba082c771020a1ef209bc2fd0a860d3c2f08b410e261c4435c86ab0d762d4c1ba8cd70202056401b833900fe2ae2082c5430e82069c0ad80c5059e0ca41b186e10dc603e402786bd0d06101412280b3020a2de43f14105857204e42308792816b05e433b828e807712145fa400b90060fbc3a084cd0ba20d3c17e854309c60cf4381803b0db61b8419b84a10d8e1af421c8405020200dc05a800b0d86197c217840b0c6203ea029c619160d002e03f86a30c760f3c029839f07361b3c17581bb00150406071840481ef06f411382fd018a113434086db05b236ba072c3f7020a0e0a066c4af0779031e22e84a480b30b243b0402994f21dfa00cc26b0a4d001e21a83530865000600082c11bbe1e4a000c00118260004003849f0aba175430a8019043e15f4014832b03063742014c615093e087c014857c8033001c0008615093e1754501801904320f442be40298baa0f4200cca270c2a0b042ae85d503862d6410c81ef0afa131401083571ba22bb4636817104d600645924027974a214c2be4001804e15bc00382c10aba17540008649163200a40318335019a0fe456c80590ce5018e11780c91a3609d41398254805315bc2ae8bbb045e0b0458c846b0c9203242ea8019005209642d7849f00ba01640a88a2300c607c456c830c80c7127c5528c73083e0c32014c12d0dbd0066426812d0b5d00060138007093e00a40008019018e0c3200cc007004e18542b6856f0052000400c82c1023616ba00cc49f17c20b042e58019005e14541a081e7084601642d38ad9030a0a0200cc0c708c60b0400c85af018e04b403140c78b960b044e88c0f01c9018e02c805d0b960b040318307018e) (q (ReplayFast.packedGroup 6 0xaac012870f00860acc11882ab01920084379820b00e6041c0374019856608c40e682ab004a03242ed833504fe00640378161009101be41b8ab500622f543c9846507b2130200cc5db066a08c41558a3900320554024c10315b100be2ed81cd03c208c415580250e1e043402182db00ea01e41d1402b8bb607342b4857304620aac51c8025065600ac55a8075041500ae2b48049041e15b4064861b0bee0ddc01783d9006201d4015847702c20b0a017c44107d60da4177802f022e005c5a38258805b0ef438240098e5606bc004402b814a081c0d78254804b073411882ab00de00ac2ed8ccd074601e405d807b004a00b412a80f501de010c10581e10512086420f8c7d0de204ea021cce7008607dc20f407b94da2cec1bc8571041501e66668231055628e406485db03fa053450f8dc50b8e05bc056843680df009401682310192176c2b9856900f203cc038825900f60734155804900de082c0a68a1f15b22d2203dc23100f203cc12c8025005a01c42b4856d0ae62d8c50f81cd0bb6092410540798176191a03bc97b130225f203ac1a9034a094a039c1b3035901c61488293006101ae07180dd12ea346c4c440678fb63782032c55b08a60d6c6ed8d710c3204641914063847236fa02aca9105ad01162eb810c807f118430c85f30e6d002e3c8800b0f3500d62648035098d00e62298796806f185c6f6403588ae1e3c23087a108be119c20e4033998630aa014c0c903e22132011c09106a9007e2dc8584803b1764072401b80520c0200ac5d905a1004630b8488801f150c167400d8976054a004c1ed0e0d00162e8852280070024007800900e200144c1800d12e6035c4ef8d9b0222049c4c6895500fe01cc4ed895f09720d0c0014009800a260c0068973013a0024008895f002a276c56b89df084e0444093898d12aa073c32986571562190c35283c704f500560088009093e003400d80150012127c1e2800d12e6366c2018343068a277c1c083eb0d0a025450e845102650056008895f000a260c00689730732005400e89d7081e202200ec0110012127c00683af0037278c251899b13be025401f401588560022008c0090022278c25089db011a128c4cd800510be260c0068973013a035c0e78657085618bc6cd834300710046004842b0012006c4eb801f13b62b5c4ef8111011226340088399024e25540118015001200144c18039006e00d4173801c802302240028983001a36ec5d78011006625546cd8023006a00e60c780a301ea00c201acced1949008e0448009093e1c9200fc49f001a247418183431b35006e004849f001a0eec00d8ad7011a0cfc1f5811b13bd006e1dd80891b7631cc022891d13be00540868389193900560068d9a801300244eb832d001a25cc00a8005130602743534009801a25cc00a89df1b3600144c18c9d06d60e041c589db12aa0cdc004801b131a007c31c86b519760f2c4af83991995007e0028983001a25cc06b86c1085d006e04e8c97155a073a004c00d1b36277c64e838113b600244cd40158f2600144c1840f13ae00346cd8e0d1939000e1c0800307d500360da801f000a260c4cd801b131a005424f800d0182096c06689de802b266c00d898d13be00144c180d9025a255403d80370f262b5c03e80150dce1954329865708622ac4317825d18aa0dac0ea821508ca26d450e8571104e27944fd819c802b266c00f801b131a277c09689550f262b5c03e800513060364203840f13ae0ebc19f831f002a008c04b8d210ae20fac4e489e506d6068c268402380460b7c4e480bd0bf607b43da401f9336278c251800510be266c002898301b2007c373898d0037045c4ef400f801a266a002c0051336003c4f184a300350036041800d13b5006e01a8005001e278c3c984c707b6006a01ac00f13c600144cd84a30f2600d40078005098d00d624f80051336003c006849b01ce172c0658aef07ce2ad4178818f13aa0ccc654401b8936130c22b82610b8a2fc2006c91d010201ec03a89b512aa257c0e880868013020c19b801a800b06d44b98005001e015425f8035131a366c22f8461024e255400289db00fe027c006865d006e002407d400d801e278c00289db066e32744eb839b01c603b434d864b0c5a327c60380a305fe090461f4009801e0024203800513b60cdc4f184a1193a00e44eb86b306de0e6c03f800d00c6273c164809a80c70024071800f13c600144ed84a1080e08045f680230f562792006c0ed0ef636ec2f0800d090e1c2c067877d140227e41648a6f0eed00e64f189db13ae038c19b84a112be02c46624035801e001402a8111097d00160c18004801301540c180551a3625cc0718b7f04b62ff405581e9131a003c4f1891d13b612fc19b800912be00e403c83a100ce19043168127006a2554134827100d626ba004c00f00ca273c02a84bf13b6049c4aa807f00aa2dfc5fe800d1b760e6419b849f1a3625cc071800900460b644e48aa904e2064c4d7400997fa2dfc68d8973123a03b4031825b03d2263400789e303fe07ec4d78009031e0a7401a4009866e038c48e8331179602d44ea869f0012087467789d680cb2ff402a800d1b760e644ed8337093e346c4b980e3171e080401a8023010a2aa202ac00f13c600144ed84a10f2500fe6cd802106860e041f58c9d078500d64e48195033e) (ReplayFast.packedGroup 6 0x335439f8005004e17bc00382c51af22a6c5eb40279b021d82003c615006500160078cd50e7e020c00580050f461e4c1f7846d010a012c549822b04521c745328006800b020c0078cd50e7e002c3c9807b08c600143d1846d004e20bc01f800b0f261e8c03d8001006201bc29440318e421c7435c8a651af200c2013c46d19aa1cfc414815b004e20bc3af402799aa118c00080270016175415c89dd1352040424c403f857227740058027007e1262018c7e70fd235dc27040058e7e00041cb8031000a072403385c9103e14343ea400590621d7c1138004806300042d981c90f39003e04180311b06003a018c76f00620194029806f00c1014e3d18031801e1dbc1a783ef1a8a10cc36887190b8a000436484b5058a01fc39f400f801e12d43b78065001e1e8c2fc806109be317a007c0650ede0fbc000803108da2a0c31187230e7e003c286874d152601ac3ee40318e7e1dbc032800f07de174403d80750f321854001800b0a960fbc2e88001004e01ac58286b1010e00c43e787dd037a014a043c79d16721a3436e876080eb153c000882d0fc216ac0358831099e2ce42de868d16661b740ab87f300ea0a12042c46d1049020e013878e80f7109c0324079892e269a03ac4eb09de1454693406b8b5615540354035887e12a2013c075004e18541208079000205ec22e87310ec217bc58282d50069009e3d1802700f60afc3bc817b0002002c3c9807908e629dc38e8a0b00fe1c9c39a81370db21cdc07c845a80ff1cc45eb876080f70b3403d84670f4605ec0008079004e1cfc3bc87310d961d8203dc00b08ba0b34606817b00021e4c013845900f601f63bc87310ede04dc3b0407b8efa1ccc3cd874107ba1dc203cc07b00f201ba03dc2c508ba17ba03cc2b902f60b14682806e80ef14f41b3836519f22e4453183ff0211009e22e807706c2153c01381ca80ef1854063402782f601bc03280750f4603e422e8a0f02f61e1401385b70bfe1c745058af10ec101d6166873e80e71de45fa879c80df01643d1401d891a0072029c4cf0ac6014a035c1c9195e1402033c5c7039101960058792807f156c18440358fb61cfc5eb82270d1a19fc5ab87988017002c23086191bce1bb4033402f990e1eec28c400b9bbe18640058461099211840378619024a0d643b7812508c2002c03786190a9e36a4338400b8c3201cc00582b908c23334033400b800201cc1f18035086201bc00583db07c60f1401a806f005e1f943f8814f0fcd00be1ed83e3078a01cc01a806f05921cfc01f80650f621fdc2a28565005d019607b814f0f6500fe400872f026e203201ac0350572377a01ac0350fd601bc01a80010c32379c3c5873f0f6e00fc0ae850517fd00fe3fe873f0f6e208407b87ea806b186422a803500f2130a01ac47f08aa376c30c854f002a01d401f800100ca01bc24f80351b0a0fa42598077134a01ec574895712c601ac28d407b8c321154259854f1bb601dc4d283e708fe127c2068135159a0ed422287ad01ce32a40c7828b172e273203bc619023231f4206403588fe0194108861900de00d422a8ddb0a9e1864087812500ee103203cc619031a043c37b40779a5619c201fc0010c3211542f9872708aa18642f9817b0e6a186422a85f300ca00fc6eb81370e7101d603b80750002186422a85f302f61ccc3b180f70e8101de037879a80eb01943b840738c32379a037c6191bd1012e16480be809308bc3df89f9031602dc01e40478576000a021c475154d00ce3bc8c830f0900c63e98c830fa900be0de83510b9e2f5c14b87190e3a14ba016c02d08fe115c5f9802f008500b601884bd005a2b3425b8a0f08fe3444019857307ee2fcc0538d150c2e351c16b8180806311fc023803108fa11fc0ec84bb147500c6023847f005e00c2023c0471bc6351c16b4047809237fc22b804717e611fc68887050096042c037853d00e60fdc1068d2304361f1c0f288151a8e043c3ed8c5f1385011e23f804907ee370c0448ccb008d01ce30b860e80df2cc414a81af021e206a024c47f08f9010e23f8d11141e0fdc6ce841f0b0212fa019c47f07ee367420f858108f900c622b8a3a805f076424d401d8b86344400e402b80361e32013c4710f09003e0ad800e804b0ab408c82a8803308c46bf8231163e347415980090bb60a9c01a8019006610f424c825108a100660048715006a1e4a004c0031af6006400484b10c3605ec24b4009803215cc01280090c8e346c3958bc500ed002601383e907ce01c41f183db004a15a42b685731af6006411880c9163e3684130802b04b213ac1d181131b0a0022015c025004e0f8c25b83e907ce093c4b78d2708362b42013c019061900962b4856d1af608c406484bd0c3617dc091802704a900661188d7f0192009401580310566010c235827f106e2ad400c879317aa0f7c0174043806200ac11881cd055600940218647014a10da021cc1d053500c601585530462073415580250bb615cc1078d0916322eac0b482f70122044c0188335170a0952015c231039a0aac51c80250192176c01583e907be0f940218569041e186c2fb844109320bcc1b4841f07f209bc3874043839a00ac04a83e907be0f94159823105561e4c083802f893211943ef402b804a08c40158019005e010c12983a31a5206dc18a4043805600640178231039a)))) (q (q (ReplayFast.packedGroup 6 0x1062eb8256807710c424c89f680170734005403381920122016c2d314a9005e00b80248047179452386d4801b00344e2401f8046007c003802d0a6629146f68a330ef227dc23c84750ee2378c3b3402d805a008c433876e805b049400140238006048400385e90e261aac4ba8b2908ce12fc1e2840319ad007e09e8213003e1dbc2f487170c4a0b94162803b002d007e00183e3012605140928867071e056442b401b8252017a00bc0150f461e14227878f002e015c38e86210bd217943b78b9d0e61005e3c2844f0f1e115c2ec8b6f06c2350c3b0805901f236cc70487310f5e1e6200ac00f0f45004e0288a68800f00943c780070ede154401983e314d635bc2d680150f461e145d78b0d0ef2015c390871d0dd21884565879917d61e7427a87ff0616065c19d842912c22e344f640078f1e004c00187a3004a151c1b585d9000e1de41a68565002e1d8402c807d0bfa154c0dc821910b60f841958a7300aa1e7200bc565004a351c3c2804108f5004e01b87511c3601443b0803b058a121c3c286ff0049003e00d8013005a003c00b85e30d321c2c3a386c71402177c16588350b7229643ab87390a4a1204692401787821d2c3b985b90aca007c5e18b0f0e5a016c3ad400f8036004c016800f002e29440364017801e004c00b85b5099e17e42e783ef0bc61c4438586fd1402088c5378687058a317c0e682ad01f22d040828744801f003c00d401780261d3c41a873d17861d7c08283ab0ed9004e009801b0356008c3ce40138026013400b86990eed005e00986991aca005a011c0230ec201d4162823716ce1cc42f2870b0d8e352c1cc8017002615341268284809b004c34c84f1086201345bc80f900dd005e3bc80170bc61c2c50082c914de006c0d5879c809b1a643ab8777004716d40704017803606ac011875d002e178a011c761003606ac56580178e16280400b82c5046e12142e583db00462b6c5b982ad168635b200bca6f0f39004e3c7806300d2119c2e5801b0bb229ac1fb8d0d08ae162c4ff866717e614cc01180710196004c039801709da059c03e401794820262009c53d0026005c68984e5009901ce1fb85d90cce139458540718b961082034c78f0036115c5f980f90d161d82031c01b1a8e1e3a02dc5471b1e1da200dc5f90f26006c2ed805b0bc61c4c38586b9140201c412d85cb046e01cc03c8069005629bc1628b67039a2de45a7873101fe1cec1288769018a1e2c2a6830f1616061403181630df101a6549806880f31e4c00d85e30e161b1c038846d1a96189a039c25b064e2a4c03486ef02fe1802038c79300b61e3c2f1870b140211b40fc875080db1e34343874a80b7006c5d6879307ee178c3858a010ea20b2c0fc86871bb2119c039401b94a21e4c2fc806d00b601c400d8a790bc61c2c50c844b0eb61a643ab40718bf2317c294878e80db1e4c02c8a6f1bb2178c3858a190ef20fdc2458a0917ea03e43af806d15e21d3c095873c80b701c402d878d00eb29c42f1407188da364c2c1871d177d01be2f1870b0d8e1dcc6928b4106960c943b2406b8e2e178a007c3db001d019e11785d70192184c13e80a90505012e2f287130e221c2c33d867f1432012c5eb406585421c741528a97140901860288b5480a7009401d805317f6178c38586c70f261de46bc878e80a70c3401dc5d70c2e014c37686110c1a119c241803b07c201843c78779004a12b439440618c2e1bb430880cd13cd0176028861714d10146169803b8076014c30b849f0b8a170c2ce8d7f16ee035402e80510232362408781150fb6036c4ae89930a362542028cccb15d608d201dc793007617143a8403b85a617142e1859d00ca018430880510b8216742eb81cd1afe2ddc5b4810f101e083c561803a80cb03545bb406180c218242ce8b6880c318142e2806105620e946f040618b3a35fa02ec5c50b3a361c14a40538c2e1f02028c5c30f09012e0de854900a22b1201fc225048d00f63bf8078807700ec4308986807721844f74039805e000a000c0010c0d00be000861a805300042324023800216c200cc0f1023e2a645d5400980020aec01c81650aa608bc01185db038e2c8c00482ab0296186c17b8395003219bc014402380020aec01c816b0aa608bc30d803b0046213468d8dd50432304c42d803d068e00ba01ec597065609e2011c0010072186c15d82930b5e304c011885a8077000401c861b0576154c2e4803b052600f441985130f8615d201ec0010076186c2a9857b10ba01c404885ae807708bc4268d1b1a7100e615d817305aa00f42e28613055e175c064864904ea28d4127803903c601740a88c73085900e62a980c9007204ec099843b063100e60b58bd51532051c0448ce101be13ec1df80af092a10ec09c4031884e1e4c39f83ed0072185c0188483162a179c1f687dd099e16ec33c85471bd61f42018c2270b9a36343eb85e30e221c2c5c386c70fba355c01887d280731cfc11383ed1b1a1f842db87430a5500de2e28e1a806700e412f40318c2e2fa2013c025006e378c30b87850ede17a43888031162a182c013879d0b8a1d846ac822d0ea100c6233848307e21e3a013c6171515009600087a0801f00ec536831d090a061a005c55104960b4c012400788ae374a002c3db0c2e216a000c00500021cc2002c08300161e4c007807b08c6) (ReplayFast.packedGroup 5 0x914170813d02ae0664109855f003e1dbc00e8d4c803f02cc07c804f005204d200ec081079219f200dc0250bc61c4433f87130d561cc439d8287142e04fc01f824505c2020404f81570332084c31a80fd0abe19743b4862d07920dca00ac7db05c2084c0138792802700543a8400580221cc401280130036178c38586c7003a1d2c00f87491aae1de4002838c803f004c00e874b07de009400887310036178c38586c70e261aac35c85d71bc61e4c1d687790aa6070c12b82670a3e0d2c3b7874d05762b9200ec0110e62004c00d801f0e92170c00e80350081007e1c68431003617e4021401b8026004439880250ea6003c3a485b7089e1d2c2a98025184615940e18048802700945e187a300221cc400d80130bae147c3c980250f1e1e6470f8d8b0edd006e00887310c2e011a009c015004a08b416382a301f229fc0094015804a2f0c3d14013804a36343c240118026004400a8024802300441864013804a354c3a8801303aa175c00082d50065004e39f81d5004a1794025815b0e1628645eb801b002635943cc401b858a0a7c0128053191a00c43c24011802e185c012854903aa378c00380030036007c008877900462c542338aa6804700943988d53037a1794389870b0a920f5c011879f1a7e010e6ba80068047185c00385350dda1d3a000c013004a1cc42a4879d0e7e01443b0883f0f46000430b8de3000e000c3c2801b003e0044021877880030094398879d00261cfc0288761107e1e8c3c980010a4a158c3bc80550ea234d4248848f0f0a008c3c740558e62354c0124001804a1cc43ce80130e7e01443b0883f0f46015400085e50e16286436e8d4e80031e4c012873100a21d8441f87a30bae06f426785490b9a000430280570f1e01ac6c987190bca1b9436e87130ea21b1429a86a100ce0d2c3bc876f02ee32341ea82510f0a080c2dd84f7077d015e012883f0f4612345f040558e621e74009873f00a21d84012883f0f4601ac38c86dd1c2901460288d89056200e2028c05d002d004e3ce805500b21d84009861700aa01643b0801300ae009439885e50e161b1c38987930002014470e877880a31d8423386af004a01443c78419091a2c843c283a70edd01462a48cff00a214d202cc05500ae009439885e50e1615240de822700b2124424687791a7e1e3a02cc0250e6217943888d590f09015e01287310bca1c2c50c80610ec22f5c6a982c508de1d4202ac0250e6217943858a19140215243d18017166e29cc54987930ec20b1423381d3169501461a881bf03760fd41f98424809b070c2ec8257041a0d242a983d10af22ebc31980770c7a3702024c2650ef1)) (q (ReplayFast.packedGroup 4 0x140288760800b001c0028016800f00140178006800b0014004878e800b0fbc00280110e62119c01285d7038a0d2c12b40059a6a0012003c0050dda1e8c0088731001e009400386990d261de2007c0050012004c00c87930f22005400780110e622d2c0e189f70076154c10c836c80331e4c01282c90b061cec1138065159216d40154015928a003e01280030f26004408e8131025e04a400788871162233400a8850801f00940018129025e04c4004811d0f2600440078469092e00f44c7895912ee00560a0809f0c6a160c3d1400f8f2600240088731004a00a42f1800f0e161e441f786c7075a099c3bc40138006004415d87308013001400887310012171416a82190099002600480170f25002600480110e62154c01281c304ca1de43d182c908e60192004c00500221cc400987930e7e154c117812b0576002412c8039017217140b983fd01a2011400c8035088620f2009c005006e005a002c011004a00143a882c7045a178c15187110e1619fc00984310e7e286452581c116be1a5c1638287142e00fc12282e10102027c0cc80fd042e1982009c02500261d445af8697058e001400a80050e7e1d440128011000a0b1c5af8697045a0a8c2f1870b1432292c0dc85210a5a070400d849f0e2219fc38986ab0e620a1c50b813f007e) (q (ReplayFast.packedGroup 2 0x1415a8003001a00e2004c0050002106c10c806105a600b41dc80528003001400380250e621794388870b0cfe280439f8001001210043a88225048a2d5c0ab87990a9a144465f84ed050a16342ca8313004213fc27e8d37011e364464e8a5f0f4607f4005837d01fe0e4a004c00102fe00160028760800f) (ReplayFast.packedGroup 1 0x1c39f8001000a000c00482b5002e00e2004c005046e352400040038012100400382950002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18588 : (runProg 6 (evenMask 217) (s18588,get4 s18588 0) p18588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h44 h46 h58 h60 h64 h78 h79 h87 h96 h106 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u108 := (R u44 Z2242 44)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u87 Z2836 87) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4109 u15 15) u60 60) u79 79) u124 124)
  have u66 := (R (R (R (R Z4110 u15 15) u60 60) u79 79) u124 124)
  have u3 := (R (R (R (R Z4111 u15 15) u60 60) u79 79) u124 124)
  have u67 := (R (R (R (R Z4112 u15 15) u60 60) u79 79) u124 124)
  have u42 := (R (R (R (R (R Z5018 u15 15) u60 60) u79 79) u106 106) u124 124)
  have good : Claims4 f s18588 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5695 u60 60) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u87 Z1163 87),(R Z2131 u106 106),(R Z3235 u64 64)⟩,⟨⟨(R u4 Z351 4),Z6158,(R u4 Z351 4),(R u4 Z351 4)⟩,Z1391,Z2429,Z3568⟩,⟨⟨(R u78 Z632 78),(R Z6492 u64 64),(R u78 Z632 78),(R u78 Z632 78)⟩,(R Z1761 u66 66),(R Z2662 u119 119),Z3841⟩,⟨⟨(R u87 Z944 87),(R Z7238 u30 30),(R u87 Z944 87),(R u87 Z944 87)⟩,Z1961,(R u57 Z2920 57),(R (R Z5022 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z5825 u60 60) u124 124),(R u4 Z155 4),(R u4 Z155 4)⟩,(R u120 Z1224 120),(R Z2238 u108 108),Z3331⟩,⟨⟨(R u1 Z398 1),Z6246,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1469 u30 30),(R u44 Z2459 44),Z3645⟩,⟨⟨(R u78 Z690 78),Z6578,(R u78 Z690 78),(R u78 Z690 78)⟩,(R Z1814 u67 67),(R u53 Z2725 53),Z3884⟩,⟨⟨(R u4 Z989 4),(R Z7478 u64 64),(R u4 Z989 4),(R u4 Z989 4)⟩,Z1986,(R u121 Z2941 121),(R (R (R (R Z5054 u15 15) u60 60) u79 79) u124 124)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5982,(R u65 Z208 65),(R u65 Z208 65)⟩,Z1288,Z2330,Z3385⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z6322,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,(R u78 Z1546 78),(R Z2502 u108 108),Z3727⟩,⟨⟨(R u32 Z778 32),(R Z6694 u46 46),(R u32 Z778 32),(R u32 Z778 32)⟩,(R u68 Z1854 68),(R u53 Z2758 53),(R (R Z4951 u15 15) u79 79)⟩,⟨⟨(R u53 Z1043 53),(R Z7686 u64 64),(R u53 Z1043 53),(R u53 Z1043 53)⟩,(R Z2027 u119 119),(R u121 Z3036 121),(R (R Z5337 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z277 u66 66),(R Z6086 u46 46),(R Z277 u66 66),(R Z277 u66 66)⟩,Z1349,(R u78 Z2390 78),Z3447⟩,⟨⟨(R u4 Z560 4),Z6394,(R u4 Z560 4),(R u4 Z560 4)⟩,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z2582 u58 58),Z3782⟩,⟨⟨Z892,(R Z7021 u64 64),Z892,Z892⟩,(R u117 Z1911 117),(R u53 Z2817 53),(R (R (R (R Z4976 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨Z1113,(R Z7766 u30 30),Z1113,Z1113⟩,(R u120 Z2068 120),(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R Z5507 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5729 u60 60) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R u87 Z1177 87) u119 119),(R u44 Z2194 44),Z3256⟩,⟨⟨(R u68 Z365 68),Z6174,(R u68 Z365 68),(R u68 Z365 68)⟩,(R u32 Z1400 32),Z2435,Z3589⟩,⟨⟨(R Z651 u79 79),(R Z6518 u46 46),(R Z651 u79 79),(R Z651 u79 79)⟩,Z1765,(R Z2689 u56 56),Z3868⟩,⟨⟨Z958,(R (R Z7289 u46 46) u64 64),Z958,Z958⟩,Z1967,(R u57 Z2928 57),(R (R Z5029 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5854 u60 60) u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,(R u57 Z1244 57),(R u44 (R u42 Z2246 42) 44),Z3351⟩,⟨⟨(R u65 Z427 65),Z6266,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1495,(R (R Z2478 u46 46) u64 64),Z3671⟩,⟨⟨(R u78 Z694 78),Z6618,(R u78 Z694 78),(R u78 Z694 78)⟩,(R u4 Z1822 4),(R u53 Z2731 53),(R (R Z4906 u15 15) u79 79)⟩,⟨⟨(R u68 Z1004 68),(R (R Z7527 u30 30) u46 46),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2004,(R u121 Z2945 121),Z5080⟩⟩,⟨⟨⟨(R u65 Z218 65),Z6006,(R u65 Z218 65),(R u65 Z218 65)⟩,Z1325,Z2342,Z3413⟩,⟨⟨Z523,Z6342,Z523,Z523⟩,(R u32 Z1557 32),(R Z2506 u108 108),Z3735⟩,⟨⟨Z811,(R Z6706 u64 64),Z811,Z811⟩,(R Z1865 u108 108),(R u53 Z2762 53),(R (R Z4957 u15 15) u79 79)⟩,⟨⟨(R u117 Z1059 117),(R (R Z7696 u30 30) u64 64),(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2041,(R u121 Z3040 121),(R (R Z5400 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z306 u3 3) u15 15) u23 23),Z6106,(R (R (R Z306 u3 3) u15 15) u23 23),(R (R (R Z306 u3 3) u15 15) u23 23)⟩,Z1370,Z2402,Z3472⟩,⟨⟨(R u44 (R u4 Z566 4) 44),(R Z6410 u30 30),(R u44 (R u4 Z566 4) 44),(R u44 (R u4 Z566 4) 44)⟩,(R u1 Z1663 1),Z2607,Z3789⟩,⟨⟨Z901,Z7071,Z901,Z901⟩,Z1919,(R u120 Z2899 120),(R (R Z4994 u15 15) u79 79)⟩,⟨⟨Z1119,(R Z7802 u64 64),Z1119,Z1119⟩,(R u120 Z2076 120),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64),(R (R Z5556 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5750 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R u87 Z1181 87) u119 119),Z2207,(R Z3261 u119 119)⟩,⟨⟨(R u68 Z373 68),Z6202,(R u68 Z373 68),(R u68 Z373 68)⟩,Z1422,Z2444,Z3595⟩,⟨⟨(R u78 Z682 78),(R Z6538 u30 30),(R u78 Z682 78),(R u78 Z682 78)⟩,(R Z1789 u3 3),(R u120 Z2693 120),Z3876⟩,⟨⟨(R u4 Z973 4),(R Z7433 u64 64),(R u4 Z973 4),(R u4 Z973 4)⟩,Z1973,(R u121 Z2932 121),(R (R Z5035 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R Z5867 u60 60) u124 124),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,(R u121 Z1268 121),Z2295,Z3357⟩,⟨⟨Z436,(R Z6292 u64 64),Z436,Z436⟩,(R u78 Z1532 78),Z2488,Z3689⟩,⟨⟨(R u78 Z698 78),(R Z6638 u46 46),(R u78 Z698 78),(R u78 Z698 78)⟩,(R u4 Z1831 4),(R u117 Z2738 117),(R (R (R (R Z4918 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨(R u68 Z1012 68),(R Z7642 u64 64),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2010,(R (R Z2998 u106 106) u124 124),(R (R Z5135 u60 60) u124 124)⟩⟩,⟨⟨⟨Z244,(R Z6028 u64 64),Z244,Z244⟩,Z1331,Z2347,Z3422⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z6354,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,Z1592,(R u57 (R u53 Z2524 53) 57),Z3741⟩,⟨⟨(R u65 Z845 65),(R Z6838 u64 64),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u53 Z1885 53),(R u120 (R u117 Z2782 117) 120),(R (R (R (R Z4963 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨(R u117 Z1067 117),(R (R Z7744 u30 30) u46 46),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R Z2056 u56 56),(R u57 (R u53 Z3122 53) 57),(R (R Z5451 u60 60) u124 124)⟩⟩,⟨⟨⟨Z334,Z6122,Z334,Z334⟩,Z1375,Z2407,Z3498⟩,⟨⟨(R u68 Z583 68),Z6442,(R u68 Z583 68),(R u68 Z583 68)⟩,(R u65 Z1694 65),Z2613,Z3806⟩,⟨⟨(R Z914 u66 66),(R Z7134 u30 30),(R Z914 u66 66),(R Z914 u66 66)⟩,(R Z1945 u46 46),(R u120 Z2904 120),(R (R Z5001 u15 15) u79 79)⟩,⟨⟨Z1125,(R Z7837 u46 46),Z1125,Z1125⟩,(R u57 Z2095 57),Z3206,(R (R Z5574 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z5804 u60 60) u124 124),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,(R u120 (R u87 Z1212 87) 120),Z2234,(R u120 Z3304 120)⟩,⟨⟨Z384,Z6222,Z384,Z384⟩,(R Z1444 u124 124),(R Z2451 u79 79),Z3619⟩,⟨⟨(R u78 Z686 78),(R Z6562 u30 30),(R u78 Z686 78),(R u78 Z686 78)⟩,Z1803,(R Z2716 u124 124),Z3880⟩,⟨⟨(R u4 Z982 4),(R Z7450 u30 30),(R u4 Z982 4),(R u4 Z982 4)⟩,Z1977,(R u121 Z2936 121),(R (R (R (R Z5044 u15 15) u60 60) u79 79) u124 124)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5966,(R u1 Z186 1),(R u1 Z186 1)⟩,(R u121 Z1276 121),(R Z2320 u46 46),Z3375⟩,⟨⟨(R u78 Z472 78),Z6306,(R u78 Z472 78),(R u78 Z472 78)⟩,(R u78 Z1536 78),Z2495,Z3696⟩,⟨⟨(R u78 Z703 78),Z6662,(R u78 Z703 78),(R u78 Z703 78)⟩,(R u4 Z1837 4),(R u117 Z2748 117),(R (R Z4941 u15 15) u79 79)⟩,⟨⟨Z1023,(R Z7666 u64 64),Z1023,Z1023⟩,Z2018,(R u57 Z3012 57),(R (R Z5175 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u78 Z262 78),Z6058,(R u78 Z262 78),(R u78 Z262 78)⟩,Z1339,Z2382,Z3430⟩,⟨⟨(R u4 Z551 4),Z6374,(R u4 Z551 4),(R u4 Z551 4)⟩,(R u32 Z1611 32),(R u121 (R u117 Z2551 117) 121),Z3763⟩,⟨⟨Z879,(R Z6882 u64 64),Z879,Z879⟩,(R u117 Z1903 117),(R u117 Z2786 117),(R (R Z4970 u15 15) u79 79)⟩,⟨⟨Z1088,(R Z7756 u30 30),Z1088,Z1088⟩,(R u120 Z2062 120),(R u121 (R u117 Z3148 117) 121),(R (R Z5491 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z341 4),Z6138,(R u4 Z341 4),(R u4 Z341 4)⟩,Z1385,Z2415,Z3530⟩,⟨⟨Z599,(R Z6478 u46 46),Z599,Z599⟩,Z1706,Z2648,Z3833⟩,⟨⟨(R (R Z938 u3 3) u23 23),Z7191,(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,Z1952,(R u120 (R Z2908 u119 119) 120),(R (R (R (R Z5009 u15 15) u60 60) u79 79) u124 124)⟩,⟨(R u87 Z1156 87),(R u121 Z2123 121),Z3211,Z5675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5706 u60 60) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u87 Z1167 87),(R u44 (R u42 Z2151 42) 44),Z3237⟩,⟨⟨(R u4 Z352 4),Z6162,(R u4 Z352 4),(R u4 Z352 4)⟩,Z1393,Z2430,Z3570⟩,⟨⟨(R u78 Z633 78),(R Z6494 u30 30),(R u78 Z633 78),(R u78 Z633 78)⟩,(R (R Z1762 u66 66) u106 106),(R Z2665 u119 119),Z3854⟩,⟨⟨(R u87 Z948 87),(R (R Z7256 u30 30) u64 64),(R u87 Z948 87),(R u87 Z948 87)⟩,Z1963,(R u57 Z2921 57),(R (R Z5023 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z5829 u60 60) u124 124),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,Z1235,(R Z2239 u108 108),Z3337⟩,⟨⟨(R u65 Z415 65),Z6250,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1470 u30 30),(R u44 Z2461 44),Z3647⟩,⟨⟨(R u78 Z691 78),Z6602,(R u78 Z691 78),(R u78 Z691 78)⟩,(R Z1815 u67 67),(R u53 Z2726 53),Z3885⟩,⟨⟨(R u4 Z990 4),(R Z7483 u46 46),(R u4 Z990 4),(R u4 Z990 4)⟩,Z1995,(R u121 Z2942 121),(R (R (R (R Z5055 u15 15) u60 60) u79 79) u124 124)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5990 u30 30),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1302,Z2332,Z3386⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z6326,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,(R Z1548 u96 96),(R Z2503 u108 108),Z3729⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z6698 u46 46) u64 64),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,(R u68 Z1857 68),(R u53 Z2759 53),(R (R Z4952 u15 15) u79 79)⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),(R Z7688 u30 30),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,(R Z2029 u119 119),(R u121 Z3037 121),Z5368⟩⟩,⟨⟨⟨Z281,Z6094,Z281,Z281⟩,Z1350,(R u78 Z2394 78),Z3469⟩,⟨⟨(R u44 (R u4 Z561 4) 44),(R Z6398 u64 64),(R u44 (R u4 Z561 4) 44),(R u44 (R u4 Z561 4) 44)⟩,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z2585 u58 58),Z3783⟩,⟨⟨Z894,(R (R Z7033 u46 46) u64 64),Z894,Z894⟩,(R u117 Z1913 117),(R u53 Z2818 53),(R (R Z4978 u15 15) u79 79)⟩,⟨⟨Z1114,(R (R Z7767 u30 30) u64 64),Z1114,Z1114⟩,(R u120 Z2070 120),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64),Z5508⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z5730,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R (R u87 Z1178 87) u119 119),(R u44 Z2195 44),(R Z3258 u119 119)⟩,⟨⟨(R u68 Z366 68),Z6178,(R u68 Z366 68),(R u68 Z366 68)⟩,(R u32 Z1405 32),Z2438,Z3591⟩,⟨⟨(R u78 Z679 78),Z6526,(R u78 Z679 78),(R u78 Z679 78)⟩,Z1782,(R Z2690 u60 60),Z3873⟩,⟨⟨(R u87 Z961 87),(R Z7342 u64 64),(R u87 Z961 87),(R u87 Z961 87)⟩,Z1968,(R (R u57 Z2929 57) u58 58),(R (R Z5030 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5860 u60 60) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u57 Z1245 57),(R u44 (R u42 Z2253 42) 44),Z3352⟩,⟨⟨(R u65 Z428 65),Z6270,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1498,Z2482,Z3675⟩,⟨⟨(R u78 Z695 78),Z6622,(R u78 Z695 78),(R u78 Z695 78)⟩,(R u4 Z1825 4),(R u53 Z2732 53),(R (R Z4907 u15 15) u79 79)⟩,⟨⟨(R u68 Z1006 68),(R Z7528 u30 30),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2005,(R u121 Z2977 121),Z5081⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z6014 u46 46),(R u65 Z219 65),(R u65 Z219 65)⟩,Z1326,Z2344,Z3415⟩,⟨⟨Z529,(R Z6346 u64 64),Z529,Z529⟩,(R u32 Z1560 32),Z2507,Z3737⟩,⟨⟨(R u1 Z814 1),(R Z6710 u64 64),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1871,(R u53 Z2763 53),(R (R Z4958 u15 15) u79 79)⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),(R Z7704 u64 64),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,Z2052,(R u121 Z3041 121),(R (R Z5416 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u87 Z317 87),Z6110,(R u87 Z317 87),(R u87 Z317 87)⟩,Z1372,Z2403,Z3475⟩,⟨⟨(R u68 Z574 68),Z6418,(R u68 Z574 68),(R u68 Z574 68)⟩,Z1680,Z2608,Z3799⟩,⟨⟨Z908,(R Z7117 u64 64),Z908,Z908⟩,Z1924,(R u120 Z2901 120),(R (R Z4996 u15 15) u79 79)⟩,⟨⟨Z1121,(R (R Z7814 u46 46) u64 64),Z1121,Z1121⟩,Z2078,Z3196,(R (R Z5563 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5751 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1182,Z2228,(R Z3263 u119 119)⟩,⟨⟨(R u68 Z377 68),Z6206,(R u68 Z377 68),(R u68 Z377 68)⟩,Z1423,Z2448,Z3596⟩,⟨⟨(R u78 Z683 78),(R Z6546 u30 30),(R u78 Z683 78),(R u78 Z683 78)⟩,Z1797,(R u120 Z2698 120),Z3877⟩,⟨⟨(R u4 Z976 4),(R Z7443 u64 64),(R u4 Z976 4),(R u4 Z976 4)⟩,Z1974,(R u121 Z2933 121),(R (R (R (R Z5039 u15 15) u60 60) u79 79) u124 124)⟩⟩,⟨⟨⟨Z175,Z5923,Z175,Z175⟩,(R u121 Z1270 121),(R Z2316 u46 46),Z3359⟩,⟨⟨Z440,Z6294,Z440,Z440⟩,Z1533,Z2489,Z3690⟩,⟨⟨(R u78 Z699 78),Z6642,(R u78 Z699 78),(R u78 Z699 78)⟩,(R u44 (R u4 Z1833 4) 44),(R u117 Z2740 117),(R (R Z4920 u15 15) u79 79)⟩,⟨⟨(R u68 Z1013 68),(R Z7649 u30 30),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2012,Z2999,(R (R Z5145 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z6042,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,Z1336,Z2376,Z3424⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z6362 u30 30),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,(R u87 Z1594 87),(R u121 (R u117 Z2538 117) 121),Z3750⟩,⟨⟨(R u65 Z851 65),(R Z6845 u30 30),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u53 Z1888 53),(R u120 (R u117 Z2783 117) 120),(R (R Z4965 u15 15) u79 79)⟩,⟨⟨(R u117 Z1069 117),(R Z7745 u30 30),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2058,(R u57 (R u53 Z3123 53) 57),(R (R Z5461 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z335 4),Z6126,(R u4 Z335 4),(R u4 Z335 4)⟩,Z1377,Z2409,Z3500⟩,⟨⟨(R u68 Z586 68),(R Z6454 u30 30),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u65 Z1698 65),Z2623,Z3809⟩,⟨⟨(R Z915 u66 66),(R (R Z7136 u30 30) u64 64),(R Z915 u66 66),(R Z915 u66 66)⟩,(R Z1948 u46 46),(R u120 Z2905 120),(R (R Z5004 u15 15) u79 79)⟩,⟨⟨Z1126,(R (R Z7839 u46 46) u64 64),Z1126,Z1126⟩,(R u57 Z2100 57),Z3207,(R (R Z5585 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),(R (R Z5808 u60 60) u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,(R u120 (R u87 Z1215 87) 120),Z2235,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨Z387,Z6226,Z387,Z387⟩,(R (R Z1445 u96 96) u124 124),(R Z2452 u79 79),Z3620⟩,⟨⟨(R u78 Z687 78),(R (R Z6566 u30 30) u64 64),(R u78 Z687 78),(R u78 Z687 78)⟩,Z1805,(R u53 Z2721 53),Z3881⟩,⟨⟨(R u4 Z984 4),(R (R Z7452 u30 30) u64 64),(R u4 Z984 4),(R u4 Z984 4)⟩,Z1982,(R u121 Z2937 121),(R (R Z5046 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5970,(R u65 Z202 65),(R u65 Z202 65)⟩,(R u121 Z1277 121),Z2322,Z3376⟩,⟨⟨(R u78 Z478 78),(R Z6310 u30 30),(R u78 Z478 78),(R u78 Z478 78)⟩,(R u78 Z1543 78),Z2496,Z3710⟩,⟨⟨(R u78 Z704 78),Z6666,(R u78 Z704 78),(R u78 Z704 78)⟩,(R u44 (R u4 Z1838 4) 44),(R u117 Z2749 117),(R (R Z4944 u15 15) u79 79)⟩,⟨⟨(R u53 Z1030 53),(R Z7672 u64 64),(R u53 Z1030 53),(R u53 Z1030 53)⟩,Z2021,(R u57 Z3013 57),(R (R Z5190 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u78 Z263 78),Z6070,(R u78 Z263 78),(R u78 Z263 78)⟩,Z1341,(R u78 Z2383 78),Z3441⟩,⟨⟨(R u4 Z554 4),Z6378,(R u4 Z554 4),(R u4 Z554 4)⟩,(R u32 Z1612 32),Z2560,Z3775⟩,⟨⟨Z882,(R Z6981 u64 64),Z882,Z882⟩,(R u117 Z1905 117),(R u117 Z2787 117),(R (R Z4971 u15 15) u79 79)⟩,⟨⟨(R Z1098 u30 30),(R (R Z7758 u30 30) u64 64),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u120 Z2064 120),(R u121 (R u117 Z3149 117) 121),(R (R Z5496 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z345 4),Z6142,(R u4 Z345 4),(R u4 Z345 4)⟩,Z1386,Z2418,Z3531⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z6486,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,Z1712,Z2649,Z3835⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R Z7192 u30 30),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,Z1954,(R u120 (R Z2909 u119 119) 120),(R (R Z5010 u15 15) u79 79)⟩,⟨(R u87 Z1158 87),(R u121 Z2125 121),(R Z3232 u64 64),(R (R Z5677 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5722 u60 60) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u87 Z1169 87),(R (R (R u42 Z2161 42) u46 46) u58 58),Z3243⟩,⟨⟨(R u4 Z353 4),(R Z6166 u64 64),(R u4 Z353 4),(R u4 Z353 4)⟩,Z1394,Z2432,Z3581⟩,⟨⟨(R u78 Z634 78),Z6502,(R u78 Z634 78),(R u78 Z634 78)⟩,(R (R Z1763 u66 66) u106 106),Z2666,Z3861⟩,⟨⟨(R u87 Z954 87),(R Z7274 u46 46),(R u87 Z954 87),(R u87 Z954 87)⟩,Z1965,(R u57 Z2922 57),(R (R (R (R Z5026 u15 15) u60 60) u79 79) u124 124)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5844 u60 60) u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,(R u57 Z1239 57),(R Z2240 u108 108),Z3339⟩,⟨⟨(R u65 Z418 65),(R Z6254 u30 30),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1471 u30 30),Z2463,Z3649⟩,⟨⟨(R u78 Z692 78),Z6606,(R u78 Z692 78),(R u78 Z692 78)⟩,(R Z1817 u67 67),(R u53 Z2728 53),Z3886⟩,⟨⟨(R u68 Z999 68),(R (R Z7485 u46 46) u64 64),(R u68 Z999 68),(R u68 Z999 68)⟩,Z1996,(R u121 Z2943 121),(R (R Z5056 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5998,(R u65 Z213 65),(R u65 Z213 65)⟩,(R (R Z1310 u30 30) u58 58),Z2334,Z3390⟩,⟨⟨(R Z517 u3 3),(R Z6334 u46 46),(R Z517 u3 3),(R Z517 u3 3)⟩,Z1553,Z2504,Z3732⟩,⟨⟨(R u78 Z797 78),(R (R Z6700 u46 46) u64 64),(R u78 Z797 78),(R u78 Z797 78)⟩,(R u68 Z1860 68),(R u53 Z2760 53),(R (R Z4954 u15 15) u79 79)⟩,⟨⟨(R u117 Z1056 117),(R (R Z7693 u30 30) u46 46),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2030,(R u121 Z3038 121),(R (R Z5370 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z302 u3 3) u15 15) u23 23),(R Z6098 u64 64),(R (R (R Z302 u3 3) u15 15) u23 23),(R (R (R Z302 u3 3) u15 15) u23 23)⟩,Z1358,(R Z2395 u106 106),Z3470⟩,⟨⟨(R u4 Z563 4),Z6402,(R u4 Z563 4),(R u4 Z563 4)⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2601,Z3786⟩,⟨⟨Z895,Z7038,Z895,Z895⟩,(R u117 Z1914 117),(R u53 Z2820 53),(R (R Z4991 u15 15) u79 79)⟩,⟨⟨Z1115,(R (R Z7768 u30 30) u64 64),Z1115,Z1115⟩,(R u120 Z2072 120),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z5529 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5740 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R u87 Z1179 87) u119 119),(R u44 Z2196 44),(R Z3259 u119 119)⟩,⟨⟨(R u68 Z367 68),Z6182,(R u68 Z367 68),(R u68 Z367 68)⟩,(R u32 Z1406 32),Z2439,Z3593⟩,⟨⟨(R u78 Z680 78),(R Z6530 u64 64),(R u78 Z680 78),(R u78 Z680 78)⟩,(R Z1787 u3 3),(R (R Z2691 u56 56) u60 60),Z3874⟩,⟨⟨(R Z967 u67 67),(R (R Z7361 u30 30) u64 64),(R Z967 u67 67),(R Z967 u67 67)⟩,Z1971,(R u121 Z2930 121),(R (R Z5031 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5861 u60 60) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,(R u57 Z1248 57),(R u44 (R u42 Z2255 42) 44),Z3353⟩,⟨⟨(R u65 Z430 65),(R Z6278 u46 46),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1499,Z2483,Z3677⟩,⟨⟨(R u78 Z696 78),(R Z6626 u64 64),(R u78 Z696 78),(R u78 Z696 78)⟩,(R u44 (R u4 Z1827 4) 44),(R u53 Z2735 53),(R (R Z4913 u15 15) u79 79)⟩,⟨⟨(R u68 Z1008 68),(R (R Z7530 u30 30) u64 64),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2007,(R u121 Z2979 121),Z5087⟩⟩,⟨⟨⟨Z225,Z6022,Z225,Z225⟩,Z1327,Z2345,Z3417⟩,⟨⟨Z535,(R Z6348 u64 64),Z535,Z535⟩,Z1566,(R u57 (R u53 Z2512 53) 57),Z3738⟩,⟨⟨(R u65 Z840 65),(R Z6730 u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u53 Z1874 53),(R u120 (R u117 Z2780 117) 120),(R (R Z4960 u15 15) u79 79)⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),(R (R Z7729 u46 46) u64 64),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,(R Z2053 u56 56),(R u57 (R u53 Z3110 53) 57),Z5419⟩⟩,⟨⟨⟨(R u87 Z323 87),Z6114,(R u87 Z323 87),(R u87 Z323 87)⟩,Z1373,Z2404,Z3489⟩,⟨⟨(R u68 Z577 68),Z6426,(R u68 Z577 68),(R u68 Z577 68)⟩,(R u65 Z1689 65),Z2609,Z3801⟩,⟨⟨(R Z911 u66 66),(R Z7128 u30 30),(R Z911 u66 66),(R Z911 u66 66)⟩,Z1937,(R u120 Z2902 120),(R (R Z4997 u15 15) u79 79)⟩,⟨⟨Z1123,(R Z7822 u64 64),Z1123,Z1123⟩,(R u57 (R u42 Z2086 42) 57),Z3200,(R (R Z5569 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5794,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1193 32),Z2230,(R u120 Z3292 120)⟩,⟨⟨(R u68 Z378 68),Z6210,(R u68 Z378 68),(R u68 Z378 68)⟩,(R (R Z1442 u96 96) u124 124),(R Z2449 u79 79),Z3613⟩,⟨⟨(R u78 Z684 78),(R (R Z6554 u30 30) u46 46),(R u78 Z684 78),(R u78 Z684 78)⟩,Z1799,(R u120 Z2704 120),Z3878⟩,⟨⟨(R u4 Z978 4),(R Z7447 u30 30),(R u4 Z978 4),(R u4 Z978 4)⟩,Z1975,(R u121 Z2934 121),(R (R Z5041 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5954,(R u1 Z176 1),(R u1 Z176 1)⟩,(R u121 Z1271 121),(R Z2318 u46 46),Z3372⟩,⟨⟨(R u42 Z450 42),Z6298,(R u42 Z450 42),(R u42 Z450 42)⟩,(R u78 Z1534 78),Z2490,Z3691⟩,⟨⟨(R u78 Z700 78),Z6646,(R u78 Z700 78),(R u78 Z700 78)⟩,(R u4 Z1834 4),(R u117 Z2741 117),(R (R Z4938 u15 15) u79 79)⟩,⟨⟨(R u68 Z1015 68),(R (R Z7651 u30 30) u64 64),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2014,(R u57 Z3010 57),(R (R Z5162 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z6046,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,Z1337,Z2377,Z3425⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z6366,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,(R u87 Z1597 87),(R u121 (R u117 Z2544 117) 121),Z3756⟩,⟨⟨Z859,(R (R Z6847 u30 30) u64 64),Z859,Z859⟩,(R u53 Z1891 53),(R u117 Z2784 117),(R (R Z4967 u15 15) u79 79)⟩,⟨⟨Z1076,(R (R Z7747 u30 30) u64 64),Z1076,Z1076⟩,(R u120 Z2059 120),(R u121 (R u117 Z3136 117) 121),(R (R Z5478 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z339 4),(R Z6130 u30 30),(R u4 Z339 4),(R u4 Z339 4)⟩,Z1379,Z2412,Z3501⟩,⟨⟨(R u68 Z589 68),Z6462,(R u68 Z589 68),(R u68 Z589 68)⟩,(R u65 Z1700 65),Z2634,Z3823⟩,⟨⟨(R Z916 u66 66),(R (R Z7169 u46 46) u64 64),(R Z916 u66 66),(R Z916 u66 66)⟩,(R Z1949 u46 46),(R u120 (R Z2906 u119 119) 120),(R (R Z5005 u15 15) u79 79)⟩,⟨⟨Z1127,(R Z7841 u64 64),Z1127,Z1127⟩,(R u57 Z2102 57),Z3208,Z5586⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R (R Z5814 u60 60) u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,(R u120 (R u87 Z1218 87) 120),(R Z2236 u108 108),Z3318⟩,⟨⟨(R u1 Z389 1),Z6234,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1446 u96 96) u124 124),(R Z2453 u79 79),Z3629⟩,⟨⟨(R u78 Z688 78),(R (R Z6568 u30 30) u64 64),(R u78 Z688 78),(R u78 Z688 78)⟩,Z1808,(R u53 Z2722 53),Z3882⟩,⟨⟨(R u4 Z986 4),(R Z7460 u64 64),(R u4 Z986 4),(R u4 Z986 4)⟩,Z1984,(R u121 Z2938 121),(R (R (R (R Z5048 u15 15) u60 60) u79 79) u124 124)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5974,(R u65 Z206 65),(R u65 Z206 65)⟩,(R u121 Z1279 121),Z2325,Z3382⟩,⟨⟨(R (R Z490 u66 66) u106 106),Z6314,(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,Z1544,Z2500,Z3713⟩,⟨⟨Z758,(R Z6670 u64 64),Z758,Z758⟩,(R u68 Z1848 68),(R u117 Z2751 117),(R (R Z4947 u15 15) u79 79)⟩,⟨⟨(R u53 Z1032 53),(R Z7677 u64 64),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R Z2024 u119 119),(R u57 Z3014 57),(R (R Z5191 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u78 Z268 78),Z6074,(R u78 Z268 78),(R u78 Z268 78)⟩,Z1343,(R u78 Z2384 78),Z3445⟩,⟨⟨(R u44 (R u4 Z555 4) 44),(R Z6386 u46 46),(R u44 (R u4 Z555 4) 44),(R u44 (R u4 Z555 4) 44)⟩,(R u32 Z1614 32),Z2576,Z3778⟩,⟨⟨(R Z885 u2 2),(R Z6991 u64 64),(R Z885 u2 2),(R Z885 u2 2)⟩,(R u117 Z1907 117),(R u117 Z2788 117),(R (R Z4973 u15 15) u79 79)⟩,⟨⟨Z1103,(R (R Z7763 u30 30) u46 46),Z1103,Z1103⟩,Z2065,Z3158,(R (R Z5500 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z346 4),Z6146,(R u4 Z346 4),(R u4 Z346 4)⟩,Z1389,(R Z2426 u15 15),Z3550⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z6489 u64 64),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,(R u42 Z1729 42),(R Z2660 u119 119),Z3837⟩,⟨⟨(R Z941 u3 3),(R Z7228 u30 30),(R Z941 u3 3),(R Z941 u3 3)⟩,Z1955,(R u120 (R Z2910 u119 119) 120),(R (R Z5011 u15 15) u79 79)⟩,⟨(R u87 Z1160 87),(R u121 Z2126 121),(R Z3233 u64 64),(R (R Z5684 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5723,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u87 Z1172 87),Z2189,Z3247⟩,⟨⟨(R u68 Z361 68),(R Z6168 u64 64),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u32 Z1395 32),Z2433,Z3585⟩,⟨⟨(R u78 Z635 78),Z6510,(R u78 Z635 78),(R u78 Z635 78)⟩,(R (R Z1764 u66 66) u106 106),Z2669,Z3866⟩,⟨⟨(R u87 Z956 87),(R Z7287 u46 46),(R u87 Z956 87),(R u87 Z956 87)⟩,Z1966,(R u57 Z2927 57),(R (R Z5028 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5851 u60 60) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,(R u57 Z1242 57),(R u44 (R u42 Z2243 42) 44),Z3341⟩,⟨⟨(R u65 Z424 65),Z6262,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1487,(R u44 Z2472 44),Z3651⟩,⟨⟨(R u78 Z693 78),(R Z6614 u46 46),(R u78 Z693 78),(R u78 Z693 78)⟩,Z1818,(R u53 Z2729 53),(R (R Z4905 u15 15) u79 79)⟩,⟨⟨(R u68 Z1002 68),(R Z7487 u64 64),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z1998,(R u121 Z2944 121),Z5076⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6002,(R u65 Z214 65),(R u65 Z214 65)⟩,(R (R Z1311 u30 30) u58 58),Z2336,Z3412⟩,⟨⟨Z522,Z6338,Z522,Z522⟩,(R u32 Z1554 32),(R Z2505 u108 108),Z3733⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z6702,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,(R u68 Z1863 68),(R u53 Z2761 53),(R (R Z4955 u15 15) u79 79)⟩,⟨⟨(R u117 Z1058 117),(R Z7694 u30 30),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2032,(R u121 Z3039 121),(R (R Z5394 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),Z6102,(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,Z1368,Z2401,Z3471⟩,⟨⟨(R u44 (R u4 Z564 4) 44),Z6406,(R u44 (R u4 Z564 4) 44),(R u44 (R u4 Z564 4) 44)⟩,Z1659,Z2602,Z3787⟩,⟨⟨Z897,Z7042,Z897,Z897⟩,(R u117 Z1917 117),(R u120 Z2897 120),(R (R Z4993 u15 15) u79 79)⟩,⟨⟨Z1116,(R (R Z7793 u46 46) u64 64),Z1116,Z1116⟩,(R u120 Z2073 120),(R (R (R Z3183 u30 30) u46 46) u58 58),(R (R Z5539 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5744 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R u87 Z1180 87) u119 119),(R u44 Z2198 44),Z3260⟩,⟨⟨(R u68 Z372 68),Z6186,(R u68 Z372 68),(R u68 Z372 68)⟩,(R Z1418 u60 60),Z2441,Z3594⟩,⟨⟨(R u78 Z681 78),(R Z6534 u30 30),(R u78 Z681 78),(R u78 Z681 78)⟩,(R Z1788 u3 3),(R (R Z2692 u56 56) u60 60),Z3875⟩,⟨⟨Z970,(R Z7396 u64 64),Z970,Z970⟩,Z1972,(R u121 Z2931 121),(R (R (R (R Z5033 u15 15) u60 60) u79 79) u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5866 u60 60) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,(R u121 Z1265 121),(R (R u44 Z2267 44) u60 60),Z3355⟩,⟨⟨(R u65 Z431 65),Z6286,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1531,Z2484,Z3684⟩,⟨⟨(R u78 Z697 78),Z6630,(R u78 Z697 78),(R u78 Z697 78)⟩,(R u4 Z1828 4),(R u53 Z2736 53),(R (R Z4915 u15 15) u79 79)⟩,⟨⟨(R u68 Z1010 68),(R (R Z7596 u30 30) u64 64),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2008,(R u121 Z2981 121),(R (R Z5112 u60 60) u124 124)⟩⟩,⟨⟨⟨Z228,(R Z6026 u64 64),Z228,Z228⟩,Z1328,Z2346,Z3420⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z6350,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,(R u87 Z1590 87),(R u57 (R u53 Z2518 53) 57),Z3739⟩,⟨⟨(R u65 Z843 65),(R Z6828 u64 64),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u53 Z1879 53),(R u120 (R u117 Z2781 117) 120),(R (R Z4961 u15 15) u79 79)⟩,⟨⟨(R u117 (R u87 Z1065 87) 117),(R (R Z7740 u30 30) u64 64),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,(R Z2055 u56 56),(R u57 (R u53 Z3116 53) 57),(R (R Z5428 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),Z6118,(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,Z1374,Z2406,Z3493⟩,⟨⟨(R u68 Z580 68),Z6438,(R u68 Z580 68),(R u68 Z580 68)⟩,(R u65 Z1692 65),Z2611,Z3803⟩,⟨⟨(R Z913 u66 66),(R (R Z7133 u30 30) u46 46),(R Z913 u66 66),(R Z913 u66 66)⟩,Z1940,(R u120 Z2903 120),(R (R (R (R Z4999 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨Z1124,(R Z7827 u46 46),Z1124,Z1124⟩,(R u57 (R u42 Z2089 42) 57),Z3205,Z5571⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5802,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1205 u23 23) u56 56),Z2233,(R u120 Z3298 120)⟩,⟨⟨(R u68 Z379 68),(R Z6218 u46 46),(R u68 Z379 68),(R u68 Z379 68)⟩,(R (R Z1443 u96 96) u124 124),(R Z2450 u79 79),Z3615⟩,⟨⟨(R u78 Z685 78),(R Z6558 u30 30),(R u78 Z685 78),(R u78 Z685 78)⟩,Z1802,(R u120 Z2705 120),Z3879⟩,⟨⟨(R u4 Z980 4),(R (R Z7449 u30 30) u46 46),(R u4 Z980 4),(R u4 Z980 4)⟩,Z1976,(R u121 Z2935 121),(R (R Z5042 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5958,(R u1 Z180 1),(R u1 Z180 1)⟩,(R u121 Z1274 121),(R Z2319 u46 46),Z3373⟩,⟨⟨(R (R Z461 u2 2) u14 14),Z6302,(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,Z1535,Z2494,Z3692⟩,⟨⟨(R u78 Z701 78),(R Z6658 u46 46),(R u78 Z701 78),(R u78 Z701 78)⟩,(R u44 (R u4 Z1836 4) 44),(R u117 Z2747 117),(R (R Z4940 u15 15) u79 79)⟩,⟨⟨(R u68 Z1016 68),(R Z7659 u64 64),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2016,(R u57 Z3011 57),(R (R Z5169 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),Z6054,(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,Z1338,(R u78 Z2378 78),Z3427⟩,⟨⟨(R u4 Z548 4),Z6370,(R u4 Z548 4),(R u4 Z548 4)⟩,(R (R Z1602 u79 79) u96 96),(R u121 (R u117 Z2550 117) 121),Z3759⟩,⟨⟨Z864,(R (R Z6880 u46 46) u64 64),Z864,Z864⟩,(R u117 Z1900 117),(R u117 Z2785 117),(R (R Z4968 u15 15) u79 79)⟩,⟨⟨Z1082,(R (R Z7753 u30 30) u64 64),Z1082,Z1082⟩,Z2061,(R u121 (R u117 Z3142 117) 121),(R (R Z5485 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z340 4),Z6134,(R u4 Z340 4),(R u4 Z340 4)⟩,Z1381,Z2413,Z3505⟩,⟨⟨(R Z595 u108 108),Z6470,(R Z595 u108 108),(R Z595 u108 108)⟩,(R u65 Z1703 65),Z2639,Z3830⟩,⟨⟨Z917,(R Z7171 u64 64),Z917,Z917⟩,Z1951,(R u120 (R Z2907 u119 119) 120),(R (R Z5007 u15 15) u79 79)⟩,⟨⟨Z1128,(R (R Z7850 u46 46) u64 64),Z1128,Z1128⟩,(R u121 Z2121 121),Z3209,(R (R Z5660 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R (R Z5815 u60 60) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,(R u120 Z1221 120),(R Z2237 u108 108),Z3323⟩,⟨⟨(R u1 Z392 1),Z6238,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1447,Z2454,Z3642⟩,⟨⟨(R u78 Z689 78),Z6570,(R u78 Z689 78),(R u78 Z689 78)⟩,(R Z1813 u67 67),(R u53 Z2724 53),Z3883⟩,⟨⟨(R u4 Z987 4),(R Z7475 u46 46),(R u4 Z987 4),(R u4 Z987 4)⟩,Z1985,(R u121 Z2939 121),(R (R Z5050 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5978,(R u65 Z207 65),(R u65 Z207 65)⟩,(R u121 Z1280 121),Z2326,Z3384⟩,⟨⟨Z493,Z6318,Z493,Z493⟩,(R u78 Z1545 78),(R Z2501 u108 108),Z3725⟩,⟨⟨(R u32 Z777 32),(R Z6690 u46 46),(R u32 Z777 32),(R u32 Z777 32)⟩,(R u68 Z1851 68),(R (R u117 Z2752 117) u119 119),(R (R (R (R Z4949 u15 15) u60 60) u79 79) u124 124)⟩,⟨⟨(R u53 Z1033 53),(R (R Z7684 u46 46) u64 64),(R u53 Z1033 53),(R u53 Z1033 53)⟩,(R Z2026 u119 119),(R u57 Z3015 57),Z5328⟩⟩,⟨⟨⟨(R u78 Z274 78),Z6078,(R u78 Z274 78),(R u78 Z274 78)⟩,Z1346,(R u78 Z2389 78),Z3446⟩,⟨⟨(R u4 Z557 4),Z6390,(R u4 Z557 4),(R u4 Z557 4)⟩,(R u32 Z1623 32),(R Z2581 u58 58),Z3780⟩,⟨⟨(R Z888 u2 2),(R (R Z7000 u30 30) u64 64),(R Z888 u2 2),(R Z888 u2 2)⟩,(R u117 Z1909 117),(R u117 Z2789 117),(R (R Z4974 u15 15) u79 79)⟩,⟨⟨Z1108,(R (R (R Z7765 u30 30) u46 46) u64 64),Z1108,Z1108⟩,(R u120 Z2066 120),(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R Z5506 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z347 4),(R Z6154 u46 46),(R u4 Z347 4),(R u4 Z347 4)⟩,Z1390,Z2428,Z3566⟩,⟨⟨(R u78 Z631 78),(R Z6490 u64 64),(R u78 Z631 78),(R u78 Z631 78)⟩,(R (R Z1760 u66 66) u106 106),(R Z2661 u119 119),Z3839⟩,⟨⟨(R (R Z942 u3 3) u23 23),(R Z7237 u64 64),(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,Z1957,(R u57 Z2919 57),(R (R Z5021 u15 15) u79 79)⟩,⟨(R u87 Z1161 87),(R u121 Z2128 121),(R Z3234 u64 64),(R (R Z5690 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18588 ok18588)
