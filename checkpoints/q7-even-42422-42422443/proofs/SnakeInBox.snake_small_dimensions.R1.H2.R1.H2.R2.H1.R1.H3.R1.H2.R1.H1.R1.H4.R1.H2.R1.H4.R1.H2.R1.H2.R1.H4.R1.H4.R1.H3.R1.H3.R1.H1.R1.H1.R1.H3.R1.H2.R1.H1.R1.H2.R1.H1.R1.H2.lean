import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s15899 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 7010555462912068419604) (lf 286725) (lf 286725)) (lf 7010555477762724118670) (lf 105785658228184424664121374) (lf 95668115193886)) (node (node (lf 1171471) (lf 972878685319921696) (lf 1171471) (lf 1171471)) (lf 1532077) (lf 17114718383) (lf 112162668904506)) (node (lf 5972893717) (lf 15638143177) (lf 3244301) (lf 7527055302971760164908)) (node (lf 1351717) (lf 1761367) (lf 3440987) (lf 1008919573745631310))) (node (node (node (lf 172037) (lf 8559982887014198624278) (lf 172037) (lf 172037)) (lf 97318457409680) (lf 1892455) (lf 11543167020)) (node (node (lf 2214731791) (lf 1044923081460269088) (lf 2214731791) (lf 2214731791)) (lf 69823216705583) (lf 16510501042) (lf 13691191372)) (node (lf 837756402512576650) (lf 44535388872717) (lf 3277089) (lf 94565516918828)) (node (lf 7046766629) (lf 1108004270019068054) (lf 3457393) (lf 118753900347480))) (node (node (node (lf 1187975) (lf 8560145016600784257046) (lf 1187975) (lf 1187975)) (lf 1387172460461703204) (lf 15638257833) (lf 113261375242286)) (node (node (lf 1543675923) (lf 891809488611885104) (lf 1543675923) (lf 1543675923)) (lf 14161584323) (lf 16577781975) (lf 139652204838996)) (node (lf 34636696870935) (lf 113813011087502) (lf 3424565) (lf 1008901981559586862)) (node (lf 3959775243) (lf 977398781112287384) (lf 3416479) (lf 666610815545278478))) (node (node (node (lf 11476770955) (lf 101165405290522) (lf 11476770955) (lf 11476770955)) (lf 101716906541208) (lf 7584194605) (lf 123157382692916)) (node (node (lf 810731505810817156) (lf 1044939574134685758) (lf 810731505810817156) (lf 810731505810817156)) (lf 7896134315035445444742) (lf 17114718399) (lf 15436021862)) (node (lf 855771900802154638) (lf 6107619411) (lf 3522881) (lf 1144027563506122806)) (node (lf 11611234445) (lf 53332690001999) (lf 14227767303) (lf 720654012013346830)))) (node (node (node (node (lf 548875) (lf 8560081965106489327636) (lf 548875) (lf 548875)) (lf 8781505959783715618958) (lf 6510338081) (lf 112160789856286)) (node (node (lf 113810124972175) (lf 7969849211738563002400) (lf 113810124972175) (lf 113810124972175)) (lf 4228341815) (lf 13577312605488510992432) (lf 12482986042)) (node (lf 12416393365) (lf 5302214723) (lf 3211535) (lf 783720900679024684)) (node (lf 11611218085) (lf 52232641372183) (lf 3318163) (lf 116555749474388))) (node (node (node (lf 1220741) (lf 7231844335302459260950) (lf 1220741) (lf 1220741)) (lf 3691421747) (lf 108203214782563297027211302) (lf 116559775957036)) (node (node (lf 3288473613) (lf 91265773994022) (lf 3288473613) (lf 3288473613)) (lf 140200551866527) (lf 8523817079) (lf 13825163342)) (node (lf 102264984453258) (lf 112713566560397) (lf 3162407) (lf 810743596478529582)) (node (lf 15637749927) (lf 53332287348821) (lf 3391859) (lf 693631314737446924))) (node (node (node (lf 1253521) (lf 6493974574551758274586) (lf 1253521) (lf 1253521)) (lf 12148170901) (lf 909387) (lf 123156980039726)) (node (node (lf 10134659219) (lf 1044931877553176624) (lf 10134659219) (lf 10134659219)) (lf 1613893) (lf 1693419988264484952) (lf 14362280022)) (node (lf 34636696838159) (lf 53331750412365) (lf 3424567) (lf 8486457135990288580660)) (node (lf 12550791339) (lf 6107586587) (lf 3441023) (lf 7010438366023221690382))) (node (node (node (lf 13624270987) (lf 1044919782925385754) (lf 13624270987) (lf 13624270987)) (lf 11585104751532957909018) (lf 8523751535) (lf 139650057355316)) (node (lf 84022336846697872777953286) (lf 8486466157489704943750) (lf 3162371) (lf 17046683768)) (node (lf 10625756950164884619280) (lf 14430134467) (lf 3457357) (lf 139646433427510)) (node (lf 792728653582860428) (lf 53332689936415) (lf 15033491552) (lf 101164599869454)))) (node (node (node (node (lf 1204363) (lf 8560181044298291658772) (lf 1204363) (lf 1204363)) (lf 62125695688749) (lf 6510223393) (lf 10603937822)) (node (node (lf 113811198697611) (lf 882793494203629600) (lf 113811198697611) (lf 113811198697611)) (lf 4228309039) (lf 974931) (lf 12483231802)) (node (lf 14564139161) (lf 13758980291) (lf 3277077) (lf 918828889500385324)) (node (lf 88859811084653856798556166) (lf 119311441748167) (lf 3457383) (lf 1144030862041350228))) (node (node (node (lf 188423) (lf 828759098526138390) (lf 188423) (lf 188423)) (lf 3959840787) (lf 1108016365787996358) (lf 126455380754476)) (node (node (lf 5436219409) (lf 972878686393663536) (lf 5436219409) (lf 5436219409)) (lf 139650796044446) (lf 8523800679) (lf 13825409102)) (node (lf 34636831121435) (lf 13758922892) (lf 3391789) (lf 7527109347266800336942)) (node (lf 12416589993) (lf 103971162662587912732344344) (lf 3375481) (lf 720652911562194956))) (node (node (node (lf 1646745) (lf 720660608143589402) (lf 1646745) (lf 1646745)) (lf 828761849185206420) (lf 1007659) (lf 139649654702126)) (node (node (lf 10403111059) (lf 104465953439806) (lf 10403111059) (lf 10403111059)) (lf 14295802051) (lf 1007675) (lf 917594)) (node (lf 105014166282383) (lf 62127843434513) (lf 3440955) (lf 963869283820683316)) (node (lf 6862972516324592599178) (lf 6510305357) (lf 11543085061) (lf 6493947546356924235790))) (node (node (node (lf 1155085) (lf 7010555469509138186272) (lf 1155085) (lf 1155085)) (lf 12819325099) (lf 7449927759) (lf 14227767350)) (node (lf 711652314142883974) (lf 7047028805) (lf 3383707) (lf 86867458834462)) (node (lf 123156108083344) (lf 5704818709) (lf 3359063) (lf 954865383100809274)) (node (lf 105015240155307) (lf 52232909938719) (lf 983047) (lf 675621313334919188)))) (node (node (node (node (lf 1597587) (lf 828747003898052630) (lf 1597587) (lf 1597587)) (lf 7583703057) (lf 1900740) (lf 10604183582)) (node (node (lf 7600842263877932630150) (lf 972865486348484640) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 8523341871) (lf 111830139851395718072385586) (lf 117661435084876)) (node (lf 50031738707979) (lf 927853687049044106) (lf 3162395) (lf 8486457131592242069548)) (node (lf 1035923583082487942) (lf 118211661586583) (lf 3285391) (lf 101166881726512))) (node (node (node (lf 1237127) (lf 972878684648833046) (lf 1237127) (lf 1237127)) (lf 12550824099) (lf 1908841) (lf 98967723868206)) (node (node (lf 10805715085) (lf 7969849220534656024624) (lf 10805715085) (lf 10805715085)) (lf 175926021586976) (lf 7986798647) (lf 123159530176596)) (node (lf 52229017165847) (lf 100949364644900102929465358) (lf 3457327) (lf 9371864819434403758126)) (node (lf 3154485291) (lf 123709622493385) (lf 3473785) (lf 792710505600253964))) (node (node (node (lf 1812045835) (lf 792718203121172506) (lf 1812045835) (lf 1812045835)) (lf 11437512784544503578646) (lf 1958059) (lf 113261777895476)) (node (node (lf 14161240211) (lf 12348801104) (lf 14161240211) (lf 14161240211)) (lf 47834057990211) (lf 14093884496544902398014) (lf 15033303136)) (node (lf 7010483411371519295630) (lf 101553310987325458780586000) (lf 3375425) (lf 1035926877858742324)) (node (lf 11068532859376786292748) (lf 53332690034775) (lf 442375) (lf 6493974567954688507918))) (node (node (node (lf 774698310208405636) (lf 792721501656055840) (lf 774698310208405636) (lf 774698310208405636)) (lf 105015911276715) (lf 17114718439) (lf 15435874358)) (node (lf 1677910037) (lf 14564270279) (lf 3260681) (lf 86868935524382)) (node (lf 12013838499) (lf 118761551708356) (lf 3277145) (lf 963883577471844430)) (node (lf 131404458762415) (lf 69825364418639) (lf 98963563118597) (lf 6493974571253223391252))))) (node (node (node (node (node (lf 90119) (lf 7305703368091958116372) (lf 90119) (lf 90119)) (lf 8781505959783715651750) (lf 1843297) (lf 98966650126366)) (node (node (lf 81604190059559036492267526) (lf 101165807943712) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 1482925) (lf 16040714415) (lf 113262180548666)) (node (lf 10268893333) (lf 1663051) (lf 3260685) (lf 7822203208151649861676)) (node (lf 10773096719422698307588) (lf 52232775721043) (lf 3539291) (lf 1035941171509903438))) (node (node (node (lf 303109) (lf 6493974572352735019030) (lf 303109) (lf 303109)) (lf 97318457376912) (lf 57731273252903) (lf 102266124582956)) (node (node (lf 3288473615) (lf 828759099599880230) (lf 3288473615) (lf 3288473615)) (lf 69823216705567) (lf 8121131093) (lf 139651667968076)) (node (lf 86871821664394) (lf 5436448781) (lf 3326241) (lf 1144008871808548908)) (node (lf 7046832169) (lf 1108004270018969750) (lf 3482023) (lf 5903597691702104670220))) (node (node (node (lf 1253511) (lf 891795194960723990) (lf 1253511) (lf 1253511)) (lf 1387172460461703188) (lf 128108541313192) (lf 116559910174766)) (node (node (lf 1812111379) (lf 7969885249331675054128) (lf 1812111379) (lf 1812111379)) (lf 13624729795) (lf 13872496543863466164312) (lf 14362034262)) (node (lf 52228882915351) (lf 130855776895118) (lf 3522869) (lf 8265060178308352278580)) (node (lf 11745468587) (lf 1008925627905540248) (lf 3359103) (lf 5682272792713718054926))) (node (node (node (lf 13624254603) (lf 855768597904474138) (lf 13624254603) (lf 13624254603)) (lf 1531963) (lf 7315497005) (lf 126455917625396)) (node (node (lf 954846693886673028) (lf 108857960038470) (lf 954846693886673028) (lf 954846693886673028)) (lf 8486430125394151096454) (lf 140204243271870) (lf 139653412798566)) (node (lf 855771350710796430) (lf 14430150867) (lf 3547567) (lf 1144031961552699446)) (node (lf 11879686309) (lf 69825498701911) (lf 1089626) (lf 8560009904213916385294)))) (node (node (node (node (lf 77978150488493595035746308) (lf 101165002522644) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 8781505959233624260750) (lf 53332690018337) (lf 113260301500446)) (node (node (lf 113811198713999) (lf 855771896439357472) (lf 113811198713999) (lf 113811198713999)) (lf 4228341807) (lf 13577312605488510795824) (lf 123157785346106)) (node (lf 14563877013) (lf 6107553867) (lf 3260687) (lf 6862999537914772619308)) (node (lf 6641602578041397330052) (lf 103367511432038939215151174) (lf 3359079) (lf 1008922872280514644))) (node (node (node (lf 1351813) (lf 720658409120333846) (lf 1351813) (lf 1351813)) (lf 3959857203) (lf 131407277777063) (lf 117659287601196)) (node (node (lf 5435957261) (lf 855785096081817648) (lf 5435957261) (lf 5435957261)) (lf 140200551768223) (lf 8121147495) (lf 123159127523406)) (node (lf 1302559) (lf 13758972100) (lf 3260711) (lf 918829986595913774)) (node (lf 11879653541) (lf 66526426882133) (lf 3424627) (lf 6493974566855176880140))) (node (node (node (lf 1384593) (lf 828750302701420570) (lf 1384593) (lf 1384593)) (lf 99517816152213) (lf 909355) (lf 126455514972206)) (node (node (lf 10403094675) (lf 972874282844225584) (lf 10403094675) (lf 10403094675)) (lf 97926090784102505085681668) (lf 1693419988130267224) (lf 139652339056726)) (node (lf 52228882882575) (lf 62127843434573) (lf 3473719) (lf 954862084565925940)) (node (lf 11745452171) (lf 6107521051) (lf 3473791) (lf 675618014800035854))) (node (node (node (lf 11476885643) (lf 6494001599448057430048) (lf 11476885643) (lf 11476885643)) (lf 11585104751532957843482) (lf 7584211023) (lf 12482723894)) (node (lf 84023517438318590189256710) (lf 5436416071) (lf 3293443) (lf 9371720695450234617886)) (node (lf 88521290481808) (lf 14430134419) (lf 3440975) (lf 8265060181606887161914)) (node (lf 1433647) (lf 69825498701855) (lf 15436144742) (lf 101164599984142)))) (node (node (node (node (lf 1335435) (lf 1044916484390502420) (lf 1335435) (lf 1335435)) (lf 7583703087) (lf 15101272225) (lf 123155906297886)) (node (node (lf 113811198828687) (lf 8560172043696106668064) (lf 113811198828687) (lf 113811198828687)) (lf 4228309023) (lf 974899) (lf 139650460008506)) (node (lf 1269787) (lf 13758980235) (lf 3162391) (lf 918828890037256236)) (node (lf 127005338427555) (lf 119311441748119) (lf 3359083) (lf 117655261102166))) (node (node (node (lf 319495) (lf 7010555464011580047382) (lf 319495) (lf 319495)) (lf 12550840499) (lf 1108016365787996326) (lf 11543642156)) (node (node (lf 9731956877) (lf 101166881685552) (lf 9731956877) (lf 9731956877)) (lf 4228259873) (lf 8523800663) (lf 139651802185806)) (node (lf 52229017165851) (lf 1695823) (lf 3457325) (lf 837765195719196718)) (node (lf 15637815465) (lf 123709622509781) (lf 3408249) (lf 828759097855049740))) (node (node (node (lf 1646761) (lf 720660609083113498) (lf 1646761) (lf 1646761)) (lf 34638307680295) (lf 614443) (lf 12080037940)) (node (node (lf 12013723795) (lf 1044939579503476798) (lf 12013723795) (lf 12013723795)) (lf 14295867589) (lf 2089087) (lf 983130)) (node (lf 87421577519247) (lf 62128917192781) (lf 3473723) (lf 1035926877187555380)) (node (lf 1417261) (lf 6107603021) (lf 11543830572) (lf 7010456380421731205134))) (node (node (node (lf 9887652990688889487364) (lf 7231916398394055458848) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 12819325083) (lf 7449927727) (lf 14362001462)) (node (lf 963853893275631750) (lf 7047094345) (lf 3178761) (lf 1144001175226859550)) (node (lf 2617548835) (lf 119311307530437) (lf 3424599) (lf 102262098313274)) (node (lf 97318524510351) (lf 69825364451407) (lf 1106040) (lf 8559964871516177481748)))) (node (node (node (node (lf 1597603) (lf 7010456384819777716246) (lf 1597603) (lf 1597603)) (lf 91882494582086001678942224) (lf 1900708) (lf 139648580960286)) (node (node (lf 7600842271574581174406) (lf 87967239110688) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 8523341855) (lf 2023635) (lf 13690945612)) (node (lf 10404368998033136959498) (lf 1679437) (lf 3178785) (lf 954857686519414828)) (node (lf 1384489) (lf 135804116066455) (lf 3375473) (lf 96763667791920))) (node (node (node (lf 1368199) (lf 101165136855062) (lf 1368199) (lf 1368199)) (lf 12550824083) (lf 66528037642343) (lf 11677384750)) (node (node (lf 11879456909) (lf 855780692532379696) (lf 11879456909) (lf 11879456909)) (lf 175926021586976) (lf 7986667575) (lf 126458065109076)) (node (lf 34636831121423) (lf 113813078204559) (lf 3260721) (lf 927837188266770478)) (node (lf 3959791659) (lf 123709622493337) (lf 3539321) (lf 101164465651724))) (node (node (node (lf 1812062219) (lf 8560081968405024210970) (lf 1812062219) (lf 1812062219)) (lf 12416614568) (lf 1663147) (lf 116560312827956)) (node (node (lf 1220629) (lf 118759604600920) (lf 1220629) (lf 1220629)) (lf 56630687948871) (lf 14093884496544365527102) (lf 15033368672)) (node (lf 720663361889681550) (lf 1728595) (lf 3408193) (lf 1144013269855240244)) (node (lf 11068532859376786243596) (lf 53332690034767) (lf 1105974) (lf 828750301896114190))) (node (node (node (lf 918813498284261508) (lf 8560081971703559094304) (lf 918813498284261508) (lf 918813498284261508)) (lf 105015911276699) (lf 16040911055) (lf 917558)) (node (lf 2214797335) (lf 15638012103) (lf 3326217) (lf 1144001175227154462)) (node (lf 12013854883) (lf 118761551708308) (lf 3293529) (lf 9371909873022863589454)) (node (lf 131403519221903) (lf 52232641437727) (lf 8926396506) (lf 828750302298767380))))) (node (node (node (node (node (lf 548871) (lf 792714903646765076) (lf 548871) (lf 548871)) (lf 8781442908838841073806) (lf 6510338137) (lf 10603642910)) (node (node (lf 81605370651179753903570950) (lf 1044936279357980704) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 12483723436) (lf 62129454063665) (lf 116560715481146)) (node (lf 14563877015) (lf 5302231115) (lf 3326221) (lf 783720899202629676)) (node (lf 11611185315) (lf 48934106587159) (lf 3277149) (lf 1144027563506401358))) (node (node (node (lf 565253) (lf 828750302432985110) (lf 565253) (lf 565253)) (lf 97318323159184) (lf 108203214782563847118798918) (lf 112161729380396)) (node (node (lf 5435957263) (lf 101166210482214) (lf 5435957263) (lf 5435957263)) (lf 105015911243935) (lf 8121131061) (lf 116562057658446)) (node (lf 102265185853586) (lf 5167947789) (lf 3178789) (lf 1008900882047959084)) (node (lf 11342766245) (lf 1108003719927611542) (lf 3539313) (lf 639588118269378572))) (node (node (node (lf 1384583) (lf 82469680971798) (lf 1384583) (lf 1384583)) (lf 12416622771) (lf 892971) (lf 117659421818926)) (node (node (lf 1812127763) (lf 972874282441506864) (lf 1812127763) (lf 1812127763)) (lf 14161600707) (lf 1693419988264583272) (lf 123159664394326)) (node (lf 34636696870927) (lf 130855776862350) (lf 3359031) (lf 927840486801653812)) (node (lf 11611234443) (lf 1008925627771322520) (lf 3383707) (lf 5903633721598635327502))) (node (node (node (lf 10403045515) (lf 8560145018799807512602) (lf 10403045515) (lf 10403045515)) (lf 32439015923739) (lf 1957999) (lf 12080513076)) (node (node (lf 1237015) (lf 118753564754000) (lf 1237015) (lf 1237015)) (lf 8486466154191170060422) (lf 2089185) (lf 983152)) (node (lf 1318945) (lf 14295916739) (lf 3227973) (lf 1144040757645852726)) (node (lf 11879686285) (lf 53332690001951) (lf 1106010) (lf 792711605111881742)))) (node (node (node (node (lf 1138823) (lf 855765298430066708) (lf 1138823) (lf 1138823)) (lf 1450033) (lf 6510288977) (lf 116558836432926)) (node (node (lf 96217938911371) (lf 8560145022098342395936) (lf 96217938911371) (lf 96217938911371)) (lf 4228341791) (lf 958515) (lf 126456320278586)) (node (lf 12416458905) (lf 5302214667) (lf 3178773) (lf 837764096207568940)) (node (lf 1368103) (lf 103367511432038939215151126) (lf 3408231) (lf 1035944470044786772))) (node (node (node (lf 1613957) (lf 720658410059857942) (lf 1613957) (lf 1613957)) (lf 3959873587) (lf 135805324288167) (lf 11543461932)) (node (node (lf 3288604689) (lf 882806693846089776) (lf 3288604689) (lf 3288604689)) (lf 105015844126878) (lf 8121147479) (lf 126457662455886)) (node (lf 18144022454295) (lf 13758972044) (lf 3309863) (lf 95665028251694)) (node (lf 12416524453) (lf 66526963769431) (lf 3539315) (lf 828750301761896460))) (node (node (node (lf 1646737) (lf 7010483408616565243930) (lf 1646737) (lf 1646737)) (lf 12416622741) (lf 811083) (lf 11677859886)) (node (node (lf 12013707411) (lf 104465953325118) (lf 12013707411) (lf 12013707411)) (lf 11953868503918762827780) (lf 1040507) (lf 15033172058)) (node (lf 88521357615255) (lf 62127843434569) (lf 3359035) (lf 9371900851529957670964)) (node (lf 12550758563) (lf 104576584825607806998102042) (lf 3539327) (lf 675618015739559950))) (node (node (node (lf 13624369291) (lf 828753601639006240) (lf 13624369291) (lf 13624369291)) (lf 94905178124557991190806554) (lf 7584210991) (lf 13690830902)) (node (lf 118208171548823) (lf 7047028807) (lf 3416479) (lf 9371729702649489375262)) (node (lf 123156108132504) (lf 1744981) (lf 3457359) (lf 918836586081779770)) (node (lf 91277957943850287122169894) (lf 52232909938767) (lf 1106032) (lf 78071634460686)))) (node (node (node (node (lf 1597579) (lf 5903651740395191353366) (lf 1597579) (lf 1597579)) (lf 7583703085) (lf 843875) (lf 126454441230366)) (node (node (lf 6420178585566483398790) (lf 891800692518862880) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 8523341879) (lf 811059) (lf 113263388508236)) (node (lf 50031738740763) (lf 13893198019) (lf 3211543) (lf 927836088755142700)) (node (lf 783718705347707014) (lf 119311441649815) (lf 3391851) (lf 1144031961552732246))) (node (node (node (lf 581639) (lf 792716004097916950) (lf 581639) (lf 581639)) (lf 12148170915) (lf 1071984270166769830) (lf 11543707692)) (node (node (lf 10805715087) (lf 1044936280431722544) (lf 10805715087) (lf 10805715087)) (lf 21475344432) (lf 8523800631) (lf 117661971955796)) (node (lf 18144022421519) (lf 52232238784527) (lf 3359023) (lf 8265060175009817395246)) (node (lf 15637881001) (lf 119311441764553) (lf 3424633) (lf 7010555458514021908492))) (node (node (node (lf 7379454317793767374980) (lf 8560009910810986151962) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 34638307581975) (lf 109412288176133264657432618) (lf 102266661453876)) (node (node (lf 14161207443) (lf 972886383511928902) (lf 14161207443) (lf 14161207443)) (lf 7822338331541218279556) (lf 14093884496544902529118) (lf 17046683738)) (node (lf 105014032031887) (lf 62127843418129) (lf 3522875) (lf 98963563429940)) (node (lf 11068262641749675245580) (lf 6510256205) (lf 11678031918) (lf 693632414249074702))) (node (node (node (lf 9887797105876965343236) (lf 792721500716531744) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 12550824091) (lf 8523735119) (lf 737334)) (node (lf 963857191877664902) (lf 7047159881) (lf 3211529) (lf 9371873817837565493278)) (node (lf 11208532131) (lf 119311307530389) (lf 3178841) (lf 8265069198701746569292)) (node (lf 105015240155303) (lf 52232909873183) (lf 17046757502) (lf 693635711844433940)))) (node (node (node (node (lf 7158066364012550996100) (lf 693636811356061718) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 97318524526761) (lf 15570862244) (lf 95669054717996)) (node (node (lf 7600842271574514024582) (lf 1044923081460154400) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 34638576148527) (lf 2023603) (lf 123158993305676)) (node (lf 102815008776339) (lf 44535388921869) (lf 3211553) (lf 963864884297777196)) (node (lf 3288670247) (lf 1108004270019068102) (lf 3408241) (lf 104465953480766))) (node (node (node (lf 1630343) (lf 1044936278686892054) (lf 1630343) (lf 1630343)) (lf 837768498751226002) (lf 62129454243913) (lf 102266258800686)) (node (node (lf 11879587985) (lf 882802289357127728) (lf 11879587985) (lf 11879587985)) (lf 13356277955) (lf 17114783975) (lf 14227996756)) (node (lf 52229017165839) (lf 131405532684431) (lf 3375413) (lf 954858786031042606)) (node (lf 3959808043) (lf 1008925627905638600) (lf 3187075) (lf 101164465766412))) (node (node (node (lf 9597722763) (lf 855785094605422618) (lf 9597722763) (lf 9597722763)) (lf 12416614552) (lf 15973564586) (lf 117659824472116)) (node (node (lf 46732801155093) (lf 104459913527358) (lf 46732801155093) (lf 46732801155093)) (lf 118211393151171) (lf 115457101795695841518534718) (lf 139653010145376)) (node (lf 855771900802187414) (lf 5839167571) (lf 3440961) (lf 1144013269855305780)) (node (lf 11879686315) (lf 69825498701915) (lf 12483354682) (lf 7010483402019495477262))) (node (node (node (lf 918828891447050372) (lf 855785095008075808) (lf 918828891447050372) (lf 918828891447050372)) (lf 855786745484361882) (lf 16040911023) (lf 983094)) (node (lf 5972893719) (lf 14564270277) (lf 3178765) (lf 1144001175227334686)) (node (lf 12013887651) (lf 117112082825364) (lf 3359067) (lf 113257214591054)) (node (lf 105015105904783) (lf 69825364418591) (lf 9060614234) (lf 720657309608706068))))) (node (node (node (node (node (lf 155659) (lf 792714904586289172) (lf 155659) (lf 155659)) (lf 8781505959783715651726) (lf 6510338129) (lf 102265185058846)) (node (node (lf 96217938927759) (lf 855771895499833376) (lf 96217938927759) (lf 96217938927759)) (lf 1564735) (lf 13577312605488510992464) (lf 117660227125306)) (node (lf 10805780629) (lf 6107537483) (lf 3162383) (lf 8264925065921484406828)) (node (lf 12148056227) (lf 48934106488855) (lf 3277151) (lf 963886876006727764))) (node (node (node (lf 1155205) (lf 7010483406417541988374) (lf 1155205) (lf 1155205)) (lf 1466419) (lf 108203214782563847118798886) (lf 113261241024556)) (node (node (lf 2214731789) (lf 1044936279760633894) (lf 2214731789) (lf 2214731789)) (lf 140200551866543) (lf 7852433461) (lf 117661569302606)) (node (lf 102265185853578) (lf 100344827885064449117683724) (lf 3195173) (lf 7822230230848925761582)) (node (lf 11879653543) (lf 1777753) (lf 3359091) (lf 6493920523659648335884))) (node (node (node (lf 1187973) (lf 1044917583902130198) (lf 1187973) (lf 1187973)) (lf 12148170917) (lf 909411) (lf 11677679662)) (node (node (lf 5570224147) (lf 96763332132912) (lf 5570224147) (lf 5570224147)) (lf 14161633475) (lf 1693419988264583256) (lf 14362214486)) (node (lf 52228882915343) (lf 1071970524325265550) (lf 3408183) (lf 7896161325630509187124)) (node (lf 11745452195) (lf 6376087579) (lf 3408255) (lf 828744804337893390))) (node (node (node (lf 11476787339) (lf 84668704227354) (lf 11476787339) (lf 11476787339)) (lf 11585104751532957909034) (lf 7584211047) (lf 12080578612)) (node (node (lf 47832447049751) (lf 127550328914000) (lf 47832447049751) (lf 47832447049751)) (lf 8486466157489772093574) (lf 2080992) (lf 17046683760)) (node (lf 6509830175) (lf 14295916691) (lf 3342661) (lf 139646433361974)) (node (lf 11611185293) (lf 69825498701903) (lf 15033475168) (lf 8560081961807954444302)))) (node (node (node (node (lf 1204359) (lf 8560145015501272629268) (lf 1204359) (lf 1204359)) (lf 3288719405) (lf 6510288929) (lf 117658348077086)) (node (node (lf 113810124955787) (lf 882793493264105504) (lf 113810124955787) (lf 113810124955787)) (lf 8523341883) (lf 974947) (lf 12483166266)) (node (lf 14563942553) (lf 13893214411) (lf 3195157) (lf 918828888023990316)) (node (lf 56628540203047) (lf 103367511405016791359471638) (lf 3424615) (lf 116556286525524))) (node (node (node (lf 122887) (lf 8560009908611962896406) (lf 122887) (lf 122887)) (lf 3959840803) (lf 131407143297191) (lf 123156845821996)) (node (node (lf 5436088337) (lf 101166881570864) (lf 5436088337) (lf 5436088337)) (lf 139650796044462) (lf 8121147447) (lf 13825343566)) (node (lf 18144022454287) (lf 112713499443340) (lf 3375405) (lf 1144009971319881774)) (node (lf 15637749925) (lf 66526963769429) (lf 3252619) (lf 7231844329804901122060))) (node (node (node (lf 1384601) (lf 7231844337501482516506) (lf 1384601) (lf 1384601)) (lf 12148056213) (lf 811051) (lf 11677925422)) (node (node (lf 14161191059) (lf 972881985465417790) (lf 14161191059) (lf 14161191059)) (lf 117111747289283) (lf 1007707) (lf 15435874394)) (node (lf 105014166282395) (lf 62128917192783) (lf 3391803) (lf 963869282344288308)) (node (lf 12550758539) (lf 6510305365) (lf 10604306462) (lf 5903651735997144842254))) (node (node (node (lf 7453250302387237781643) (lf 828759099197227040) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12819325107) (lf 8523735143) (lf 13825065014)) (node (lf 118208171532435) (lf 5436416069) (lf 3547567) (lf 837756396002263070)) (node (lf 123156108132496) (lf 48933972369429) (lf 3342673) (lf 9371864826031473524794)) (node (lf 91277957943850287122169870) (lf 69825364451415) (lf 983045) (lf 6493929535256949604372)))) (node (node (node (node (lf 1335443) (lf 6493947550754970746902) (lf 1335443) (lf 1335443)) (lf 7583703081) (lf 15637979301) (lf 10604118046)) (node (node (lf 7600770206283894702214) (lf 8560181050895361425440) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 4228243487) (lf 679987) (lf 116561923440716)) (node (lf 50031738707987) (lf 13893197963) (lf 3227927) (lf 7896161321232462676012)) (node (lf 1035920284480454790) (lf 135804250415255) (lf 3457387) (lf 117655798153302))) (node (node (node (lf 1171591) (lf 101165136740374) (lf 1171591) (lf 1171591)) (lf 12148170899) (lf 1108016365720617126) (lf 139649520484396)) (node (node (lf 11879456911) (lf 855780691592855600) (lf 11879456911) (lf 11879456911)) (lf 21475344416) (lf 7986798679) (lf 14227816532)) (node (lf 34636831121431) (lf 100949364644900102929465414) (lf 3408175) (lf 918829989012013102)) (node (lf 1400875) (lf 119311441764505) (lf 3449251) (lf 7231916387398939181068))) (node (node (node (lf 1006739467) (lf 7010555466210603302938) (lf 1006739467) (lf 1006739467)) (lf 11437512784544503578662) (lf 1958091) (lf 112162266251316)) (node (node (lf 12013756563) (lf 118759604551760) (lf 12013756563) (lf 12013756563)) (lf 1630279) (lf 14093884496544902529086) (lf 126458870415456)) (node (lf 105014031999119) (lf 62128917192721) (lf 3350935) (lf 1008905280094470196)) (node (lf 11068532859376786292772) (lf 191321466372172) (lf 11678048302) (lf 8559982882616152113166))) (node (node (node (lf 9887797121270329483268) (lf 7969786161343779700768) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12550758555) (lf 8523735087) (lf 15033172022)) (node (lf 963857191810515078) (lf 13490512069) (lf 3227913) (lf 9371909846634584522782)) (node (lf 11476967587) (lf 119311307415701) (lf 3211609) (lf 954876378217087054)) (node (lf 105015240155279) (lf 69825364451359) (lf 94565516541957) (lf 8559982885914686996500)))) (node (node (node (node (lf 106501) (lf 693636812295585814) (lf 106501) (lf 106501)) (lf 97318457409704) (lf 1605796) (lf 98967589650476)) (node (node (lf 1140973581) (lf 972865486751203360) (lf 1140973581) (lf 1140973581)) (lf 69823216705591) (lf 1728691) (lf 13691125836)) (node (lf 102815008776331) (lf 5436448837) (lf 3244321) (lf 1035922479141044268)) (node (lf 7046766631) (lf 972895731106496662) (lf 3441009) (lf 118759604641880))) (node (node (node (lf 79791760605869320014184452) (lf 855766397941694486) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 1482805) (lf 66528037642313) (lf 112161863598126)) (node (node (lf 1204243) (lf 8560172052492199690288) (lf 1204243) (lf 1204243)) (lf 13624713411) (lf 17114783959) (lf 14228062292)) (node (lf 17044242358287) (lf 130855776895174) (lf 3391797) (lf 95665028546606)) (node (lf 3959775267) (lf 1008925627905638552) (lf 3219847) (lf 6493920524759159963662))) (node (node (node (lf 10403029131) (lf 972878684917268506) (lf 10403029131) (lf 10403029131)) (lf 12416516248) (lf 7584194637) (lf 12080332852)) (node (node (lf 10182981044251920580612) (lf 972881979425620030) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 127008023109831) (lf 17114783935) (lf 15435956326)) (node (lf 855771900802187406) (lf 6107603027) (lf 3473729) (lf 1144026463994478646)) (node (lf 11611234469) (lf 53332690034719) (lf 14227767301) (lf 720654011073822734))) (node (node (node (lf 918828891648401540) (lf 101165807829024) (lf 918828891648401540) (lf 918828891648401540)) (lf 1532085) (lf 17114718415) (lf 17046683702)) (node (lf 2214797333) (lf 15638012101) (lf 3195149) (lf 1144001175227400222)) (node (lf 801734203301724323) (lf 118761551593620) (lf 3391835) (lf 1144027563506221134)) (node (lf 105015105872015) (lf 69825364353055) (lf 94568603549726) (lf 8560009907512451268628))))))
set_option maxRecDepth 524288 in
private def p15899 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x70c10349b3838611724d8c481054e138a4d7c27509412646187847b132125c608180f0929f12e40c78971129e095a4d6c439086526ae2ab84c6935308b413440f5820a03d24d3c5430931269621c841a93470ac446849a188a60f324cfc20f056926761b1837a93370b3c1bc499984e604924cbc049078926560dd826a813b08cc250406780ce02720e7c1cd039e0e8a4c9c06111fd263e254898e93230b7c19f42c185820b524c7c29b09b12636113890293170c1c08a85b4930f164c4c38194931305e40c5498782ea106a4c2c2bd05c125ee096838c92c311e425e82f9060210c24afc36306f125660d48194807f01cc296803e928f162c26185718ae216c248cc1c9041524560da844291eb155c2c048eb840e08240e381968213042407045558546155424945c5819a0382275c51309d51706169836307660de22dec30f065516de03280968b6b06ec29a45af85a610622d6c1b30885169e2b585730715168e05b809a8683115c1a045a1857a0b9229ac4d112b1025601b80948423084429a4599899a23aa2c5c4b7128d162626888f48aff00c44b0456f882a15ba212c46d12310efe14e8914859713341df426b89a209aa0c1c415084903ae011818280e70094165401f803e01ca03ac01f00e901de00f807681d300c40754083806203a2017c02f010502160178084832300cc0c842cd804a0b3206fc02101bd136626684d8884f105421345318b8214c227ac5c509e915c62e2858a8acb17142b845458b8a1512295c5990a55140e2cc85028a77166429d450b8b32142a2b1c5af0ac9150e2b1854288ab168c22a45678b4616822abc5b70b6915062db85408a5b155c2b345298b1214b2274c5bd09d113ee2de8528893316b424c44f58b4e126201fc4fb007d13ce27a803e89d713cc01f400b89d6002a2aac5550ac6173426e449387ee0a8c08a8269092e133413584530926112c26e85c70b8215fc1e64933899a24ca133c4d104cd09b6268826c84d3134413444dd899a13721e6c4cf0799252601b897a923700e44af4909806e252203cc0bb00f10b8e01e82e285d3120c48d4029805224220cac03b0329065e01d819685cb00f417242e7807a0ba2170c03d05c1066601e82e680fb00ec0cc4027804e01f203dc02700f5038e01480e281c300a40704099806e026204ec037013903ce01c80f281ef00e407b40f5807203d204dc0370135025e01b809680ff009c03f40f1807203c20c5c02b03150b5601682d489d313a40054095812a260e033898180d211724bfc1cf039a25f6250836986d20dac00e497b80d2025a4bcc037007608124bbc10f02e125d6187834292e70034007812292e3105423984b9031e109a299c5a30a65170e2e182b692df06f44a648f5837a23d24b6c1dd08b915b62d1856c92d70fbc26a4969845609024b3c23d094125960dd894c92c708a412b45618ac212642b185ac8b7f15342ac456f88de109227bc5af09ee00fa291c56f02d2155c29145a9872a05822bac5750a2716f4289451f8b8216a424c451782d2147c28b45778aee143e2df850e92c30304075495f820a03c24aec2590b9215262db85488b5716dc2d584988a7f170429f45798a36141e2de85068a3f16bc28f44ff8b7e13fa293c03f0306149c27a44f9807e13e42bc495b806e082a093c5c30569049609380110249256613589550799255e16282bd06f10c4611d8239062125562aa85630b05254e268829f077d15ce2db857292a3158c2aa494f8a9616462d18590922f134414f891683df083c0f744d7899a135c2498266929b134414489169297014c112491d88c224724a4c0b7012d251e16d84248a3316f428c494589f200fa4a1c1af088525061b0838c926f0ecc49b459788d2135222ac59708a924fe1a5848a927b072422e493b83920a9c24084e3093a09f249cc09306850cae169832a926f0d8c1d04935893e0dea2bec5c50af9136e26684da926711d426d43bf896a13621dec3bd00a20efa1d1c36506ce0072110c2a909c5087e110804b043d0e7e1d1849b073d24c618b8315003924be26684b108de135a214c4150851165623d82df098210da2c9c1a9034a106a278c4f10b26115229bc45503da16542e08536925b17042bf431186260c4400e44ed89da15fa495c4a1058f01b416380d9003924a610a8488924f0ecc1bd49258b1e17222b4c5a30ad1248e0b7859a8a6b118448c84890a6a17142cd492188d2247e26684d6923b0854245491b8126072415282068b1f16dc2c74919837208440f6425d84ba115248bc22d04cd24560de822d04d9135626684d48a73168c29c44f98b3213e2171c2bd05c5244e05e817080f3009c0f28078819f143c2df851c819b033c06684a09223127424f839c910b21bc0d18884885f10bc22e490f921e224c177889c921f0bcc178888e921b11ec485c30f08b9242606580e0920f0ab424082b0920b04340b54903897a1282480c1e711fd0486139812091ff009c03c45278b7e149a47ec1a5007605d40cb48fb89060d1a2a6c5c50a9913b627685c689df13bc2b048f985a6107a47bc5c70a9f17042a748f58456099a479c2ff088509762e0859484b70974027825a91e30eb425688ef894a131a476c4cf022a09aa475c20f08ee0a6415a84d70b8715640b7c5c50b8505b60b6804902dd23a6024804f0449) (q (ReplayFast.packedGroup 6 0xbdc1714a118906024c10549d1853e284448b496983760a7c13347eb84262742284c13502721faa11bc2370a110406252896881bf040406f49d1851627d426b456386020f1221ac47d086914160d5818a89ef147c2a38256859b02ac19082cd0a0a01da039c053009a0892002c0250ac613dc00280728f2b07f422e41d1825e28920bec17d03a11dfe08580e280d701b4035845c8ef701b418c45938b26065a284c23500390cd619a813d0a111bee0ba89d08deb08ac26b8a230485146611a823712610fee1fd86f70dea0fb437d43fb87f61dec1fa879487f70fec1f8877e8413013428c4201841211641004a318b8e153c4d44947896e0eac4a340838182020a4e9c0f913a5275616a8401057e0cfa06cc0d913a925161918057128928760278a1c928b027c03a450b928a14840b4442b8856110a200c2bd05ee0b52042c0a5066a101c1e380850a16100202cc05900e928be07f8139145d289e25f85768a2f03ec096851701d1020e07c8a27010528be06080ce945b03440794a2b80ba02cc03d4a21819203ca505c3c7028e18420bcc1790479038e06680e2800f001c03a434182722882031c2bd0b420b8423d843280c30184031845c834b0694505402180420d02514c0b311fd24a61b183a48aef11fc27144d7851616221c3c2ab03290cf614781bb09ad07ee25a8295125107ce19d833d08b9076e0f981fb08b907561c380e8836b075422281da81bf037c2bb83b0835b06d40d6841a944f145406f40cf82d2033c06f4a2580b600ba041c0c10105279602889e4836306c412f457580ba0262130c05100a609821cdc0e90aea0ec2081c1030735288e2a6853c944303ec0744a1f81120d0a50ec04b02e1286e14489650b7e0ae250cc4690952247a27cc4f90761285e0bd823c87370324070436786ce03ca1ccc0f307320e6c2504a158192040c0794a0b82ea062a3c8c3610f2127c621b8959086126ae20f81af0831263601c803702c5194605e89768c830d841e64601852a0b2c4d585c88baf12d448f407180e219322eac4c106c612822c5c4150b1501c632383cb00e2193a0d0c47f044101c63248071141619440d08645095a0eb4300898d0c8217542eb83cf07a2190c31f81cf121526364fc846b079e0f44321863f13e228542614601895a27e423f84790c82251c32541a180e20d8c0d040719416194432386010c8a0f2c3248361099e27e432784ad075a131c2dc85b30a66159c038844708ce147c4c6864a93db0f3c32146018c9e1804325843b08ce27b44fc84c5142b16e42b3863905021872300ca0b0ca212fc23c822107961802506c2df13720e741d28437123606a400b81948343283432140238342008a300c60114161944323864902da0f7c0b3888304b608cc48140e781ce20b24a3c46b082a10ec4a3439d85be13041ce496b896625aa505ca15141501c6140861d042a118431c848b08720d3c1a986410c7e0c3c50081db00e20cb250ac4031427134c2734a1192a2173448f4a0f852a247a506c3cf14170f2c3244a09923e112c133436f8a82155c2d5824306de131a1e5c3cb0c8d281e2628a058aae167a4f7c21503ad0f2e272865113de19341e5861d042a193c2728651140711a42548929824e247a1e5c3cb050218f231cc46112510f2e27286510c9e12a43268469051e247c2e4855713f20f2c21c84c487971394328864f09521934234828f123e171c2a7863908a60f2c135463989ca194432784a90c9a11a4147891f0b8e153c2e4854113f2280c0dd861d050618e41158a010481280e14789fb04ce1184115861d050618e2132c44f04ca147a500c181083527fe4e2891e93fb08ac28f85b30989269e4e48229134d13d611484f493f711a414789cc93f3193c252863904fe0a0c326863d0c3a085431d89f7851225944fac5bf056927ce1e8864693e310e42d749ef852a18ea4f6c4af0c75271e169841f049e0df2398c24f06fd1cae4e385c88a5b1cc414f872a8a4b0b4c1be40d581e6034e06a80d30941148e187850f890626ca279c1c7032611f41014359815e148c1ac434592160b521a0c4f30a1e037a0b9c341068903ae23c84e2804700cc0b98023032213ec29280ea8a0b14b428249e993d2110a4f5c05313d3013c1e149bd809e26f2086c10d02e125d623f897493cf126c1bd49e1821e27844f2c04d02e1278e22b832c82370f1c08d49e1821e0f0a293c559056d008e011843d0a4d277e088825e93bb02e44bb422380a6088a4edc5670abd27661b984a093af012c22140d781ae017c13a812893ab035c25049d38182037a125c24b01c127460d281948b0f032c071450b8a16161a284c057010a01d427f85088a3301241e1411b80b2007c08d851909f9273e02e80b3012d135e0b7854d09ad2736268848f08aa154c2e584d6891f123c24a89cb923e23dc13349c39262270a4e4c2290481271e2ab84c48f2312b41d683d90715028e05180a110e91d7605780a50fb11d36025804904c1129e3a6875d094e1e423a6c4a3094a1d32492c4b1125e24942b745a185ee16824e2c5570b9114562878514938711ec22e44dd88ee13723eec13f0fb927062818510937f08ac13449bd8092088a3cbc1c904f91e3e25484d887530ea43c383af0f2d0ea61d683a90f1d26ee1148258937311ec26082df086126de11485aa936b) (ReplayFast.packedGroup 6 0xeaa2b0c21504261c1a1d5c4a3099e0d7c3cf83ab0d161b1425f86610bd2179c12d8677095e08a4140862f042a158424082a703921d9422e872f12f915863178649043e256c3cc856092fb0c4c188897c8f3f0d7c26784a306da1a2c140862f042a130c36b825b136e1e7c3cc896111d20f1250dca1b079e1b441e78a4d0cea293e37e82830c5929361e7827f0d11292e33a8967052210942dc4a498c0e28fe15585769437005450d8a3f0db1290e26f84e101bb01ac06e4a3f8cee1bf4141862e9437005413f868a93eb00544fa83cf07aa1a6a502c977021e01341e24a018cee099433049f58d3a0f4c36649b78cee19844d6c9670b6213d625784f4934f0d3c45b443188f210c23b2c4bf12f1130e233843b0956130a016c213005909961328764805b11b4245402b805a00ac20f42bb82ce0a4c15d499f82ce0a4c15b497989020aac2714967895e131a4adc291133d25360308026892b113c24a826689d313a427e4947822a1b5249fc9c9056a060410681e892570a4431e491b89060d0a164c43905921062488c48109c514ae2958520807700ec01e84369213116c0f449058e42083c39f48d5895e08a41b745798af205a241cc43b095613123e3c28701d5005627280150dd1002e294800a8033006400d8966802b139400a86e68f2f0a244d444c3898618e206ec0d902510056272867f01ba139400a87858dfa18da0d8c8e903610376272867f0506139400a81d30cd209942a8894d01ba0d7c36a4015802a1da627286928ec710942af82b4884b11b429c8567084a1d8c31c476788ce10ec50247658aa203744a64763831a26b23b0c1bd042627d4133474d88f212f421945838ab20ad2132c2890eb60ad410c87eb0456128c2c140dd85121d6c15a82190e9a12bc3f5822b09a2128c22782650932269c2a385b30a8603723a6c7eb0456128c144875b13520ad42a882190b0715042a485570202037612180dd0e9909b626885810b0616ac4a8844f04d91d6e257822b09a215742ad836f0a9e113c4a6436f89460dba3a6c4af12e2008c4b1472393ea253237fc21514351bf610a89f68de7085415c417f838e064c0bf46ed831a10ca18ec31d09150cb6187832c89ef1e7427b46eb895e26da2c9c74d1209142614882b88a0b21e44248143104500562728014857f0afc18c44f1894e220c412814b0fb5129e284883b027a1f1a220c84b1106050c412442d88d624fa213c18f084d1006194845c87830a9c3cb40158502005217dc30f127102ee05d807e85ab0afc16a401584fe005417d43458872280217dc6e70c6e085415a855d0a82155c1b684a70dd219fc4b88439083606044e4866885ef085437342c791d202f40b542c191b620e41c488d484a700e401b8160834f100420c82fb1481005600a84e504fe0a0417b81c9050e0db425383c1146a069c02386e90dc6094c1a2846708e21e12129c2530eb608a43b342538cfe094c213404788fa1174163842d044a011c020808704160b040c9892a885b11040d5841a858f11f422e8979040606941608193083e128401682c687830db42538227047228e437b86f308ca11f437186e9068b1b9c2558415087619fc4b885b90b66159c51f86390e450bde272867f05220f2a036c461037213c200ac4e50dda0724140827f050e0db43978a390dee005424e827d05ee01b423e83c10402289403281230032290a036c45d0406082c03682bf068a242217bc59305830694216841a802b09fc140828709ca1bb40e4872f0dee28e41b684a70582127c11d86f3090611f417b82e3078200541fdc91112360e9200ac6ed09060fec00a43c18dee16b4282841a802b1bb423e84830dfe1bf4143836d04021bac51283c113c601245228015012d1bfe3b482930dfd0b060e4872f147200b437b827d094225cc06c82c70582048c22e805f13c51bf63b382930df91bae376847d09061bac14987630eca251c3b0472f847227a413e46f3805a072422e82bf05aa0c4401d895a8ddb1bb414b82930e5d1bb637682910de5291e221841a948b0b54520c9ab0886106217bc1a505ee106a37bca3900a60bfc52046eb8dd61bdc10a83ab1195290e4f182d49483062c20d44278956119c21d84270ae213120ecc46103b1281631c8a0512e128fe267835f0a3d28f620d88f3083d28ee0f1841b083e0bfc2d644c3940a130a1ccc20b016e08920d3ca35023a07241748093142223a40d38225017a05841cc81729473107c4d5818a9273120c49c4a37852a10aa51ac1c9054a09f226cc29b07ee13622a5c29b07ee136a278c63909e2166a0f6c25703da14e42a54089811205ca519c4b502de153448f844b129928be2e684ef0b92152415b80fb04b128a6234821503f512461fb811509b613642258449092214d2503c2fb05c127a6009801702452746503848892e312bc262460189521802067c0ff019d145e25a89d0859b0bbc1664335814e0cd2042c0c50a2d016e02d808488a3102451740c9819225c2132c45104c925a618089e8891f111c247455587ee1552108c46d0421175e1168968885711a42eb42f7835210aa031c2f700c5075607e81d48b1711c42c540a3814a028a3aec0b10eb915fe07c857e8adf12c42b743bf89a20efa31ec0710c79289602e8a289447041c2c34575816615d2075c4bd01d5261617b898485c7))) (q (q (ReplayFast.packedGroup 6 0x128c01184a50cd1008e0e9800109460a2411686690dce1fac01182a30da9008e25785510a9a15042a485570ab20904121825712e20adc15a80ff0432008a151c289045a13442578797092a0f2415144a38506126600087850dcd10d64c2843489270304010449188721322237c41b034a10ca151c4a50932147c2a185b304820d14262421b8546086a02dc14700b510a62588428831f08b40c7896e886312f421844658f42147a22ac04d132d112e04988fa885b0414078c0d301e1102e22f842c8763011c0008014875f1304504439d8a92123a1cdc4a3075e259a1c2c34f09150c9e1a9845f09150b2624382c9064d0e0e252897086bf13440dd846108a90d762ab848e85eb0bf41be42b1808e1e2a063c483018d086e24988f7092103f622483cc81d30e8426082e28003134c381800081bf0f44316400181be000414180e90c5e0a7c5198559056a083415b822d095e123c2a48257031a0964269826301fa04ac09681390562049443140fd895e08b423b85ff0c660f2c0498469090608140db851681d30a7c5198559056a0adc056822d095e123c2a4825901f6095c000828301be155c2c7847701fa171c2a789a9122e031409681bf01d1075621d858a81fb286448f84750e29000606f8001094a0a7c11684af091e155c2c7854908ee0d7410d8a3304b2095c2ac82b5056e03ec05680fd089606fc48f85c70a9e07544d440fd922e145c4a8846908de173407e89528437037c00084a5053e08b4257848f0aae163c2a484770e8a171c2e6854f09de26a448b81bf145e0ad415b825904ae02b40eac12d018a03a60b4819d0a36148428984fb0a76064410d843b0ade075426440df80021294257822d08ee0d740dd85d70a2e2544234846f08ea17344a980df0dbe0f8c1f583dd0efa1e243aa87930e7e17f42fd840b0df1037e2eb89510b9a254c2a685590376145c237846908ca0a7c11684af091e152423b835d01be1af44fb82b704b2095c1068139031a0bd41f786d90dbe03a436342f58e7e1be4049820508b624e207ec74b0eb21d5c3aa83ef0ea203a61b1838281bf175c4a885cd12a606ec28b847508de11a414f822d095e123c2a4835d0eee1e043c1825901ca1df41f7877906c60ecc4f840c781260812000c29f045a12bc24785570a8216ac1ad80df0002090c26380db074e0dea000c4af053e08b42d5848f0aae152423b835d06be28cc4b3897104b2095c2ac82f5033e00c4063838501fa0ad415b80ad073a0a0c000899f01d217442754001876213e42bd8001073617da1cec29f045a28cc2ac82b5056e02b4257848f0a92095c2ab896704b203f42d58385006225c40cf82f508ee0d7420783b109f215ec00085f9073714a441c819087070ecc1ce435f8bae25442a685cd0ab2254c14f822d095e123c2ab835f12a612bc14f822d0b56123c2ab854906ba259c4b882b704b20bd41c180fb0272031c1cd440b8baa0b7c049851911f50d7e4b3840b056d037e269835f01be1c0e20184e686bf12bc14f822d0b56123c2ab854908ee0d741af82830e3a1c6c381896712e2096412b883908720e140c6871914021c5a38ec4af053e08b42d5835b091e155c1ae81bb0bae145c4a8846908de11d42e6878d0eee254c4b38383074e0e743c3435f895e1c9c3a5896712e2096412b883908720e140c6874914021d1a06fc4af053e08b42d5848f0aae15242a0835d12e2090c263825901820bd41c280de86bb128c14f84af045a1c8451985ab08ee123c46a85b106be0d742a4897104ae10e40c6872905061b4437e88390e3a26e438f472189460a7c257822d146616ac23b848f11aa16c41af835d0a9225c412b8439031a1cec39482830e421c1438e883914021c7a394c7290eaa1d3c41c8a010ea51cee14f822d095e123c2a48257031a11dc37e81bb0a2e11bc23a87830ef2280439d4a1b84c60a12504c2df07491d1650c891f08ea1d12500c4c108fa10ca4f8c4c107411bb623c84bd0dd91e0623484750f01235614f822d09521344247844f11a9063e0c785510a92095a07bc0d301ed080e47e8202830710ec0c145978952165a276c4ed12d5272e234896a80d701ac09449b791ee28624bdc3fd12f511de1508477037a272a103c093090624e422d820692fb05bc2a68a08885311bc21446f783161bdc523495b8fd619224aac4bf094114be19e852e8f3f12a42cc4799848e128212ec54f092a09723adc2df098211ec4f8474185321d6a29bc55d12b511ce20a8473031e14da100c09304011cd63f587348e4b1584392820f0e81011e02384e68b5713342d545e389a2153c2f1475b88ee247a1b7c28f09521334115844f06de123e2a8848e8b57113c24c85ab12a2123e2e48a08889f113c247472f92aa0f32383c16102ba019404c45e5890224f2111c04d0445011e269804684ef09dc22e45e3892a147a1d5c28d04cd099625f8220808f27d450d83ab075e128c13283cf0e0e19d4368862d09861b3c23c82150bc6179437e89670d1216ec15381c909de117415d83110c22011c1e047078da218b426186cf097a11e452586468bcf1044462426583a60f3c32f86d10bce191c14086890cea09943ad899f06ba18443b286c28bcf1fac14086888757005436680150db2286c00a83ab0bce18bc2f4c6fd0ced179e0e9835f14010eae50d89f5002a) (ReplayFast.packedGroup 6 0x200c19982c4866b20143d387f90f7e201c19183348f171f2c22887ec8f0b104420488c68ebb04fc3c240a381461d743f245e7881e179a061c87b10121f9c061885a8f130c041e147878f6a22ec4008871106622dc05584508e0b085410987048efb1ff43f881350f81011620b82510efa0114479477d88fa1df202bc80b0f761fa402b88368ed31ca40c38324808b01143b4477d893a00ec3b4c2d1046d072e3fe87f502622032079c1cb13020812008c01101e5145607984df01a50bb61768492858b261417082c506f912464bc809881c7204c3fb87f301c6204202bc0570921140609e8135108d046e1b98798818b03140a1811a89f71ffc249882e87c70f8c1ec86d483fb15fc28a89d2833b07f40d1819d114d07f6451819f1169051640d884d026a1f4a097c12f028a04c40a087c4825f1d64097812d0f9104fe275813f025a04cc3e6406783fa019a275c4eb027e1df2275c7cf102a052c42944c98c06059c33040f981f603e43fc449189f6007a123c283048d0e6e00086e686d30da433d4247848e00b433d84e506d3008c3724247805a127412342bb804619fa123c67b0c661b643728001095e1b9c4b289f70bf6154410786170ae6155c3268765147e1b1c36886af075a1e441b484c905ae1b7c21c843084670f74361402d84661a3c11987870d0219ac34887690d1612bc280849d0506188c016839b048e1a12016c21506a6117c2dc85b10b76159c0b784ef09d600b449082bb0d0618f45248692848f08cc3358691095e127c124824706f6106c1d384908f0f08cc33586910ed21a2c280849f0506188c10a82b50aba155c1cd89c70d091da6119876904661a3c28dc66b050628a431145018466146c335892b0a3608cc280849d0cd60a544bc86928afb0a2433e451b893a140428d8289051625e431d43378cde19dc33d86730cea19e41a783368a3b191c32483d10c7d146e144828f0cfd1406280828d05121812280c2330c0e0a4c33544ff822a15f42a689a111d90d0623e89b2844b06ac0f1822482ef05dc0c54007815e04e419185010a36147428984ff000e0d0209fc12f027d1e163e88849026a205a3b0c4bb0cfd08f6009823c832f05ec0cb475f8d8a0fbc366429d853a0a843af4757816e01523a7c6130d1604543664163931a058c0ae80b500a908f6008823c8e6f0fbc1f986a686930d4c1a486ae8e331b6434e834b0d551be625a82568ddb207c09a87d483db06340f646eb8456099a297c45f06a61be2215ca3108550c7623481bb042a0a3c19e852f139a166c18e42f585ea0dea1afc28f123e23dc4df426b83760d7c2a9826a8b4f0854107873689bb036c1bd449785421372134c49704d114be0dd8469042a14bc0ec451981c2005c0c5447185161d8219bc4b705b611c41f6830b06c2169c19b402b8056146211bc02b046d073e01581ce89b700ac4e143a3805625fa1c1c02b12610c9601583a2803b00ac00e40558056015218fc31f064a136a18fc7b9063e1eda012c383004a16c22e8c4d313e91406053874e87f7127c1fd4259895e096222bc4570e3113d61878a1e807f0c5c01f4483894a26b2225c4b312f50c8626085d080eb11844f74025894a13d2004c4a50dd5001614a8a3280070c84002850100ea000c00480248757103444d41f383be07ca071c389010900ce085875701c5002e019800b0321030e05080c283a302840e8436985b61e42026c04d13ad0d1e0498483054a2462077c02b0906130416f843708960d1c0c9893106d203bc1d24059814e0162188c5570a9212bc1c1825708721bb2048c02b062224f2037c1bb075500fe0e5809100dd0096012832105de00fa3c1c291134d063e144818e89b70c8c45e4477845611da093c12709b5122623484888f0311a431c44938062124a0a3c295056904fe0a3813f10591df63f081430f891de624f837c8eef126c1be4759909a1f7441340e787ca039a08ec11d047628d23abc37509411cae39586b88eab1a141e786888af326e434640c3818604bc0674021818600820e8c12f0af207423a9c67300021a1a3a8c5dd0be600042ed449381f2124a3a7c40901f605a23a5c2890cfd1d264a3861a8e8f1ba43a2c67f00461a4a029c11104be014c1e2473f82060e8239dc363124d1cc637186e908761b9a395c0470db50bfe17f89d48847238c45484230886239a394c479097a00ea37cc2130df200b20f7c1b903dd1c9e25a829512c500f601c803d07491c8606483a087f712741fd471f87c20d2447244b9861e246a0c7c4b9031d1c7626082df08f60ebc250843701a6285a1a3c317011e0d1a215c29f08551c6621b84330586281a0e6c239039a09f203cc06100f11c5e0dc820f08e503f60b7857d06c20fbc07e896a8e2b2694244470382ba01940b046f993b60ae2378c12d056d17f61b08115079917ee4b285bf133d17e614d82950c0917de14d82950de1175e35f83cf0da517561f989328ba311ec506442985ae063421445c388ea0fcc26a458b887624922bdc4a90e56165a2b7c689076219d229dc47f067d14a617c82e48a43084c205451f8536170c3c740bd817a089227dc9c113a513e61698330898b129426244eb842a102a251c4b5141d126614d8692868b12942a0855713920d141c144958022012407041b5830206d2151c8f905a61cc2011c4990002)) (q (ReplayFast.packedGroup 6 0x223a0a5c2fd05a9051624084e108fe1c1a079c23504a1001e272800681c704cc28880ce800f001c1de401b92c2006c21840b3816613aa067c4fb027204b442c409f88b21e640f44033813e00ca05fc4bd1206027e12481c480f716843bb405b83660bc2003c4e500b611fc104807b000e015e08583770f121062003c05b000e0c3c028c2d3065d001e17c828300a2126c26f84bd0eee0bd44b4825b0b420f0c0278105147a28ec47e819d01420db419a800701e6052c3c240518506016c17c836d03a615dc130878d03ba01441808145017e1e3c15581f7013e033c253834900ad033e43f84eb069102fe14082611212143c031c06301521e1410989f30c7d02a6330895b0d15018e43f886f042618fc1a9864880a3016c2bb81dd0f1a0a04141826105f211fc1b681d3074e100420c841b030a0624028804313b2060406280a9070602fc067806303e60e1c07180b3082d038e050819e819f02841138431032e06740798423019e0aac26484a50482150c2dd883912ce19e2067c2ad0256087439a80cf01c5108e36d86e10da61b2420883d9084501ee03081e1121601ea265c131026e2082130c11104c20f0a20bc6090c220f44309414588fe105c0628317028910be187832e869318241a9861285f3104c4f042e1882605b2035c0d904e601aa125c3770496107a00dc74d05c2006c0ca42cd83be04d419b424b8216033412580328587185421d8618833f067c02b421d88761a3432587eb0cc5081608280d483bf1c641a4834f0d29066617c8198818b077c22e405b80b6079c2728209018a138403088f900f507760828514818b139407589690835016e141805b09be03140e2c10b0b89031602d84e10f0e1394104897705060db40e983a703ba02841b381c5043a070c4d981e904b625240c0820511fa25841618439082e031426484f10502186425284cb0b6614fc4e481010ddd031606287ad059a21fa10ec4e5041225dc3c3805b06ce071414082ac838b13840ad82ab013207144c041dd80b6137c27084e503c607743c7845d03ea087422b8a3c80b71394075896900b60ddc20c405b89ca03ac4b48787041225dc1b684d30f160d9c0ae83350836077c101809b01f2186402d843b0c29016e02d82b3085d0d9e08283c306ce0bd23c7c9bd04460f0a3c3c7870f1b0a04521478789ca030c104897705021e2c3c681df0f0e080e075848104051e360f481c30f0d1e2e0758a3a8f0f1c1c09247438e8622d2217c7e31142282c42a42c38e9a10c4161842e8efb0acc466477b81420d523bac77b057e1dd2102c48104091dd61b2837c8ed70a44455457f820a10063c483c307330bf420c40c3820a28b202dc8c90186016a07fc45d08020c62010c0ff00410c960d58399043d08960f1821e84170c044a141c78832062e180857e828b29040c2837d0e520c92055c0a106da0cd4003814b015502de05080f2815308940f181ab016e06940c5821f1312071c24089d909be082a050c0a1015100d601a8131025a20ca01ac857026e205a018c0350062210a001c145000622ba3a1c2b311a514064748742800714040508002833f067c3fd45018ed61402001c8ad00061eca3b5c0fb1062121441e40c5909e1ebc44880c5105102c60fb82ac814302b405040a9814202c405440ab881222ca052c0a501551d0e104894b07851cd6208840911cd09ee13d84a0863f0cc418f87850e861cd43b541338eea04b409988468eeb208409c88688eb3050c41540b3827e1d740598511890a1442228c17305f2144a179c0650685001e1b68335000e08640a5400786da0cd40558007026e20c20a5c2170566052a003c36d0156001c1798830866b0cd43c340a5910a052c05280a8866b09540568335090a23744068451107d0cd6470880f08a2210212ac88d090a221a055c8850a1a21d405587aa818304f419a886f0f0a0304418413d8ac204ee3828213042a0f443804135919a20dc12a88a4825f095443640f9827604ba051c77d01f2028c3c58135027a211207cc0f90fbd140607d8836816714043eb405d8166017424889ce8a231444096813310891d5e4118485105d0d561aa850c86af04f43e1405b90921f6402d887886ab243c442835706a915fe22181af083d144e23f834302e60c54172451190ce04e440e40a3815a028a0a4c0eb090223aa097c759025e1f3c0a488148a1b14443fe435983b6087a079c14b01e503060608359019d13ee40b813310690e9641d813310310e26096813910c10bce4e980c10a1a033c28980af0afe23041c488c685df289c25f80eb05c60e92176c1e708350bae26f826f0941052e0a5889510561ff4176889c829712140a5414585de0512054c0a90f61052e27d82eb112d02ae055814a85df0bbc17988be8a231fe424287fe86af13ec242814a81871e1406142c385860b821aac90f092620aa0cfc82513a6144428187ad128a1f6a079c7f910d621ec0cf814a812f03cc04b42f1806e1d5a0a2c8c905e222f209dc12f028a04ec09b87c286a3241c3ca82ac814b0d5c1aa83510ee9028605080a7015e1ee2050c7ab015621d204fc0a1013e02ac05287a2813f1ec404f87de8143029c05780a10f490d6605780a10fd1052e43a887b10460bcc24940f99056052c44d4007901220143d387f9100e1fbc1798007064603e409c838906b2) (ReplayFast.packedGroup 6 0x6627384bf06c60df44ec803d13ba057c05084e10552018402e828303c2006407f405d80c20a144a682cf046d015e01589dd0052139c25f897900c628ac02e830f0a76068423f8057072a0e4408d406389ce00a401589dd02b603b41ca8563078a10c417e81c680a3102446c402b805601440c4824a80a300ac0c4877e805701941b1809f00c605944bb84e7008202d40288955097e15dc4bc847f03420d0c143802b0a3a02a42978144811f18d431180010c41018e04f802900ca0284047836309ce255425f8979034200f4196809905ba08dc03140a182e60e540ad409f89ce12fc4bc809f03be030c457409f80be019204cc4bf0aee055c4944065940a00a4032815d072e067405f814313c6138a032c06502ae00a404c809309ce12fc2708221065a027c14280a10832062c20f81870eb5028617e89d4813f0cb4141809f0602275420f8a410df6165204fc0a1065a02dc0c2817d063d02660ab84e7097e138422a898301450196014815b01da0f142b1839880bf0d8c292404d83ce23e2014c02902aa054c032805f06c6139c25f857712f203ac1778099009a106202fc02900ca055427384bf0aee25e422a80988053017c08780d11446027c01440d180be053c0a680d106c60df417784e681a3281402fc05f021600a40cb809f84920d8c4aa84e680bf06542d4817300be0654068836306fa027c06b89d8813f017c1b1819501a226bc27380d9094225e427189e3013e077c09e88ae80bf017c0c4c4bf09cd017e02f818909cd017e2d480d102e6017a068c39702c1017e0b080ed01a20e4c4d783c502520bf402f8331017d067651384e6832b139c25f818989c201aa0a1c1430312065435983dd0d5106561ed83e70da9062636e86ab07e61b320bec2130c9227b4323417980ae23fa028c05109e9052e3a885f482930a6429641458d021fac32b4143916623441598882826704440d6825e825b04b439b86a907f21b0a096c6cb0daa0fb435941239242248c244401b94562894194801b03c20d044868574823f228443c8485113503ce4248855090a2142067c03902b6173a065c6030fd6181a062c0c50dba0f8c36540c58ebe0f8c11940c384261472060c3010b5902ee21f843d0dc102e60998142816f052c062841a8167033c28240ab82ee117204fc45903d2027c0bc40958c32183430283b10c0d015e0f0845c80a302e44f1404583ee168a009c1e50175004624089b2800f116c19f4003833e139402b819f0022004c001800709ca14041048045097a137c05b404588fe03644f4897302460e0c17940138026067a01fc45d13260142009c00709ca1404104800305c2004406180f5002625a43c48111023e0db42de8095050a0ab401f80450289025608f847f1276025403880c104261d72009c0ab0186001c272850100060b84009874d055a07fc05980f2802702ac06184df000e004c14240ab84fe1394008847f1276030c26f800700060824237847f0155030e003801109ca1404001820901d602de228896908fe138c07587770b420cfc22d80950406106a055c09508a101f62658865025a210203dc07b110e20ac0a0885080f71d5c03d848504aa050442a407b90e205044244003833e004400182f9018601ec08580cb005201f4381827f025101f623f815505520d0c18b812880f7004423f800305f2030c03d831500fa0cec2948161097a01aa03ec011000613944f589df000e140423f82f9023e0db4061817302aa024c07584e300fa25a424d819d05ea02ac05b407b88fe0cfc1a1815501d601ec271400380060044003811f944a11fc1a18975062e009a001c19f09ca0be4001810b1442057426f8032800700441b3832d05f2004423f800702b6057404784df0552000c4b48285023e05161be8769083d000e00882f902ba0aa426f815b012627ac4ef80070a020db423f8285023e1de43bd82510df6067409e8002823f056c049803706e62764015811b82b6023c250817d08b900462728010817f077c04d401180220ef2051c49102b5026e43f877d115d006e10588f8802313940088007041201fc47f83130655004627c84e500360dd400880bf049e0ddc4b4841c8037026c23c84bd12c2001c07582c5003610dc0fa821e8037139404d84bd08f2258400882c5086e006c17080eb01ea001c13f836d055a07fc0ef80a301e7181c2ff80a58dfa181204dc4e5038e001c28082fd07860444008801b01ea25a40cc82e106da004c26f833503be029415988ae803713e427280110036042c3c48377049e107200dc4e513d6277c4f5801100360c044b482c5097a11e4075843712f20e1c37d80f2803700444f5809b09be0aac00d8012813700444f08209074e03ac04d849d0936094417a88fd07860414166409b89c608140a24013838e046c20d401189ca0044085878906ee001c4f585190839004627c84e5000e098414280110136138426f827104de0bac22e89d906ca0c640098a38813703d40038501041225dc4f5836d01d625a40cc80eb013616dc0a4807d033a077c05b80a30311026e49d81cd03be026c07c8194802308244bb8007050a0aa4008811f0eea17942bf870680230aa449d815f02ba02640828010832b065409a8604828720bc450814310a9067e27283bc832f042c2c3418985861d0a0c2c50d06aa0dc44498873090a)))) (q (q (ReplayFast.packedGroup 6 0x7cc33386e503061b2423484d500fe0d7c2e4830706161a442b986a10d620a044a0832d01ca00c20f9c1f30cca1b1c05dc0bb11dd07ce0f98a190b92155c477865d00fe0c0c183832b0cad07ce14a8195832a165c2e4855711de194a0f8c6d10daa1b4c23481f10cbe12940a782950ce907c6141862d04fe1a2414789b7132907a6083899c83cf1d2434941e58e961a4a0f1c7051209078626786e50d4219f43708213060e117c23941dd8d1e1a4433580fd0d19076e35e86bf0ce203f435d41d58cce073e0118652839710e421d8578838f1b940d9c635145219f20d7c45f08c618ca0d6c98f0c69069e3168a290ce9049e10a81268347190c31e83b10c75068607e86ac833f1b2433986b507621a1a0c3c1870d7d067612c867a831712a425a867c8313062c0c4861a833304940cbc4df04f5060e0c186d28313062430783ef0c21060e1f786c880b7016c2558182832b19d41f786728317062436583f10da906261fb83fd0d85061e33880010d09060e2338182830b0a3c335402b805605f6147860682f3247c49784b50cf105de1ff83fd0d4d058623484750d5d057e00a86c080ff0fbc03f40cf806e033a0a4c2950ce101460a48050826f103c46b4111822227ac12f41318262050409b884a82632094098881882af1b941d482b082a70064001414f895227fc263414d881a10444404143852a12d44ae84a2827f1ccc39e83b10e5904f608385c4815706bc055413984261422099c4a904560a3c4be852681530b4c47c81e7085d01fe1b080a8804f009c24a807e823f169c38840fd88760a4407e411b85220ad2087c19912ae0b9a07fc9c511dd03b637e80ed0e0103ce0dd81bd0e11016e2b88838804b016c36280ff0cee03cc34582a901d61b3436b86db099e0d8420a86d90876009413f866081e719dc25d86cd06c219dc36d84d10db21bf4317810f0dae105421d80f30235043e33b86d9045a12f451f84710c9103fe362805b021e1aac36c846b01fe1b5c36d81d50876163c2cf8639050218ba07fc46b08f212f436d84ad050209fc3178661042a118425280ff13a1043e35586c50db211ac08786d7096e1b6c0ea843b0b1e16442cf85b90c72131408f410f8db21a2c02d810f055619dc32486fd0fd6047e317811b85061982087c05b097a11e436c868b09a21b1436683610db612b40878677045a1bf4144862f06820a0c22b866104b6063425284f6821f1b6432482130fd60a2c33082830ec618ba085c51906fd03fe21c846e81fb253c246842681e712944fe40f186c20c2c39783be81db08b423840e384520c4206cc35b09ba090a02dc6dd00b6029e14080a70c5d035e1b2899a81a30b4c51c40c3845a0e7437c4029854200a42c440bf893e02fa060c0050a4d02fe0e7827c817703f42d8405b80b61b6a05cc635075a18aa05bc1a502ee2842056c49b06f101f6056807c816b1d4c36440b18bce02c443a40b3896612d433940b1881a21da056c40508122222054c46909da0f32053c6d9145219da050c65b079e197a04fc6290ce228a435e40999452181204bc22b0bc501f6445840f11bd01ee03e807b0756227a03ec4050812101c44c407b881e104447240798dca1a3c1cd867a80d31a8402fc3d10da5016e36e867700021a2a028c739053a1dba022c4a9051e08ac1ae88ee806710440284031944a0584139815a805323dc24b4019805200643288033076e0d8c1da84e708fe289c03c819505d60cb402280b10062105a022c7650142089402d841a806700a400c84e7144e01a40fb81f5006605cc2ca81a680670c3c0ed84b8805300cc014801903c6106a019c4e7097e006410f8045122100a6014836309ce255400c80c101d609bc23c84bf00661de402f8045050625b411e82be808b017c00c84e70ca2087c3b28045082d017e01484e7097e00cc02f40298032194403484e7097e12042718765008a00a2035c3cf0c1901160228999006300c40294069937a088c1e2406783e207e422e4057843e0d6447d4053813213ac376813906ad013e0538056806312fc216401989ce12fc00c816d009e0d8c0198031144e14940ef8133013500c601884e7097e013c01983b706c60ed404f801902da13840ca82eb01e224a402983af122a13c419d835080a70df415e803500a613ac04c86ec80a7019c22e80690a4a0c6201ac0b70d560fd4366403189ce00640b6809f009e01ac0758a27076e0d8c1b684bf0066014c1be82e301e201ec01a807d015a068c24280bb039600c42498021103901ae1db84bf032a03c407180b3017203cc08f84850eb1013e27380a90602158c027844301d6139c05483010ac6013c2218479020a044422a84bf013e00640b6806b016613c40be81ff0b2a025a054c72b08aa139c04f801902da02d451380a9016f0f7c1f486a8816b1cac27080a907be0fa435486b70ba200f6187803d065902a60b3811e814f029c36e83f70d99029e1ef83eb0da9027e04f836309ce12fc00c80330a4a105a051c6190c36181c0008604813f00640144099822604fa032c0a70109018e22f831c80c3117c164405d85221c5a02bc6110c360f743094053935e049201ec06102f100ae14684988053183400dc611079e184a00cc01900360d8c2738955048a096a00dc053003300ac014805709ce12fc019836306fa0064512801b05d9) (q (ReplayFast.packedGroup 6 0xfec16b82df00b61b3a027c04f004f0d8c01384bf09ca032c04e825b02da033c44140cb8196035633a8a4f0d11032e01384e50196033e30880cd82ce002a065c02709ca01960b6802984b6220a013c6d30daa009c13f84e70b820a0c01440278daa165c2e684ef0702032c2fb825b10c2139c201873b0b820a04064802710761ef403282b6819717dc12d89a28177071c37440b78196185a053c3d10d3d021e38e8595137208d44ac400b80160094043827f050219dc05386dd0eca0aa4026821f0e4a02be12d876a814f029c043c68b015e18bc14281bb0016009436c8019010e1b7423485170ced021e043872a815f1a2c00580250506198436c84e70eca1fac026400b8c261b3439584e70db2054c00580af07e2137c36283630e422672005c6db09ce184c39586d901761984252815302da02dc366800b044e127449a80db0192033412181090a7a150409880750aba1a2c15a8281042a18ba005c4e70c261b6405d80b70d9a033c3a78281078218bc018856103720a5c23682b50016157a067c72b00ee1b1436c86db019e0a041e0821f0ac22162067c361095a1984252868b050a0a3411587eb04da19243208481060626ca05dc28304fe18bc2f4868a816f27a409281130d9a184c36d872b09ce02dc13f828104ea198403b86c501a21a7418386410b020d1433b40b78d9a02bc1f8819706c61b12057c6cd006a0fc451386c4810f01dc124899c80ff12a4022407786c6255203ac54d022a0a3413484fe8017118410a85330ace002a002c22b051e11a4002842b028615643784045808a0e9c115848f0a82129406c85aa80c702dc0d281ab040101460b386f2809b193c018863d004618ea018c64f0c7600c432284bb0c7a08b41e5864909a227e41d689670c9a16cc001864706c20f6423240318c9e193431d83cb0c7a068c37e861d00570d8c25f828302a61cfc1bd40298c5a1a24031869a800f0ecc27280070062062408b83a700520a0413f802b0d961ba437386d50c3618dc334821511de16c42dd856509de25040a082b4805700ac02686d101761842026c1c7009a17242e685730aae13bc47786650cba180c10a83610536112c15c404d8b2e263c30b402b8bfe18d430f80ff035900a608b83a700a201dc0f3802b124217242ab80290d2223bc28d86548053045430c802911de17fc14186028063001c272841307660e9c2018189019e04944298051009a0a0c03a807700621b2c34986a30c3618dc1b0828d131500c61418117005624842e3854f00fe00c4311407f843626542ff40778dce185c10d868e80eb100c1d984e5000e06241d380cf024a104c4298051009a045c2de80750dce185c34781610aa901d614180750d961a4c30d863706c207cc14685b480eb045c0158469123e17242e385570a9e01d4185807f02a9013643383a7050a013404340518da21b5436980510d1101360e980af06da0c6c1eb85850a0601dc02687a8819f0e9c1d984e5000e0a0408c85bd04fe033c37386170dca19940b0829b094a053a067c189022e033c06a86d4819f11a406784d50b92155c09688ef0da6049c364412d8cbe1974093c30b00fd0466140827f0312021c36886110daa18b405dc29b08d2049a043c117010e1b9c36386e50176199208bc0b30ec21b2a043c0d508d213542e48557010e0c1c03f86c911de197206ac6cb0dd219a41b081f311de23d41e640cf82c21abc305862702ee0a6c09340878cae23bc35040758d621a0c47789950cb20a0c313400789ca0e9c00386d10daa1b4c02886890502069a028c469008a0a3c32f8a190506172c31685330ace118410a81bb001701d40c08714800f13941d983a7000e002c36386e507de0da4347827f0cca1294300867a8017002c1d980070166014420983a708d2021c0c186c909aa172c2e485c70a7215cc2a7894101ca05740ad8287010207bc1e582a50d22259433e408780160ecc00380b3074e00a40188a29032900c613f8a290cd500a610a8469051e0cf42c1400b8766001c05983a7001618cc31a862b139617242ab88ef0c3e09fc047400b800e0e9c14182810016199437280450d1d002e1d383b30772104c003828300620a04059812b00a2033c1dd846901aa199c0c185ef0d921a4401484d506c20a3c08b8119079617242e385490ae6153c4a0838b0dd603940df815b0126021c33e86b100aa258c16d82d90336002a06ac28105060ecc05984e5074e035432e80450d0d03564e585c90aae23bc0e78654800f0144272841307760ecc1d386e90dce06d4003863705021d12003c6cb095a19a447785bb09de16c42b284a506c2074c10a84c3056a1b8c143815d050a03944a0838f01aa04b416b849d08f6001c13e41b589ca015a028c4e507660e9c08981f1036a014402bc6e904fe1d12028c3a700a209fc03c40518166044c028805702ab0a0c315846904fe1a1c147844f04d5015e181830706561a62028c11306c20fbc03f89cb06060c1c18585c90ae60e2c16b832b05061a54312827f127205cc02b821500a2055445d41b5874e0ecc272811303e2104c01886e90cd20aec1d384e50dd20ecc36584ad11de16cc49685b90ace14cc08981f106c21b9c2678693050218dc10a81f3079a04b42de86a3036a111c241867e836b11842458715064606d20f9c303060e0cac35140318166) (ReplayFast.packedGroup 6 0xbdc31b4017800e0d8c39d81e90206038402d816b075e005c02586f6803b0a0427280ba801b03d406489e6801300c4004800d0da21b9c15481cd04fe0a04272800b01a2029a006c27f0502003415482a50cd218dc33f80710dd20d1429b400d839a0074040800d042a0232006ca35093a0474006827f0502009424084e504b6054c1bd808901c204f40ef88e90135023608e81c904fe0a0433f80bb00bb19a4252876714720b4c37183450d4601742cf840b0d65020613f80710502036c10f808d004a0202046c00d04fe0234005809102a60dec058810313ca28740838162812319fc3c186b2811b1394040c25b0ed619fa00ec27f050218dc310801d00e2087c06d80ae803b09fc14080250c4e13943b2825b0016054c05c834f11ad0026018827f00120474152800d146a12740e684d309ce001c0408379020604f40ac808d00390026004828100e2036c04884d30f3e02ea048c46903f61882004c27f0da20a043198665099a19ec14a80910c9a0a9412d879d10ba0f241e382cb0b9200243724091896a1662018c6bd0502024427280310d6d024604f86c080630244018405384f2014a048c3d107a61ae2045c66706be1a42040c00706f5010602088dc8063022c34b80950d8200c427286b88063196c35f80810062084c33881db0522038c2ae811a81031afc32d848101220a0429189b30d0a1a9435b830307b602641068671069e11ac2408289014615742b5899f0672006c04082ab1369028e252855701c620e435d40998ce20a2415a83450ab9024635f865b0c52118410a80910d0a179418786a500aa167c1a28670812302443144095850618a413f868501231bf4338408b830e0a0404f400f88d2003a028c28d00a101ae0b6825b110100ee1d9803b09ca1b0201dc3b30d7e0e9c2548149030e01ac2d8816f123e24bc35d847500761a92035c4a911de09fc32d403b85be00ea022c6170036186c02280990bfd011630c801b0c3612a403586030502181c0be836f008a1832035c01b04fe028a00ec2d10039006e30b84e500361834309861901160eb43078077097e0e9c03583a1019224d2045c61301160a0c309801b0c1a096c045802b0c1e000c30883d911b5022e2ff808b014a181a045c08b04fe180a045c21508c201ac30c84a50c0a1d9c1a286150aba167c481811b00aa08e411d804d0c16072402e406b8116184403586190c22013410983630c1e000c1d683d91196087c1408283016d022e3088619093626c404a83630c1e000c1d683d107b2182446d82a304b5003600680be811300340484087801a03ba02ec00d09b5014e00683a2803b003400e4043904a04bc43e40418822222a01cc30f08fe16bc47c80a9054602aa01bc3ad1195003e19e859b0f0100360218041001a05ac0b8800f09ca052a006c00d001e17742ed814b00ba1ca415585eb031e0132007c05d05520a9414085f5009a174c3cf85f2801b0174007800d024200e42e7803700a5017604380430082003c006805d02d604a44c6408780ba010c020817109ca17d404385ec80bb017412985ce810f176c51482810ba5017601b80390256021c02e80f8810f010c020816a80bb04ac4b9405588d60e1201fc44107120e9201dc9b9060216540d484c108f600ec01f83af020a01540b9808901160c8201fc36306d626e42ca84c108f600ec19f899105fe0e0c0ba841e804b009402e830f08fe13d401f402580ba0c3c012847f09ca021c132827f04ee055c1de825b10be1b441e388da810f0094372803d010e289c3b28287027e042415a855b0a9e011c4b78770810f017423f84f5004a00f417d83bd02ae1b94158821f021222c408680b080bb01740438a3f097a035202ec02501d2017407582a90d1d0176012803d0da2017434f40e9807a0a24074802501e5021e0748025007a289c3b28287010e03ce0798722810f00942e88a27050e11fc132876501d200f439987730e1a1db43b881b9099e0c1c231807706c611cc043868c80bb0c1c267805c81d3083401284e501fe03a2084c6e5027e083c38683b10e3503fe155820681d3047c39283d103c5034e107863280bb1b7c0268633035e0172012c0250eca289c143847f04ca027401e804d01a61d6c2ca89b9031a05ec21c821100ee174431440db84260132069c0d300990366272800a819718ac37e8686804b03640b982d708fe032c07582ab043e139414384bd0006027401e802500f6059409d80db0d320d4c067c0cf118d036e28e846d0272157c2ae8567084a15cc19387130f221c3a06cc0cb01d61394001815100f60092065c0cb01ab024c155820700e6144a067c4051189032e001809d09ca0094065831500f627941728513011205440b88577020e126c1bd8a4481971394001803d08fe033c06580d513ca290206ac02500fa0a4402640cf88fe027401e8287055211740db804d01aa033a069c1dd01a603560ee86fd01fa18c2069c1bd019f078436940cb8b420cfa04ec47f09ea0c3c22e8993065900f6272800b007a19b41e88674807b11fc27a803c80b70e7c1b180e912bd009e368802709ca016c26080070e7603241cf82d70c221b5436986cf0536162a02dc0270e76032449b404f819207141d04027804e013c3668077097e05b41b1861102ce00d402d809d01a9016e36986110cbe096c252844101a6))) (q (q (ReplayFast.packedGroup 6 0xc0958067008600d41b088f90d6d019e00281df04b6235a032c025000e1894000863280a70a2412c4035812e0e341448082804f0014005804502ce009a014c02110f1009e11f805f008a019c013800502da12fc01483df006a1adc23f8a270ba20c3c22e80530add009e1b1800500ca0f7c01a80270332289a033c04500ce059c036823f00be000c1d6806a80db011411f8167000a05b4361825b07be220a035c00500d5019e02286d107be059c11f8065800a0192030c14d026e21fa02fc00509cd0176002805a805f001400540238002051200fc37f015a04f200dc02f0da9001600d80230dca06cc01182830cce1b9423484e508060a0433e80710bde17c40c5804101161a44369822903f6172c00f8005018211dc28b8143041a086410b856d031a011407d804d03a206dc2298085018e142c1f786b1069a0ce2011c02304fe0a0c02e808e8047139402f8023051e0184024836f00fe19c2030ca1b00bf017402f868f050218ca02fc05d00c20a0430f805f0c41018602e866b00be0124385405f946e0d142e4405d80ba017c13f80610cf612a400a8045068a172426c86d080c3005433d879f009a0d1414a84a90aba17240a3891f041a0ba40b0405f80ba139403c405b819a0112024c2830029001e003862880870f84043404183ca0a540c24017802e05b201cc041080e1024443400f8086104409a40078c6600e4003863705a623e41958313001e01244808330801f0b4c4d588f9001e054c085404f822a214a01cc00709ca18da003c039000e0fcc2de8626800f134c31a804f094a005400382a2809f18cc31a85af087215ea01cc6d1005e1b54272800f005e1b5406c86d30c5a1b4401d86c3075a13940a980d7002a129426186cf11f200e425e8479034a017a01dc4e502a60b4c4af402f834e1b42015c025008900661e8800a802b005433486650032195402e82810c3d00660ea80158cce199406c8015000619741d68019003b096c46d4019802a19741ec865e802b00bc26980190016005432d803b00b5006633280190eca0134109802f0cb211ac32f830b07b6133c20184d3003a0f3c32d802b043e187c3cd806c8033199432f8403097e0f3c32d83630032013c4ce402f805e195c32f83d101b100be332865f144e0c3c06c84e500c2187c04e802f042a01140b684c907be21e2030c66509ca036401580a0803b19a433384390876198c23c84bd086610c40c68067009a194c03084af0caa0ec437e822d0512196c30f82570b5e26cc2a38657060624b40008a3f05be0114006801d0cbd019e21c86690cce10ec33184bd08f2019c21940618cd2199c21d80610cc5019e0f5898680c30a9c075405f886e281c219402f80ce087a010c04d01b6034a00fc4b5053e030a007c1530545001e00384e68003003c04080010016007c2738153004200bc141828107aa0f4402f800d075a1c7a02fc05b0d6d00be06f800a8043139c0a9800b03a6085403d8a1d017a033a00fc00100be002a000c00f0102000400d8403060a11ac22f805d00e218d42e58283050215a42b685670cce1a44290840b13f6085c10c81c1037e008437084b100c2007c27e86d30a0e0fcc2aa802f0671008614780710b921524210818b0cfa1c9c4dd80050182064407d852b02d10006007846b0102117c0468263003601c400085cb0b92159c2a0840b090e085c10c843f0bb20244141865309521294115813306de0d7c010824281230174047408d8036017403885c9011a188c13f861f068a1882046c283050219541a2866a8113044c004400f8d620234359800f011a1acc14180890cb1023627286ab07a21aa2043c3d90d5102061a586b10696020432c8087011312a402e80710c4e17242a08557098a10e420d818102020a0434140878636006c0ef40818636077c00d834b0506003e007862680e302042a78a3700ba1884046866b00e2013426b82830ca501c62348a37011a19ac147891f016605e4044866f010e01c2044ca37011a19ac1478088811b28dc02e82810c4102262ea86748103020451b8185143219f2040c08108d201c6022854b00e1020651b846900e225ac3398a3700e216340c587410b860134337808701260d1c33c842902e501c651b867480c70a5433e405d801e074c0e3400f88c208542548063001e048c14a805c80c728a421c84a908c20854234841b0302018c0c2891f0b9614cc0eb81bb0cd5018e21d8439095208540e98a290cf209fc20d8419034a280c2cc82870bf201340318a0108690176335827f08c2085425484890b3e155c2628652803713940af80150e8e09fc3748669094a1b9c1408637042a118433f8345095e157400d82b502360a1c149804d008a072423e8009023a09d402e819302fe0c94279401b8dd21b9c39886e308ce2742006c00d016a0222006c6c70d8a19cc065808100e21b1436380b50d961a1c33980cb05121a9c1a7800d0506137c12d88cc801b1b1436386a7069e02d436586870ce6032c040819f0512120414180dd04b6003400d82ab119901c62918070811313943654081809a0204141865c81031fac140868680e31a641e886c280b7016c081899c80971564028403f851224fa00ec3f10bf90036095816d04b600fc00680f6802f0db4004804506da002400e84e5050209fc2c98017058e05940c4851f1166) (ReplayFast.packedGroup 5 0x2c1ec83810052137c01982ab02da011402d81150cd603dc0734033800a002c1c0801f043e008401980370006232c01a80b9075a059437f867c806f18cc4fb867a806b0014058800a80670e0434780330d2100a6002800b07b200a2011c01f004500ce0018036802f005c002800b07b200f401a82ab000a002c1ec803d0702007c02682ad004a00fc1d6821f0042232c08889e10066220a01fc67d0d2203c4358403d800a00a600f82a9054e05b402d8023843e00a200bc00500160f3c1ec86c1007a1a4c1398009002e008a01ec0050016007c31b836107b226540dd85530a9a14d42b3855908921b9c3798411123900d6002816d024a008e02d8852803f0a0c002800b003e008a017c0050016008e00a800f00d1007e00f800f0091007e14180050016175c01386e900461b940018005001601ec169801e804f0014509402380be009c1408283002a003c01182270eca013434884710dc9009e1418281024a001400a800f008a002c02e816d0da61a441ef804e804700141418015001e017c03b85d7001500761e7800a802706ec268846b069e085448e84610b3a16942a7853104ba13bc4ca826703b20c14184830d057208c411784e900b1004603785bf00a1003e013805f001e007415480050016004435486af00461a9c021801280471d94075866f0342013200ec2810049004e002800b079e017c0028027001623c42d9892d06c20eb42678011001e00240898641089a0a0424180250cdd004602f8005004e002c00782a9047e096c00e801311e20f842d9892d0022017c0028027001608fc00782a904b6007400983ad0da20d3c00188d6803b0014005876501d6013400e83db0d9e1b4407e8674803b013446882910cf60d3c46c401386660014005800f0d8e19cc361846b069e00041e786990502001c48e83450b3d004618583cf01121902007c02f047e004400683ad001e1a3c02f8003003a0f643444011801e08fc013868f005e017c2528765009a084c23680110d0600f40e581dd045212bc14889d10b2a11140f640118eca0134199802300761d52007c00f03a6098c11f8284801f0014005800f000a011a007c22b00be08fc01384a5000a01940088013095a0eb447885b30b6216ec2a7853f0a8a13bc26b804d0556070c12d867b0512014c4b1803f119e03940c689dd001d004e115826300be009c09584a5001a1d94026828b0dea135c0fe85510a920672008c26300be009c25287eb009a1d9400881c3001a23c42d985bb0a7e13bc01a803d01fe0c3c009803e806b1294115823f004e098c02f87eb009a1d9400688f10b6614fc1208181048616c42b283ad095a)) (q (ReplayFast.packedGroup 4 0xae002816d00b621e2010c00500160e0400f80c500860f9401540038046000c3e380168007008c002800f002a002c1d680170702007c13f800300660094010800500160cdc14487548043007c0128381002e0014007801504fe000c00583ad0042043c1bd8a15049a0b02019c00502da016c44f402186ca126c1c080170006001400583ad003e009417389790036005c00f804d00420a2c461868d05b61a0a001c0030d1e0a2433d4023802e0104011800f005309fc00a402380c61ba200dc005003e06c41c088e900360f0c48980610015006e00f8072803315f434840178032005c00f801a802f006400f862d002e001400583810da2000c10a86d3075a00a445c4019802e001400583810032278401c4019800a017c1c080170032008c372800b07b20eb446f4023800a002c00f8003004602e410a8033081a22da019c01f000a23a4489807c80470014005801f005222e410a802280530014005801f11d2244c03d4019800a0062011c3cf000f001c3124017804e005c36a801f0c5a00140058029009a083c01182a90065008e002800b02da011402d83e5004500a6153802880671a244fb867480530aac34486750bf6011200bc017005200cc374800f002a09fc1574033802e00a4374800f002a00cc13f81e680670a943a24029800a) (ReplayFast.packedGroup 3 0xa002c0018001003e0f3c1e880068007000400f862c8003007c00b800100621a1401386c10d6e000c35a800500161af42f085df0012011401287650d4a004c0264001801a00040178015001e000c372803b0d9100360008015001e009c3744001804e015c001800d000a002c00f8077044e091c0168011007601140128765000203b4336400d84fe003200bc005003a005a009c28b0025005e369800f005215ba004c3df00ea012a001c0230042000c00d8017000a002c00f86e50da618d41b08461042a00ac01286b100aa0c2c2ce892d079e0f3408980090031)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15899 : (runProg 6 (evenMask 217) (s15899,get4 s15899 0) p15899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h32 h46 h64 h78 h91 h96 h104 h109 h111 h114 h120 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u110 := (R u46 Z2348 46)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u126 (R u117 (R u114 Z2784 114) 117) 126)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u126 (R u121 (R u114 Z2977 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u126 (R (R (R (R Z3205 u110 110) u118 118) u122 122) u125 125) 126)
  have u94 := (R u126 (R (R (R (R Z3209 u110 110) u118 118) u122 122) u125 125) 126)
  have u30 := (R u94 Z1500 94)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s15899 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z7109,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1176,Z2425,(R (R Z4734 u14 14) u78 78)⟩,⟨⟨Z281,(R Z7439 u28 28),Z281,Z281⟩,(R u126 (R u94 Z1535 94) 126),(R u117 Z2847 117),(R (R Z4814 u14 14) u78 78)⟩,⟨(R u4 Z561 4),(R u68 Z1864 68),Z3375,Z5061⟩,⟨Z864,Z2189,Z3737,(R Z5734 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z7186,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R (R Z1232 u96 96) u120 120),Z2613,(R (R (R Z4753 u14 14) u78 78) u91 91)⟩,⟨⟨(R u4 Z339 4),(R Z7486 u111 111),(R u4 Z339 4),(R u4 Z339 4)⟩,Z1568,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125),(R (R (R Z4846 u14 14) u78 78) u124 124)⟩,⟨(R Z646 u78 78),Z1937,Z3472,(R (R Z5168 u109 109) u120 120)⟩,⟨(R u4 Z986 4),(R Z2238 u111 111),Z3829,(R Z6677 u111 111)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z7263,(R u68 Z160 68),(R u68 Z160 68)⟩,(R (R Z1310 u28 28) u30 30),(R u114 Z2696 114),(R (R Z4773 u14 14) u78 78)⟩,⟨⟨(R u1 Z389 1),(R Z7667 u104 104),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u65 Z1694 65),(R u121 Z3039 121),(R (R Z4867 u14 14) u78 78)⟩,⟨Z717,(R (R Z2025 u104 104) u111 111),Z3566,(R Z5294 u120 120)⟩,⟨(R u53 Z1043 53),(R Z2292 u124 124),Z3875,(R Z6895 u104 104)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z7350 u28 28) u111 111),(R u65 Z207 65),(R u65 Z207 65)⟩,(R (R Z1446 u96 96) u124 124),(R u53 Z2757 53),(R (R Z4792 u14 14) u78 78)⟩,⟨⟨(R Z487 u78 78),(R Z7794 u111 111),(R Z487 u78 78),(R Z487 u78 78)⟩,Z1813,(R u128 Z3246 128),(R (R (R Z4895 u14 14) u78 78) u124 124)⟩,⟨(R Z756 u111 111),(R u57 Z2095 57),Z3619,(R Z5463 u91 91)⟩,⟨(R u94 Z1110 94),Z2406,(R (R Z4011 u14 14) u78 78),(R Z6943 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z7116,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1180,(R u46 Z2458 46),(R (R Z4739 u14 14) u78 78)⟩,⟨⟨Z316,Z7456,Z316,Z316⟩,(R u32 Z1554 32),(R Z2881 u64 64),(R (R (R Z4818 u14 14) u78 78) u109 109)⟩,⟨(R u68 Z586 68),(R u53 Z1883 53),Z3384,(R Z5069 u120 120)⟩,⟨(R u114 Z903 114),Z2207,Z3756,(R (R Z5764 u109 109) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z7194,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u57 Z1239 57),Z2639,(R (R Z4758 u14 14) u78 78)⟩,⟨⟨(R u4 Z346 4),(R (R Z7620 u104 104) u111 111),(R u4 Z346 4),(R u4 Z346 4)⟩,Z1595,(R u57 Z3000 57),(R (R (R Z4851 u14 14) u78 78) u109 109)⟩,⟨(R (R Z650 u78 78) u109 109),Z1957,Z3498,(R Z5200 u109 109)⟩,⟨(R u68 Z1006 68),Z2243,Z3835,(R Z6776 u111 111)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z7295,(R u68 Z168 68),(R u68 Z168 68)⟩,(R u94 Z1320 94),(R u53 Z2728 53),(R (R Z4777 u14 14) u78 78)⟩,⟨⟨(R u65 Z415 65),(R Z7676 u104 104),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1712,(R (R Z3077 u28 28) u64 64),(R (R (R Z4873 u14 14) u78 78) u124 124)⟩,⟨Z722,Z2032,Z3575,Z5377⟩,⟨(R u117 Z1064 117),(R u46 Z2302 46),Z3883,Z6908⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z7395 u111 111),(R u65 Z214 65),(R u65 Z214 65)⟩,(R Z1470 u30 30),(R u53 Z2808 53),(R (R Z4798 u14 14) u78 78)⟩,⟨Z514,Z1817,Z3317,(R (R (R Z4902 u14 14) u78 78) u124 124)⟩,⟨(R Z780 u14 14),(R u121 Z2123 121),Z3675,(R (R Z5507 u91 91) u124 124)⟩,⟨(R Z1125 u118 118),Z2410,(R (R Z4024 u14 14) u78 78),(R (R Z6986 u28 28) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7156,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1186,(R u46 Z2469 46),(R (R (R Z4743 u14 14) u78 78) u109 109)⟩,⟨⟨Z323,(R Z7465 u111 111),Z323,Z323⟩,(R u32 Z1558 32),(R u57 Z2921 57),(R (R (R Z4823 u14 14) u78 78) u124 124)⟩,⟨(R u68 Z592 68),(R u117 Z1903 117),Z3417,(R Z5134 u120 120)⟩,⟨Z940,Z2217,Z3789,(R Z5787 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z7227 u28 28),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R u57 Z1254 57),(R Z2660 u113 113),(R (R Z4763 u14 14) u78 78)⟩,⟨⟨(R u4 Z353 4),(R Z7638 u28 28),(R u4 Z353 4),(R u4 Z353 4)⟩,(R (R Z1602 u91 91) u96 96),(R u57 Z3010 57),(R (R (R Z4856 u14 14) u78 78) u124 124)⟩,⟨Z708,(R (R (R Z1976 u104 104) u110 110) u118 118),Z3528,Z5223⟩,⟨(R u68 Z1013 68),Z2264,Z3858,(R Z6787 u104 104)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z7301 u104 104),(R u68 Z172 68),(R u68 Z172 68)⟩,(R Z1338 u122 122),(R u53 Z2734 53),(R (R Z4783 u14 14) u78 78)⟩,⟨⟨(R u65 Z424 65),(R (R Z7702 u28 28) u111 111),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u114 Z1746 114),(R u57 (R u53 Z3123 53) 57),(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120)⟩,⟨Z739,Z2040,Z3593,(R Z5386 u120 120)⟩,⟨Z1070,(R u46 Z2350 46),(R (R Z3977 u14 14) u78 78),Z6920⟩⟩,⟨⟨⟨Z228,Z7425,Z228,Z228⟩,(R u94 Z1475 94),(R u53 Z2818 53),(R (R (R Z4803 u14 14) u78 78) u91 91)⟩,⟨(R Z540 u91 91),(R u4 Z1834 4),Z3341,(R (R Z4958 u91 91) u109 109)⟩,⟨(R (R Z810 u78 78) u96 96),(R u46 Z2154 46),Z3716,(R Z5547 u120 120)⟩,⟨Z1157,Z2414,(R (R (R Z4039 u14 14) u78 78) u124 124),(R Z7047 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7177 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1202 32),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R Z4748 u14 14) u78 78) u124 124)⟩,⟨⟨Z330,(R Z7474 u104 104),Z330,Z330⟩,(R u32 Z1562 32),(R u57 Z2929 57),(R (R Z4840 u14 14) u78 78)⟩,⟨Z619,(R Z1919 u109 109),Z3441,Z5152⟩,⟨(R Z968 u91 91),Z2230,Z3823,(R Z6449 u28 28)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z7243 u28 28),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u121 Z1279 121),Z2666,(R (R Z4768 u14 14) u78 78)⟩,⟨⟨(R u68 Z371 68),Z7655,(R u68 Z371 68),(R u68 Z371 68)⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R u57 Z3014 57),(R (R Z4861 u14 14) u78 78)⟩,⟨Z712,Z2001,Z3540,Z5257⟩,⟨(R u53 Z1027 53),Z2279,Z3862,(R Z6823 u104 104)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z7340 u111 111),(R u1 Z180 1),(R u1 Z180 1)⟩,(R Z1364 u28 28),(R u117 Z2745 117),(R (R Z4788 u14 14) u78 78)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z7720 u28 28) u104 104) u111 111),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1776,(R Z3234 u64 64),(R (R (R Z4885 u14 14) u78 78) u120 120)⟩,⟨Z752,Z2052,Z3614,(R Z5408 u120 120)⟩,⟨(R Z1100 u30 30),Z2402,(R (R (R Z3991 u14 14) u78 78) u91 91),Z6934⟩⟩,⟨⟨⟨(R Z275 u78 78),(R Z7431 u111 111),(R Z275 u78 78),(R Z275 u78 78)⟩,Z1484,(R u117 Z2843 117),(R (R (R Z4808 u14 14) u78 78) u91 91)⟩,⟨(R u4 Z548 4),(R u68 Z1853 68),Z3355,(R (R Z5032 u109 109) u120 120)⟩,⟨(R u65 Z845 65),(R (R Z2183 u110 110) u122 122),Z3729,(R Z5721 u120 120)⟩,⟨Z1164,Z2418,(R Z4297 u120 120),Z7070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z7111,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1177,Z2454,(R (R Z4735 u14 14) u78 78)⟩,⟨⟨Z302,(R (R Z7441 u28 28) u111 111),Z302,Z302⟩,(R u126 (R u94 Z1544 94) 126),(R u117 Z2848 117),(R (R Z4815 u14 14) u78 78)⟩,⟨(R u68 Z574 68),Z1871,Z3376,Z5063⟩,⟨(R Z887 u50 50),Z2190,Z3741,(R Z5743 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z7190,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R (R Z1233 u96 96) u120 120),Z2623,(R (R Z4754 u14 14) u78 78)⟩,⟨⟨(R u4 Z340 4),(R Z7567 u28 28),(R u4 Z340 4),(R u4 Z340 4)⟩,Z1569,(R u57 Z2949 57),(R (R Z4848 u14 14) u78 78)⟩,⟨(R (R Z647 u78 78) u109 109),(R u46 Z1939 46),Z3475,(R Z5171 u109 109)⟩,⟨(R u4 Z989 4),(R Z2240 u111 111),Z3830,Z6716⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z7272 u104 104),(R u68 Z161 68),(R u68 Z161 68)⟩,(R (R Z1311 u28 28) u30 30),(R (R Z2717 u120 120) u124 124),(R (R Z4774 u14 14) u78 78)⟩,⟨⟨(R u1 Z392 1),Z7668,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u65 Z1698 65),(R Z3073 u64 64),(R (R (R Z4868 u14 14) u78 78) u109 109)⟩,⟨Z718,(R (R Z2027 u104 104) u111 111),Z3570,Z5356⟩,⟨(R u117 Z1053 117),(R Z2293 u124 124),Z3880,Z6901⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z7367 u111 111),(R u65 Z208 65),(R u65 Z208 65)⟩,Z1447,(R u53 Z2763 53),(R (R Z4794 u14 14) u78 78)⟩,⟨⟨(R Z488 u78 78),(R (R Z7820 u104 104) u111 111),(R Z488 u78 78),(R Z488 u78 78)⟩,Z1814,(R (R Z3263 u111 111) u125 125),(R (R Z4897 u14 14) u78 78)⟩,⟨(R Z757 u111 111),(R u121 Z2112 121),Z3620,(R Z5480 u91 91)⟩,⟨(R u94 Z1113 94),Z2407,(R (R (R Z4018 u14 14) u78 78) u109 109),Z6944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7122 u28 28) u104 104),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1181,Z2461,(R (R Z4740 u14 14) u78 78)⟩,⟨⟨Z317,(R Z7458 u111 111),Z317,Z317⟩,(R u32 Z1555 32),(R Z2883 u64 64),(R (R Z4819 u14 14) u78 78)⟩,⟨(R u68 Z587 68),(R u53 Z1885 53),Z3386,Z5074⟩,⟨Z911,Z2210,Z3784,(R Z5770 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z7196 u104 104),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u57 Z1242 57),Z2646,(R (R Z4759 u14 14) u78 78)⟩,⟨⟨(R u4 Z347 4),(R Z7634 u28 28),(R u4 Z347 4),(R u4 Z347 4)⟩,Z1599,(R u57 Z3001 57),(R (R Z4852 u14 14) u78 78)⟩,⟨Z705,(R (R (R Z1971 u104 104) u110 110) u118 118),Z3503,(R Z5210 u91 91)⟩,⟨(R u68 Z1008 68),Z2245,Z3837,Z6781⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z7296 u28 28),(R u68 Z169 68),(R u68 Z169 68)⟩,Z1322,(R u53 Z2729 53),(R (R Z4779 u14 14) u78 78)⟩,⟨⟨(R u65 Z418 65),(R Z7679 u111 111),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1734,(R (R Z3078 u28 28) u64 64),(R (R Z4875 u14 14) u78 78)⟩,⟨Z723,Z2033,Z3577,(R Z5378 u120 120)⟩,⟨(R u117 Z1065 117),(R u46 Z2304 46),Z3884,(R Z6911 u104 104)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z7411,(R u65 Z218 65),(R u65 Z218 65)⟩,(R Z1471 u30 30),(R u53 Z2809 53),(R (R (R Z4799 u14 14) u78 78) u91 91)⟩,⟨Z515,(R u4 Z1825 4),Z3325,Z4920⟩,⟨(R (R Z805 u78 78) u96 96),(R u121 Z2125 121),Z3683,Z5525⟩,⟨Z1129,Z2411,(R (R Z4032 u14 14) u78 78),(R (R Z6989 u28 28) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7170 u111 111),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u32 Z1191 32),(R u128 Z2499 128),(R (R Z4744 u14 14) u78 78)⟩,⟨⟨Z327,Z7466,Z327,Z327⟩,(R u32 Z1559 32),(R u57 Z2922 57),(R (R Z4825 u14 14) u78 78)⟩,⟨Z599,(R u117 Z1907 117),Z3422,(R Z5135 u124 124)⟩,⟨Z956,Z2219,Z3801,(R (R Z5792 u109 109) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z7229,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u121 Z1268 121),(R Z2661 u113 113),(R (R (R Z4764 u14 14) u78 78) u120 120)⟩,⟨⟨(R u68 Z361 68),(R (R Z7640 u28 28) u111 111),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u32 Z1614 32),(R u57 Z3011 57),(R (R Z4858 u14 14) u78 78)⟩,⟨Z709,Z1977,Z3531,(R Z5231 u120 120)⟩,⟨(R u68 Z1015 68),Z2269,Z3859,(R Z6818 u28 28)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z7304 u111 111),(R u68 Z173 68),(R u68 Z173 68)⟩,Z1352,(R u53 Z2735 53),(R (R (R Z4784 u14 14) u78 78) u91 91)⟩,⟨⟨(R u65 Z427 65),(R Z7703 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u114 Z1755 114),Z3211,(R (R (R (R Z4880 u14 14) u78 78) u109 109) u124 124)⟩,⟨Z742,Z2044,Z3594,(R Z5392 u109 109)⟩,⟨Z1076,(R u46 Z2353 46),(R (R Z3980 u14 14) u78 78),Z6923⟩⟩,⟨⟨⟨(R Z249 u14 14),Z7426,(R Z249 u14 14),(R Z249 u14 14)⟩,(R u94 Z1476 94),(R u53 Z2819 53),(R (R (R Z4804 u14 14) u78 78) u91 91)⟩,⟨(R Z543 u91 91),(R u4 Z1837 4),Z3351,(R Z4965 u91 91)⟩,⟨(R u1 Z814 1),Z2164,Z3719,(R (R Z5562 u109 109) u120 120)⟩,⟨Z1158,Z2415,(R (R (R Z4040 u14 14) u78 78) u124 124),Z7051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7179,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1205,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R Z4750 u14 14) u78 78)⟩,⟨⟨Z332,(R (R Z7476 u104 104) u111 111),Z332,Z332⟩,(R u32 Z1563 32),(R u121 Z2937 121),(R (R (R Z4841 u14 14) u78 78) u109 109)⟩,⟨(R Z621 u14 14),Z1924,Z3469,(R Z5153 u120 120)⟩,⟨Z970,Z2235,Z3826,(R Z6481 u111 111)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z7245 u28 28) u111 111),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u121 Z1280 121),Z2671,(R (R (R Z4769 u14 14) u78 78) u91 91)⟩,⟨⟨(R u68 Z372 68),(R Z7657 u111 111),(R u68 Z372 68),(R u68 Z372 68)⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u57 Z3015 57),(R (R Z4863 u14 14) u78 78)⟩,⟨Z713,Z2016,Z3548,(R Z5264 u120 120)⟩,⟨(R u53 Z1032 53),Z2281,Z3864,(R (R Z6833 u28 28) u104 104)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z7341,(R u1 Z186 1),(R u1 Z186 1)⟩,(R (R (R Z1442 u91 91) u96 96) u124 124),(R u117 Z2751 117),(R (R Z4789 u14 14) u78 78)⟩,⟨⟨Z440,(R (R Z7724 u28 28) u111 111),Z440,Z440⟩,Z1782,(R Z3235 u64 64),(R (R (R Z4886 u14 14) u78 78) u124 124)⟩,⟨(R Z753 u111 111),Z2083,Z3615,(R Z5414 u120 120)⟩,⟨(R Z1102 u30 30),Z2403,(R (R (R Z3992 u14 14) u78 78) u91 91),(R Z6935 u28 28)⟩⟩,⟨⟨⟨(R Z276 u78 78),Z7432,(R Z276 u78 78),(R Z276 u78 78)⟩,Z1485,(R u117 Z2844 117),(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120)⟩,⟨(R u4 Z551 4),(R u68 Z1854 68),Z3359,(R Z5035 u109 109)⟩,⟨(R u65 Z851 65),(R (R Z2185 u110 110) u122 122),Z3730,Z5724⟩,⟨Z1165,Z2419,(R (R Z4634 u109 109) u120 120),(R Z7071 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z7112 u104 104),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1178,(R u46 Z2455 46),(R (R (R Z4736 u14 14) u78 78) u91 91)⟩,⟨⟨Z303,(R Z7442 u28 28),Z303,Z303⟩,(R (R u94 (R Z1547 u78 78) 94) u96 96),Z2878,(R (R Z4816 u14 14) u78 78)⟩,⟨(R u68 Z581 68),(R u53 Z1874 53),Z3380,(R Z5065 u109 109)⟩,⟨(R u114 Z897 114),Z2193,Z3746,(R Z5749 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z7191 u28 28),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R (R Z1234 u96 96) u120 120),Z2634,(R (R Z4756 u14 14) u78 78)⟩,⟨⟨(R u4 Z341 4),(R (R Z7582 u28 28) u104 104),(R u4 Z341 4),(R u4 Z341 4)⟩,Z1593,(R u57 Z2950 57),(R (R Z4849 u14 14) u78 78)⟩,⟨(R (R Z648 u78 78) u109 109),(R u46 Z1942 46),Z3488,(R Z5174 u120 120)⟩,⟨(R u68 Z999 68),(R Z2241 u111 111),Z3832,(R Z6725 u104 104)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z7280 u104 104) u111 111),(R u68 Z162 68),(R u68 Z162 68)⟩,(R u94 Z1315 94),(R u53 Z2725 53),(R (R Z4775 u14 14) u78 78)⟩,⟨⟨(R u1 Z398 1),(R Z7673 u104 104),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u65 Z1700 65),(R (R Z3074 u28 28) u64 64),(R (R Z4869 u14 14) u78 78)⟩,⟨Z719,(R (R Z2028 u104 104) u111 111),Z3572,(R Z5369 u120 120)⟩,⟨(R u117 Z1059 117),(R Z2294 u124 124),Z3881,Z6902⟩⟩,⟨⟨⟨(R u65 Z212 65),Z7368,(R u65 Z212 65),(R u65 Z212 65)⟩,Z1464,Z2806,(R (R (R Z4795 u14 14) u78 78) u120 120)⟩,⟨⟨Z493,(R (R Z7834 u104 104) u111 111),Z493,Z493⟩,Z1815,(R u128 (R u126 Z3293 126) 128),(R (R (R (R Z4898 u14 14) u78 78) u120 120) u124 124)⟩,⟨Z758,(R u121 Z2117 121),Z3635,(R Z5502 u91 91)⟩,⟨(R u94 Z1116 94),Z2408,(R (R (R Z4020 u14 14) u78 78) u109 109),(R Z6976 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7139 u104 104),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1182,(R u46 Z2465 46),(R (R Z4741 u14 14) u78 78)⟩,⟨⟨Z321,Z7459,Z321,Z321⟩,(R u32 Z1556 32),(R u57 Z2918 57),(R (R Z4821 u14 14) u78 78)⟩,⟨(R u68 Z589 68),(R u53 Z1887 53),Z3412,(R Z5111 u120 120)⟩,⟨Z917,Z2212,Z3786,(R Z5779 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z7199 u111 111),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u57 Z1248 57),Z2648,(R (R (R Z4760 u14 14) u78 78) u109 109)⟩,⟨⟨(R u4 Z351 4),(R Z7635 u28 28),(R u4 Z351 4),(R u4 Z351 4)⟩,(R (R Z1600 u91 91) u96 96),(R u57 Z3002 57),(R (R Z4854 u14 14) u78 78)⟩,⟨Z706,(R (R (R Z1974 u104 104) u110 110) u118 118),Z3505,(R (R Z5218 u91 91) u120 120)⟩,⟨(R u68 Z1010 68),Z2248,Z3841,(R Z6782 u28 28)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z7298,(R u68 Z170 68),(R u68 Z170 68)⟩,(R u94 Z1326 94),(R u53 Z2731 53),(R (R (R Z4780 u14 14) u78 78) u120 120)⟩,⟨⟨(R u65 Z421 65),(R (R Z7699 u28 28) u104 104),(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1738 u50 50),(R u57 (R u53 Z3116 53) 57),(R (R (R Z4876 u14 14) u78 78) u109 109)⟩,⟨Z732,Z2036,Z3589,Z5381⟩,⟨(R u117 Z1067 117),Z2321,Z3886,(R Z6914 u111 111)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z7412 u28 28),(R u65 Z219 65),(R u65 Z219 65)⟩,Z1473,(R u53 Z2810 53),(R (R (R Z4801 u14 14) u78 78) u91 91)⟩,⟨Z526,(R u4 Z1828 4),Z3331,Z4936⟩,⟨(R (R Z807 u78 78) u96 96),Z2136,Z3684,(R Z5528 u120 120)⟩,⟨Z1151,Z2412,(R (R (R Z4036 u14 14) u78 78) u120 120),(R (R Z7024 u104 104) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7173,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u32 Z1197 32),(R u57 (R u53 Z2518 53) 57),(R (R Z4746 u14 14) u78 78)⟩,⟨⟨Z328,(R Z7468 u104 104),Z328,Z328⟩,(R u32 Z1560 32),(R u57 Z2927 57),(R (R Z4838 u14 14) u78 78)⟩,⟨Z615,(R u117 Z1909 117),Z3424,(R Z5144 u120 120)⟩,⟨(R Z964 u91 91),Z2224,Z3803,(R Z5795 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z7235 u111 111),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u121 Z1270 121),(R Z2662 u113 113),(R (R (R Z4765 u14 14) u78 78) u124 124)⟩,⟨⟨(R u68 Z365 68),(R Z7641 u28 28),(R u68 Z365 68),(R u68 Z365 68)⟩,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R u57 Z3012 57),(R (R Z4859 u14 14) u78 78)⟩,⟨Z710,Z1986,Z3536,Z5251⟩,⟨(R u68 Z1016 68),Z2270,Z3860,Z6820⟩⟩,⟨⟨⟨(R u68 Z174 68),Z7305,(R u68 Z174 68),(R u68 Z174 68)⟩,Z1358,(R u53 Z2736 53),(R (R Z4785 u14 14) u78 78)⟩,⟨⟨(R u65 Z428 65),(R Z7713 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1760,(R Z3232 u64 64),(R (R (R Z4882 u14 14) u78 78) u109 109)⟩,⟨Z745,Z2046,Z3596,(R (R Z5393 u109 109) u120 120)⟩,⟨(R Z1097 u30 30),(R u46 Z2359 46),(R (R Z3982 u14 14) u78 78),(R Z6929 u111 111)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z7428 u104 104),(R Z250 u14 14),(R Z250 u14 14)⟩,(R u94 Z1479 94),(R u53 Z2820 53),(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109)⟩,⟨(R Z544 u91 91),(R u4 Z1838 4),Z3352,Z5011⟩,⟨(R u65 Z840 65),Z2166,Z3725,Z5656⟩,⟨Z1160,Z2416,(R (R Z4048 u14 14) u78 78),(R Z7062 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7182 u104 104),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1209,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R Z4751 u14 14) u78 78)⟩,⟨⟨Z333,(R Z7477 u104 104),Z333,Z333⟩,Z1564,(R u121 Z2938 121),(R (R Z4842 u14 14) u78 78)⟩,⟨Z637,Z1928,Z3470,(R Z5157 u109 109)⟩,⟨(R u4 Z976 4),(R Z2236 u111 111),Z3827,(R Z6497 u28 28)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z7246 u28 28),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R Z1282 u91 91),Z2672,(R (R Z4770 u14 14) u78 78)⟩,⟨⟨(R u68 Z377 68),(R Z7661 u104 104),(R u68 Z377 68),(R u68 Z377 68)⟩,(R u65 Z1689 65),(R u121 Z3036 121),(R (R (R Z4864 u14 14) u78 78) u120 120)⟩,⟨Z714,Z2022,Z3563,(R Z5273 u120 120)⟩,⟨(R u53 Z1038 53),(R Z2289 u124 124),Z3866,(R (R Z6836 u28 28) u111 111)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z7344 u28 28),(R u65 Z202 65),(R u65 Z202 65)⟩,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R u117 (R Z2752 u113 113) 117) u118 118) u125 125),(R (R Z4790 u14 14) u78 78)⟩,⟨⟨Z456,(R (R Z7784 u104 104) u111 111),Z456,Z456⟩,Z1802,Z3237,(R (R Z4888 u14 14) u78 78)⟩,⟨(R Z754 u111 111),(R u57 Z2086 57),Z3616,(R Z5416 u124 124)⟩,⟨(R u94 Z1104 94),Z2404,(R (R Z3996 u14 14) u78 78),Z6937⟩⟩,⟨⟨⟨(R Z279 u78 78),(R Z7435 u28 28),(R Z279 u78 78),(R Z279 u78 78)⟩,(R Z1499 u125 125),(R u117 Z2845 117),(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124)⟩,⟨(R u4 Z555 4),(R u68 Z1859 68),Z3372,(R Z5053 u120 120)⟩,⟨(R u65 Z854 65),(R (R Z2187 u110 110) u122 122),Z3733,(R (R Z5728 u109 109) u120 120)⟩,⟨Z1169,Z2420,(R (R Z4636 u109 109) u120 120),(R Z7076 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z7115 u111 111),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1179,(R u46 Z2456 46),(R (R Z4737 u14 14) u78 78)⟩,⟨⟨Z315,(R Z7455 u104 104),Z315,Z315⟩,Z1553,(R Z2880 u64 64),(R (R Z4817 u14 14) u78 78)⟩,⟨(R u68 Z583 68),(R u53 Z1879 53),Z3382,Z5066⟩,⟨(R u114 Z899 114),Z2198,Z3754,(R Z5757 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z7193,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1235,Z2635,(R (R Z4757 u14 14) u78 78)⟩,⟨⟨(R u4 Z345 4),(R Z7586 u28 28),(R u4 Z345 4),(R u4 Z345 4)⟩,Z1594,(R u57 Z2956 57),(R (R Z4850 u14 14) u78 78)⟩,⟨(R (R Z649 u78 78) u109 109),Z1947,Z3489,Z5198⟩,⟨(R u68 Z1002 68),Z2242,Z3833,Z6736⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z7290 u111 111),(R u68 Z164 68),(R u68 Z164 68)⟩,(R u94 Z1319 94),(R u53 Z2726 53),(R (R (R Z4776 u14 14) u78 78) u109 109)⟩,⟨⟨(R u1 Z402 1),(R (R Z7675 u104 104) u111 111),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u65 Z1703 65),(R (R Z3075 u28 28) u64 64),(R (R (R Z4872 u14 14) u78 78) u120 120)⟩,⟨Z720,(R Z2029 u111 111),Z3574,Z5373⟩,⟨(R u117 Z1062 117),(R u46 Z2299 46),Z3882,(R Z6906 u28 28)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z7385 u104 104) u111 111),(R u65 Z213 65),(R u65 Z213 65)⟩,(R Z1469 u30 30),(R u53 Z2807 53),(R (R (R Z4796 u14 14) u78 78) u124 124)⟩,⟨⟨Z512,(R (R Z7840 u104 104) u111 111),Z512,Z512⟩,Z1816,(R u128 (R (R (R Z3315 u96 96) u120 120) u124 124) 128),(R (R (R Z4900 u14 14) u78 78) u120 120)⟩,⟨(R u32 Z768 32),(R u121 Z2119 121),Z3641,(R (R Z5505 u91 91) u120 120)⟩,⟨(R u94 Z1119 94),Z2409,(R (R Z4022 u14 14) u78 78),Z6980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7143,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1184 32),(R u46 Z2467 46),(R (R Z4742 u14 14) u78 78)⟩,⟨⟨Z322,(R Z7462 u104 104),Z322,Z322⟩,(R u32 Z1557 32),(R u57 Z2920 57),(R (R (R Z4822 u14 14) u78 78) u120 120)⟩,⟨(R u68 Z590 68),(R u117 Z1900 117),Z3413,(R Z5130 u109 109)⟩,⟨Z935,Z2213,Z3787,(R (R Z5783 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z7200,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R u57 Z1253 57),Z2658,(R (R Z4761 u14 14) u78 78)⟩,⟨⟨(R u4 Z352 4),(R (R Z7637 u28 28) u104 104),(R u4 Z352 4),(R u4 Z352 4)⟩,(R (R Z1601 u91 91) u96 96),(R u57 Z3003 57),(R (R (R Z4855 u14 14) u78 78) u120 120)⟩,⟨Z707,(R (R Z1975 u110 110) u118 118),Z3527,(R Z5221 u91 91)⟩,⟨(R u68 Z1012 68),Z2254,Z3854,Z6785⟩⟩,⟨⟨⟨(R u68 Z171 68),Z7299,(R u68 Z171 68),(R u68 Z171 68)⟩,(R u94 Z1331 94),(R u53 Z2732 53),(R (R (R Z4781 u14 14) u78 78) u124 124)⟩,⟨⟨(R u65 Z422 65),(R Z7700 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1743,(R u57 (R u53 Z3122 53) 57),(R (R (R Z4878 u14 14) u78 78) u109 109)⟩,⟨Z734,Z2038,Z3591,(R Z5382 u109 109)⟩,⟨(R u117 Z1069 117),(R u46 Z2349 46),(R (R Z3976 u14 14) u78 78),Z6917⟩⟩,⟨⟨⟨Z225,(R Z7423 u28 28),Z225,Z225⟩,(R u94 Z1474 94),(R u53 Z2817 53),(R (R (R Z4802 u14 14) u78 78) u91 91)⟩,⟨Z532,(R u4 Z1831 4),Z3339,(R Z4952 u91 91)⟩,⟨(R (R Z808 u78 78) u96 96),Z2140,Z3696,Z5531⟩,⟨Z1153,Z2413,(R (R (R Z4037 u14 14) u78 78) u124 124),Z7041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7176,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1200 32),(R u114 Z2602 114),(R (R (R Z4747 u14 14) u78 78) u120 120)⟩,⟨⟨Z329,Z7472,Z329,Z329⟩,(R u32 Z1561 32),(R u57 Z2928 57),(R (R Z4839 u14 14) u78 78)⟩,⟨Z618,(R u117 Z1913 117),Z3425,Z5148⟩,⟨(R Z967 u91 91),Z2225,Z3806,(R (R Z5811 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z7242 u28 28) u104 104),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u121 Z1271 121),(R Z2665 u113 113),(R (R Z4767 u14 14) u78 78)⟩,⟨⟨(R u68 Z366 68),(R Z7654 u104 104),(R u68 Z366 68),(R u68 Z366 68)⟩,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R u57 Z3013 57),(R (R (R Z4860 u14 14) u78 78) u109 109)⟩,⟨Z711,Z1998,Z3538,(R Z5254 u120 120)⟩,⟨Z1023,Z2272,Z3861,Z6821⟩⟩,⟨⟨⟨(R u1 Z176 1),Z7334,(R u1 Z176 1),(R u1 Z176 1)⟩,(R Z1363 u28 28),(R u117 Z2744 117),(R (R Z4787 u14 14) u78 78)⟩,⟨⟨(R u65 Z430 65),(R (R Z7718 u28 28) u104 104),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1765,(R Z3233 u64 64),(R (R Z4884 u14 14) u78 78)⟩,⟨Z748,Z2050,Z3613,(R Z5399 u120 120)⟩,⟨(R Z1098 u30 30),(R (R u46 (R Z2374 u14 14) 46) u62 62),(R (R Z3984 u14 14) u78 78),Z6930⟩⟩,⟨⟨⟨(R Z254 u14 14),Z7429,(R Z254 u14 14),(R Z254 u14 14)⟩,(R u94 Z1481 94),(R u53 Z2821 53),(R (R (R Z4806 u14 14) u78 78) u91 91)⟩,⟨(R Z545 u91 91),(R u68 Z1848 68),Z3353,Z5028⟩,⟨(R u65 Z843 65),Z2177,Z3726,(R Z5713 u120 120)⟩,⟨Z1163,Z2417,(R Z4173 u120 120),Z7066⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z7185 u111 111),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R (R Z1230 u96 96) u120 120),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R Z4752 u14 14) u78 78)⟩,⟨⟨(R u4 Z335 4),(R Z7480 u111 111),(R u4 Z335 4),(R u4 Z335 4)⟩,Z1566,(R u121 Z2944 121),(R (R (R Z4845 u14 14) u78 78) u120 120)⟩,⟨Z639,(R u46 Z1935 46),Z3471,(R Z5167 u109 109)⟩,⟨(R u4 Z980 4),(R Z2237 u111 111),Z3828,(R Z6513 u28 28)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z7259 u104 104),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1288,Z2683,(R (R Z4772 u14 14) u78 78)⟩,⟨⟨Z387,Z7665,Z387,Z387⟩,(R u65 Z1692 65),(R u121 Z3037 121),(R (R (R Z4865 u14 14) u78 78) u124 124)⟩,⟨Z716,(R (R Z2024 u104 104) u111 111),Z3564,(R (R Z5288 u109 109) u120 120)⟩,⟨(R u53 Z1041 53),(R Z2291 u124 124),Z3868,Z6889⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z7348 u28 28),(R u65 Z206 65),(R u65 Z206 65)⟩,(R (R (R Z1445 u91 91) u96 96) u124 124),(R u53 Z2756 53),(R (R (R Z4791 u14 14) u78 78) u109 109)⟩,⟨⟨(R Z462 u14 14),(R Z7788 u111 111),(R Z462 u14 14),(R Z462 u14 14)⟩,Z1808,(R u128 Z3244 128),(R (R (R Z4894 u14 14) u78 78) u120 120)⟩,⟨(R Z755 u111 111),(R u57 Z2089 57),Z3617,(R Z5453 u91 91)⟩,⟨(R u94 Z1107 94),Z2405,(R (R Z4009 u14 14) u78 78),(R Z6940 u104 104)⟩⟩,⟨⟨⟨(R Z280 u78 78),(R (R Z7438 u28 28) u104 104),(R Z280 u78 78),(R Z280 u78 78)⟩,(R u126 (R u94 Z1533 94) 126),(R u117 Z2846 117),(R (R (R Z4812 u14 14) u78 78) u91 91)⟩,⟨(R u4 Z557 4),(R u68 Z1860 68),Z3373,(R Z5055 u124 124)⟩,⟨(R Z859 u113 113),(R (R Z2188 u110 110) u122 122),Z3735,(R Z5731 u109 109)⟩,⟨Z1172,Z2421,(R (R Z4733 u14 14) u78 78),Z7080⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15899 ok15899)
