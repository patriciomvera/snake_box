import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s26455 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1080962874132037639) (lf 155655) (lf 155655)) (node (lf 15637749925) (lf 9371909862027747311674) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 6789149499130388987926) (lf 1663051) (lf 1663051)) (lf 2007251)) (node (node (lf 13624270987) (lf 125353386082380) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155303) (lf 136355548954736) (lf 105015240155303) (lf 105015240155303)) (node (lf 103367511405016791359471638) (lf 101165807632416) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1720444884563640382)) (node (node (lf 5838921751) (lf 139649520484396) (lf 5838921751) (lf 5838921751)) (node (lf 9002857885867424759956) (lf 6051198665889813790732) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 130307766132933) (lf 101166881374256) (lf 130307766132933) (lf 130307766132933)) (lf 3350935)) (node (node (lf 4228046863) (lf 9372026952319524274228) (lf 4228046863) (lf 4228046863)) (node (lf 4228341807) (lf 96766553096206) (lf 4228341807) (lf 4228341807)) (lf 1941613) (lf 3359091))) (node (node (node (lf 1597603) (lf 138547391594550) (lf 1597603) (lf 1597603)) (node (lf 11745452171) (lf 14362001484) (lf 11745452171) (lf 11745452171)) (node (lf 12322920481182758551622) (lf 104463671476246) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 16712114405)) (node (node (lf 783705509597364358) (lf 981902375571374166) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695672337) (lf 1026943867054456908) (lf 62125695672337) (lf 62125695672337)) (node (lf 8120901705) (lf 118757993938976) (lf 8120901705) (lf 8120901705)) (lf 3244301)) (node (node (lf 3825475609) (lf 11677581358) (lf 3825475609) (lf 3825475609)) (node (lf 136901614280857) (lf 7231952416195958210572) (lf 136901614280857) (lf 136901614280857)) (node (lf 130857454854310) (lf 127555697705016) (lf 130857454854310) (lf 130857454854310)) (lf 3375445)) (node (node (lf 11476983971) (lf 15435874358) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 114358739402766) (lf 14161584323) (lf 14161584323)) (lf 16980484269) (lf 3441021))) (node (node (node (lf 1171591) (lf 14362001413) (lf 1171591) (lf 1171591)) (node (lf 97318390292621) (lf 16912449614) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353737) (lf 7010483408616565243930) (lf 132506252353737) (lf 132506252353737)) (lf 2039929)) (node (node (lf 10805715087) (lf 1080987064797626464) (lf 10805715087) (lf 10805715087)) (node (lf 3691421747) (lf 1117010363385823310) (lf 3691421747) (lf 3691421747)) (node (lf 190221619118106) (lf 101166076067876) (lf 190221619118106) (lf 190221619118106)) (lf 3195173)) (node (node (lf 10404369013426299748362) (lf 12080037940) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 105016045559979) (lf 81373390077966) (lf 105016045559979) (lf 105016045559979)) (node (lf 136905372803303) (lf 127556100358206) (lf 136905372803303) (lf 136905372803303)) (lf 3539291)) (node (node (lf 8412490009117514285188) (lf 1135039055815114806) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 6789122476433113088020) (lf 1630279) (lf 1630279)) (lf 17114718439) (lf 11543830572))) (node (node (node (lf 1646737) (lf 16107044871) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488437388) (lf 139652607492186) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569875) (lf 118757591285786) (lf 14698569875) (lf 14698569875)) (lf 136904768684216)) (node (node (lf 12013707411) (lf 11543167020) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 9298185953719744233562) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1843297) (lf 96768163708966) (lf 1843297) (lf 1843297)) (lf 3359031)) (node (node (lf 12684796045) (lf 123157382692916) (lf 12684796045) (lf 12684796045)) (node (lf 68723570810925) (lf 84671925010446) (lf 68723570810925) (lf 68723570810925)) (node (lf 9150666052579047833768) (lf 127557308317776) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3424615)) (node (node (lf 2751782949) (lf 1008908577555447866) (lf 2751782949) (lf 2751782949)) (node (lf 7047028807) (lf 5903651740395191353366) (lf 7047028807) (lf 7047028807)) (lf 132507057856689) (lf 981880385338818606)))) (node (node (node (node (lf 1204357) (lf 442373) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123428) (lf 9298140900131284402234) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698504387) (lf 7010555464011580047382) (lf 14698504387) (lf 14698504387)) (lf 2007157)) (node (node (lf 9887652990688889487364) (lf 138547525812300) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015105904783) (lf 139654620758136) (lf 105015105904783) (lf 105015105904783)) (node (lf 14564384967) (lf 104464342564896) (lf 14564384967) (lf 14564384967)) (lf 3416479)) (node (node (lf 963853893275631750) (lf 8265123224305089069100) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638441930803) (lf 82472767504396) (lf 34638441930803) (lf 34638441930803)) (node (lf 1099008067021611204) (lf 107763951239216) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3227975)) (node (node (lf 1318945) (lf 981886979388424246) (lf 1318945) (lf 1318945)) (node (lf 69823216672815) (lf 8560117990604973473806) (lf 69823216672815) (lf 69823216672815)) (lf 7584194605) (lf 3506547))) (node (node (node (lf 172037) (lf 102263507484730) (lf 172037) (lf 172037)) (node (lf 1417261) (lf 15435874380) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 108861718052886) (lf 1712209) (lf 1712209)) (lf 16443547829)) (node (node (lf 1187857) (lf 1117010364392734806) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 1117018059967332428) (lf 132503030849709) (lf 132503030849709)) (node (lf 136903762043033) (lf 127554087092256) (lf 136903762043033) (lf 136903762043033)) (lf 3195157)) (node (node (lf 10805780631) (lf 125356003328046) (lf 10805780631) (lf 10805780631)) (node (lf 136351858360472) (lf 104463000387596) (lf 136351858360472) (lf 136351858360472)) (node (lf 1908841) (lf 108864268189756) (lf 1908841) (lf 1908841)) (lf 3359063)) (node (node (lf 1351717) (lf 17046683702) (lf 1351717) (lf 1351717)) (node (lf 945866985711370435) (lf 118756785979406) (lf 945866985711370435) (lf 945866985711370435)) (lf 8523751535) (lf 3359103))) (node (node (node (lf 79791760605869320014184452) (lf 14630821978) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390243469) (lf 125358687682646) (lf 97318390243469) (lf 97318390243469)) (node (lf 131955422724240) (lf 96767358402586) (lf 131955422724240) (lf 131955422724240)) (lf 13872496543863466164280)) (node (node (lf 11879456909) (lf 1117018060974129252) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 1135026961187029070) (lf 12148170915) (lf 12148170915)) (node (lf 14698569883) (lf 104464611000356) (lf 14698569883) (lf 14698569883)) (lf 3457325)) (node (node (lf 14698111115) (lf 102266661453876) (lf 14698111115) (lf 14698111115)) (node (lf 103916399583387) (lf 6936651389728249266190) (lf 103916399583387) (lf 103916399583387)) (node (lf 136904835915945) (lf 114362363281476) (lf 136904835915945) (lf 136904835915945)) (lf 3440993)) (node (node (lf 1368103) (lf 12482871354) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 6493992585651732906004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129856913489) (lf 1008900883457245228))) (node (node (node (lf 7379454317793767374980) (lf 16644104312) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637904994343) (lf 136354475212896) (lf 34637904994343) (lf 34637904994343)) (node (lf 5570600981) (lf 6936714450018637217824) (lf 5570600981) (lf 5570600981)) (lf 208915598835772)) (node (node (lf 14161207443) (lf 8043618180232095678508) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 9372081016405773746266) (lf 101716973740197) (lf 101716973740197)) (node (lf 193520556703776) (lf 101166210285606) (lf 193520556703776) (lf 193520556703776)) (lf 3522871)) (node (node (lf 103364831690892) (lf 136351522422836) (lf 103364831690892) (lf 103364831690892)) (node (lf 139100906021045) (lf 7231844330904412749838) (lf 139100906021045) (lf 139100906021045)) (node (lf 892971) (lf 127557845188696) (lf 892971) (lf 892971)) (lf 3342697)) (node (node (lf 3288670245) (lf 1135009369000869946) (lf 3288670245) (lf 3288670245)) (node (lf 7047094345) (lf 84672461881366) (lf 7047094345) (lf 7047094345)) (lf 1085498367919587504) (lf 1035923580867362862)))) (node (node (node (node (lf 1204359) (lf 9060319286) (lf 1204359) (lf 1204359)) (node (lf 3959808043) (lf 8855464078357723643962) (lf 3959808043) (lf 3959808043)) (node (lf 44535388872717) (lf 7969822184643240591382) (lf 44535388872717) (lf 44535388872717)) (lf 8121131061)) (node (node (lf 11611021453) (lf 119855693643854) (lf 11611021453) (lf 11611021453)) (node (lf 8781505959783715651750) (lf 136347495546956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 972895731106496662) (lf 107762877497376) (lf 972895731106496662) (lf 972895731106496662)) (lf 3383707)) (node (node (lf 1253401) (lf 837765192095285294) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 87970325725196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1099008066820014244) (lf 103366441533496) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3490125)) (node (node (lf 15100813465) (lf 1135009369000722486) (lf 15100813465) (lf 15100813465)) (node (lf 12819316910) (lf 7674701296663068655630) (lf 12819316910) (lf 12819316910)) (lf 8389501005) (lf 3408249))) (node (node (node (lf 1220741) (lf 1080966174076698682) (lf 1220741) (lf 1220741)) (node (lf 33538393350181) (lf 17046683724) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523155985) (lf 8560226081394077073430) (lf 44535523155985) (lf 44535523155985)) (lf 8121147479)) (node (node (lf 5435957263) (lf 1026940570868416602) (lf 5435957263) (lf 5435957263)) (node (lf 132503030833297) (lf 1135033558256894028) (lf 132503030833297) (lf 132503030833297)) (node (lf 1008925627905540248) (lf 91270471270436) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3162391)) (node (node (lf 12416393365) (lf 138550143057966) (lf 12416393365) (lf 12416393365)) (node (lf 33539064487979) (lf 118756651761676) (lf 33539064487979) (lf 33539064487979)) (node (lf 66527500755017) (lf 118759872987196) (lf 66527500755017) (lf 66527500755017)) (lf 3490135)) (node (node (lf 88255274414891845003001860) (lf 131948912164918) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6778593349) (lf 5682272796012252938260) (lf 6778593349) (lf 6778593349)) (lf 7449927759) (lf 3473791))) (node (node (node (lf 1384583) (lf 15301640197) (lf 1384583) (lf 1384583)) (node (lf 130304007577741) (lf 138552827412566) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 104463939911706) (lf 1728595) (lf 1728595)) (lf 136905641238745)) (node (node (lf 14027202705) (lf 1135033558256893959) (lf 14027202705) (lf 14027202705)) (node (lf 837768498751226002) (lf 1144046255204073550) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 17114603739) (lf 108862657576996) (lf 17114603739) (lf 17114603739)) (lf 3457327)) (node (node (lf 10805797005) (lf 8264979113515059462196) (lf 10805797005) (lf 10805797005)) (node (lf 855787295844221082) (lf 7674521152677973508110) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 136904835899593) (lf 127556503011396) (lf 136904835899593) (lf 136904835899593)) (lf 3375461)) (node (node (lf 127005338443943) (lf 123157785346106) (lf 127005338443943) (lf 127005338443943)) (node (lf 963880284776317062) (lf 7010510426915794632724) (lf 963880284776317062) (lf 963880284776317062)) (lf 13577312605488510992464) (lf 1144008871808172037))) (node (node (node (lf 2885787659) (lf 16912539772) (lf 2885787659) (lf 2885787659)) (node (lf 34637770711055) (lf 131956697071716) (lf 34637770711055) (lf 34637770711055)) (node (lf 1531272257321074708) (lf 7010555469509138186272) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 139104597409980)) (node (node (lf 1220629) (lf 117659287601196) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 9372081021903331885156) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622460577) (lf 104464745218086) (lf 123709622460577) (lf 123709622460577)) (lf 3391803)) (node (node (lf 2214813711) (lf 1135006070465986612) (lf 2214813711) (lf 2214813711)) (node (lf 12685058221) (lf 87970459942926) (lf 12685058221) (lf 12685058221)) (lf 1630363545496010794) (lf 3457387)) (node (node (lf 7046832169) (lf 1080966172667134010) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 6936696430122569564182) (lf 14564270279) (lf 14564270279)) (lf 1085497268139327664) (lf 1144009971790233646)))) (node (node (node (node (lf 1335435) (lf 119855827861558) (lf 1335435) (lf 1335435)) (node (lf 12550774955) (lf 9298276008120105762874) (lf 12550774955) (lf 12550774955)) (node (lf 12249124496039062568972) (lf 103364159832086) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 958565)) (node (node (lf 5301723147) (lf 126452897726542) (lf 5301723147) (lf 5301723147)) (node (lf 8781505959233624260750) (lf 1144031961552699468) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973401625) (lf 108862389141536) (lf 5973401625) (lf 5973401625)) (lf 3260681)) (node (node (lf 5972893719) (lf 102266258800686) (lf 5972893719) (lf 5972893719)) (node (lf 66524279136309) (lf 90169349013516) (lf 66524279136309) (lf 66524279136309)) (node (lf 13208400242012188368934) (lf 114361557975096) (lf 13208400242012188368934) (lf 13208400242012188368934)) (lf 3490127)) (node (node (lf 2885984291) (lf 14362001462) (lf 2885984291) (lf 2885984291)) (node (lf 17047216302) (lf 107761669537806) (lf 17047216302) (lf 17047216302)) (lf 16980517101) (lf 3219847))) (node (node (node (lf 122887) (lf 1105996) (lf 122887) (lf 122887)) (node (lf 90673421238059478307651620) (lf 15301640270) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62128917192781) (lf 127553416003606) (lf 62128917192781) (lf 62128917192781)) (lf 8523800631)) (node (node (lf 3288604689) (lf 1135026961791287386) (lf 3288604689) (lf 3288604689)) (node (lf 1080961229026328720) (lf 1135043453861691468) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1117015867454455960) (lf 96768029491236) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3211553)) (node (node (lf 14564139161) (lf 1080959575597367342) (lf 14564139161) (lf 14564139161)) (node (lf 11584834534455803985946) (lf 5534689832924518449166) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 108807751488355205487591464) (lf 114361960628286) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3391835)) (node (node (lf 99517413531813) (lf 1117010363385823286) (lf 99517413531813) (lf 99517413531813)) (node (lf 109964384813188) (lf 82473304375316) (lf 109964384813188) (lf 109964384813188)) (lf 7449731119) (lf 1105925))) (node (node (node (lf 1384581) (lf 15436128358) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488486564) (lf 126458467762266) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698602707) (lf 114359544709146) (lf 14698602707) (lf 14698602707)) (lf 136905574121688)) (node (node (lf 3422724115) (lf 1144052852273938439) (lf 3422724115) (lf 3422724115)) (node (lf 33538930286629) (lf 8412724221582542372950) (lf 33538930286629) (lf 33538930286629)) (node (lf 15034171606) (lf 127554355527716) (lf 15034171606) (lf 15034171606)) (lf 3309873)) (node (node (lf 12684845197) (lf 12080218164) (lf 12684845197) (lf 12684845197)) (node (lf 1548349) (lf 6936669404126758780942) (lf 1548349) (lf 1548349)) (node (lf 9150666052579048063176) (lf 1622086) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3506533)) (node (node (lf 1035920284480454790) (lf 136351925076026) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1646665) (lf 103364025614356) (lf 1646665) (lf 1646665)) (lf 132507192074449) (lf 95666437718062))) (node (node (node (lf 11476770955) (lf 9060335692) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 131956831289446) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761367) (lf 6936804522011184791584) (lf 1761367) (lf 1761367)) (lf 210015244697710)) (node (node (lf 12147957909) (lf 126455380754476) (lf 12147957909) (lf 12147957909)) (node (lf 134702591025317) (lf 6493893502061884063756) (lf 134702591025317) (lf 134702591025317)) (node (lf 57731139018789) (lf 1359910) (lf 57731139018789) (lf 57731139018789)) (lf 3522875)) (node (node (lf 4228128783) (lf 8486484157588052852788) (lf 4228128783) (lf 4228128783)) (node (lf 1564735) (lf 7674593210272011567118) (lf 1564735) (lf 1564735)) (lf 1958091) (lf 3375473)) (node (node (lf 12416524455) (lf 8412679170193105797178) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 7969714098252183502870) (lf 15638012101) (lf 15638012101)) (lf 974931) (lf 12080685108))))) (node (node (node (node (node (lf 286739) (lf 1144013269854748677) (lf 286739) (lf 286739)) (node (lf 12416589993) (lf 8412697184591615311930) (lf 12416589993) (lf 12416589993)) (node (lf 5302231115) (lf 7010510428015306260502) (lf 5302231115) (lf 5302231115)) (lf 2007219)) (node (node (lf 11476885643) (lf 126452763508812) (lf 11476885643) (lf 11476885643)) (node (lf 105015240155279) (lf 138554572243056) (lf 105015240155279) (lf 105015240155279)) (node (lf 12618104419557713690646) (lf 103364830920736) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 17114718399)) (node (node (lf 84023517546404981246148614) (lf 1008900880974053420) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002839869819446395028) (lf 7231790286609372577804) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 130307766132901) (lf 103365904662576) (lf 130307766132901) (lf 130307766132901)) (lf 3547567)) (node (node (lf 1288063580436119574) (lf 9372080995515052818484) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 69823216705583) (lf 6936804512115580141582) (lf 69823216705583) (lf 69823216705583)) (lf 7584194661) (lf 3391859))) (node (node (node (lf 7158066364012550996100) (lf 12482723845) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 14630469708) (lf 12550758563) (lf 12550758563)) (node (lf 100949364581849158054887438) (lf 7305793441184017317910) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 16712114357)) (node (node (lf 79174434898054) (lf 1026938371845161046) (lf 79174434898054) (lf 79174434898054)) (node (lf 11215841098488869093392) (lf 1035951066443415628) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103972048137830297584074776) (lf 118757993938976) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3260685)) (node (node (lf 5972959257) (lf 117659421818926) (lf 5972959257) (lf 5972959257)) (node (lf 101716906541208) (lf 101164465455116) (lf 101716906541208) (lf 101716906541208)) (node (lf 1071984270166769830) (lf 104466221613116) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3424597)) (node (node (lf 12013854883) (lf 16107044918) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 8560226076996030562318) (lf 13624729795) (lf 13624729795)) (lf 1135039063399366828) (lf 3473789))) (node (node (node (lf 1237127) (lf 14362386518) (lf 1237127) (lf 1237127)) (node (lf 103915460059301) (lf 17046683726) (lf 103915460059301) (lf 103915460059301)) (node (lf 132506252353681) (lf 7231844337501482516506) (lf 132506252353681) (lf 132506252353681)) (lf 66528305946681)) (node (node (lf 11879456911) (lf 1135030260460388448) (lf 11879456911) (lf 11879456911)) (node (lf 3959857203) (lf 1026940568519524430) (lf 3959857203) (lf 3959857203)) (node (lf 1558295504352788506) (lf 103365099356196) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309861)) (node (node (lf 12550627475) (lf 981883680853508148) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559963) (lf 5682272792713718054926) (lf 105016045559963) (lf 105016045559963)) (node (lf 132506789404873) (lf 7674737355146901635140) (lf 132506789404873) (lf 132506789404873)) (lf 3318163)) (node (node (lf 8412526037914533249156) (lf 1144046255204073526) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630151028807) (lf 6936696429023057936404) (lf 56630151028807) (lf 56630151028807)) (lf 16040911023) (lf 94563100622853))) (node (node (node (lf 1384601) (lf 16107233392) (lf 1384601) (lf 1384601)) (node (lf 1433647) (lf 125359358771296) (lf 1433647) (lf 1433647)) (node (lf 981902380672499858) (lf 1261594) (lf 981902380672499858) (lf 981902380672499858)) (lf 2072701)) (node (node (lf 14161191059) (lf 981879282806997036) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 9371972930014716657754) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287299617) (lf 7010591501604692099110) (lf 53332287299617) (lf 53332287299617)) (lf 3408183)) (node (node (lf 846764701211852940) (lf 125356405981236) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1423171021246464044) (lf 6493974567954688507918) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9150666052578913616040) (lf 1704016) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3457383)) (node (node (lf 3288670247) (lf 1026922976333365306) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 6936669408524805292054) (lf 5436416069) (lf 5436416069)) (lf 132507057660081) (lf 1008901982968873006)))) (node (node (node (node (lf 1335429) (lf 1089590) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 8412724206189379584058) (lf 1400875) (lf 1400875)) (node (lf 14698504331) (lf 96767089967126) (lf 14698504331) (lf 14698504331)) (lf 8389599349)) (node (node (lf 9887797105876965343236) (lf 139646903238732) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015105872015) (lf 139654889193596) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564384919) (lf 104464342564896) (lf 14564384919) (lf 14564384919)) (lf 3482023)) (node (node (lf 963853893275631750) (lf 9298194935630231552044) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339772698647) (lf 6493974566855176880140) (lf 31339772698647) (lf 31339772698647)) (node (lf 1099008067021611172) (lf 114361021104176) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3375437)) (node (node (lf 6509830169) (lf 1008908577555300406) (lf 6509830169) (lf 6509830169)) (node (lf 8523341879) (lf 101164599672846) (lf 8523341879) (lf 8523341879)) (lf 8389501029) (lf 3539315))) (node (node (node (lf 303109) (lf 102263641702458) (lf 303109) (lf 303109)) (node (lf 26941055131685) (lf 16107044940) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523156041) (lf 8560181045397803286550) (lf 44535523156041) (lf 44535523156041)) (lf 1135043461982748852)) (node (node (lf 1140973581) (lf 1135024762768031830) (lf 1140973581) (lf 1140973581)) (node (lf 132503030849705) (lf 1135032458745249868) (lf 132503030849705) (lf 132503030849705)) (node (lf 136904298930377) (lf 6789149506826970382372) (lf 136904298930377) (lf 136904298930377)) (lf 3227925)) (node (node (lf 12416393367) (lf 126455514972206) (lf 12416393367) (lf 12416393367)) (node (lf 1116994424494424216) (lf 107761535320076) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 62129454243941) (lf 114361826410556) (lf 62129454243941) (lf 62129454243941)) (lf 3408215)) (node (node (lf 55528894308389) (lf 123151745384502) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 127552879132686) (lf 1613893) (lf 1613893)) (lf 7584211023) (lf 3383707))) (node (node (node (lf 1106053) (lf 14630838362) (lf 1106053) (lf 1106053)) (node (lf 130304007577765) (lf 126458199326806) (lf 130304007577765) (lf 130304007577765)) (node (lf 131956429430928) (lf 101165404979226) (lf 131956429430928) (lf 131956429430928)) (lf 13872496543863466033208)) (node (node (lf 14026940557) (lf 1135032459483644004) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 1144034160575987790) (lf 12148170899) (lf 12148170899)) (node (lf 14698504347) (lf 7674728330355460833316) (lf 14698504347) (lf 14698504347)) (lf 3522861)) (node (node (lf 14698373275) (lf 837768491838160948) (lf 14698373275) (lf 14698373275)) (node (lf 105015911276699) (lf 7010438366023221690382) (lf 105015911276699) (lf 105015911276699)) (node (lf 136905372803301) (lf 118760409858116) (lf 136905372803301) (lf 136905372803301)) (lf 3473761)) (node (node (lf 56628540203047) (lf 12482887738) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 7231862348601457147924) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 62129856913457) (lf 1026915279751708677))) (node (node (node (lf 1138699) (lf 16912449541) (lf 1138699) (lf 1138699)) (node (lf 26941189316623) (lf 138553498501216) (lf 26941189316623) (lf 26941189316623)) (node (lf 5973254165) (lf 7231862355198526914592) (lf 5973254165) (lf 5973254165)) (lf 1711436585663037500)) (node (node (lf 12013756563) (lf 8855274919476792344620) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740181) (lf 8486529217773582450784) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101272273) (lf 7231979452087373643814) (lf 15101272273) (lf 15101272273)) (lf 3277113)) (node (node (lf 103364428988556) (lf 138550545711156) (lf 103364428988556) (lf 103364428988556)) (node (lf 12685107373) (lf 7674566188674247294990) (lf 12685107373) (lf 12685107373)) (node (lf 909387) (lf 1900648) (lf 909387) (lf 909387)) (lf 3359083)) (node (node (lf 3825541157) (lf 963872580610670650) (lf 3825541157) (lf 3825541157)) (node (lf 7047159881) (lf 84672461881366) (lf 7047159881) (lf 7047159881)) (lf 8892402629997261095088) (lf 1080959577141149742)))) (node (node (node (node (lf 1335431) (lf 8926117942) (lf 1335431) (lf 1335431)) (node (lf 3959775267) (lf 9150611983537613340730) (lf 3959775267) (lf 3959775267)) (node (lf 59928820162573) (lf 101165136543766) (lf 59928820162573) (lf 59928820162573)) (lf 8389566565)) (node (node (lf 774698310208405636) (lf 119855827861582) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781442908838841073806) (lf 138546787237964) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1777753) (lf 7674737335355692335136) (lf 1777753) (lf 1777753)) (lf 3178761)) (node (node (lf 1677910037) (lf 11677384750) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855638) (lf 6493992581253686394892) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892455) (lf 103366441533496) (lf 1892455) (lf 1892455)) (lf 3408207)) (node (node (lf 15100813457) (lf 1144016568389681206) (lf 15100813457) (lf 15100813457)) (node (lf 139650796044462) (lf 104463134605326) (lf 139650796044462) (lf 139650796044462)) (lf 8389500973) (lf 3424633))) (node (node (node (lf 1351813) (lf 1135009369605242938) (lf 1351813) (lf 1351813)) (node (lf 26941055082509) (lf 14362001486) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 114359276273686) (lf 53331750412361) (lf 53331750412361)) (lf 8121147447)) (node (node (lf 2214731789) (lf 1035947769988956250) (lf 2214731789) (lf 2214731789)) (node (lf 797232803100295312) (lf 1144040757645852748) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1117015867454570648) (lf 6789194542823244169252) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3162395)) (node (node (lf 14563877013) (lf 139649654702126) (lf 14563877013) (lf 14563877013)) (node (lf 33539064487963) (lf 118756651761676) (lf 33539064487963) (lf 33539064487963)) (node (lf 66528037642341) (lf 127555966140476) (lf 66528037642341) (lf 66528037642341)) (lf 3539287)) (node (node (lf 99517413499043) (lf 136347495546934) (lf 99517413499043) (lf 99517413499043)) (node (lf 6778626117) (lf 5903633724897170210836) (lf 6778626117) (lf 6778626117)) (lf 7449927727) (lf 3506559))) (node (node (node (lf 1646727) (lf 15301910628) (lf 1646727) (lf 1646727)) (node (lf 130304812884133) (lf 139652339056726) (lf 130304812884133) (lf 130304812884133)) (node (lf 712787) (lf 107762474844186) (lf 712787) (lf 712787)) (lf 136905641238713)) (node (node (lf 7674638256168252850316) (lf 1135033558995271782) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1482805) (lf 1144052852273938510) (lf 1482805) (lf 1482805)) (node (lf 17114603735) (lf 114360215797796) (lf 17114603735) (lf 17114603735)) (lf 3522863)) (node (node (lf 12684894363) (lf 8412553066105004310580) (lf 12684894363) (lf 12684894363)) (node (lf 855787295844155546) (lf 82472901722126) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 136904835899561) (lf 114362497499206) (lf 136904835899561) (lf 136904835899561)) (lf 3391845)) (node (node (lf 127005338427555) (lf 125356808634426) (lf 127005338427555) (lf 127005338427555)) (node (lf 1035937878814244998) (lf 96766955749396) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 13577312605488510992432) (lf 1144008872278605868))) (node (node (node (lf 5033271307) (lf 17046741118) (lf 5033271307) (lf 5033271307)) (node (lf 91277957943850287122169894) (lf 136354743648356) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1531287650886631444) (lf 7674638256163890004000) (lf 1531287650886631444) (lf 1531287650886631444)) (lf 16980541628)) (node (node (lf 10182836929063844724740) (lf 119858310889516) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447589) (lf 9372081023002843512934) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709555343520) (lf 107763280150566) (lf 123709555343520) (lf 123709555343520)) (lf 3440955)) (node (node (lf 4228128795) (lf 1144013269854945332) (lf 4228128795) (lf 4228128795)) (node (lf 16980091061) (lf 7674584203072756809742) (lf 16980091061) (lf 16980091061)) (lf 1958125) (lf 3506539)) (node (node (lf 7046897705) (lf 1116994970222968890) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 7010483406417541988374) (lf 15638012103) (lf 15638012103)) (lf 974965) (lf 1144009971924451374)))) (node (node (node (node (lf 1597579) (lf 125353251864630) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 9372062984415078187066) (lf 11611234443) (lf 11611234443)) (node (lf 44535523139599) (lf 7305766419586253045782) (lf 44535523139599) (lf 44535523139599)) (lf 7852564533)) (node (node (lf 5301985295) (lf 136348502523982) (lf 5301985295) (lf 5301985295)) (node (lf 1450033) (lf 1026940568519524428) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 7969930276531855818784) (lf 66526963769431) (lf 66526963769431)) (lf 3293449)) (node (node (lf 2214797333) (lf 837765193437495342) (lf 2214797333) (lf 2214797333)) (node (lf 11511025036863824265240) (lf 7674638245168773726220) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 13208400242012120989734) (lf 118759604551736) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3539279)) (node (node (lf 11208532131) (lf 14630469686) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 107761669537806) (lf 4765294659) (lf 4765294659)) (lf 16175177901) (lf 3375485))) (node (node (node (lf 188423) (lf 638981) (lf 188423) (lf 188423)) (node (lf 90673421238057828838834188) (lf 15435874382) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 101553310987325458780586000) (lf 1228822) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7986798679)) (node (node (lf 5436088337) (lf 1135026961925505114) (lf 5436088337) (lf 5436088337)) (node (lf 1080961229026295952) (lf 1144052852273938508) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1794139) (lf 8560081973902582349860) (lf 1794139) (lf 1794139)) (lf 3244321)) (node (node (lf 7969822190145161576596) (lf 8043744282121173909550) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11584825526706189451290) (lf 5682263785514463297550) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 108807751488355205353373736) (lf 114361960628286) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3440987)) (node (node (lf 125906229469349) (lf 1144031961552699446) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026930679425286276) (lf 5903651739295679725588) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16175194343) (lf 1089543))) (node (node (node (lf 1646725) (lf 15436144742) (lf 1646725) (lf 1646725)) (node (lf 8707655931444491223180) (lf 131956025983066) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134467) (lf 8560226083593100328986) (lf 14430134467) (lf 14430134467)) (lf 136905574121656)) (node (node (lf 1812127763) (lf 1144052852877934716) (lf 1812127763) (lf 1812127763)) (node (lf 33538930286613) (lf 9298194958719975735382) (lf 33538930286613) (lf 33538930286613)) (node (lf 17047486682) (lf 6789194543922755797030) (lf 17047486682) (lf 17047486682)) (lf 3375413)) (node (node (lf 10805747853) (lf 12080234548) (lf 10805747853) (lf 10805747853)) (node (lf 33539064504365) (lf 7010456380421731205134) (lf 33539064504365) (lf 33539064504365)) (node (lf 9150666052579048063144) (lf 127556637229126) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3539301)) (node (node (lf 1035923583082487942) (lf 138550948364346) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 4899528773) (lf 107762072190996) (lf 4899528773) (lf 4899528773)) (lf 132507192074417) (lf 95666571952174))) (node (node (node (lf 13624254603) (lf 117656670355532) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510375) (lf 136354877866086) (lf 97318524510375) (lf 97318524510375)) (node (lf 48934106488855) (lf 7969822190140798730272) (lf 48934106488855) (lf 48934106488855)) (lf 1720444884563640382)) (node (node (lf 810731505810817156) (lf 131952938975276) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025301) (lf 7674485122781442850828) (lf 134702591025301) (lf 134702591025301)) (node (lf 13134604257418583777348) (lf 127554489745446) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3195197)) (node (node (lf 1812127759) (lf 8855464075059188760628) (lf 1812127759) (lf 1812127759)) (node (lf 34638576148527) (lf 91268994875406) (lf 34638576148527) (lf 34638576148527)) (lf 1958059) (lf 3408241)) (node (node (lf 15637749927) (lf 8855401027962940342330) (lf 15637749927) (lf 15637749927)) (node (lf 14564335817) (lf 87970996813846) (lf 14564335817) (lf 14564335817)) (lf 974899) (lf 12080701492))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144013269854748679) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637815465) (lf 8855419042361449857082) (lf 15637815465) (lf 15637815465)) (node (lf 6107537483) (lf 7305658333195195957270) (lf 6107537483) (lf 6107537483)) (lf 1728691)) (node (node (lf 13624369291) (lf 126452897726540) (lf 13624369291) (lf 13624369291)) (node (lf 131404458762415) (lf 139654083887216) (lf 131404458762415) (lf 131404458762415)) (node (lf 12618104419007622332438) (lf 103364830920736) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17114710206)) (node (node (lf 118207768879251) (lf 1080958476085723180) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 81373255860236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705812644005) (lf 104465416306736) (lf 134705812644005) (lf 134705812644005)) (lf 3178821)) (node (node (lf 1288063580436119566) (lf 12482723894) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 8523341883) (lf 7674674275065304383502) (lf 8523341883) (lf 8523341883)) (lf 8389533805) (lf 3424627))) (node (node (node (lf 1089541) (lf 12483338298) (lf 1089541) (lf 1089541)) (node (lf 12550758539) (lf 15033172044) (lf 12550758539) (lf 12550758539)) (node (lf 12322920481182758551566) (lf 7969876227838769135638) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 16980549861)) (node (node (lf 95667176464518) (lf 1035945571099918422) (lf 95667176464518) (lf 95667176464518)) (node (lf 11216124826914660876304) (lf 1035953265466703948) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 136904298930391) (lf 127554087092256) (lf 136904298930391) (lf 136904298930391)) (lf 3162383)) (node (node (lf 5973155865) (lf 119858445107246) (lf 5973155865) (lf 5973155865)) (node (lf 136351858458792) (lf 103363488743436) (lf 136351858458792) (lf 136351858458792)) (node (lf 127558852591782) (lf 107764756545596) (lf 127558852591782) (lf 127558852591782)) (lf 3473749)) (node (node (lf 12013887651) (lf 16643981366) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 114358739402766) (lf 14161600707) (lf 14161600707)) (lf 1957999) (lf 3506557))) (node (node (node (lf 1368199) (lf 14362402902) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 119861129461846) (lf 95119232770189) (lf 95119232770189)) (node (lf 131956429430984) (lf 87971265249306) (lf 131956429430984) (lf 131956429430984)) (lf 66527500640313)) (node (node (lf 14026940559) (lf 1144037459715145824) (lf 14026940559) (lf 14026940559)) (node (lf 3959873587) (lf 1035947767908483150) (lf 3959873587) (lf 3959873587)) (node (lf 1558295504352788506) (lf 103365099356196) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162407)) (node (node (lf 14698111123) (lf 1026919677798301748) (lf 14698111123) (lf 14698111123)) (node (lf 103916399648939) (lf 5903633721598635327502) (lf 103916399648939) (lf 103916399648939)) (node (lf 132506789404841) (lf 114362363281476) (lf 132506789404841) (lf 132506789404841)) (lf 3375457)) (node (node (lf 8412526040113556504708) (lf 1144050653250650166) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630151012419) (lf 7969714097152671875092) (lf 56630151012419) (lf 56630151012419)) (lf 17114718383) (lf 94567060308012))) (node (node (node (lf 1646745) (lf 16643981317) (lf 1646745) (lf 1646745)) (node (lf 26941189349415) (lf 126458870415456) (lf 26941189349415) (lf 26941189349415)) (node (lf 5973368901) (lf 127553684439066) (lf 5973368901) (lf 5973368901)) (lf 208915598835820)) (node (node (lf 10403111059) (lf 1008900880973873196) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025196665124454420) (lf 8855473103149164445786) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 193520556769360) (lf 7231952430489609371686) (lf 193520556769360) (lf 193520556769360)) (lf 3424567)) (node (node (lf 87971266199692) (lf 126455917625396) (lf 87971266199692) (lf 87971266199692)) (node (lf 103916399665325) (lf 6936696425724523053070) (lf 103916399665325) (lf 103916399665325)) (node (lf 909421) (lf 127557308317776) (lf 909421) (lf 909421)) (lf 3506535)) (node (node (lf 3825541159) (lf 1080966172667117626) (lf 3825541159) (lf 3825541159)) (node (lf 7047028805) (lf 7010456384819777716246) (lf 7047028805) (lf 7047028805)) (lf 132506789224625) (lf 1008901983103090734)))) (node (node (node (node (lf 1597573) (lf 1105974) (lf 1597573) (lf 1597573)) (node (lf 3154485291) (lf 8855446063959214129210) (lf 3154485291) (lf 3154485291)) (node (lf 119860392116362) (lf 6936804516513626652694) (lf 119860392116362) (lf 119860392116362)) (lf 8121131109)) (node (node (lf 9887797121270329483268) (lf 139647037456460) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 131404458745999) (lf 123151745400908) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134423) (lf 7305793446681575456800) (lf 14430134423) (lf 14430134423)) (lf 3514795)) (node (node (lf 117657945956486) (lf 98967723868206) (lf 117657945956486) (lf 117657945956486)) (node (lf 30239992635415) (lf 7674566187574735667212) (lf 30239992635415) (lf 30239992635415)) (node (lf 1062977070777794724) (lf 114361021104176) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3440973)) (node (node (lf 6509830161) (lf 1026922976333217846) (lf 6509830161) (lf 6509830161)) (node (lf 8523341871) (lf 103363622961166) (lf 8523341871) (lf 8523341871)) (lf 7315693645) (lf 3252619))) (node (node (node (lf 565253) (lf 102263507501114) (lf 565253) (lf 565253)) (node (lf 33538124898341) (lf 16643981388) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750412365) (lf 108861718052886) (lf 53331750412365) (lf 53331750412365)) (lf 8523817079)) (node (node (lf 2214731791) (lf 1135024762902249558) (lf 2214731791) (lf 2214731791)) (node (lf 132503030849681) (lf 1144039658134208588) (lf 132503030849681) (lf 132503030849681)) (node (lf 136904298930329) (lf 7010510435711887654948) (lf 136904298930329) (lf 136904298930329)) (lf 3277077)) (node (node (lf 14563877015) (lf 131953073193006) (lf 14563877015) (lf 14563877015)) (node (lf 1531963) (lf 108861046964236) (lf 1531963) (lf 1531963)) (node (lf 66527500755045) (lf 114361826410556) (lf 66527500755045) (lf 66527500755045)) (lf 3424599)) (node (node (lf 55528894341157) (lf 136347495530550) (lf 55528894341157) (lf 55528894341157)) (node (lf 5167947843) (lf 1163278) (lf 5167947843) (lf 5167947843)) (lf 7584210991) (lf 3408255))) (node (node (node (lf 1187975) (lf 15033475168) (lf 1187975) (lf 1187975)) (node (lf 103915728511117) (lf 131955757547606) (lf 103915728511117) (lf 103915728511117)) (node (lf 1080987069898621072) (lf 101165404979226) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 113643491687329514818043960)) (node (node (lf 11879587985) (lf 1080990363466727526) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 1135033558256894030) (lf 12550824099) (lf 12550824099)) (node (lf 120410617757850) (lf 7969876235535350530084) (lf 120410617757850) (lf 120410617757850)) (lf 3408175)) (node (node (lf 981886983751221386) (lf 7896044232040197341236) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015911211163) (lf 7231799294908138962958) (lf 105015911211163) (lf 105015911211163)) (node (lf 132506789388489) (lf 118760409858116) (lf 132506789388489) (lf 132506789388489)) (lf 3490145)) (node (node (lf 88858040197222780681601030) (lf 117660227125306) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023060679) (lf 90169885884436) (lf 127008023060679) (lf 127008023060679)) (lf 62129722499121) (lf 1026915281966759980))) (node (node (node (lf 1006739467) (lf 16912523388) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994319) (lf 139653010145376) (lf 34637904994319) (lf 34637904994319)) (node (lf 7852302357) (lf 90170691190816) (lf 7852302357) (lf 7852302357)) (lf 1711436585663037500)) (node (node (lf 14161240211) (lf 11543347244) (lf 14161240211) (lf 14161240211)) (node (lf 103915996995749) (lf 9298194966416557129828) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101272225) (lf 7305766428382346068006) (lf 15101272225) (lf 15101272225)) (lf 3309881)) (node (node (lf 103364831641740) (lf 139650057355316) (lf 103364831641740) (lf 103364831641740)) (node (lf 139100906021037) (lf 7969714093854136991758) (lf 139100906021037) (lf 139100906021037)) (lf 909355) (lf 3391851)) (node (node (lf 7046766629) (lf 981886979388588090) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 6493974572352735019030) (lf 13490512069) (lf 13490512069)) (lf 1085498367919390896) (lf 1116988374160179246)))) (node (node (node (node (lf 1597575) (lf 9060335670) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 9298185936127558189114) (lf 11745468587) (lf 11745468587)) (node (lf 12249124497688531386436) (lf 8560117995003019984918) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1024117)) (node (node (lf 1171471) (lf 125351037091847) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651726) (lf 139646433083468) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510288983) (lf 7969885240535582031904) (lf 6510288983) (lf 6510288983)) (lf 3211529)) (node (node (lf 2214797335) (lf 95662746550318) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730988573316399126) (lf 6789140486433576091660) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 57731273252903) (lf 104465953177656) (lf 57731273252903) (lf 57731273252903)) (lf 3440975)) (node (node (lf 123156108083344) (lf 622646) (lf 123156108083344) (lf 123156108083344)) (node (lf 17047216314) (lf 104463134605326) (lf 17047216314) (lf 17047216314)) (lf 7315497005) (lf 3449251))) (node (node (node (lf 1613957) (lf 622597) (lf 1613957) (lf 1613957)) (node (lf 33538393350157) (lf 14630469710) (lf 33538393350157) (lf 33538393350157)) (node (lf 62128917192783) (lf 118757322850326) (lf 62128917192783) (lf 62128917192783)) (lf 8523800679)) (node (node (lf 3288473613) (lf 1035947770123173978) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026328744) (lf 1135039055815114828) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1117012018962432152) (lf 7231916400593078714404) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3408159)) (node (node (lf 12416458905) (lf 1026916379263598638) (lf 12416458905) (lf 12416458905)) (node (lf 11584834534455804051498) (lf 1146892) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66527500738633) (lf 1540156) (lf 66527500738633) (lf 66527500738633)) (lf 3277145)) (node (node (lf 125905692565667) (lf 138546787237942) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681079912863791333380) (lf 6789077440436839301140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8523735119) (lf 3539327))) (node (node (node (lf 1187973) (lf 15301927012) (lf 1187973) (lf 1187973)) (node (lf 130303739076749) (lf 123159932829786) (lf 130303739076749) (lf 130303739076749)) (node (lf 745555) (lf 107762474844186) (lf 745555) (lf 745555)) (lf 136905641107641)) (node (node (lf 1543675923) (lf 1135039056419192944) (lf 1543675923) (lf 1543675923)) (node (lf 31339638579221) (lf 8412697199984778100822) (lf 31339638579221) (lf 31339638579221)) (node (lf 17114554583) (lf 118758262374436) (lf 17114554583) (lf 17114554583)) (lf 3211569)) (node (node (lf 10403094669) (lf 8855274923874838855732) (lf 10403094669) (lf 10403094669)) (node (lf 846779546229620890) (lf 82472901722126) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 136905372803273) (lf 118760544075846) (lf 136905372803273) (lf 136905372803273)) (lf 3424613)) (node (node (lf 783718705347707014) (lf 126456320278586) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1035945575462789254) (lf 101165002326036) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 111225344864161882050265136) (lf 11678031918))) (node (node (node (lf 9597722763) (lf 17046757502) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 138553766936676) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1531287650483863572) (lf 96767761055776) (lf 1531287650483863572) (lf 1531287650483863572)) (lf 16980476092)) (node (node (lf 10268876947) (lf 123156845821996) (lf 10268876947) (lf 10268876947)) (node (lf 103916265447573) (lf 9372081032898448162936) (lf 103916265447573) (lf 103916265447573)) (node (lf 1876069) (lf 108862791794726) (lf 1876069) (lf 1876069)) (lf 3473723)) (node (node (lf 2214780943) (lf 981883680853704756) (lf 2214780943) (lf 2214780943)) (node (lf 16980091053) (lf 6789149494732342476814) (lf 16980091053) (lf 16980091053)) (lf 1941707) (lf 3539307)) (node (node (lf 11342766245) (lf 1135009369000886330) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 7231844335302459260950) (lf 14027399365) (lf 14027399365)) (lf 958547) (lf 98964972421172)))) (node (node (node (node (lf 1335443) (lf 126452897726518) (lf 1335443) (lf 1335443)) (node (lf 11745452195) (lf 9372080998813587701818) (lf 11745452195) (lf 11745452195)) (node (lf 44535523106831) (lf 7674701301061115166742) (lf 44535523106831) (lf 44535523106831)) (lf 958517)) (node (node (lf 81605370723237347941498886) (lf 138547525812302) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62125695688749) (lf 1135026961187029068) (lf 62125695688749) (lf 62125695688749)) (node (lf 8120967257) (lf 114359947362336) (lf 8120967257) (lf 8120967257)) (lf 3326217)) (node (node (lf 3825410069) (lf 9371783754641110941742) (lf 3825410069) (lf 3825410069)) (node (lf 11511308765289750265880) (lf 96766418878476) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 131407143297191) (lf 118759604551736) (lf 131407143297191) (lf 131407143297191)) (lf 3211601)) (node (node (lf 11476967587) (lf 15033172022) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 8560181040999756775438) (lf 13356277955) (lf 13356277955)) (lf 16980484325) (lf 3391869))) (node (node (node (lf 319495) (lf 1089614) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 16107044942) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901283135817486237712) (lf 127553416003606) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 7986798647)) (node (node (lf 5436219409) (lf 1026943869403299936) (lf 5436219409) (lf 5436219409)) (node (lf 1080961228892078224) (lf 981902372551442510) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 190221619183690) (lf 96768029491236) (lf 190221619183690) (lf 190221619183690)) (lf 3277089)) (node (node (lf 1269787) (lf 8855401021365870575662) (lf 1269787) (lf 1269787)) (node (lf 11584834533905444192282) (lf 5903624714399380570126) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 132506789404901) (lf 118760007204926) (lf 132506789404901) (lf 132506789404901)) (lf 3473755)) (node (node (lf 125906229502117) (lf 1035947767908483126) (lf 125906229502117) (lf 125906229502117)) (node (lf 125357547602052) (lf 84672327663636) (lf 125357547602052) (lf 125357547602052)) (lf 17114734831) (lf 11543814188))) (node (node (node (lf 1253521) (lf 16107044869) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488486540) (lf 136354072559706) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134419) (lf 114359544709146) (lf 14430134419) (lf 14430134419)) (lf 136905573990584)) (node (node (lf 10134659219) (lf 95669054717996) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 9372062999808240975958) (lf 31339638464533) (lf 31339638464533)) (node (lf 17047486678) (lf 96768163708966) (lf 17047486678) (lf 17047486678)) (lf 3424565)) (node (node (lf 12684894357) (lf 117659824472116) (lf 12684894357) (lf 12684894357)) (node (lf 68723570860085) (lf 7231817309306648477710) (lf 68723570860085) (lf 68723570860085)) (node (lf 8855486620552901755048) (lf 118761215164496) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359079)) (node (node (lf 1035923583015338118) (lf 139650460008506) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416071) (lf 114359142055956) (lf 5436416071) (lf 5436416071)) (lf 132507191877809) (lf 963865986829303854))) (node (node (node (lf 10403045515) (lf 119855693643852) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155307) (lf 138553901154406) (lf 105015240155307) (lf 105015240155307)) (node (lf 12618104419557713788998) (lf 101165807632416) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 210015244697662)) (node (node (lf 1237015) (lf 136350985551916) (lf 1237015) (lf 1237015)) (node (lf 6936804533563976614036) (lf 7969633027961332547596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 13134604257418583777316) (lf 7231952435987167510576) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3244349)) (node (node (lf 4228079639) (lf 9298185932829023305780) (lf 4228079639) (lf 4228079639)) (node (lf 4228341815) (lf 7010555459613533536270) (lf 4228341815) (lf 4228341815)) (lf 1663147) (lf 3457393)) (node (node (lf 11879653541) (lf 9150548933142830039098) (lf 11879653541) (lf 11879653541)) (node (lf 15638077641) (lf 87970996813846) (lf 15638077641) (lf 15638077641)) (lf 679987) (lf 98965106819124))))) (node (node (node (node (node (lf 1138821) (lf 102263507337270) (lf 1138821) (lf 1138821)) (node (lf 15637881001) (lf 9150566947541339553850) (lf 15637881001) (lf 15637881001)) (node (lf 6107553867) (lf 91269531746326) (lf 6107553867) (lf 6107553867)) (lf 16376283314)) (node (node (lf 1155085) (lf 131950321729612) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 138555109113976) (lf 131403519221903) (lf 131403519221903)) (node (lf 14564384979) (lf 7674701306558673305632) (lf 14564384979) (lf 14564384979)) (lf 3227907)) (node (node (lf 83573018345606) (lf 8043744281021662281772) (lf 83573018345606) (lf 83573018345606)) (node (lf 9002857885867424645268) (lf 6789077436038792790028) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 128108474179749) (lf 107763951239216) (lf 128108474179749) (lf 128108474179749)) (lf 3211591)) (node (node (lf 1288063580033433614) (lf 102259816349750) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 4228309039) (lf 101164599672846) (lf 4228309039) (lf 4228309039)) (lf 7584194637) (lf 3473779))) (node (node (node (lf 106501) (lf 12483354682) (lf 106501) (lf 106501)) (node (lf 6862972516324592599178) (lf 15301640268) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12322920480632667160590) (lf 107762206408726) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 16980549813)) (node (node (lf 95667109314694) (lf 1080981567239487574) (lf 95667109314694) (lf 95667109314694)) (node (lf 97318524526737) (lf 1080989262411497548) (lf 97318524526737) (lf 97318524526737)) (node (lf 136903762043081) (lf 1310752) (lf 136903762043081) (lf 136903762043081)) (lf 3178773)) (node (node (lf 10268893333) (lf 123156980039726) (lf 10268893333) (lf 10268893333)) (node (lf 136351858458776) (lf 103363488743436) (lf 136351858458776) (lf 136351858458776)) (node (lf 130857387475110) (lf 107764756545596) (lf 130857387475110) (lf 130857387475110)) (lf 3490133)) (node (node (lf 801734203301724323) (lf 16912449590) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 14161633475) (lf 118756785979406) (lf 14161633475) (lf 14161633475)) (lf 7584211047) (lf 3539325))) (node (node (node (lf 1630343) (lf 14630469637) (lf 1630343) (lf 1630343)) (node (lf 103915728511141) (lf 123159664394326) (lf 103915728511141) (lf 103915728511141)) (node (lf 123159329702032) (lf 87971265249306) (lf 123159329702032) (lf 123159329702032)) (lf 13872496543863466164312)) (node (node (lf 10805715085) (lf 1035953267681312868) (lf 10805715085) (lf 10805715085)) (node (lf 12550840499) (lf 1080983764853276750) (lf 12550840499) (lf 12550840499)) (node (lf 14698569931) (lf 104464611000356) (lf 14698569931) (lf 14698569931)) (lf 3375405)) (node (node (lf 12550627467) (lf 1080962874132054068) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648923) (lf 6493929531958414721038) (lf 103916399648923) (lf 103916399648923)) (node (lf 136904835915977) (lf 8560226106682844512324) (lf 136904835915977) (lf 136904835915977)) (lf 3408225)) (node (node (lf 8412526040113757855876) (lf 1144052852273938486) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630687948871) (lf 87970862596116) (lf 56630687948871) (lf 56630687948871)) (lf 1974385) (lf 981879282806915077))) (node (node (node (lf 1646761) (lf 16644087928) (lf 1646761) (lf 1646761)) (node (lf 26941189349391) (lf 131956428636256) (lf 26941189349391) (lf 26941189349391)) (node (lf 5973368853) (lf 6789140497428692369440) (lf 5973368853) (lf 5973368853)) (lf 1711436585663037500)) (node (node (lf 12013723795) (lf 102266124582956) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447603) (lf 9371981937213971415130) (lf 103916265447603) (lf 103916265447603)) (node (lf 193520556769312) (lf 8560118003799113007142) (lf 193520556769312) (lf 193520556769312)) (lf 3473719)) (node (node (lf 103364831690900) (lf 131953475846196) (lf 103364831690900) (lf 103364831690900)) (node (lf 12685107381) (lf 7010483402019495477262) (lf 12685107381) (lf 12685107381)) (node (lf 893003) (lf 1769560) (lf 893003) (lf 893003)) (lf 3309929)) (node (node (lf 7046766631) (lf 1116994970222952506) (lf 7046766631) (lf 7046766631)) (node (lf 5973352521) (lf 7231817313704694988822) (lf 5973352521) (lf 5973352521)) (lf 1085498367919587536) (lf 1026916381612605486)))) (node (node (node (node (lf 1138823) (lf 8926101558) (lf 1138823) (lf 1138823)) (node (lf 3959791659) (lf 9298167921729048674362) (lf 3959791659) (lf 3959791659)) (node (lf 42336231399437) (lf 7231952421693516349462) (lf 42336231399437) (lf 42336231399437)) (lf 991349)) (node (node (lf 11610988683) (lf 117656804573262) (lf 11610988683) (lf 11610988683)) (node (lf 7010555477762724118670) (lf 125351037091916) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430036119) (lf 7674728328156437577760) (lf 14430036119) (lf 14430036119)) (lf 3547567)) (node (node (lf 117657878806662) (lf 8043591159733843034158) (lf 117657878806662) (lf 117657878806662)) (node (lf 65424633159703) (lf 87970325725196) (lf 65424633159703) (lf 65424633159703)) (node (lf 1099005867796758692) (lf 1441840) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3457357)) (node (node (lf 1297089471455625232) (lf 1116994970222805046) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 140200551866543) (lf 103363622961166) (lf 140200551866543) (lf 140200551866543)) (lf 7315693613) (lf 3375481))) (node (node (node (lf 1155205) (lf 1026922978548154426) (lf 1155205) (lf 1155205)) (node (lf 24741897609229) (lf 16912449612) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434573) (lf 114359276273686) (lf 62127843434573) (lf 62127843434573)) (lf 8121147495)) (node (node (lf 3288473615) (lf 1026940570734198874) (lf 3288473615) (lf 3288473615)) (node (lf 132503030833321) (lf 1117019159478976588) (lf 132503030833321) (lf 132503030833321)) (node (lf 1117015867454570696) (lf 8560036937906308562980) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3293461)) (node (node (lf 10805780629) (lf 136351119769646) (lf 10805780629) (lf 10805780629)) (node (lf 34638710399003) (lf 114358605185036) (lf 34638710399003) (lf 34638710399003)) (node (lf 66528037642343) (lf 118759872987196) (lf 66528037642343) (lf 66528037642343)) (lf 3473751)) (node (node (lf 88253503491431971867082756) (lf 138546787221558) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6778560579) (lf 127552879132686) (lf 6778560579) (lf 6778560579)) (lf 8523735143) (lf 3441023))) (node (node (node (lf 1253511) (lf 15033491552) (lf 1253511) (lf 1253511)) (node (lf 130304812916909) (lf 136353804124246) (lf 130304812916909) (lf 130304812916909)) (node (lf 1080987069898621072) (lf 103364428267546) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 13872496542763149099064)) (node (node (lf 14027071633) (lf 1117019160485757030) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 1144040757645852750) (lf 12550824083) (lf 12550824083)) (node (lf 15101288663) (lf 107763145932836) (lf 15101288663) (lf 15101288663)) (lf 3440943)) (node (node (lf 10805797013) (lf 8043618184630142189620) (lf 10805797013) (lf 10805797013)) (node (lf 855787295844221098) (lf 7305586271203111387150) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 132506789388457) (lf 1605700) (lf 132506789388457) (lf 132506789388457)) (lf 3514795)) (node (node (lf 88859811120685952419553286) (lf 119859250413626) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127008023044291) (lf 6789149498030877360148) (lf 127008023044291) (lf 127008023044291)) (lf 62129454063665) (lf 1080958477495304236))) (node (node (node (lf 1812045835) (lf 16912449543) (lf 1812045835) (lf 1812045835)) (node (lf 25841409253391) (lf 126459138850916) (lf 25841409253391) (lf 25841409253391)) (node (lf 1531287650886631492) (lf 6789149504627947126816) (lf 1531287650886631492) (lf 1531287650886631492)) (lf 16980541676)) (node (node (lf 7748434236364146507923) (lf 11543363628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996995733) (lf 9372063007504822370404) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101206689) (lf 7674701309857208188966) (lf 15101206689) (lf 15101206689)) (lf 3359035)) (node (node (lf 2214813719) (lf 1080962874132234292) (lf 2214813719) (lf 2214813719)) (node (lf 16980091067) (lf 87970459942926) (lf 16980091067) (lf 16980091067)) (lf 614443) (lf 3441003)) (node (node (lf 3825606697) (lf 1008908577555464250) (lf 3825606697) (lf 3825606697)) (node (lf 14027399367) (lf 6789122477532624715798) (lf 14027399367) (lf 14027399367)) (lf 1085498367650955440) (lf 1135002772669693998)))) (node (node (node (node (lf 1204363) (lf 117656804573238) (lf 1204363) (lf 1204363)) (node (lf 11611234467) (lf 9298239979323086733370) (lf 11611234467) (lf 11611234467)) (node (lf 12249124497688531386380) (lf 101165136543766) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 8389566517)) (node (node (lf 5301739535) (lf 125353386082382) (lf 5301739535) (lf 5301739535)) (node (lf 8781505959783715618958) (lf 1026938369496236108) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8120901719) (lf 108862389141536) (lf 8120901719) (lf 8120901719)) (lf 3227913)) (node (node (lf 3825410071) (lf 981880382318624814) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 7231862344203410636812) (lf 1515577) (lf 1515577)) (node (lf 13208400242012188368966) (lf 107764488110136) (lf 13208400242012188368966) (lf 13208400242012188368966)) (lf 3457359)) (node (node (lf 2617548835) (lf 639030) (lf 2617548835) (lf 2617548835)) (node (lf 139650796044462) (lf 7305793436785970806798) (lf 139650796044462) (lf 139650796044462)) (lf 16175177957) (lf 3187075))) (node (node (node (lf 1105927) (lf 1089612) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 15033172046) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843434513) (lf 118757322850326) (lf 62127843434513) (lf 62127843434513)) (lf 8523800663)) (node (node (lf 5435957261) (lf 1080983766262743130) (lf 5435957261) (lf 5435957261)) (node (lf 8855234388183685070992) (lf 1144046255204073548) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9150593986187843141784) (lf 7674638258362913259556) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3522847)) (node (node (lf 14563942553) (lf 1035923578652573742) (lf 14563942553) (lf 14563942553)) (node (lf 11584834534455804051482) (lf 127552744914956) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 108807456308923179341512744) (lf 108864402407486) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359067)) (node (node (lf 125906229436579) (lf 1080981565829988406) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907571876035) (lf 7969669061156398088212) (lf 125907571876035) (lf 125907571876035)) (lf 8523735087) (lf 8925921287))) (node (node (node (lf 1253509) (lf 15435874309) (lf 1253509) (lf 1253509)) (node (lf 6936768500368374268044) (lf 125358956118106) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107619411) (lf 108861986488346) (lf 6107619411) (lf 6107619411)) (lf 136904835801273)) (node (node (lf 1812111379) (lf 1144046255673950320) (lf 1812111379) (lf 1812111379)) (node (lf 33538661834789) (lf 8855419057754612645974) (lf 33538661834789) (lf 33538661834789)) (node (lf 139653010899158) (lf 1343524) (lf 139653010899158) (lf 139653010899158)) (lf 3260721)) (node (node (lf 12684845205) (lf 9297996781644673400884) (lf 12684845205) (lf 12684845205)) (node (lf 855786745484361882) (lf 5903651735997144842254) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136905372803241) (lf 118760544075846) (lf 136905372803241) (lf 136905372803241)) (lf 3457381)) (node (node (lf 8486285992611741450374) (lf 131953878499386) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575395639430) (lf 101165002326036) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 13577312605488510795824) (lf 11678048302))) (node (node (node (lf 10403029131) (lf 8926117964) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122137102) (lf 139653278580836) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1531287650886516756) (lf 96767761055776) (lf 1531287650886516756) (lf 1531287650886516756)) (lf 2089087)) (node (node (lf 12147925139) (lf 125355869110316) (lf 12147925139) (lf 12147925139)) (node (lf 101716973625493) (lf 5903597691702104670220) (lf 101716973625493) (lf 101716973625493)) (node (lf 59930430971941) (lf 114360350015526) (lf 59930430971941) (lf 59930430971941)) (lf 3506491)) (node (node (lf 4228128791) (lf 8043744285419708792884) (lf 4228128791) (lf 4228128791)) (node (lf 1135011022429913260) (lf 7010510423617259749390) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1941675) (lf 3285391)) (node (node (lf 11879653543) (lf 8043744288718243676218) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 7674566193072293806102) (lf 14564270277) (lf 14564270277)) (lf 958515) (lf 12080021509)))) (node (node (node (node (lf 1597587) (lf 131950321729590) (lf 1597587) (lf 1597587)) (node (lf 12550791339) (lf 639052) (lf 12550791339) (lf 12550791339)) (node (lf 43435743043599) (lf 104463671476246) (lf 43435743043599) (lf 43435743043599)) (lf 16980582645)) (node (node (lf 96216999387275) (lf 139647037456462) (lf 96216999387275) (lf 96216999387275)) (node (lf 62125695672361) (lf 1144034160575987788) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510288921) (lf 114359947362336) (lf 6510288921) (lf 6510288921)) (lf 3195149)) (node (node (lf 5972893717) (lf 11677564974) (lf 5972893717) (lf 5972893717)) (node (lf 136901614280873) (lf 96766418878476) (lf 136901614280873) (lf 136901614280873)) (node (lf 130857454854342) (lf 1507384) (lf 130857454854342) (lf 130857454854342)) (lf 3260753)) (node (node (lf 12013838499) (lf 15301640246) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 108861181181966) (lf 13624713411) (lf 13624713411)) (lf 15906676909) (lf 3416479))) (node (node (node (lf 581639) (lf 1105998) (lf 581639) (lf 581639)) (node (lf 103915728511147) (lf 16643981390) (lf 103915728511147) (lf 103915728511147)) (node (lf 101553901350691461164236816) (lf 6936696432321592819738) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 7986667575)) (node (node (lf 9731956877) (lf 1035951068658057312) (lf 9731956877) (lf 9731956877)) (node (lf 1466419) (lf 1026938369496236110) (lf 1466419) (lf 1466419)) (node (lf 190221619183642) (lf 7231952429390097743908) (lf 190221619183642) (lf 190221619183642)) (lf 3178789)) (node (node (lf 6107389979) (lf 8855419035764380090414) (lf 6107389979) (lf 6107389979)) (node (lf 105016045559987) (lf 7674512145478718750734) (lf 105016045559987) (lf 105016045559987)) (node (lf 136904835916005) (lf 1556542) (lf 136904835916005) (lf 136904835916005)) (lf 3490139)) (node (node (lf 6641602578041397330052) (lf 1117012562409111606) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125357748953220) (lf 6051252713483388846100) (lf 125357748953220) (lf 125357748953220)) (lf 16175194287) (lf 11543085063))) (node (node (node (lf 1384593) (lf 16107217008) (lf 1384593) (lf 1384593)) (node (lf 8707709974640019669132) (lf 138553095848026) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569923) (lf 118757591285786) (lf 14698569923) (lf 14698569923)) (lf 1121530463204868280)) (node (node (lf 10403094675) (lf 98967589650476) (lf 10403094675) (lf 10403094675)) (node (lf 33538661720085) (lf 8486529214475047567450) (lf 33538661720085) (lf 33538661720085)) (node (lf 17047437526) (lf 8560081975002093977638) (lf 17047437526) (lf 17047437526)) (lf 3473717)) (node (node (lf 12684894349) (lf 119858847760436) (lf 12684894349) (lf 12684894349)) (node (lf 68723570860077) (lf 84671925010446) (lf 68723570860077) (lf 68723570860077)) (node (lf 9150634525732254580904) (lf 118761215164496) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408231)) (node (node (lf 1384489) (lf 102259816497210) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 1212436) (lf 5973286983) (lf 5973286983)) (lf 132507057856721) (lf 981880385204600878))) (node (node (node (lf 11476787339) (lf 125353251864652) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510351) (lf 139653412798566) (lf 97318524510351) (lf 97318524510351)) (node (lf 12618104419557713788950) (lf 8560118000500578123808) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 210015244632126)) (node (node (lf 5838659603) (lf 138550008840236) (lf 5838659603) (lf 5838659603)) (node (lf 9002857885867424759972) (lf 78074720927756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 13134604257418382180388) (lf 8560118009296671146032) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3277117)) (node (node (lf 4228079631) (lf 9371972909123995729972) (lf 4228079631) (lf 4228079631)) (node (lf 69823216705591) (lf 96766553096206) (lf 69823216705591) (lf 69823216705591)) (lf 130857723052202) (lf 3482023)) (node (node (lf 12416524453) (lf 9298122885732774887482) (lf 12416524453) (lf 12416524453)) (node (lf 15638143177) (lf 6789140491931134230550) (lf 15638143177) (lf 15638143177)) (lf 1666396741098422322) (lf 1035926877187244039))))))
set_option maxRecDepth 524288 in
private def p26455 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15c02a8007001a107c43985bd1d3a065464d84d1056610346ea8390883f012c02c800b03aa3adc43680351d263abc4398e9d06f2214c3ea88251016216441e858b06ba08446c485b30c7a072c20f4d8984223622757c8731d3a00c40178eaf0686059275bc5411d313ad611f857e9d673ac40e4829b04e53ac62a08e458b7617a26f1c6671bc6391238bc77f0e2d3abe018802f02d93ab619a86ef9b7e1bba755c2d10c0d3aa6108837b06693a4601780331d213a9e01880330eaf0b1c1b383048dbf1d5c3bf86de9d4b0ddc6624ea3805e00cc154821504b53a862bd85ec9b5f1b4437a46cf9b5e17fa13bc5b30c7a072c36782769d070124741808c9d2308647484e9f80aa01641594e9d8b7a1a1274dc033006a32ac67384f919c93a662dd85208e6f1cdc3d5874509c93a5e6f384149d2b129432c47618ec21e5438a4e938c42152c2844e9186d6097a747c77f0ead3a361c589849d1716bc28b46978f1a1a5c0244e898eaa1e543d04e878502075a358c7970d613a1625680688f071e7c3c185fe9b9f373c473835d11bd373e1af836112911aa63cc86a88d3f1a7c6e782a49d0739d434a46bb8d76063a740c12d020d39fe22180689cfb2a2c1c189309cf718d431e89c68dcb1e543724e798c361e163ca87850bfd1a963cb86a49ce739cc4ed4e778c7611f46f985168e3b1c7473ac7990d3d39ce1bf89a69ce3024412e4e6f8272196a458c3c7112d22be45888af00d139b606280689cd704e40344e698b2623da733c20f06be0ce2732c2a91cc716fc14a4e619af218542b386649cbf0ce437c84c49cbb11641d283d086a70dac1a94e158b8a385272dc2c5027e364c25f86f98df21c0c3a04e598b821a1272bc37f0e99368e6d18736862b18fc18a4e55819a0652396c7950e59394e3a787189ca304e41018e4f81a201a2726c7030df1392e3738e498efe1d8a6f6c37f1bd9391e162837d066939163d486ef1c8719ec720c5fb066938fe3a384e69c7b36a43cd4e3b827e130271cc79f0e8d38de31a85af0cf138d606180a2862b040418a4e33878e145a718c55b1c5f080c1954e2d87f201a2715c5290bcd382e6b783551ae20b341678e0a9b3b19cc33a86031b391ace3cb86b28d331a640244d6f8afa088c1128d6e8edb1db43cf87128ddb1d0c3764e2988ae11fa713c5a90cf11dc63b885708d131a243ce4e25885e175a6fdc4050b2237ea711c21f0afd38863d587369c3f16d433f474d8c7219f2348c7a90f5a1a44344879b0e72387a346c68d0e99387e26084bf0ace17d43324e1d81ca043a70dc5a91b6d12ce24a847e895f12bc03284b28573081415942b58572017c15a4e198cca1a2c70bc6350b5e19ea336c5910c2a19b270ac38f0d09384e0fd81f50a151dae348876b0ae11cfe346873e9c231644707c44b0cca365e3cd86910e6e1ea46cb444b880e16d42f985f50cf2112c25e4e0d8f3e1ce2705c40b0812008a225c44b0e71382604283a701da008a703cdf70f5d381621a8d3a9c0718dc33c4e018f461c3e3bf870e9bff174c6fec79d0f3e1dea3bccd750ef137ee3d686890e721ea4348879b0cca17d425e4df98c4a167428546d383460772366c59f1ba91a2e6f187a8883f1bc437a86890d161b343af877104f2146c20f85708d1f1a3c36946cf8a321b3c6fbc7950ec137d6106829d04e50c9e19385709be71d8c3bf872e9be3032415d4def8ae21cf43bf87709bdb0b1419a4deb88a611f26f3cde70e6d37a63d48de78f561c2a6f2c7371bc71eac3cd46d18efe1b426f0c211070609e43408ddf8da21dfc3d84109814e029400b805d02111bae06e80fa863b0c7402486eb0d331ddc34c4307806607d40cd81c285fb0bf430183069bbb01140fb828103a9038607180e10c0d376e163834e993713bc2f64c9381be0e946494c95890e181a1f3c3e7192a0f7464d4c938992118a1f3c3df07ce324a6ecc031026201a228ec51d0afd375e0cd81c0991f011c6eb4c8d991a0f741ed8c8e991b324c1f18c8c9baf0e8c1e84dd5843215fa6e9c28107212f0e0aa815917853746265857e9b8f371c1514dcf8f321b526e6cca90b9e327a6e5c3290646188c1824dc9829e054c1824dc78daa1b063cc86c09b8707d46e14dc5826a06526e1c045033607626e0cdbb09820cdc39b85f71b7f1a446dec79b0cd536ee37786f70d221a343cd873f097e13042fa85670cd506161c0809b030936e62ce86250ce136de31c838b0d0136d61fe80689b6336c43358db38f361e0634887810bfd36c62b485ff066a36be3c287950de536b602e84b09b571c442b8868d0ee536a63d586ee9b4f363433d4da59b2213926d1c7ab0e89112e34487ac888b1114030844a9b4310b420184169b3f10b42744d878c36163c6c34d9d8aee0d3a6cdc2c70609366624a84e49b2f16d420386790bf212f26cac3f70cb1364e09f833c9b2335d43a24d8f8c2e164c1b086669b1b1eb46c5c79f0de1362616183349b0f06b427f4d85885a13926c1c7370e721a44344879b0f5a360633285650cf10d4e10c83529aff04fc10884bf0bfa0cf26bec5710f5a0c9e3cf876c864b0c9c03183249af7182c2c886669af3115425e4d77827e0ce26bac7ab0f5135ce34687b29ae3133430283549adf133422f8461004535b620183c70841156e02e8063057915662ac80670ab5) (q (ReplayFast.packedGroup 6 0x11f27a5c59d0c4a19ba7a4c7290f1d3d1e3b38f458a52191a75dc6890e5515462a88eba9e870e14161867b1e831e0c3d64f3f8e7e1dca784c59d1e113c661d98f189e7b01f40504f3b8d121e4279cc0e51e6f04ac0834f358c1a14b43244f3384320d5271fce611c7d3cc62228d629e5f0d9c1aa4f2d84060c8a3b2c40708ae1d7c3b28e0d1ca61cc4262842702f61212795c295052e08740ec4f2988ae125c6bc8f2788fa1cb439d46d98db21a52792c21f069d3c8e78884c09e4306b43cc4f1f80fa029a78ecca9194619146404f1b8a5a377e2c68dde9e333a1c3cf4f17837a0bfa78ac7ad1e2738343cf4f119bca19aa787c5930cd53c360f981e50a31398670686891cc13c2e1b783909e1318942844f0780fa38d2782c07d01453c0e29484930cc13c062c886648eff10b43bf4eff8c163bf62c88ef11df737943324ef9818a0292776c4071dda35e277bc7170e793bd624e84e49de71a342724ef188ae3bbe20284bc9ddb1cf438b84249dd71e8c38b8ebe9dd32dc40bb8b549dcf07f40e34ee58c3e196a771c2050ab93b6e20384bc9d0f11bc741c7230e75396e07281069c67183c24e86469beb10142604de18d2a1b641524ddf876613ea6bfc5a1056935b6108833c99271c54396847c9787030c05247ab841a1dc23d4c4970c8d1e7e2028d788f33186c3d44797804e3a0a3cac3811afd1e4e0208eda8f1b0df472d478b870e377a3c4c63b1c651e1e2db8de08eff16c46b6477d808a3a1a3bbc12b06451dd62d68df48213010c084475d890e324a3a9c151178503ce01480f2836300ac0d841af805606ba1dac02d0769022601380888117009c045408d804e0232081c03b0205027601c809c839b00f40e641cf807a073a1e4c03f07910f2e01f83ca8e9f1e7c3a947298f561d7238fc7ab0e511b863d586e08d471ddc35146d78eee1b5a384c7770e3d00163c680048d571e3435547038f1a1c22374c7030dd11b2e38186ca8d6f1c0c35b47318e9e1cc2393c74f0e4d1c463a787108ee31dfc3b847698efe1df23b3c7950f251b763ca86dc8e471e5439147558f2a1d52380c7010ed11d0e3a187668db31d0c36c46c38e861b0a37dc7990df51b163cb86c48bff1e2c2ff47738f1217fa3b7c7870bfd15c63ba85708d3b1dcc2b8469b8ede15c2024c69d00911a5634d80488d271a5402446878d260122002c68700093b861d9858d0c321064043825f035213fa39cc385027e0cdc2fe83390ade17ec2b6867b0f5a1e7c39c84c49d97011c7654ec980823b22740c0431d0138d60208e349cbb011c72e4e65842a3992369c0450da51bae01886ea9c3b010c70e4edf8b6a380a6ebc1f51bad075602281d483af01140eb41d9808a07620eec04503b90f5e02383d687a7011c1e943d1808e0f421eac04707a9076e02281da838300cc0e040a78082029a085c0430215043e021810e821b010c08640a580820292050c0410141028e02080a2812700bc04940fb806203ea083c043020d06fe01981be838f00cc0e341c38066070a0e2c03303890ee601a83b8877b00d41de43bb806a0eea1dfc035077d3b360208ecc97eb00cc5fa4e938b2e3a4a751c59b1d451db63b685709aef04fc6dd8d76963308d41188b189dbb04045264edb814201fc040857e9db333ec2e78cf69daf2ebc0b88c649dab2a0c498829d11fd3b4e11282230c0e3b4622d845d004532166428d2d09c634c2767c01f002e10326b9c3a7081a005c231471982da059c03b80928a3316bc28c46818b6a10943408d730e313b360628ec89d970e8c1e94ec98102028a763c041008a0a4a6efc5b7013636dc6ef82789d8b18842a586589d870d342bf4ec18b1e06b411c4ebf880610b42124ebd84d633c275dc6211b2a1422636cc9109f231b275cc21906d6054412e4eaf874610246f184de9d4b13cc742c4ab1d0938e6096812b0cb9378e25484909b7f196432d81390645310e53e83c714a12fd6028801303852da65b48bf502f6310a622cc4517f605ec5b74dbd9aea1d42656c5b30c7a32b264dc58b0c2608441c18c9a99d706b4664479d9c721e72656c1cb0a31326e2db8de2863b047418e47a98ea21b6c27e82e10a520c5c32d47638c26162c6de441f8c26162c333404b90da00d4749804b1d46107c42987f90f7a162c309880b1d222094107835f0ec63a7443986ef1bd91d8e1628ea30f7a0d7c10780351d26214c309858b06f23ab220fc04b1d4621b401a8e9300660b4c42987bd06c206b4752804b083e1d5e70a8872883f107c02580351d26214c75187bd035a202c019838b1991107e025886d006a3a4c4298ea30f7a202c1b0858b0c2e107c42c85af1b6e1bc66df87a88d931dfc364441f8b7e150429082811d610e4e2038d78809700d474980310096002c0198059083e326c33b875710a61f5441287f90b6e08441c181d510160e4c75b8639058a21640e58ceb195a13e428c875f0ec61e7c3bf86f10dce37b41888359062e0bf2748c36719c700c401986231b35326e3ab887317a30e4474e4757806200cc3fc86230ead107e01a8e930096002c02c81d51d6e107c64d867700ae0b4c02c83230096002c0ea803100660e4c3ea8825101621641c181cb17a1326e64d885297a3338c5e882dd1959326e40587d510b2072c0258059001607540198e910f7a06b4658441f80b2) (ReplayFast.packedGroup 6 0x43f615782070bd11b6636c82a2a1f70c1c14850f98196111a87bc5550bcd43d63628686a1e7186c27c82e0a1e30aa42f450ef840e0c8a876c7411c9a0cda875c149028a008a874c5a90c5a19ea7e5c6291f95439e1f884b4a1cb0e741dd50e3a0f6041a354c6a901e5438683d810e8dd7049c37550df833606fa86ec2cd04460d3a86dc5271ea6147a848c60d212143662f185dd0afd435e31c867aa11342243c750d5803a070a869c5bb0a82179a71fc49d1c7d43463c7864a8be31bc433c45ef8be215cc2f750cf8c0a13246b78356a19b19946f28edaa197368c77a50c98cca3cec32350c7858218fc3c050c587de0f52861c12b02194306394879aa17f1e8c3b485d0a17b132470546bb8d2e1aea85dc59f04b942e62998646a16f423c27e50b583fa0aca36ac0b50546022473a86d4a167423c32350b18c8e3d2428b50af8596038418244678cf615b419a42e38dba1d9c3c282e308ce192a856c4150852179a855c53d0b76179a3b7c7710edd42a6747873ca14f13ec20a90a58e221d626cac3bf07f23652851c201038d42861fc83bea13f0b043c0509d878e3b7c3d88717084117ce2fb85f30bea1824372872d062611fc18b84930cb9426e1078334a133066c0ea47798b5218b429987790cf5425e100855ca12b06f42cf8258a1271d3c3bd50918a6613ea847c74f0f21423609b908b819e065207bc2cb01ee0c02844cd750cf1421e30b908586ba199a7e5c59f1f951de63bc85d0a107185433250819d02039c074907f8ca2181a83ec10b20f703a40738606a0f3149c2ae5077859a088c1aa46af81e60c6c37686aea0eb177c2ec857ea0e70bdc07d50718b2e157a837c6290a213d3e1fe83fb00ce01947a78328a0db188c32c502780c6409a001c003039941ae15d8203040a1982834c3f307a9419e09b84b69bff16146ff506580ce0aea831c5750afa0962830ce490edd414605f9050a0bf03ac303505d833e070a82dc5070ac51afe36286be813b01b404e505980ea02fc0514e438ee21bd43d88e42a0af19ec6c68334a0ab0864799836b058e0b3412e825f03fa070a6ffcdff0cc9414e0668dc49c5b00d47164dcf9b9e25ac47f835b13b5414603a8092a09f23f41af89d8a09b159433d504b8f021e3a5e5c029005a00ac5e5504985160e62823c1310609411606182830f2514ee34a87430a75410e79d8668a08318d470b8e071d1540fe3b387aea07b18e47ed44e98cfe3644274503b83961e2a81cc1d9052540de094810ca06b030405250338b6e19ea5b3c17b16cd40c62bb8354a05f0b047e3502d8c1619a2815c4531fa13c3e30a8f0ea05316347f6502780ba0aea812c4050831408e316867ca043187c32c501f81ca042a80ec56b0979406e1608312a03308641b5834ea02f19fc33e85650be6199280ac9f1085a2792809c38513ad40462d086709eeb124c7ba500f8c5a3f6a2fdc7410e7e39343d985faa01b0ffc2b1500b835a186c27e500987161d32803c2c10f0940161c6867c8bf70e1433f867d0ada17ec19e5001871a4002801c35d1b1140062db867e9fff18543344ffd8c4e19c27fdc61f0cb93fe61c082111b253fde10a825c852b085414a4ff5842a15fa7f9c13f06753fc60d682e09fdf115425f4fed876613fa7f5c1bd06093fa61b382c71f1e0d9c7e24fe783fa0aea7f2c4070b72109a7f1c4051c753f860e583149fbf1ba42ff4fdd8d1e15c278bc6291e2d3f6e332868b0cf93f6676983549edf18847b74fd78b26199213bc09b04ed3f562d78fc70f5e36da7e9c5b51b6d3f46080849708fd3f3e08083c709093f3609381069f9706f42854fc98c723cfa725ce4b06213f1e31e87849f8b0b1c1a847ab8b721eaa7e1c29b04e9391e107835f1c8d09d604d85b904e93f06162831499e3072c6784fbf813616e475f4fbd8e6211fa259c1010c7e114c2594fbb8c163c02714c1011c513ee62be825c9f6f101c04d85b908493ed616283369f6704b40864fb18c061a142bd834e9f5f17143424fad826e12e403081949f5737942604fa9826a0ca27d3c05d089d3e9616383009e670dac799425384a615fa7d1c129020d3d362298f4c9f2716d470f842d1f263afa7d0c1bd1f3f167c2884f9d8296382a7cdc5a106ea19c27ccc45308dd3e5e1a183949f2b08641a74f9382f213a27c8c2c70c0d3e3e1aa8f8d843e0e627c5c7230ece1e1423982d50c95360e316860b1b053e263d686890cc93e1e2c586130cc93e1603f80a69f0708646ed4f81836609627bbc4551eed36066c084e69eff181c7bec3a107713dee30e87849eef18546c1ce611b0612f43d68f769b031d1c3a286891aea36027bccd75097a3dde2b586789eeb14a432c4f738766163430c845308de1c943908e8f0e3e13ec23e8f718a520f0428f4f6f8a7e384a7b3c09b1729384e28f85250ae6170c7098f6703a93db62e1851e9ed7067c0df4f698e4e1e927b3c19b0a153d961ce83d09ec73c042168ef39de61e927afc58d092a186422983b308de105438787249e8f151c7af86588e631cc43b94d798c1618c479484971af20f0439d8f470a3d3d863068457092e3c627afc5c107e20ffc28f4f5d8b82149c28f81fb0ac53d6e0c984f29eb305bc6104f57993e326420e8b709eab2e2c5d7864517513d4e0fd81d49ea304c41914f4f8cb2188c1914f4d892e))) (q (q (ReplayFast.packedGroup 6 0x21c0b145c98766186420285871d1e1c3c3b88ddf0b921052910c4c902d1487e2358ca0a2e316ec8b8521da14a40923b9c46f0e4e1dca90dc40d0afd48662d88770a42f116430352158b621daa3d4c60f0f51484e2b78338a393183c8e4520f8b56483a908c3b321211ea631887a8a41f10bc2e850938b5614cc2c183b3085e424484985d0a3a7160c22a860f080a0ecc8e99091027a1d6438887270832483623a808701e205aa905d1831be948268288164a40f3cfc6fa52058c761e12901c5291f9546be16491aea403170429051ff84161dc28fec0df01f50b8e30782e2a3f70fdc1dc4765878e1d943c451e7827e10148f351af842e46ba1cfc59f1f420e7c8fa51bfa37e05328fcc033005e095a8fbc14d01be05b28f9c1c90a41142e83791f30a1547d67d08fcb23e70fe41dc51f1803e05328f7d05f02993fae3148fea83a7074c74c50078c66401a8f6c06300ba0aca8f5c403083147a60648092a3cf37bc6fa51e582aa097a8f1c5950ee1478610182b29f070d947c151df88aa101c2624e258b5638928eec05f00ba0ca227fc619076613fc6fa51db9d1e1c3c77051d98b0614cc84890930ba5475e3c0875089ff42a427f430d88aa18641d9830c99e73cdc08380f906010e7e1cf857e89870e7c1de430f84060ca2186c405184e33cc261830f061a3cfa8eac3f70775474e30c85830a6611541d9840509f642a426151d18a7e14828e7c16d01921c62641cb8d190605d460c4f8f873e0ee21a8cf8f06a14736310853f1ede472e1ce850ea39318c424b864a9a3704cc07d4d17808e0f3c0114bd59a362f542358d16a38f436c2bc83a8a38b034415e51c3874e118a1a3c605068e13328e0c5b1078e1d9428d51bf8036118a8dec329060546ee06182bca373392428d51b78b3617b2664c6d10dcd2ca6664823716513e0610b8f80a36b14a42e9407f9e3e029c03f8354a36716fc154859b0bd2096429481a92363162c30984fc9b9700cc02c803100ae372c17e4fab880a3eac7c35195a08e0bfa1d2c021074a46528d7c1b3034d46b61638f32a3570bf4831825702aa13327eec4071fba09d28d4c59b043209628d3c52d1959469637891898f3615b48c44eb39d663ada8d1c2150b3615fa72fc13f0cfe19f42b6856b0bf2397a8d0c6670d1640228cfcd8f0d1640028cec4051e45466633a85730d091bc6378867a9cff110473f4e4b8c7a072c7259198a337421c71e9002a33314ac656509b85860d6c84d5197863218cc3244eaf874e3aba7c4c5851f1101ee098807a8d5f04743574f298c623ca27e8c63f1fa1369e31c8da69f3318547cc509d8b6a4272815c63f20553c6630c8f18a32b170486d50d78b52435a82dc11d20b543f62cd90fc9e6b18bc79a517b819245ea283c2010a0d464e1b98ffca257049c895448d84021232848c583212141ce09890728f1316c43c450ab8b2e42aa04ec0ab01393c3631a8f0c8a3318d428c4e8b8c6a3a2a3bec1f70ef942660fa9098a1cb00e45d643ed87da43927d0c6291f4146461f78eca9baf00cc6eb4da786fe369c6f6518fa0be02140a64f899f12435a8b1c2cb22c53fde1548ff6a31b0dd433a518b9c9a1e9c33451899b520cd28c3c54b1d2616ec8c2c39d0a3d460e37c833a8acb15942b49056a30309e42b78426a2ff0ffc25c517d829e05540694e6b840639aa8bdc1fd04920af2283c3f90a0d45e60338061056616fc15e51778c42142a8bac0c51e0945ce1019027065145c62cd85eaa2df030c79e516d9eba15628b5c5730af609628b4c6d70d79459e06580929b6b08146da5165810a020c2bf51638592008a8b0c591080a10528afc27f01861e4a8aec4030829456e300865c852f0fbc1e9428f852e15ec14751598b4e1daa8abc6730c3e189c4b451558f6a19fa8a9c4cd08b213728a8c7a31d1e13fa8a7c0c11e0939de09480e981d2407c2664735878e14ac73b4699878e14b473b44a38d321cd4251505f81da417a045c06d01154536031805f0329022e055808a839b09142bf4197832e07328a5c02d07c61a628a4c3f100d1451e32a80e0a28b13bc0ca51438b8e1112130c0c50145095e12b857704c1141e283855ea2830fbc1e8513f82720ca289ec1390cae44ee1ff84b48e0f0fcc1e846a98d521c1a1cec39d07da0ee289cc0b70822022a89bc0c7032944d60fc8322a267030405151318a96165c2f4512f825a042a896c3f107a144ae06e810aa253188c1638c94a24f00240088068a24b001c007806885f30be41748606a0f7017402f82e706450bee83d8e8085d70e7c1dd407b81f60bac17d860680f301e403d857ea1bf07d486f5123849e0ad287fc59b21fd4486096901e850f0e841de427f84fe0a1c2bf511f819601ec049505b81ae0b7407946ed80ba0194223448d87f2416a18dc6950dda0c6a0e1c021038503a624680e9021544760728e809b5b01846d641b183c2065c0d8511b840e07fc2854f6587da3d926dac0d11b6944663a7875e9d1b3a344ee837d13513a361c28e8ca22f27441bf899ca22b14bc5374aaf8a562aba885c0bf2215444e019802f04bd44460378088a08f0c948238328a21f030c886c2830575442e03a80a0a2130194033832a8ef3160c3bc51078a5629ea882c963076625626f0c0b91bc1440e1ff855ea20315bc26150ff856217b23a1c7430d29) (ReplayFast.packedGroup 6 0x11964e886331f060de430791b308ca0d647c18a6b25ca27441bc84d51b62291a232c9d10c663e0c1bc860f08ca46ce95f8a5488cb3e0c1c88a6b25ca274416286330c1e190426a84af148e114c24b8101252a23d48d98a670b0a30dc91b90c3021e258423282cb249d46ce8d9928314c54a561628e47252a1bca8d9c2c50f0a1e0437987511c8e46cc47a52e5872a3e0a378c5650de1413622a904ca5c71e6c2b68da91bd94b862658ec2a5bf16ec29e851ea54716ec951853d1bba3a62714c633092e38a2940c59b0bd11bbe1af86ef1c8d42462dd92a295d7183c1d9909095b318042ba84cc954340ac396928088cb18cc2328f8306f2183c5508ad91e02114c24b81010f421b943968767062a12043d48aeb03924b761e085290a4948de18c835d210e48dc3d044658b0a183c33292c70f461e84747876708c947ce2e091f2a5b718a492a52d98c6648ae18c922aa5af161433252d584063762963cdb31f0d495624b860f24a9384e284839d1c25475e8eb9210a54b08dc81250e9a54a43a2233c31906fe0b14316923708cd4ab61bf82c5099a04f4963867ca3734ab4874516b841e369a87ec1ff22d643f27b8c4030ba23dc42104f29880e3ca2397d1b90e5d4b4e780868b1dbd4b46297925e9e570a3c0fd8f2aa077083481d52a38b2e4a8a967c3fd088d4b362d48f88a58b08447875095842a4252880d10106791196307853308c94a4e107835f252238f419a50918a6642cc848523b89760cb491d4f83a5263e0c94cc36f1b394a4e7c1899d13a20b1494c8a6d06fe4a4c53390e9255a4b1453152cb841e478e20191e2a5274a645368f830b3227444ce837f25254b2616287849e37183c78d52c79b1a0cf2962c59d25273e0c4ce864123264a4a94cd29913a14b0e0fd81daa5332674319860f2582295426a9298a5830df495fc2c508aa04fc79f84c5257b15bc3678d929fa30c6468f4f8394d626743198f8314da3ddc52a8fd10c820e2c950929392c20c9418c8d14a09b1e0c3c287ad0f4241327e8cf8314d629b44ce89d10c1e395c3d6868925253e0e7c18a47133a114c53592bd14aa39843958fd0a57b4af44e88f83148e114c4ce8fd10e3f1c7c3c7899d2542472418c8960a57b3e0c94cca47133a0b1422986330c1e1cc47e84f8394d62674319860f146e135452a845507261cec79f89d125323e0c80389609e7f0b1479f52bb8c5a389a701c5a91c053d067a08678a4bf183c229925ea4af114c92b52b985860b9292ac7810e421e3c92a52b7871a19ea95ac38521354ace2dd9296a0af0e0c2db821120ad48ee52a89d11fdb0dbc7f64aeb95b248ec57552b18f0a4abe39d84bc9d0711cc74184bca55b14cc316860f0f621ebc747876708ca1e123b7c5af0edd4aae2da8a36a55336a43a852a79e96298a952c7ad1b16426a951c53d0bd13c3e2dc84030ed5399e1af8e671e1d48fe203923ea543213c426922e84bb15ec12e529f8b2e1422826d04d0cc94a762da8678a537166c12e451b8b5e146a8d2c35d058615948d29086a533183c52a8a3711ea164c9374efb8b263bea94bc631092e114c396876708fa3dc43d452958c1e114c3188784a5273c04512529186be3c3a6c4c35d1b113ca61e38f28a51f37947f7528d8b061dc2945cda91fe54a260b3816d250f01dc0a6528582963cca941c59f042a16fc15485ed0bd209742a690f8a5031ebc3a651b3842a46ca93fc57d0812102c88980229ccf38f4733527d85da181a925c19524953fb633986010c06052c1aa8e438afa1332638c5b50806390a3aac3170766183c3aa87231fda377c0d4864505fa03c423b4c099e2a19f25becc71181205d45be527b8f4a3c028c2c5bb230947fe3878e8f0b1a47fc7704dbda1d236f490851858a7a461428445fb827e17ec25f50ad8b1a0ecc20285bd0b321e7c39e8e8f0e1e42b46ef5279a1420efc1fa85e6a15b14a4856518b8e7e1e7a711cbdf1ace11ac6a744678de6119a2ffc5ff0f0a3934233c7af08cd36268c58d889a6316fc7114d279a62349c2358bd8a4ef18b47bb51a38b7e468a93ac1f7056549ce2e28e22a0cb0184832527199462ea40ba8c3685c70b8c3d0526f9df60e4a936c36f0ce949ae0a58d6e86930d242bf45eb8a7a17aa934c6f91fdd483616383671e4932263cd8e210f421c8c3d1870f08aa37d41d9813d241a409260fcb93183e05d464452678c520d9c0db526587ea0efa865c43521960e4a931c13703293c961c78f24a13f18cc84f52618b82147a92fc63120961ea27fac5a11fe949761fb83be9b5736ac8ae520788aa481a39bc42d0e6e1e7a285c035006614420dbcf91058e116c7ec850b028e06dc7684da39b461e7a78cc4551e31496e0a5821f1e5d49660a5836702d1495e24b92558f524916922846ea4a716fc1cc4db1858a18546d852518c460b1c7698f2ea49f0dc478b524da2c6181a6d8c4531b61492e017803102c93cbe1638f2ea4931804266524787664572922c52907561422911c3b32445490e301865ea483100c3b8523f8b721dc26d8c63f1b6111963238465212148f602280470a4d48ee29787a8a4731e8433452378c6648aa91ac405082d48ce0a591ac88771c7421d523186d63e72917c3671f3948b62cf850ca4570b041715229805200b423a5227827e477a912c42f22b9488e23a902501e2)) (q (ReplayFast.packedGroup 6 0x3e2e3088f8aa367017c2b1518d8b1a4ab284fc20f11b9412e18c896ca0870fec2234ff58b4246326d9c4551b6619ac2b392b099130fdc25a46ef8b261bba3b9c599232511960328ff486231dcc229845506222914644864109a21194257849d1acd3f4684c91ca8f230a0493a47738c1e1dcc3c890430c660b1496383111fa21e8478086651442160451392db12b13f46307863325911e463078633058a1dcc18884970f0a1e847808a208ee7427c3078633058a3f443b9896b0632412c325477386223f44528909f0f22183c31982c5145e1dcc53a859725b53f4684f8c890f2216f41888641058a16647e88d67095e497c29484eb0bcd427e3c88311092e3f463208a510b32464c1928fd112b91e4630791b30f220b14541909f25a229f4644860f0c660b143c1925f0e5614a493083c1020212023c8c633058a3d2c3c1879125ce46e61b992e2a367125c84fc3110c660b145268a511e9629248d98a209913119c1888c8908a6294a644c3110c1e119c31982c514a628c424b91b9191249545454c89a13e165c233831114a6125c30790431e0225b43d086290e461d9c644509f88ce0b14319860f150a0c44529849708a6427c53b9255151636cc97b525588ce0c4452984530c660b14312859d24a949169228f86a5e316742854e5f80b200cc018805706520bf2188c31109aa397a956c3b322b94a8629e850ca11f14b478d908f1c65491629692a09b57100c6d5515d885a45728d5c5750ce13fd602e84489cbf0cb41ca837d1a7d384e922873a8eab16ac21a85d0873f169c2e843118c1e0c4495684d308ca127482192f10c660b144af839f124a0dec94988f306e21d5430791ab1f96397c3d0439fa55a4bc430783111c26134c232849d2086257c2de8633058a0df494988f3042a0dc41cf87559446295c2c88f010eaa1e82188d2ad1c26134c232849d25e2183c1884e5f8a521d9c71946e188061db2188c5bd0c660b141968a5f1d3a16641bc91930722257c18c864b0f221e3c6c586e121360c4447981c905523fd410a8e5f0bd94a8679d8e32a1833e1c86091a69e933d247194e13a5e2183c52d92f908ca12749508465093a4bc431992fb14ae384c52c852f25f9384e24e92f10c66384c29492fd9c661d9c3a484e5086a28d2709c59d0c4a384a97dc465093a18cc5758a22a543297c97b87a5146a1a3495052458b3a189424e860f0e461d9c9224f09875614a478452f989a64ab297bc6651e02161451552f592ce243414e88dea5e70c6448652e78c66192c18c89672172258a821c63306320d74821864aa55b119c9788a60a52b07c436a4ea9858a3aa2922d2451c6546e653b87731461427e82590b89e2f166c8d182151d460aa476385e90bda427c8314e5784220cd2712c5871c49119e72b91b91e2e189c2338672a3734a5478b87ad1b16119c1bf82c51b724ab48dc92e725df166433a52e791f6426c4b352ad91ee426c4b152959e2e168423386749e2f1eb434492ef0c164b9c78b8f0111d93c5e97792951e2e182c3d686891e023e1c5134f178c161eb434487af0ece0dfc31982c51f9614a432483171e2e41348d54f1788ce18cc78b51ab9e02288a78bc1bd05fa03e478b86051f963e841fc86290b3e142c8d5820523ea00542048069255a0244105825ea52b4bbc94a835d0c161eb43448f0112b144066c58e0d22014bbe97792f18c66183c96052efa5de2a8452852ef94be4bbc2678a6aa1e3166c2df90f0a5df1ecc3468a2f093a361452052ed886a175a975c5a90ba1478e2da91e2956b10d455a45eb8b7617aa3aac7670ea949062c89240a5d3163497252e786be4a52972c5b704221dc2971c6270ce51d5624e87550c95465e3089196a5b3083c2c48770a173183485c52bf886a10e45474f159e2a19ea72fcecd05251ce639c8d8d1cbd4aae10a85bf05520a4294ac6330c16493a6d3cf4b0cde166453844679b4e0d6430792950c66119c4b58371145e0d64162837f0aca23fc10792a798e229026d3c37306b2119c1ba835911be083c6d385b512b54a8621a84e4a52b18cc92752678b6a19ea92bc13302c9493e162837f0aca199c97186f0a477085414951d78aea15e42f4424b847a092c2bf50bb85ee05b284fc2011cfd148e2dd8522a0c3418465643cd8a8616ec1e6851e8ee70ecc3b94aa187162a8209dc0f90275406e10c90ba9f0711944ce4c898c1e495a232c2e108ca32245318f1386de36e2644cc8914aa3c4c232860f146e289484990ad14cd3c4e6448a55213e29b2644c46524760b8238fc31920351196644835914d6183c38f8a5508ca19a238fcf1314da1c7c26a8a468e3f0b8438f902a9e2729ac3198f131eee2952789cf830c660de48eb8c8906b20b843d792a125b22582714ce291e261caa91bc21905653226535860f246e295423286650b0a322453344658f3638842324c89991248de170884f109a3e728ebd2ab0cf546ce30791d6a13f18cc7c1837918122892644c2e114aa29ac22a884f109a183c51285911e0232243d0879b14c61cb42cb8e29148e499c84f896088cb0e4c51b42e1a3660d6423289d1058a3e0c1bc860f06ea0dcc47a89610632426c37986dd05c206b495351b393a20b14319860f144a46cc52a84550f0a1cec3cf51b388ca36e45318a2525ca18cc26a8675148e166424b8aeb14cd) (ReplayFast.packedGroup 6 0x18a46a783ed077a0efc6ac801b00c210740518bac800312747c387a10e464cec3d2868d0ece1e8c747858b1c6613ec8d8864f0bf218cc1d881eb08e6139c00086ae8903189c2408a2ea5b7026c5aa4481863628c424080490b1618249378a1e890308bc02493251442265408084530c62125c7c387a30f423a3c396876725b6120429483c124c14c9626a8a22a5d314b474552db9bbe1ea45104f999466287c24b8f698766472c7b48f98a49f288487a8a4ca423189c52851ffa5ca1ec2858c52d216143d6908903f9d12472a11cc23b016a08e27dec1eb23613de67108f788f5712747c146798b1e1eaa18dc31b0cf21eb470683931f7a390e3138a4086373ef43138a5f1c863ef418d862713b5390e3008e429fb7162c7ed4fbd809219e43d686891f0d19e6117862d0cf216d48048996923716d42db891a9c87052c7218f2e9bf7100c974431b845e18b402486090636189c1178467134d0c6e2c583851fb50a866fd9008853f0a8414f831a9e5318b495d903f2171073e87a81ce9c830e147204a918d1619fa311d0a5255908be5488623045e2a22547c35f249d08be11787a30c464334794422f8c4628b47948a8f0092188c1178e8f205206a41d9870f0b1628fc47e85b50806166c92084191f7a082c04392db125d3ef62db932523fd08be0248f290b160ecc7479029045e3ef2992c36525ca2762117c70f080608bc8f153238ade08ba720c67f0cfa15b4720523f9b3213545274dab876636aa548c623147e188c91f8a5d09aa188c5488a690092293c98a8a2ca47f3ef479480490b1618249374ac1842248fa548c6090c46012479484d114ba134c43f8ac11dfa2a4296ecf1107254b0631f92c0a447157c2f7521d88aa0ecc23a4539880a11542c683b326221e7c78c873d0e763a3c38787710e46377c20c84150b5e11d40f683e9016e047c29c472f8766487481444858e5e1212367c2c50d9e37b254bc58307662a5c8e550cda39628b274bc583076610143cf84391d2d3ef63118a3e9b9716a433f4d9988a612546e5479d886a420c3ce8d989e53188c3138a869b970b14080863f1f791d9631d87649b0304f42624a8f8c4e188c5478a869a8f14ac6a34d79a64a1e7a55fd065153703442244a8f8092188c3048a8f0b1628b451f83b31e022a5e7009224951f188c5404935827e4cc244acddf1d1219aa1cfc52b073d21fe22a858b21991e5622a92228093188c314804914e51e1e31c8f768e0318e492745379c4236a43ca4049a6462a6c31680490b0a420c3cd8d751c4d0126991932b0c122a6c31693230f0e3e0c24e87a10ece192c71981f30e464cec3d2868d0f3635d479486290a26360433c84e5024216d405d83e90a6e1c0444a80488f0f1e1c3cd8d75157e2a6c3168629200a24a23c3d3231536472c55f8f290c5221fc6bc862d126a2a3c04d90010f5e1cb43b38a970f0e278a54bc4cf152e114c24b87a925ba11f26bcd323153618b47bb862914ad21fe314932315360d9c8e5862d1eee295c0a5888110fe382a55fca9b0c5a4c8c79486290c06170c91e8abf06ce372c7ce9334957f18a499343f387e608042b14a9ba6664ce47c184d109a63ca42e093230c522afc56a92970f42472c54d4abfa6723e0c99984d31e52170499186290c1211546bc8abf219a164454b4d798c1235e494b85670f42199299ec58521054cc66fa93299bca472a95bc5e10afd3f961c9809b0e7a1c5c7f24f29a6523ca42db862d26621e6c6ba92b68f0f07243c34f299e524cca28dc03f007a146a99dc029005a11da947d28f21053ca699c8f830c5229bc2688a5709a628e47948a4889cf139c272812101760c6a99cc49d264618a43048a391ec6289a99bcf3b23954c9e99389d2a66b3ddc52b5331a6464cae8e58629144d4ca6994933126564cce3148a76a6574c8c3148e3726561eb2998c62914dd4cbe18889d4a65b122c257532b8d12472c51353298c5224a44cf8311241a274a993c311133d4c9677b8fb6a3db47b472a53238c52189c53a53218716263a98fca5d0a66295a98eca151e3227a298dc9cf13a63c644e447438c421d0a98ccd7524a94c5e2a585ee845f08bc20c5315885a100c7af47438b7a394229cc7430a714c4e2228c9ea6231e7c8549028a61f05e45d64d818c2a12743168d809ca3165c2a591311d8a15442f38e510cb539c62cd8e70a3df45948f7530d819a0af2985c23516694c2603e814ca60f107461953058b3249aa981c42d1b314c0621a858509ca1e7433252ff8c5a19e297ec1a505a14bee160861d0f054be633f8e610f594bde34591ca84f707dc0d0827b03a949ee38b8426a4d7187c33751d381920af2825c31113ba412c545836f1b7229dc43988752356298433a8a310b32474c54251aba4d646aa825c31113ba49ec530814b0c823fa4192904b1a3d49ee93d904b0c820c9468f527b9462290c201860b0622277497b92f9043e3cbc09e927b09814be616384030b2224cc80c87ab12014bde518860b0f463c02973c79b1c420e4a80cc399203149ee39f927aa5c7115c76d52db8552096a3a5c74b09c94b462028770a4cf37e486f8520a4bf0d744b64739870a1ce287ec2af21f917ae2cb85eaa4ab18dc93350298c3240a228dc6350a35472e30a8f009bbf18646ef500b8b1e402a8d5c36f02960d5430191ab1ae1)))) (q (q (ReplayFast.packedGroup 6 0x162c44a4ff783f6075a152c1ef01720a927e8ca7f078e290a7e6c06100be15727e0c933053a24027dbc1fd03813e6616d82dd198511361fd844c9f0712948104f7b8aee15ec2f44f79880a101c50f4f73819a47827a6c3fb1cfe12e2736c3fb1cd93d267c18a689e8b12fc6f28ffe9e37249414e88f29def329c6b384e31ac53afe6868cd304662cba33cc6790e79390e2cf853f22ed38fe316860f0f563de4868464b8f56192a71ec2f5064538ce3bf87610f1137fe2c8860b0a5e42fc7804dc78aaa155c0344dc19c1a1a2477785f51e0136be2da92fe9993170491e4b8382ea325c20e8c9c95a3150428f4acf8c5e423a024c6210a7e0122566c385200a36346b640dd81ba3f32560c04722912ace0a5835295330c546648278952b04ac80f4a4ba4263702139c5b304e50ec61d887b0942f0dfc6d849c186fa3f02213c40725c63bdc21345199c2e381c28c49b78c6e19ea49ec0010816493249bc35906b6455a48bcd8d24a91d2622a8f7a8e8f164491a4709a3963a2481446a986fe435a34ec5850ccd1a662c684030d39189e293852107461c1a139c37b1d52072c6d782728acb08040e04223859a088c1ab453585fe13f60fc904689030004182830103fe3ea2239cb8302ea30321f9ce1505690f2631a85f087633a3c81443af870a19ea18dc5650de24624333422fa09626a2115c00100b200cc01880572379036629383f30a41035e99789a0809317049308fd10a4100061698609009208bc000863108a6125c06b822b0b163e1c96387a30f421e6c74787230e5a1d9c71083b108de11cc3258647075e036408e852d0726114c23e86a9079108ae06b822f0002125c22980490c4e3d84549822b09f9035e06b822f0002125c23c86310092189c304831b1f322b34549852d21663c6a18dc22f0002125c318831b009217047b9848081af01241178001092e035c3048f6915321c2206bc5350d3200041178f830c12012424b8a990c4e035c9598749260613f234cc31b0c4e134452f45358c1201241178001092e2a643138a83212613f63138481156108ae2d8869881af29f454c8a408003000406b84d506350006000822f009214d47c189171f0e1e843b386090f5613f431986470a5242e454a822b063628d452d87a30e2e1b4452c838724c23a641e081c90e8d13f6024822f0a6a3e0c48b8f870f461c3c2c584fc8003012411785351f06245c7c3879b1c421e8416986090001245e48b8627134d245e024822f045614d47c189170c6614b47a491a6922f390c11785350f56035c115831b0c4e182453e84d50c66297c1c98fe50e760f043b38f4524c11c262408a288c5314cc2968a788a6b0c6c26980d7845e2664319831b0c52484411580491f0e43043d187a10da21c5c3b385350e1213447c18e33149614a41c392611d320f040e480d70e8f16e404d91808e13291429ad21100923e1c3cd8e210f420c6c11782d30c1200047c1887f0a6918a6908822f249e012227dcb8b182e05d464044e78e8e268a21ec709139908ae11584e712460c6c117804909aa13ec7c386290f3618cc710843d122d18a626987ab1f063e1c54a87a10f4a1d9c3468e3309ca14a42148d670bde12245e192611ab22eb420e893689cf0c6c11786291c2a139c26984d50f5624f4188931a927b012427d8f870f3638844cd89158726265a273c999045e0c6c70a8311139908ae115831b045e139c49e89b71c2a0c444fd44e7845e24b427383111345139e18d822f0092189c3048e1509aa139c4f8887f14091d1e18889d68e130c444cc44fd932e4ab44ca400187260002273c9c10622285a115c31b045e189c11584e689f70c6c117862709cf24c470a843793b60c444d3422b8456012411785330b0610dc2738f8315663e1a273c31b09a6134452244378456035c18d422b8c1201242c1822f0a663e1c3d18e8f09fa1da416984fb0b56101c6ff85d10ee208ac0f484371b8e139a27dc31b045e13ec7c1853589a628ca27dc0491f0e1e8c3b487a1045e14cc2c182d30c121d54000443d872624521d8c3b10a6a13ea06bca3509aa28ca000c49d08aa1c8c23783b108e63c647c38e3f1cc21e6c08d87471c423bd47f780bb01ae03cc3568709087a14cc0004ab78a5a1e22559cdfd0ea92a7e09f8ff30bfa12fa262c457027e13120c3c18709891b8671e841e8d6b04fc2038ac10dea1cf435a8ff8886716343708ebe830b0e0409f8407030a10cc37a873d153d1ad62fe84c48867062c04d85b9080e0e0410886d10e2e2b0433c827504f23edc2c181e3086637820c2c13f080e061435a8e0d1b162a7e26285fd1ad92a6631883c70b6242c20c3c7410d6e061a394c35f1201188e2c686231bbd1abe2cd8ff689cf07a41158199035d0c6e27380490d5e2adc02486af063608bc2408ab3152a3e0c394879b1f0d2a5631792448e531ca418d848115662a7c2738a95099e2a6254ac78915292a7e35784e7063601247c387a30f363a3c7108ddf153e0e4c54a4ab7a07e377a273c22f009214cc18d8acf0d5e2adc2738ad0959f0124117852d06363d3456786af009208bc296831b1e9a139c55953258bce17a406884469e9b18a42dd85290a3e0fb424080490766353a50ec6311e99271e50e8311138d1abe18d86271515193e07c816c89cf01242c58f870f461c3c92380490766) (q (ReplayFast.packedGroup 6 0x1894171861b10e61ef426881ad1092158c85688368ac7219c019805900b6217c2b1829d0a6632ea417c4071bde0e4a416c29d0c4a00cc01a88530ff206b441b83b3196920a621c8cb685c71f3c17188310c4a214c42f822b00aa016415d8035106e0ecc684829d10521ef2363c61f0ce5142e3b48033006a142c287858123690cf60008d9a85c70b8c43686c7067a015c018802f006601644178359046208d44168ad116021fe419582db162920be19e87cf0b6e20bc3fc882d06d220948b5880a905f1894429833d006606b4662882f06de2092417c5990f9e0cf410685b70706426c41786f50c5a18d436888671d662162363c33d0d8e0d644188625105a2b4458982290456015c018803300b23a7c429832b035a32cc16d8bc8965700c401982d905b62f32590c0310066330416f8bd696271b1c1ac8831105a1fe2363c2e30d8e21b2417c2c320ad1b1e41787cf067a08342db8625045208ac0178033006a3a7c3fc88530b1e06b43638b13196a103c41b482f8ee620c240fc36f15a10cf6171882f10da166419e881f0f790cf63e78211070620bc1718b2110da20b4018802f0ff2219c161862d20661eb46c5833d027a05aa590c82f05c621b4568c599151f187c338482f85c620bc436483185c621b2417c3750f7920b62cc8ffc90530dd48fc481fa2260864412481b8b762b42409c61525b91fd62cb87f485c708ac171879b1aea40043ea480f89421ef2403c38320051fd6019803525411f3e11587d48f6f00047534709858239e2367d3290f3d1aa630a85911e221e7a2e9c5a907163e22250c3b3094114e6310850e8a233ffc236c79b079336a46ba8e4084b71ec43b492ea8457144411583c904b63ab4751846d1016217c412886d0d521a2c1714511a65e096a171d1cb106d096e11583c908da1ef4405851104b621b41718639151d096e3de802f006a1894429825b106e174c1d982371655096e11583c91016338c412846d0f7a096c8b545118c321854429862510d90f26115846d006600d43fc861d0a721ef436788530c4a3a4c310850f0a2214fc436885f0b0221641b085a907911b3e3de81ad0ba700cc01a88370766333a29cc22b0ba6214c29c88368ba700cc01a8f9e8a733a8c42f8539265e21b229cca97107912866c78e891b0d0ca630c853885c73a44412429f8a82196212dc5b5107908ae194825b08da0b8c1158807041e4a443d1880f23c6204a115c2e3053e096c194822b0fea06b4384880e85c711b4433846716420ca4433846d0c5a096c3fc8d8f06c20c6416082e2853f0a7c3fc832904b60d8436787a108da219c316922b10150a7e36787a10ece1e8c3b4832904b6164c23688670c1618b4019803505a6000411587cf20de143c2cb85290c92191c14f8831105216a42e8842f10590a7e092802508ce1edc40f84a10b520a7c2e947cf90360c4441746cf8652096c2c988670c16199c1ac8e5f0652096c6c787f88a1b165c286425b8f7a3a8c42f821508da0ca4433860b005e00cc01a85a90b0a1b3c12d911305360d6434e87a30ed2174c29485330a1a214a367c32910ce167c42990f5106d0ca6194883686db18e4367432990da189442988670766016402b832900aa2d9c405831106da08a415e87cf06321fe4590c22b10491f3e0178033006a32fc590823319f90db623683b3005e00cc188836d0b5247643de829b042a168412d436d90620db43e74b679d461ef402c8057065200c40198b6706e60bf25b3c3b300b2015c19487f9006600d40d68cbf0632202a115c2c704552a7e6c28d911b5d22e68798d868bf317e471348ab9c7615bc54f48438b224672419cc6705be31e23abcc4116ce2fca236c75710e611b470a882488db0cb402b846d09a2016c26a84b1184911b602b80550012001c70a814d08da13849254821a1da12fa236ce1508da185442684d31092202c41292c1108511b600480071c2a053402b8055249600240038e15029a015c0838031001a00d426984631d56208441988ab117204fc960810117ce11b45d84eab8012002c30f91b91d551e762c2879c978f324490f8bc6984b015c004810b104a202c4218c2510993e7e3108f9e98db31b46524ce386d2338a6ccc585251d30960808031006a12545db8c2508da36623abc75710ce2094188880aa66b0f1c6f5532b8c4a214a1b6c36d26551f362c585930f993ab61b28ce28ed7164c75646c78ed61b1c7605333842a0af26a3c42f1a8d1ea699b87a8a5e30ecc6c346258c4a4bc2997c37526551bc61c282c306ba1bc2995c2150b42444a2bec045008215f42bc82988877022c20e843a926724cc993c38512314c6e31e9060a553124426c524f8172063a8a8c0c322a149362e382bca48b063c8b482a29fd33fa41ca4fab827e3eaa03ac07500fa05aa91ac2071bb11b560f1823504d61b52909c35f0cd548462298474a3c304a480f51bd953a04fc4f451a78086011c248518987f612da8c0c06f016a0222853c58d214d455e0368088a2a30a0c79e514985062f0a86bc1371ca9434602080450531430623482e49d5b083c75650bf83f6076285cc06500ce0ca2859c06500ce0c8a7e0cfc1150942c62c5861322a23e1a71ec1311c79424e1178a88912b186444a508f8256449c79b504793ba0dec4d4503fa0164aa484d500595163fe692f89dc912b) (ReplayFast.packedGroup 6 0x61e027819500262b442a585410aae15542948379027a0e441cc833d0296134c0d485650b363ae414d8877030e1f6c40a8897113232b488c91b0830f061c452881704ee1f720c3c04f0e9e207445a87e90202101c22b809b030d1d3e3c487650ebe22bc3a791b090ef22ec456889d0eca234a439cb2704663312436c5bd24a5219e042840c90bf1804870469d95221a7242cc00707f6393a429cee9030205e45fe484d89c238fa424c619215920f61c38fe08a17142c84c48378b1a491a418c61910fd20b62b493229053185493748258c264b1a115c42f0455203e1c693269017164c90946278af2189a1d7c5b5075d1fe630c921c8ecb16c43b2472f8b1a1cba27fc58d09fd07860008dc881ab044c06a405b858e016a0cbc1e1032d1fd60008fa48fe300047c840f7800203da17fc00105fd0c16000830486030004180462b800218aa3f1c00119e51f5630a904c8edf18d43b747d38042471a3e7c6171b111f362ba927e8f93165c8c247bd8c22401a3ddc001215d03ce2c3922481ab035407943358d12362c16190870ad20cd23dbc56f08aa1d249574799829635c23bbcc5f174e05ec61a476198762eb40ba8ca68dc330ec0bd8bac8d2b05c45a9467182de30ea317c3b31a8918960bc818117ed16065cc8175184d158e5878c9d0822324228bc839109e013c02680470082010c41f842d185e2e840ca8b828863011c02184590921025e2018431012e1092286c79f2152377a285c0070b7e370c2a090f121be375c0008e5086070004181447789163eca238c0c11b8911a609590e2889f15147224423846a4602171c027016e1a5215bc1ff05ee4354839426d87ee0ee41d0807a84d3145c3b0842084cf16ac3b48717085e3dc2132c52923e508ae20185ab0841075e1368ebc830b2dfc5bd826917250286160831905a1016e000836505fd016609587770002438a02bc439085e27ba02ac4770bea11c201ac00700d239ac102865a8067001c0688db51cd6196a018c5c323a2437c8e6402f8b2e152c8bb400d8c2a3c8a005c5430bcd00262b9857b04bd001e005800905c608ac006802f10e61f5440582c506f6001c18b8e4b10b217041c88684800f003411587d5000e202c15b800b006200cc17e83590dc23aa2017c00905c608ac4398bd110bd00360048824801700244128007006a002c7d088528017001c0198035001641bc429400b8f7a002c15b835f001a0adc1af87cf056e001c000885310ce165c305885f0cce16b414e850b0f4500360038009000200cc01a88530a1e165c29f800d10bd002e15b8007006600d42c0906f0f9900263db8007906e20f43e787d30ff200bc004800b11aa185c003842d1182134c26888a71dfa22da003c02f0ff2015402d8449000e08ac0508057006201640c2809b167e0b741918b84830b00bc02a805b0892001c11580a10066026c5b9400b856e161c3fc86170cca10bc2c385b90806015402d802f08921f4c003822b0142002c02c87a30f361c5c3b485d70ba214a40c2842307823c3c930826503ae2de20c2c58704ce3c3a025c17903022fb2017c7f900b2015c025832b0456002c15b86170faa219c0178529030a214c3fa81d710b2202c3178031006a0b0418c9061039633942348bce830b219c0178529030a202c20f8f3b232d00be22788530456002c02c802f10b2075474c402f84561f5400580590a26075c4058319005d113e01980350a190ade004886c8097002443680351d26214c41b80090096166c4074273a13606b46d48798805f072c74d4009801208ac02a805904e6187c56886710b420adc3ea87bd10be0a7401742738012397c3fc800900ae00cc02c82d304e6158c2278cc505ba0cac689444f84e60b4c02b8059089d158e13982d30012015c018805917b2113e195818484e70b4c139805500b6158c0048ad10c3e19c4227822b00b2168415b862500661f54429885f0f7a20dc0d6829d105109ce02a800915a208ac02c861f0ce2168415b85630fc6230441687c8830b2cac590402f801200bc01980259a062c7c11b8cbc80130dcc004400d84561f543de829d04e5002600680090fe100363e9836f0ac618941158825001a13540c287e3045600943ea400d8fa60024312800d00b61eec1e88f5c8f771f4c1b7822b106213543ea8185904a158c312884d004b214c424883d004a1eec0c248318b3201542b187d30b8208ac006805b07a2149c22385ed06ea49d2139c22b0faa2164412880b042209ca3f8c5630c4a219c4298859109a2b3c41b47df84663302004c36f0011157634285730cdd0b4630d8ff08013187c02c8057064619746df800b00120b44312805b0fbe4c142ae47df8fa6187c115800b001a016c2e090db192a0f423ecc1ad19a91f4e17188728e6b46346f383928ac7158c98282e304561cd43f888d72656158c418861f00aa00d402c866f0b421f4c15b829d1a0d1cd699585630c3e1894115805900b6134443d855d0cb2124c43b87350fb23c643ef487790ee3c64448473580b2189402d84d110f6157402a8449265600d42dc873510fa22dc45983b31a8d21ee115800b001a016c2e084d307a2436a39ac4550ac64cac30f862500b2016c2ae86591f06124c78c888710f61cd4441488b8b3216f42f4483185c60ecc445456384561f54312885323721fe41158ff51d3e))) (q (q (ReplayFast.packedGroup 6 0x2dcc476842f11dd2dce2e3829d16e62cfa66fc561199201a266dc23501192d3e01c8b4e997b02bc05a8af698ab005c0494c41a24a053261fc8f7053a24a25f9cc3d02ea2eba5f8c11f02262fe25dbc11502462eda5f2c28b07212f4e0418292977b167c284c6210a112e6e00082f10c0d2d9612491e896b72d6c5b281f103c6339a5b2cb5b19b6079c67f4b5b83ca07cc0f78cde968333a40f18d0090e715fc26591ee909b07dc0ea47df88aa21322d0cb65187e05ec5f8432397ca31040ba8b5a846708cc0bf817302fa2d12119c75702e205bc5a541878bc2168415e41379ac604dc59a40a98c3e02a4276865d0cb2081c09a91b9064504de2088d4e815302a409a81952372017c19140c1875222da054c0c10152187c32e8f4b24b9030630f8bf28153187c32e8137032a033c6b18f4b0c3e19bc2d0865d026e065402f867306e6071c06080cf0152057432d908102be395459a8873030e08cc66b418797a61f7c66b823305ba061c4ac47df8fbe3402439c8f71682347c4398b1983d607bc65e4873a1ca047461d8873173605ec62a487387c60ecc3cb4025804a2c644394bb99a1a334c68c82311a592d065a08bbd02f62ee2671cb531e810c560e583c70629300e0e58101180533562c9820d080e16e43b8873d0f463b6c2fa8fd6999f115c79392e28ba3161c3b4870f082a3c242e84cc5842a2a662cf857e922b245422a8e611ffe1eb43cd867f1c42407248ac38b1ffe1e6c71089148dcf000493e4315813616e418a8a990dce15bc93d40078082001a660c19d037d32fe06885e507fa112265dc137096132de2e191d0996b114c31f8fce8f070f1c3c1872b1bd532ce16187811e412d7e0d181d881fb03f4622816f02ea2d7a658c4e318b932761618c9c995b320468e84e31a313276160898a98cf04fc9348ff298cb01140fd806896cf0b0498d4a0d9b4a372a4f0c19f038909ce161835b04e5277e8c683b316cd25fe30c861d12fd1a0604d86808fff0d6c3ff4955858a083c6c9494792aa0dfc4a346df85a21b7c6c34237846e13e447b405780ae4054506405780ae278421a89de98bf312462e85cf18c9109e1e38426962f15dc2b990d0923b00b40158027162d244648e838b122122e629f92668fff0b0c81f909b0a521bd437986611d1e1b7418b88b88a371ffc28d8804986b019c03184b0985f13e41f2853a85130a24766857e8e03185c1ae8700984f0b240e04c258e921cea5fbc0a7014a006402f81d497e7054c3394bed885e35e25ecc1ef0d7524f6204893c97af0174191464b8c1e192a5e8cda31de92f3e33986750c0640c25e6c0651f4d14f66eb853d1b852f267498a768a7b14f494f423184620b6446f43a187420eea071c4cd01c603ea5d3c20303fe095a5ccc5990b7a179a5c9c2ff0592075219ac35d06692dce217892096a715ac9584b3f94560a7448f4b2d8c42181a580d18b108126c62868f751e3121960f98fbc90bb07f417f4851a5f61eb2420c7b30cfa1ecc420867e908f14fc310865a908316d431c87b31b96211c42089b0908f1ecc3d29016908321043d98e1f0e9a26d2420c7b320464c1470f8a3e9077187c2a08eb121a648f4772865907f604e4019447d892611f241ac407001a477c2b49182904701e4049436586ca46b410c82c71fd6167c0de91e48c9b183485b864c9013152c2f3470d8b3a49aa1b4c3690e1a18545a987211c420e4c41d47f7894a3b123e8ccd919a2145465847cb8a963f2a3e3c0cb08911f0e5848b3308f62cb23dcc1ff06451d6e2218f5a8e1b0da442b87b9108e18543ad87f70f86208c457883b06b21c3441a47c38c2a0d745b986dd0f423ffa3adc7b911ae208c3ad84cf10811d6e30a802d005218ec22992110e421e0416288088e1b164459f86cb9c0219aa1b4c85710d621941b48027005649ac2d0859d0f861f2c39790290f8e1d442688d751c6e1f422a8c5511ef90da6982861f004e00ac3dc885d106a16241b488471e9619cc428835920521d6c3658b010476083c41143698b12009c015802d0e5e101481288510e1a1c2c6dc872322b22d4c107861d10460da43fb4b85a2323a2a5bdc7891c0e3b7a5bcc0e11a352dce015802906ba4ae25b3d0a51b0d2d4e22a9228967f009c01691ea9657185422a92290e4a1c3c013802d0b224092593c9c906ba2562590c63b078e16c4203845719261082003c0071cd92c560038f4c9627001c6e3493d800e24f2560c00715811d0e00387429603001c8d541b7800e06da567c00724612a46003925091af001c91748d5800e345a460c007239d22ee0038e7e916f001c8b148b3800e39aa457c0071f39229e00390ea912f001c8674891800e42f2443c0071fb1220e0038ed090ff001c7694719800e1c6243ec0071c1121ee0038ea48ebf001c742474f800e35ba2f5c0071c15008e003802280d3001c0344011829e00420c3cb1d1a161044683401182a6004406380cd019e0304436818707320e54357834d067a0a4c6eb85eb1b85061e4368011019a033c060804d00be01842f790ff0bda15042bb8187067a07841c882c92071061e00385ef0e86159401082c907760c0432b8e22802300040a980110cb619642768dc48023001c00080111b8e0c8409b865c8023152c009800f0022013c0ca81510e9e159435781868e9f0cf41ca84d10299) (ReplayFast.packedGroup 6 0x13242658d790002187c1bb8c73169935e661a8d1c9ae3417c9844c9f99ce327a674cce902d935be2e386850b8a30d46d682bb1699358632a914700f62de4231831f002a1d7a68dc4af0266346c258800107fe196a6a3ca6b1a8b28dc4098a54997b18546d94c45817232f2605c1150242305a127cc3d1816173c619423f847e093c25784ed1889332e124922c98ab46e47fa8c5501f5317e016802b1995312625684ab0ca208145c085c516a1093e12784ed047e31160b3912b189205a25a8c0c9095a12ac3af86a50576449400a821504a2486a127c23f0b8e30d46d6824f057a2d4430f901096a336b4931823f02ce04cc25883ff1b5a093c61a85c7057a0aec2e28fb30d0a4434226849318be2ef45a88b2e849f171c6d6844d24c63114099912b09620ffc1274c5f87ee0efc25886211cdd2e9647a836112c12e060648df100a200d25b4c6830afd2cbe5d28c5d02f630ca370c6e118c5093e63b8c5f02de2eec34a85cf187908fe2e38b2f16d233fc5c08133096a2d6c25784d120ca171415e824f047e0dc468d8ecf0afd2cde6a18c4717fa05f46454b2f970204cc5b4913b0b8e2da45e68b4c963f2c7c59b85cf165d350e6a18c5102ee2faa6a1c1731eb12e062e38b69170212bc67f84ed02ca2f848e94b818b8e2da45e684af09da2d6c67f85c702ca41645c083ff19be04b407e4b8198ee350c5c085cf1dad341682c8164983f13b48334bcd87f613ac5e684b6977f05c45ca4b699a0a2da468285c71a8e2efc89584ed1ac20dc46a28c1f01f9358668281331a8e2efc89584ed09a203ec7678d610d0635bc70a827d06ee093c2bf4d6f8b8e448c75a82b49ac304cc07d80171c6a08ca5dfcd051a8e04cc2e384b107fe35140ae86eb20ca38542e28685177e03f26a3c5c71a8e13ac2224d479a0a351c276912b0ce1351e682813309620ffc5a64d4580020bd432d4b4d969a358a5b4c61f06e62de25a6cd0f0b9e35aa3abcb690eae05c40b78b4c9a0b34142768fb319c9350e63b8c5f1a5b05c45d24b8198be05c45c04d1d8c0e196c1738dbe9a0b171c6d68c3519d231145f082bc988b33a4622865118d233960b28c49a0b203f2622cce90b8e111463b8c5f02ca41647d9817102de2d52338c671194d2fa62bc8b398192208a34acb39189119c63388c6281fb2fa407e8695188909c66728a1f086a28920ebc54900d106160eb818504e2341263bcdcd18ed0bb61768f6a9a33265451788ed139218543774d179292250418889689637417c58d4d1380ee024a060c4cb018134260a584d8990f038417881c10c0e00842314b5f990e16144d34b5196a22c0c6848613144a4c0450f43039b862d7c1814c29807630a2613c301184e0bf2138c27119b9343645b83009a1725644b5933112bd34265818439148e3da45314bc185020aea060c149099203043034b9787ba2f048a58175172d090e2828243036a229c8c74b4f80762d3a5aec08516b9341e1fb8f8e99ff019c67f4d0380a6013c25a4b5b80c2017425a469796b600f434b4d0187fe158467fc06309692fa607e8be899fb419481384b499e70fdc7be4bff97fe3582674cdad24c5321e4cb899b1052269a639c24f1d6931a6096907c83af075c0c24b9383ee20cc1538b92988309045a2c2510afd2a962ba8fb884bb15cc12e43f18a6614bc5524113968a044a129c3f107a9090e1218252984708547c2451da4024984647851c810302040534c1d983a23f260fc20523753076470831111cd303e8938c40981b1714149425592820d8447041cd84aa0732602c9d50a56274a590c921053a23ba524ca6f149228e45908a5697ff0f941f08d4297cf310c5204be182ca09340b34b51a57e298a581ca2f087229aa57dc01916a1009e014802d004e2c0a05ecafb01792f4e0bb817517212d3e01f8b4e97830f741f18c228227044c5d9811717812cf659e911514e52c1e08a8121160e2ffc6078c15046e30325dacbb5139225648cd8a2e977f0a0c1c84b0d80fa0a2c0534afb81722bea05ecafb017a02d45864b5d881a2d5e00d91f086470d2c3034233864608ca5a8c01d02992cf6299910685b305640aa82d88eaf2d740ba8be68c4b2d443128c1c8ea700b405d8b3c807b00ec01e42338eae08cc5ab818117c10b663a982d8976b02e49224b4582362ed25a1d165004527864f08606967b0f8c35d403d807e00f4602411d80760472419c04503ee01a23a9c83305b60b7463442d98ea62f0416c8bbe967731dc5c0817518152ce663b816f18152c6e1c88bd30299214e4298c1e8d5b0fe41f690788d4f2c6c59d411d80722d12089c11d0236044c5f746a5a24a024a04ec5c523dd022e35386ad0d4a1a8c045809c96372c6c0b8816f16712c6e5d9817b16790c8e119832302f205dc5a143e987d235941f08d5287d30fa41ee8d5a961707f410182fc811710bc0454afb95f602cc05d8b1a95f72c2c05b8c7295f32be45b180ab16152bde57d8af719d12dae6438b6a95ef02dc0588af699d32c340558b6a95f702cc05d80ad15f5321e3128c8699cf2e940ba8c32976b048408a8bb495f302cc0568af8989b06440c9806897e3290453e876514bd24ae492892312561d944904b8b982e31340bd8b8a9777317464f816f1865140628085a29763046c5f84b3b96762eec0ba8bb099cb10e42178a3696e7)) (q (ReplayFast.packedGroup 6 0x204a142c285072d1d7688b8a6c8187030c764827e8eab136c0b28be922a50f6e30f8375056a0f6c7718ee504063472378cbe124111b4e1ca885287b70a141408526879709f4142857e87130df41c4891082fb0f2c1ed817d02fe2d521edcb6103022faa1e5cb95184205ec628439b87360f6c1e546cd827e073234ecd3f187606045d6443b8b521a721eec3dd087507de0fb8bc0830f08140c346bd86fa255234bc5991075142e022850a8b9b16143aa45818c76470208dc11b176d154e2c68794836f0d9c0db403387f600ca282c5bf1e2d140e2dc8fdc84d316c4134443b816e10ea280c6170de112362d38dfe889b2eb4653817118c5012e5be804b168e05dc5b143f382b203f21f8d14305b10d3e499880f208d0c761ba905085e300fc61442ef8ca241fc1778b7885b309c46b140ad815a02e45bf423f87e208fa148c5730aee0a42122c1fd048909b6014831c84a3160c2c488f6848b309c0e34243818a3cf211fcaaf1551077e144879283b72e8c618817b18b5073622a88208177364467a4077988a2be2013c23f004e055411f911d004e04cc03b90e716b63c142e38bcd029e12d41fb81de813b1a0c04e4077847e009c0aa823f004e01dc06f8f1f03b63854268930880ef01dc11f802701be171c0ed84d109d602ec03d8d611af20fcc8be40bb804e08fc0a781cd03b613ac26880770d06037c09980fb0002055c05d911d0b8e196c12182ff0c0a0b1c04e8b570a0244b427085808487000406f82f10402181c64391c31af2140c7614077847e073401380df029e44742e381db09d601dc03d826d0eba077e09b8a1f175a2e0c61d407783b612ac268868301be04cc07d800102ae196c0ef91ef1af22d5c2cf8607225a01dc12b8b930a4e3b8a0efc0010cb635bc1b2909700b5076e06f8d1b1a1235e403d41cd804e08fc0a78696830b009447640bb82ae1b1a04ec607069647ba03bc2f104024172013c0bb20b2027489e823f0176171c0138d011cb212bc268815907fe340c67f900d16b6344c03b8f4b183e447409e82fd09f6342c7cc8bde80ef167c2e08077091a091428281b5039a417c439802310fa323c1c787d2813b08fc05d8077004e0274075cb5b0125027605d823f223a077c26884ed09d6009c7fa81db01d61a0c0c2862b04a208fc2e38cfd1c2a02720c2c2411532341c66540eb81d6077a089cb8902ea3052088cbf3195102ee013823f0b8e02ec0ef84d116ae44b40888f4b0486044c0c2424387fe45b20c2c23f223a009c2e38bcd03be13b4088816d06ea33fc5ad834e8223077c276816d047e02ec2688b57225a13842e38027179a44740c283790d06340c67f8b5b23f63c1416c83ff0ac2403466f913d0a4e04445e0824306e204dc68c424382da2d5c1bb822904862d3c57b8137089a13ec64f8b3b163217345da444d99022c446468b190f2d0b6611f81df004e171c5e68b5b1e0a33fc276816d223a0b641b8834f857a076a16cc1df047e02ec2688b57223a009c2e38bcd030a2d6c78284ed0d0605b4433837718e6076a0c2c1df047e009c0c241df804e12ba05dcb0d01750616075811396b63c12075c4ed0d2e08fa05dcd09047d009e11f911d089a134427684eb004e06145ab912d00ee053405d865520bd02ee5ab8077029a03ac0768b2d23aa12b4255864120fe01dc0a6815901ee044c82c84e10b8e49845a68369019245ec60781df017506160c286550cae3854226802720b208fc25684ab09d613b488e85c71702076e63b8bf31676173c64f418583b608fc22684d1004e056416c85c7189238542bd85c10d060d3c369818483b711342e382d909a2009c25684ed095608fc0ac86c703b6447434285530e3235bc7e64553812231945af8d1f18760c2c67c41db8b8e0b6422684d1004e13b411f84eb02b2312432887f5223a385429f855320be076c0c2868306960d3483f91c30afe1b34281905917722dcc59d41858a52385482c818512550b6611f844d09a213ac01381590fea13b488e811320b212b425584e10b8e196c3108fb1077e1a0c5a68b5122f6077c06488331796480412980bb85b21af405d80ad17411af65a7818f0d761af45cb8bfe85b30b646368962804f113411f84d11b2613b401386550cae12b488e8d9b0d0635c46d191b91635368e22684ad047e447427680270cae19546c984d102da2d5c8fd8d9b0d06368c1c885c716360dc42d1809c963736fc79681f91635368e2878bbd05e60dda6cdc6850b8a3c7c4294d93889a2c36276816d09da08fc70a8f1f223a0d0c4294697a23a214a013c23f223a113427680270b8a3c7c3418852804f1134276816d047e1134268868506862d5c2758d930c4247544338027225a194430f800109da44740898377045231cc09b80bd163e023435083e90d2e01145868b4f01a61e5c0ef875e9b271134276816d089a08fc268868506862d5c275905f23f64c2489684ed09c244742c0c13715ee327c653858107c62cd46ac843b17592d1605680b315fd11362e38b451b5a11326c8c30b1859362682c87609af313248df4b45847e2d141ff911d1b5a32ec78287609adf194482f8e15069641fc674c3a508c50c561c38314968b08fc67485c7186a36b46898d6f0d0613642658b4d057609f45a24d6f986a171c34285c51be22d32674cce91ade1a0c11f834309b2) (ReplayFast.packedGroup 6 0x48da366c6cd0bd92e0e31f92c8970316fc15491b696ff196c18f8d1c8af315d42bc85e696fb173c6ad46d5a08a16646bf406d80da1b525b9c11b17622f125b8c1e503de33825b1cb4501562dc25afc3cb05652d561388a3d085a28aa44bc89709992d460768d788c532cf4538862915012d2652889cd06ba25725a3c7f516ae34325a1cba704ae0bdc1954b3b9962311a58eccc5042a43ea2a6c54f0a9a01a258dc19d1f6d1a7e1fa8f8e8bc73b342f185dd22bd108e11a869f08452c660678dc4961f15047fb4b0d9a6a4c2c6874af98ca6181a0bfcc4716e205fc6454ae182e205bc5a44add8cc2197431090a083870efc1de806703850916125824487c30fac1f08d54959304640928bee955f00b40158c6a9553048408a8c1084b7096c6e54a9f80c246ca039c07300e21dc254cc38b134526ee4dd831115b927860658d12938f045c5fc49c183922702410c593104125564e38af49267182c80748eb8aee0a4a324c62d21121922462c60d0c91230e41685c8917b2fec64b847b1941213e24a849d149d210624e8a9e8edf0c843b7483b8c0219623cbd12b01f91e5658986588d6707b461746878d661a1a3aec95f06c223ca3aac61911ed1d1653589d106ba2582273c4e715010b86170899c8dcf2a044d1831912cd1b362dd862385da488a288c38521363634811448788aa338a225c5bd236d0f6e09c8e2e86eb30b461e8515180d039657d8b5701ca2d0a177c5bb0a8a147a059c0b318ea02d458740b3817202cc58e42ed87fe0fec2f74291932e0c644ad404b94e20ecc5154007800e4c14148400785de13541ba836b00960bbc14884d508b20dd43f884a7000e0bb453583c991ea258451284a114c50bb601781fd05d90dd625384a9000e012c148837506b20aa4123809d0fca00bc4618827118a326c45e437580960bbc1bb8001242e0afc1ba89d111ea1d749494375809629aa1a3ce4d22a90bbe1489305000e0a4402584a709520d64427809d11d50a461f88a670097012c1a384590522001c253836b0296435c26a91530aea15e43aa82ef26490d1e148804b000e435c26d8e9d0686452419fc48b01f90aae22a8e828523012c1b783f109262552025c04b05223a7400384a91caa122c8a484d5094e0e4415582ad181e03f2148c04b0522001c2538375056a1714342848709123d2c1ed4291809613541a3404b80964c1402580070952129c1ac833f07920aa414843c980960cfc1ac844b1ffe1e6c6ba83c908db40244c2444b86ee144422c86e7005e0d6473989db11fe29d4107858f254e28ba19fc79500950b2e15582ad00d10a46123809d005e21c441387d71936215204ec2af056201a2025c04b0c3e0fc454283591f360a42025c35907e22a0c0258fff08da275a025c3f11509001e0258007067e112a003c04b0952112c2de8e9d09aa121c24582cb0c3e02a42cc888b013a17b42ab80068597012c225848b090e3a742de84d509520b2c2f485ed0ca2155c846809d000f001c07e444b889613961f88a668897112c1b7844b0096139419fce9d1c2a0cfc1a18487091641fc2f7908d1df203f2272c04b09aa0fc45418a5b147a0e4c6f289e08897012c26a844b260a012c225861f07e2325415f89d714b60d64366837907021a142e2892c8897112c26a804a8897012c1ac8493068e16f474e8379090e0b2c2f6844b085220ea165c4891036121c2de91311d3a12a42ba85770b3649741bb83a9000232541c882e705960b24763865b217e008c589809f0525112e22591310bd214a483f82bf0d9a2b2457086231539112e89884930f2d0d1e1f8835913ae2a0c52d813f08aa3d12025c04b260a0d1c1ac8a6d14d618545128591146e19ac3cd8d751fa626721a3c841089611640258359092613941a38fff0f3635d48048e370912206c4d043478fe225ac5178a4106d623fc4ef8a751d262cb4683834689cb13947ff87a30f361e9438b8d7507921a344e58f93139113964ed8a41145e10b427283c90e8921063ca804a906b15d42bc85ec8f2b0d6454586151462290c2c8842d0cd61e8c3878837106a4572225c79506de012c3ca844b108224ca4f0c3591ffd24ce1ac8a5f1ffe1e6c6ba900913352106025879508960d6448a884107261cfc3d98fd3134d112e1ac836f14c2124c5458a430c2a204c225858b106b0eac5e4479580961e54982851186b220d44e7851114bd20d61ac883510832454520483587261cfc3d288411ffe39ca3cac04b260a290c1ac89dd151629843ca8371027e25b4161883491d7351c47a859314d51e565458a610f2a24023b7c31f00d1112e22a8e8707250e262258d970cd1012e1f8849300960dbc4aa429193ae23ec5158a3d070a1f4a025c3f106b2124c4aa837306ea187c3b78459242e19bc7a584450ae615d492e89e10a2e13342458489027a05640a9814502920ea401181a3072a268c293829114f2029c02583891c2e1eb46c58fb500ae3afc475404b9f82012a3b7c3f106e60dd4542861f07e20d644eb8a5b1ef223ec4b38a3d145611544d88595041e0b0c30e87d314e21dbc499803114f125565418a67147a28ac30a8f629267275c1c1892c9257162c40949118702466a41dcef31ffd20ce3d88e1e9043162c47b42738b1e09ca3e9c595041e31c23cbd31d14110bb601786211d260bb47bf47958b26))))) (q (q (q (ReplayFast.packedGroup 6 0x129427984310aaa150429487f709a612942148443260a049c2fa81dd07823b2c83a820b08422b9c5748ae3159616c42c88daa884310845618b851589108620185b508421c547298df70d323a2c56f45f5877e48d471141278862155c45d81270fee15541df84a51c4510c63fb8529094a10c442a884b0a1a20e223fc1351e590926064824886270c4c321847e8a6f0b14108878d0bea04fc29b8d6d0f361bdc332873f0ace38ea4a9c4d116ae134c1e8494fa512132c0b3494b92a6253c424894a96eb31bc5ba817518010a26154821523463a742de85ed0512303462481d88a6338e483e43c3878614c48204b5387320d4a0ddc1bb005d199e5a986669a3b188429f8f6f0912196241bc3931bce20da5ffc4070b262ffc3cd880a9a0f32cc5108a2d132a0c444e484971a0e28ac7898f29144d341e6598a2d132a0c444e4836f25dd32ce5108cf319664c145154cb3939218dc2298cb2980f301c5144cb38c3e1b1c7a58f9b06b20dcc513825111da256430c8cb299e70dbc3634b2d9d262cb46798ec481cf043c0738d0681033e140404c67841e0b0c1ad8c669947328c63081711751346e30590c893cf18544f38efd13f934664e7835f11e52f162c98bc48e531ca44ee4d09889e0a4a4d0c9a1132d278e3548d090ad2162c6bb89e29a2729843548a309a1b0d744af4a7b8002465206bc0d714f5342e1e585ec9a131854354866b196b32d43cd4d0781ba430c1804d038b363752680c5970a9a179a468c35d130915b678a856d0b5e2bb4468832899fb1154517896b0f3e18746434c7b8b2e31ea67cc3852641338e5c08ce1a3463b3473244a1944623cc4af84a114ad337e35485910f3e1cf4387890114ee0ecc9529310999b27644eb89d5139232342464bc19782273a3e9c35b0fa51a6e817869a8aa315445964911924a24444af4ccb86ce1fd265ace210726287a658d2c1132d31ae5108a1f123e31ac514483d858220f238fc6330e3d32be657879e8adf04fc30a82c306ba19ac006879b0ade4a2a5b3c52b16cd32be39f87b31b9532ae71c90e29937220c3f84c978b524be241ec63f1079225644a89c8991f16342ca88f6912b225451645f38be61cea646c9cb085e275a643c2c11f91320608089a6970b2e146ef4c7f8c7609a263dc20b0afd31e67e98de9106d1a062a090f0871b0e343404c7797124362146cef9051a0a2241ecfdf107931b665a8df30f1131ae1e38fe498cb0e4c52046678cce36da62fc5770af6179a62dc10f021a005c02e80a2982b30541ab45fd8bfa10fa5f8cbf114a11b0e2cd8dd50c4e1b0c624c021003210324d0c99913361d944d04c479c3a214a353c6a708d61d5a5f9c943039625e25b9ca5314c23bc451840c381862f0a58dd1cb14551b660f886d892470e2c4d3484d81fa452459b4303924623c20fdc1fb06051c766fe920e88d3180c32e44118ca611a21f1c3e3082105ce1bc81728d8721345b946b380be1b0a2dbc5b717e5068613d81a083a3170c0e8423d847a2c6a2a9c6190aa506de00081b6890b00ac359443f8c761212211c0b50845104620880b722721c7421f4c4589f2231a459c0d107f622ca3b5c35f0ed5001e25280069863274447a835f14d530be247810c98430e647ca420184020bfa5b8c9151469092612490b4896f0bb425b4b6190aa21a4296885a968316f44e34aaf909e359a0f5c02d0056317c55784e3199907962ed92b683ab07cc0f281eb195d06862bb81a103a905fe5b88b4082e705fc0bc817316c12da61a68b68810302042bf4c159f0a08ca089c11318fd2cee59d8c6097c7176c2f0916488e711cc63c4b59a49219ba554cbe302ea2d624e3c5ef20e217b2091c1231552271c63d45cf8b9e357a5d9d1c500ce2a6a22ec45d21252ec660a895896c72a1c4b58319134d2d165a28b631621173e2e78d6883bb456c24841d583ba0752227c5771d41077622781dc96e73d4c8b881dc959329a4610896088bb18b431c89a483d307a40f781e31955046e08d8ac881df117416780ee9227244c979892e95932ec45b981191765048e0918ac88a8f272c51f8311132d129e25484a700d1142629f850883af151c0eb4c298c7a2fea610c3191339307e4ec831913092d565aa827114cd3056516831913290a461488a3e97af017c5eb4c11827212c211dc1ad0b1e08ea5dccbb90725301e31d933497ff083c90a46978b761a5a5fdcc2507252fe693089d497e70e0c1a38e56956b10b455a47cf8f9e24925f7cf8b0f5d2fae78d8a5a9013165c40447098c7e1c249574be9946a10bc5114bcd8e461fe25e5ca5b14ae1de452e4bc992be266c18c8a5c893318dc24c4bc58b2223b224cc639093110f621e8a4e9783266c1888a5c92470a744914bb98e7e1ecc6d749b98002255a361c1f7040a48022a4c0010d8507460e885490a41225618889948c8f182c32346c38ede197224cc62d137110de1d985bf0b360aa487885ed0a5210a48534419886e2a1a171c6150b2219ac3d087230f461c3c747845308060ecc44a8837205211bc20c842b03da06bc24c86c305c52ede98c879a8d1736bc345902c976b188432c4b938a7e2e4c7b741bd837a390a5d3c3a310cd2e8e8598660972f101c6f792e28ccf1d243d745338a66402a133c58704cd09a61e38268883f107c734866697273d945de4b89843e) (q (ReplayFast.packedGroup 6 0x109214acb2725ee105c1ae861713962c9c1308745052a275c7018298852b272c33b8295072e147214ac3591b9e19dc35782a90b7e41641ca829484c33c043d1879b0f4a1c5c6ba868d1f2501d66e789db04c20d645458e7300ea0a662678b4880eb01d47328a831482085423c92550f621ebc38b86e5145e08ac5f385c3053227044d34261882e276c73e8359200a0b0c4988a41099e2d2431b8acd027a12f482c856c80eb416413082a71c6a3c1c764807502d204bc071451d9b9e0d6428e85af842a0aa435790591cc514761ac851d20b23c7c2b6d03502d114761a78417097a0d747b38918897b3d9c4984217842e1abc2df90590b360aa491d819b04b1105e07a895f0a3a25b420b84d10e89105e4ac84bd12b625ac6e783590b22100c216856d12d23eec3d1870f0e2e105c04386af1f7e24322b6c95b085a100c28e896d097a03d44af87fb0e8613544b18f5f12b914764ad84bd12d625246e78385164e164428e88330cee15b4486839519c114764ad896b1b9e12f459384030b2225241c2851d126625a22b6c40325ca252228ec3850b36434c5c08965121a47fc70b44bd929225ac25e925f12b60e1470f87ad0d12472c4ac44bd897a257407a84d512bd12f625e874512ce25ac3ce895a897b03d4268895e81eb256c4b584bd01ea25aa25ec1d312b111fe12990690cb110fe8c68962886f1cf43d885f9097910c609e869088430484208c0b917b10f3e5b58bd30c490d266458bbf18a105ae0b3913702d50d1630e84550c720b04333428385061b521a0c4f3192a44f2177ced51a1d0b5e0ab80fc852f1bb4845426184ae09745528b1c811f023c82a421b859e050c79941d383a625846e087131c2225b43fd8fbf121a086c4b487431c2a258c7d589488437074c4b08dc10e263efc4868e1112da3eec3cd8e211fc638544a441d39c2225b43fd84d312ba3bf477f861312d21d0c4b140f592ce185496b879b1c420e4c4ad40ef888643fa024c0ef00921b3c4ac40ef809203bc36780f483431e7c39d872326220b7c3fc40f581ea3a7400c81a103a6287c4958a2683a716f45938361071e23b43618c6a834303d474e8019088213bc27581a1164e0d841c788ed18d6166c10c85410a390686932837913c60e3c77c8127218644ac08786611a4e3b3c1a09074824f03f41a18c8281eb16f476284eb101103be518804901de1aa415f82d726222cb453b40ef8092101422a861500321aa41ac8ff906c2294c5b989010e7a1cec2cd82191d1e1c3c9028ee114fe461c53b40498c2a00645308e9d06f201240778a21114225dc55e89f70b22100c3a182c323362b543b5893b086e241a077c3790c2a114c51189cf12be164468682c31b6219b448887a10f3648146d4909b137a1a0447140499d3a0e3c2de801901de150475b8049034212842cd86c308821472077ca450c2a114c077899b14b220f449240ef921e2fcc4ba8979128616e41e38101087d016623f85ee8033129407a8e95024e12942798059099e006407a8e95000218243fb842901de074c22a879f0e7a1c3c8b083b3220a321c4cf41d3946a295c63c899a81df03d42678f8314be03d474a805900023e0c67e89a680b3133c00c84a501ea3a5400086031f061fdc26984f3085201645748af1106e2b4a02cca6119be1aa4878835918423fe200cc4d31462129407a8e950c02469c00086090c0619847c184d3068a00642f78f7b0882110c2678059092203bc1cc80a510a503be7bd85ef0b7e086c6ec826103a603bc82c917502c903be73180fd01de051c1ca40ef872a23540a180ee84c30a5c00d8021014640e210dc1f903a20a4c14b801b04c101660958059185e041c79c913505de005c10d80a306ae09ee1cc886d052500661a284a501ea3a5430091a70cc2080c00c812b117613ca00cc0f51d2a18042528491099e0d142108eb7079e00646e984110bc609ec86c8ba70465006607a8e950c02129424884cf0c061984279820308860d245c48ba7081a0d5c00c8ddc884303d474a8601094a1244267866104060d1400086091f06086c20891910691104625284f28693110c63b4345894a03d474a81278cc2049c000847e8437086c54e8ab112e227a422a86350b5e3d0a10dcb27144632d4334412781ea041627785ee81eb133c07a8a23260a0414218855501ea12943ad8549143e115451789590c2a0e4c6438994820b03d42698a3081eb4c142ab84310aaa313426781270c8215041b487f709a612943ad84f300d215242f285d9068a03d420886eb020a11a40b38719251240648ba91a9060e48ea07ac5d90bbe155c2aa80690a82086c411871902d2376407a917522ca07740a68ecb20ea0d34429421b8bb2177c2f285570aaa01a410d82191baa4a6c757856c843715542a084210436085c611821511060e5c1a444218bbe17942a0907504b24644767894f20e607721a2c5550a920d641a2842106ed15b603c840c8843150429485c70c820e54670834f0841039637580e502c90d2624883d316ae08ca1a2c5d90bbe17942aa85490aae01a42a0836b104615b483a8d3106920d141a081650dd630522b6c3590a923b348c8856d0dd638e40b28609027a3e5c4218f2b11fe29f44d38a41151640ec498456d83ba3abc91a886702c9108628686a915e22bb473d856c824f15542188557189a) (ReplayFast.packedGroup 6 0x1f6c66487e90082010c23c802700a61d943f0814b02f9014e294852b0cb218843f3405186f202c40cb87eb0fb633243f480470082010c02880530c8214bc2b081170fca134c3ee83c7173a060461541978afa2c5c93940b181621f5c1c08826822f10d46b240b186f20134022804100a20a3c2be8b170b8a4ccc2bf4015902e072c4524003800620fa009c047008a0104183400f80822eb402380430025000e00180470082010c5d6800f0302004e9838c2c801f34ec20e8d36800720fc001800f022e01045d680150026026c0928e150fdd0056001800f022e16f402780150896166c2f385290162332400c930509a221da00ac003001e045c2de880906f2005444488810f8a16648c9881f0c3e1ff4139882a802b013c026805300a21a9400a83bb026d045e46d889f260a004a007c00300822eb4027804d002a0144029800f022e227c04d87f30b7e2e0440481971119045e0078117107d04960208bad009e0134023804300a2014c01b819509a2303c597841d185a05ec62b41178b7a2024023881b00822eb408b8827013638543eb411780822eb4027804d10b6215404d80370c261f5c0ca8b8109a21f045ff884a820701045d68047008a33d420e8cf6801f000c0078874817716fc684400f801e01440298cc9168220fc02784d10163395401b400f80a2014c6648b41009e003c2698e55107e00de02080471eae2eb40218c9f02ea1074616400f80a2014c6648b4100822eb40238045001e0054021840d006e22a44478a211142229430584030b223c043d1879b2432388410584c103ca05ec1ba40379992011c021803710f222141e38c2d0202204201bc00f002a10346648047008600dc44988b5078e30b40808818806f16f46648eff1dfa3bc444d88cf0c261cf42d8924118f62322001c241000620fc009c59923263d2c0208bad008e004c20e8d58802708cc00a805307762fd46a48cd3008e354c0208bad008a0144029855f1aca09e46224003848201045d6837900a2014c41f8e1f0f621eb47248003024a040c00988cb0466157c13588d280271a24747837900a2014c00980370466157a01bc5b5008e011402183e90a46215c463858b10ca00dc6198cf70616207201bc041175a011c0228037008602c420e841b185a33d405d8327022e09bc0e740138c1639240208bad008e011402880530a26157c13581b104f2354c20d822d0026107a116c041175a2e0404d87e68027011c022801300a220840e088f7243208b43e84279883a145467b41b183624102135c52d25d206c620e8d64832f0eec3528136824b0de470f87af0ece16d44348047008a18b4092860b0c9214a42918b60824b011c02288cb118a3cd4294852311a5000e43890ab10b6090400188688207090443440038b2e0de470f87ad0d121ebc3b387b11c9209040208bad009a014430583cf0206000c1318417056614a4687826b0a31040e2da86490a52105a001cf0d06f20f0c31a8597215613d40208bad0086105c2948b7b2082191c28c841d078a049461982790616065c66985071a92000c38291cb0769000e35886c50006040a0cbc1b10d7e065a20bc04d00a217bc2bc8b5e879f2e043eb8041049b026c5d642418a2e0934982889d00320934023881b260a22b444488d306f20f3c3d88e490cee005402987890a5217bc20b857904820ee409b44178cee137a126c5170032011c40d8379079e1eb4344801500a60ee47498f871ab2228c45888c6848301340078093049a3104120879905090f3e71b8e1f11310c1e5bb8ced083a33ba153c2c30b6d0a56027804d0082010c0ca83ce84f3465c4064275870a387a119c047008a16ec29342178b564bb20f1c2bf058226e4303418b8d660aea048c001116e181a040c95d13320c64527407581221d14268808101221d141ca807481230204270809115062c0c222829509aa009c5a484951ab902460488081042e28ba048c3071b9e166c2708359031616fc35782a901224b3c2f4418b860e1384040887102d61bb48458a2f148225ac161886f10d6171c4988ef904220e0415385b901363efc219871b0e2e29d434787b104ea09e40f1842304661d0c54384d509c21bb46e782291692462424d8b6d15fa062c6f083d921f108ce49885b9200a0e5c4db8e1704662d2453e848f25bd085e0b5808112d60b0c6e78359042e2902183c0811b9e05ac5178a41052a2e0449882111f7e0e0438d868f1f86112a10bc871027a051415389312346085c3e642a79f7e0e043898d8b1ad90a5614a8081200a290415384931ce6387c3d9868d1b090a560408a41060e0a546af4307885a0a9a14ac081200a39cc52085b51b9e08a414a8ab51c3e34ec274886b10de28bc54187b1072e06340c5858704b61da413185d707d61b6214ac081200a29046e782a71ce610b414a8d38854f0204517429597020e5a0b5c9db01032c9c2c882951ff2105c1ae82a713ae272c2688745085a10942de8dcf0b360d6404086af0552416412c8c0d25060c1a040c9cb1232020404d8ba10dda13546e8816b21161e5a212c9cb0806373c1058215123213442dc87450eda3efa153cb27082e0d744e58585082e185c1ae8dcf06b20a9c3a28f010f461c3c3b48da101e6483c712808707560a6c12e82670a52171c6028bbd19990a9e14a84d11ff10a662d58403085e))) (q (q (ReplayFast.packedGroup 6 0x3c64988873d0e761cfc29481ed07d61c3c39187a5082a40943fc8429016e047c34986c103324b442e485a5130206bc7c38982835f16642f34199833220b40d7429f8b521014212843683a342cc0e84283a56a0e141a341e3819a471427941d197ae43bc224813509e506862a090bf1a1105ae944905f02cd04be1e1806506e9015e141816b13aa07440d084d500ae1884423853f1ede3d1c6df8f651cba0be428740578b8a0a0c0d084d102d6275434281e3053e015c22283d51b8a06549318add025e357c6a4846b17b90f5603080c7077e04da14fceb70a820a0414b85ee83c7171414181a109a213540b589d503a21a140f18eb70a82206c14085ef0dda0fbc022843309622f5c33041e380ae11140f1829f021e043470e801700ba31740518d2c853f074464f9059051604dc356852083430a0c2e2868502d627540e883d509a606843108cb70a7e3dbc7a390e1051619644a984ed01f906861f983d5053e1824000849b03410a7e7a383071b2a43847a3849d026e13ac14f865d08922a6c5eb80c5090603f224ed05901fa417c943448396a247bc30382f90b4641ec12b43f387aa187c05486971e8e43847a586731b2a0fcc22484eb0cba46e45eb43f3826e0c741f943d589b2347429b83d50c3e02a434b81e300ae11146558ce71ae22eea1eac9f51412283c39a8a1482d705ac4e541e380ae4c4a0b5c28302d6078c1ea89cd09a6273c4e8842d1e6209344d889d287ab05ac1ea41e382d6078c1eac4d51399078e141861f0002180429b899113ea078c4ab8c29141106864f5894d13fe27e44fb81a10b22204a0b5c2830c7605ac1ea86090002187c310848309a2126e4ed8efd139d120e4a88a0f14163274229882487ab11e428990e108fe272c1e38c2d07aa1344080898a87ab11e4289847f21c20f1c61683c70c7604044c487650a5219642498cce82d70a0c24e816b139600042708479085a148c241865b0cb21bb47a784b082d7127414184e1093611e426c851302d6272c21683c70a460f5487890c506ee34a224ec28309c2015c22284830002272c1eac4790a2638cc1e385291aa60f541298ba2890711e428990e108fe120a24dc4790a26187c870847f260a015c22284839866354c1e3854c8507120c24d89da83bf166414181df0bd9126e4ec849d08f2147426884af1e92126c6b3451da3723fd44ec849d1e9615242b092ef06b2252c24b851d06320b042b68e29140515b67b083b30dbe23a22b0ca051ec228422a4c479004e125c6b3451d93123c644c6448393b2198c2a4848309a227bc28e849c8a93120c24e856d09a23d22241c49d0ac2152450489ed1312040424b860b0b2218c47808d1b0f4214a4396848307820f1c5fc456d8c16126c7b1456193b6127477f85488a9b04044c34549893a281c50c847913cd12764e684d50a9a15242b6856113b636e43b98f4900ae15ec24e8bd113122814501863315d515862b689cd09aa15342a489db1b723d242b0857b940e27cc39a8a128adb15347a489d9139a13542a4849d0ac20dcc504873713e915864e789850a8e25241c98633058230922a6c4d3139915264e684d50a6f1b3c4e745238a52150471989d48a3b182c24d8f6313950c263078639090e0c243ef451988a618ec3c14517872e0d3c6454515a3ee05a2283d0cb143d138e1c28dca897b302451544a7800241f2247c46509e5077e06281de801716ec220800a8867206c2a08001053e196c2448c351b5a0c845604425880a10e42e842899d3a166c1c890f10aae150414444238b7a340a20fc5bf058e00042cd8d0305523e0403486068837082c4e344178af615dc0628792812335d495d400380060242072c00301c90fa60018c9a879f000c68043c5800622ca1e1c0030a91075e00181d68777000c25343b5800615321cfc003112d0e1e0018b4686f7000c96a437580061e52193c0030edd0b2e00182ca813b000c04e40c180060302183c00318990a560018858806b000c01a4033800600ca147c003246909e60018b1484df000c589426b800624f2126c0030e8506de00181b68483000c567423380062a42116c00311ad082e00188ba839f000c45b41b1800622ba0cbc003114d06060018890824b000c71641178006221a081c003110502c6001887e80d3000c43e4053800621ea028c0030ebd013e001874e809b000c2f5404780063762011c00300450116001806880870bcc85d4041986e2ff42718c32806f16f42bf40158b060e7a001c003009e01348a2804100861d82009c37b0a6d003e0aa929a8007000c009886310ea145c00a88711072011c022884b107e003c21784cf1aa6211401b847b09da357a022ce11107d00560208bad008e46e47fa8f4b0ff62fd43e08855035a3344669841d107d004e41f8003024a014466480450086203402981970162134c08180131132300c44740138082010c009809b002a04045a54103808e010c3f487dd0fb60f1c0808c1a8163014c0cb80510162040c3f28e050fb5040e058805300a233240208103117e226404d84351721040e029880d00a2011467840b180a6065c4068051199201144668cf10fd5014e1c787d7101a332442d8053107d01460288041070e093440a40538396040a028c3790162065c3f587db00a21f7426987e5086a0a52028c3790162065c02887ed0fd6) (ReplayFast.packedGroup 6 0x40198607022e16f400780b101c2040c7928243008e1fd406e814f0ec1011e8ee81ff21723ea4023871882070b1c00082ff09fa040a070c2c70002340c03481b30a6a46ba019c033058e04ac1aa8ddb083e0e62019c033001e0b1c070810505fe29ec187820723ad041607082c702560d5401991751bb60e6443682c706aa000434f853d0526080c09a4103834e051c08140e18256436416383551bb6003c43683990afe45d408280e1033629ea095c21f073200cc7e2812b026b082c0a584da82573f14163812b00c7053c03181e082573f140198e5b043e105c429406383fe0c02019c063043e105c13c8033026a04ac42942799f1a018e15b82c706aa018c0078a7b033603e42df8301026a45d414990d90552447c0b6419b858e0d546ed82810336370c848841f0381003e00781f5864200ce07c87f4801f00cc2ab800f063e1982019c00f058e000401980b1022e485c303845b028e19642069074833b375c0e0819d04f64372019c20b058e000426c81810c0d003e1638001001e0c041828139078a07fc10580330cae181c7bd83550992325426c4033858e003c1808139060a07fc13c400f8266003c13c82c7026600cc0fa8f7b0403081c10041f58266003c1fd81f5052a12d20fac1f5056f0e646ed429589a612e20fac2c701c204cc01985bf043e3c94149917506a103860fc81f505fd00ce1018294801f04cc0008033058e03847998219001d0386163800101c2181c15b813305f23cbc0a7814b22520fec8e184b120ea13dc32d42f9858e0004112834d01620be417bd16702d10ade09983fb0002376c86e822507d212c4221803504de3dea101c20310b909fe13785ee82e705cc1a4424b813a46da0f8c5970b7e152c12591310a46179a0f6c6311f15051631684551c263bba08ec4530efe0f1c24a8c92823700a43304119813624ba082c57311d503be15b816c8173051c1f484dc81670bdc7a840af9876329c3b0817722a234fa055c02b155900a60148193025e00a409a819304de3cb4082402989e6110c22080ab0052155c8478ce509e6110c22080290ca617642ef83270032459482f80ad029a2d440a28af8815b052c26f8e9d16d235cc191402989e6110c22080ab0052080c847876109e645d4378402989e602ac00c80ad22ea430c8eb80290c82046c5ef80af194231d465281f108d6324422f80ef0b2e02cc13f910a815f359c3208c6308d602bc0b78c38815f1a540f880b901de353a056c0ab005202bc05640298c8200a4016836917b60e7440d40af8032430a056cd6b015a07c40f681e71972142c66e40ad8236190427080af015a388c077c5c7073a117c17884f507c214ea057c11b1942047463a8b6f07d602bc25188bd073a2f1a055c019026202ac279844308820c9c89580fb23fa005c2a680fc8157053c0ad8019225604c432085c7260a1d6c0ae826f10761964762807b025e180c15b801f002e0ef42a6811901de373c0558c1881df03bc87e8009041613fa08cc35504323dec10f8f72815700ec6618d331a5e2c946928b8d023202ac242454d8eb6028a2a4c59b04bd05160a2814b25fa3742295d11f02c9148e2208cbf059612b4330452182a204da27bc4ab0cae17bc22184f70e3114761a180fc8a270e5c287c14b01f913e631c88511b6d016627984f90a1e0164330450f8a1e13ca27cc4f309f21984287c5550aae0c1a27fc5ef0bce166c7b944f989e604d4836875b04dd092e01781ff1d2644c440480d108821a7c86c83270496330227bc3270caa2de2077c5bf21e203bc137449d895a12ac04e84eb08950d7e107835f027e36ec455833b0e7e17dc3d2880a893704fc8168dbb0f36388445542ef856a0bba241d12b203e058a23ac3771b9e34d2237c5270e0e1482230c44b09bd117e85092650bdd10de22f83a8884b100c1088fbf0b721db2210c6030cb504be000812e86070c0c52640c1800203021f9c13116850e0e108838318e10b6e5ef82db1a3d0f7e68a8d3d0c8a35021eac13319110c56003865c82f705ec5c7427f8b7e09fc2f4403f807e0f7c21042f987f613c465d42df94da0e2c4ce42a5854a45a492742698fe20e520d5c31502020f1c2fe41a98b0e1c748e541998a5609a208fcb0915fe05d458840b788c2008a044c3850fa501c65778f4b15e900ae84983d500563fd4545402b87aa00ac518819908aa01c46fa813d1e66186c1d982f9011211bc249847506d614a427a9243216242cc16f83bf1a4902261b582191fea0ecc2c6840508aa14a430d87250e421c8c747870f23b638843d09029204a15cc2cd8df50352021c09e82571e660d4c83b82bf0f02377429080890a5618f44e14089a3962bca015c02b13b901c61d9861b0e7a1cec39f8e8f0e461e94814847505be19b2015c3d505f2066430d842509ee0fcc3cd802b1fea421455d402b87e61e6c390870b05f2109427c8199035613dc01582c307aa08a430d8405086e115481287f9023e11bc20a80b705be0fac24186931cea444404480712415120e7fa88d8884b0fcc1ea81990ea240a4212443786ba19b2212c4251fea2aea212c35d0ec50fce5188e211fc50f56518819912020dd60d69310868f06b497884ff0eb204f438887270aa50be62868a30833306644b9411f88aa0ecc3fc811f08dd06662c683b3080a200c402879f0a1a)) (q (ReplayFast.packedGroup 6 0x41440c0857301d603245ad8a9f09161224088851f0c5103ae0718ff500563d2c279925d026e4144075418181c63fd40158f4b09e6497409b90510cea03ae0ac844c80f3038c7fa802b01563d2c2cc92ef047a04dc0ac905102be13cc03c833f19fd038e038805301c61664977926d06b21ce44e440e39fea01c405591b91e9628b44ac88ed144e024451540c99fea03ac38c40798b32038c8f480c900f216fc1594071a372014c7a5810a8057014c8dc818100563d2c055866300e2412c4cf418180a612ec0c0842901563d2c1b7929925de0de4124862d036632bc3bc8a2684932a046578a2c83033fd48dc80531e96042c21480531e9606044e989c9106e272a0c0c249030246e40298f4b1472287c1ba895a849323bc0c0c0531e96060447b8429106e23b20c0c181049246e413ccf4b12c5092605591b9030225a4316820f0b6a014c203858f0ee21ec41d7418180a602ac7a583850b6a426c0c08e4d0b1e1ed433d862d14e506062da818081573d2c02991b9049202ac4ac8a271fea33cc65988ed139212941c287fe84933d2c02991b90492258c7fa86c719e623dc1ac89d3041e0b0c09f920a8493014c121c61f1361042e0158a7681c7166436640898b7e342a029c0e300a629747fa80891e96042c1bc91b912be298452b88f30122296c2cc926d139e0e5c81f85bf1c55042e94c80531fea02240718f4b14c229744e78385237223cc52b895f21d240fc6758a5b0a523b9c2f7405381c63d2c679930523723fd402940eb82663152044c0eb1fea02248dc80e31e96014e5308a5712be273c4798a5b256a1bd40298a2281d7022421480e31e9633cc1b78d9d06f22f2c5304089a5de46e40718ff506de288c530895f146a273c04488f281c7038c97782491fea3d2c075926509d6042c0ab8e22821713bc2cc92ef021646e45ac81651d9a1bac07e410b82b2447c5ac40eb899e341c2cc93051fea3d2c07584f324ba33fc3668b5b056616fc411813681d74bbc2cc815302be0a545ac40e38492038c26784ef1a0e3d2c13c91b901d6054c0a781510d8e04dc69a83bf22120b6a075cd071e96090c0af80eb0cde15d42668287026d03ae30082950999038e1248ff501c60a4c267816520b2042c27980fd225e0bec00b861f01d5042e071816520b2133c7fa916708ca005c08580fc85273d2c1248ff501c6133c68382931e9609247fa80e3099e341c156901f05ef45d43b042c980ce017c224429389e6497414981610d8d0a4e92e8b5b05250ab6032805d08ca0efc149c71902c3056409b40e3a3721bac7a584cf1a0e0a4c8fe824301c6058414a8ecd01f90a5626181368097012c3ab42938266123a13ccff523723d2c4ac88df12c616547f68949070a083c149896725de0d6413c4293a3723fb44a4820f0b2a36f449b827998e2256a124d1b91e963fd44bf8a31099e25b44808a7714a64bc42298751218e26a2121c67315b219d211ed279077e45e422f423b856a2fac6874237840629ea112c60d0c2225ea0fcc36f13b1078680f912b02c906ce25e8a5a833b41445c0910a80df01bc1f1419b906a113c2cc80368303083c203909b1c9a15c20a1d0c509e500262e28fe7001104d606c85588257015c48c4127859246bc0d982ff03f229ea08bc2c506fa115c95e84c508ae3cfa082c9531eb9040e1b3814f01df0b1c24040e180020b9c30340b98c5a11545f792fe8163428c77385e8812314cc0488750815b033c967407b81be01ea031c09b13e1014e3648e8f041e0d6c6c3900b1d8208ec2e5840f25b1009602980250205014e02982ed004a0b1c00785ef0002018c1808139068245fa031c133192a12d2012c00f00a6113c16383550bde000498b8063236e009432b907f20be0bfc2b2814b004244a42314025801e014c163844f06aa050c3f180251e4a3c7c3b040258002009432e82c7001e014c2278355028e0fa42f785550786376c03191b70aae4c5c05680ef017e0672056c305034e41248be4025801e014c031931700020b1c30382870bde113c1aa81430fc6052c27991b70aae04f42318ef709ba00847928b0f03820c140aa802511ee2394481830d1211018e0078053089e21b46ed4053858e080c0828063015a003c163800101f20384029826f0a960ab41cc8ddb21ba08f417f83410171014e07080ad0162052c1638203001e317c6ed8399055a014c26b40e180c603e40aa80ad0162120c0a580df058e00042de8f251d3a09346ca916f06460d3423183a7004207946818fb7024e2cd46a78d6b046e335a058c2c70002485c30380b1022e116c4338c9503ca1962056c2c70206000464a80630256037c056802101c2060423140e182060b1c000812b040604d41918dda815b0b1c10181351bb600040568069064502b61638203026a000464a83d503ca4a7c056859b01c104d61638001192a2d6c5c4412b858e080c082c355171203240b44103801e03b627980ec80c70b1c182806306aa087c124816281db3bdc7a44063858e0c140a38b6502d900ce6408a50801f00cc00781b109bd011e76680c51a620292007c001058e181c0c08001058e181c019800f008e15dc2cd859706aa03b4231802100c603860e08a7a80c700cc07382c71e4a090c0318760808f00cc00082c70c0e13642de8e9d1ae613bc5b480371a06089417b4033858e) (ReplayFast.packedGroup 6 0x15741bc83f104e623ea048c61f00160fc46d340539e96014c7fa80a1012223dc476873511dd028600f8015015602840548d0e8157002c7f6930507e2275a054cff5139e385440f8bea81433fd405089cf1c2a207c15a40a19fea3fb498289c900ae0ad2048cf4b00a6007c00a8ff50122028434b8e5906f202a45388a2713a61e7c2c484391c2a1cf44948c3f0da21da42d685d504ca1dd2054c01f002a3d2c04880a11cb20de434b858f0152272470a891f167e08342818a1e8153090c00f40a194520dd453740919e96007c00a8091144e272430e84551c2a207c48f8a2b16ce2652048cf4b003e00540548595080a02441b78e15068e24a430e8455133e083440f8a710b5a1a6a048c37513a5014e005801f260a139201fce1b133500b672687b504ea28da015c59d00560e74284402b8a7e149486f8df8802b002c7fa8015120200b453b8a6d1486277c518401d8216298200ac00b005600742d4802d002a00fc3d88db7130900fe00e800b005a00544e889d31fea239c1288e8f0ed2402c60289cb042e0a7448c85c304ce272200acff50016014c95a88f511ee138c47787b1086a1da400a803f012223742e1826711d902466fd88ec80a739343da84e2807f16a47fa89d5050623e2016c70d003d007600e8f13003a3fd4169801f260a23ec54289d720264ad472687b51c2e29e445c85a50cfd00767fa82d3003e4c1447d8861150a0074538861b035a00b401f89d720260b0c1ad820f256a40fc37a86f300a63a3c36e836d2182361a01fcff506de43740e28a99198d00b600f9305150a0de41ca8fed14b62c04515401f803a007c0488ff5003a23f40168c6714b900b630d801d012200fc016800b247e29a2048c01d13b23fb452e8ff511fa3c4c53981ad262228b2029c1ad0b1e186c107835b05861bd43798e8f0d921b746c38ec104720b4417283e503de09b2016c02d007f00744d2402d803a2a247fa88fd07161d343d68d8b256a27647f6834514b900ae7f684da803f3d2c539401d8c82002c7a4801f005600b426a85c700162d5432082d3007e007451a8a230b56100c2e887ab0e95012e00583f0807f171c0058b5517a2141a016c02b003e009c3208aae80571904015802d14b63fb4273402d8c820b4c016803f003a36e41b78bc0807f007c320800b09aa12bc00f85bd0b320b4c7fa8fed1e9602c401f88e70fb2274a01fc5990b7a3fd416980b10622267c18887d911c100b600587aa8057002c3d5802b003e16f434281df0c82002c6b38fad265a1d82015c9a3058218cc5fd8a3c803f08bc015801f1fea0c6432089850a223072015c01f005a1e3c6ba9023070a00aa016c62d0016192a015c78f1aea11b200fc64105a6007c7f6836f1b72007200fc00b0c5a18443ef87ab090e0b5405c856b0555007600e801f0016136a00fca57045229745e4899b0c66007c0d6858f00161eac326401f94ae2974294931f0a5a296c52c888b1d3a2e6474c80d10f2100767fa88f2801700ac025803f001600747fa801f09ce0dbc4f08bce803f00ac02591b9007e00742698f4b003e343c7fa84d1005a08ec1818457150218c497a8325044a268c37382c116461e0447d8a710db608d4050402d805a139a01fc01f001600ac7a591b91fea13442cc92ef0b7a3a74221845f24da13ac41184ef03be039416b8e22803f002c01591b91fea1344068803f0b324bbc2de8e9d24da208c27780e51e160f2c5ae884c8017014c00f802b00963d2c7fa859925de134c2de8e9d035e0814048800b060e13cc5ad82b30f22189c68540918abe440c1fc84f300e305747114053803e00fe00e802b009646e47fa8e310ab6134c4d186e7021a3b7460b402d9c2a00aa00fc01d0056066c7a591b91fea134400f802d010e23ec4b38a7114b606b4397402d8056066c00f804b1e9604dc1f6803f24c218a46b5401f945600767a591b91fea00b40c884ef012205740ad80fb003e00741de81c5026e0614016809102ba01c4277802b009646e40ad8f4b032203ec00f83bd026e28840c98053002e028c0a791990cea3fd481b85c709c20af40c380670d660f4411f87c303b6356c1ee8bae812300b40c980530b8e3d2c7fa8091057a019c049c3bf1c4502460298e230056012c7a5802d09de171c1f68b4d007f0fe48b6402d80a6171c7fa84f31766014c03884f3007e01e40168d0e80f3017406581e0807f014c01584f30096171c7a591b9007e018402e80cb018a2a7c07e811123fa18a40b6836f020900fe02984f30b8e3fd40168bb31a1d00b6029802b09e6171c02591b908ca0b24224832b00a600ac279804b0b8e3d2c27083f507de0ff493086291ad234846a88d5b195200b401f407189a600aa029c02b09a6009a025c4d300e2009c038802b09d6187c7a58d950aba0de467986c7260a46e47fa805302c246e40158f4b0c3e4c140388b791b2a134c29886c70152059418e804a80e34c148dc8ffb03a24082029c96f13ca2a9c13989048057014c015867480a701e47fa8071015646e40298f4b06b20dbc39c81f91292239c4e9809113ad00ae2b980c900f2038c7fa802b015646e47a58d35012604dc1ce83bf2142070c28f8067221218a49868d2119b208c468740938192064c7fa8f4b02b6024c00d83bd01d713b471140c980f2038c7fa802b01563d2c279925d026e)))) (q (q (q (ReplayFast.packedGroup 6 0x42c0f386b503d90ad60e48580841b05bc60b41ad838608c40d68236836718c431f89ac830f214c88e8172816b02d466d417b989e05ec60c4181830206cc0c38ab704190ac613784ed023501de05e917500ed06961ac81b0813b19442f085db0aaa2d444398be320fe069404e428f8cae00a2110c53f1769087610e8221016d0666107819884bf161436580f284bb0ccc19787d4847716845708aa883ef0d9c69a41d7a5ce3ffa083c2b11ce10346068844700ce3854159821b088a0344223806718ee1bb472a8e1505660fbc8218107004a0dac0eb81b117c2136443383a70921075e10d86ed01f506ae07a895e83330dfc48b8dec831718ec0cc414380ca017425483c2826b075c32d406388aa1e32015c38f00133ebc74e802b00123964269813509a22b5c49f8ae5078e026c0a1903500da018a0a1c18b04a6050a0c5cb9f1932042478f8d42826b00ac00484d1158d00ae00481ab001200ac49c89f1070234fa015c009125a134c72c80090b72026c0158381027e2e5478f8c5080c7281449f8ac707023d9a015c91913aa018c4f8842713f50026269802701921a1416882cf09a2054c0c9815100120ad4015400980120972015cd0f047600ac590858510510366653930f1a7d02ce5d2810c80db06ac03684d11c2a0b5415a85850476343c4148b2080db06ac26980271c2a134410c821b06d6043c0598d35051e064c81a84ef05ae1a14164818b04ae406c6879099026a036459e8ed9163e01b45d7418b83ee45cc15d818b03fa081412f859f0c5230f46908cfb06162682164c1510dc10a3e064876081670dac10d81ab09a6009c70a82db051e13cc164846501661f1c7a783fd0cc102ce0b682570166197400080fa851f06ac2698027051e385416d836b0322053c0a8825720360b943dc87f1050e388a172c02715ba388a147c36b1e6646b414742db957e3d6c83542d786d615cc341835302a2002475c41ab89a60b5c70a81ab14990b5e16a8e1509a20b5c4d18a4d125a28f452d8967145618fc2dc82c10f6e16445cb42d78b82385426883670fe20e9423790990f7633a2147c60308d219645eb90b321de0a3c0c8816685ab385416a84d305b613cc77c802b0436043c16b42db9c2a40d4269903705af079c00592db04450b56269802703a10ae622782b918bd06ae4d1892d14f206ac51e42d1988e05ca167c173206e05f2156c14b009d00961b3802485570e5467141ab839616cc0d5429f853e064c6d6429f89da498a125c5bd04950a76593822e84ab0954112427f836201d2132c27f096d007e16984d1099e0a741a78265003e0a7c07189932056040439986e90e3d0a7e13280e314350a7626884cf053a133c24c84d1069e014c33e87af0f5a1d9c34483352396288460f91c8853b0d3c14f829d00a50a7e4c789fd1236114c27c429d893218748d2429587fe04e4022426b84fe09bc7968660816f02dc00140e1a4b201ec17a80e109920592019c4c704d5002e005803280eb002c03a40f5801603d2149c00b16c50a0e005892284f3002c739427380163192136c00b17e1099e0058c3084cb002c4aa42518016373a124c00b0e89090e0058be6847f002c581423d801646f211cc00b188508de0058a74846b002c4354231801623fa117c00b145d089e005886e844b002c4d34223801624c2106c00b157107e60058a7c83e7002c4da41ed8016276a0f3c00b1481077e0058ada83b7002c54541d180162a0a0e2c00b06ed070e005896a8367002c54941af801626ba0cdc00b12e1061e0058ab0830b002c485418180162aaa0b0c00b12f90516005862a82232f5c8598446809f013c111839f06ae10242058023859e008a04ec09d0596089a086c00b14d5042e0058a5e820b002c54340e5a67a3aec25940e39a2e187422980e30c620d7416187852471038e0718f491a2e0394268835d020a26fc7ff879b1c420e4c4d9410594ba18fc161835d1979039668b82c306ba114c30e80e5138a18dc67c85fe81cb345c380909281c7345c1ae84530c3a3ffc3d080e317060d747ff87a50d1a26b498189b281c7345c1ae8fff0f42114c24a81ec819707cc0f38b7480f705a40b68b5100f5032677c903509e503168ba914f09e502e611b82568163002c3948a8a8157002c23a40a98eca035a029c00b0831012e0058a508057002c1774015800e04ba005c015237202ac00591b9009600544af400ba372002a00fc9bb1401002e00a80a9003e0314580800b12d200ac4b19305053e3c4c4a3402b92d21154777873b0e461cf4724870f0cee186474b83b3262248a4416832910021a5c28d400b9602002c3d583091e3205144a2401f818a007c00a80b100a6212413c401f8152031400f801512c61cd44ad401f8152031421c8595002a007c5e88968803f00542ce802b12ca2a3c4ad836f003e083c4a440a98152002c7a480c506e62b445338db90172298a062c01523722562015cff5005502e63cf873d0e1e0ecc4619310816300544b340ab9fea237a054c00b002a2582050c2e708d1012e025801500164c148dc83f112cd012e00a800b01423d24025859909aa464c7a5895d12b6256498a8962809700548dc804b12cd028600a800b237225844ad896912b2210402940919fa2294a029c01512d9007e2d8882e802b007c00a809100a6187c7fa800b260a) (ReplayFast.packedGroup 6 0x16c79b804302a23622021c21906d60bd46ed821b00b63cdc1698229065a34d41b186ff0d461bf43558043235a01a48a88103011901a669a83f31a1e02d458280d51611016e17a82d304520cb41b580691a6a0d8c37f86a30dae010c8d68147058e48cc10c8ddb04360e1c02d814f02aa06e404982630fc602341e8828b02fe343c03b82a2811b2d14046811e81270bd41b58219056d01a61b582f50432376c1cc836b05ea08646ed91ad06de049c034826880870bd48d682c706ca08641b58ddb05a6086c19682290fc60e640818093073e02e469a83630df61ae4021818f24ca4974076418f826e329c605914322ea13845a2818e81270bd48d6836b06ca0554665833d03fe42e489f809285f70c2c0528047081d023e120836b06160864799860520ee041c10d8fa3032a498c954806507460f4c0118381011d00de764803685eb0c9400f8d1e85bb28b49988a5c852709fc69a4055a1061e84391805481730dc405c429180ea34d210bc1c502d9075e0e983e913c106be195828c82ef329c61d81771a7d038e26584d101c5066e20381e682c326144ee8787139d03d62c282170ef61a2499e40ad881e02b41d240e386de0e5a040c10300490126269800906f2012403684d10102042c4e7899b148a34346d84081803e0c5c013865d0c1201b4040822500964b040f64081803e01b418b80270cba18242c2808101c62574960894881c70b0417a89cd139618fc5fd40819282234440989968093007c33b84d10092020400f824d062e038c07a8f7908aa08dc384804a81eb07cc4cf81af07264c4439d82dd1799038e0b0819b1e323c0c2864081803e134433b80490215007e00f8bc901ea0bea00fc44503ae133c00f80810056038a0ebc44503ae038c26a808083af1124222838f12262b241498bb123961e8c38b8fbf052103d622284d317920a4c564829101ea075a224c44509aa11140048ac90526185442782911ec62ec2071c2931a2e038c60f4445888a424c14989a50716185481e859117611116222909305220a4c345827f86b209fa222d09305262f2422e8f76833b01b4186409b833a026a036c5c700d90ac6158809a813b027404d428f851e026a15cc2b9013509ae135809a8497092c04d426584ca026a012c0250135041e083809a8847108c04d42ab8556026a00ac0150135110e24e809a801f003c04d4037806e026a13dc27b013500a6014809a80b3016404d411b8236026a220c5490135011e023809a83e307c404d443988be026a21bcc5f013510d6230809a837706ec04d412f825e026a144c2890135078e2e381e28837106c04d41a18342026a219c4330135109e681809a8033006404d441fa566026a024c04901351066671809a8113022404d43cf879e026a05dc0bb0135105e2e38c8c881f2e0404d440da0ea026a0f2c1e501350ff65f1809a87f7113c04d43f5a536026a1f7c57901350ed61da809a87db20d404d43e9a502026a165c2cb01350f963e5809a87c3188c04d42ed85da026a1eed1b701350f56225809a87a3171c88743cd8eb6026a1e4d31701350f1e285809a805f00bc04d40118022026a1e2c3cd013509be137809a8787206c04d43a5a1e2026a1cfc6af01350936126809a873b141404d4381a546026a1bbd2ab01350dd6698809a86e71f2404d436fa346026a105c20b01350db686c809a86b7434c04d4357a1ee026a1aacec501350d4e749809a869b3a7404d43499d62026a1a3ceb701350d16732809a8683153c04d433f8a96026a19dc54501350ce62a1809a866b150404d43338bca026a197c5e101350cae2ef809a8653177404d43218bb6026a18ec5d901350c662df809a861b16f404d430b8b36026a184c59701350c162aa809a8577171c15d42a98552026a181c44301350abe157809a85b3110404d42ad8bce026a0e9c5ef0135007e0e9801f1a2d074e2688399055903d61498bb10b2203d48498e0f052103d65d880f500da0d641498dc10e260a440e98fbf05b2244c1c785ae85f70a4c04082fb12d2182c5d88efd05250bee14986171dfa2ec216cc29306c223f418c825481eb0a4c07a835d183d0b365be8d5280470b34011406d80da026c22282d8857b079c8658104819f04fc15e4079819e01e20d5c07503550a56265886683eb0d9c0fa4207840e0a52177c409086d0af66dd83390ad2292a0f1c1e30579074e0e981c285cf344c0ed42e58942042a152c3c90219048609082a483a31a44800409b83a20bec04d82e5150a404c1ca8d3e85cb0bbc26a8a4c813728f404d892d03a20b9c30a8a2b1e021b3c3d1879b0f4a296c38b8d750d1a052c7c982e51509026e51e82e703a218542dc809b14563bac78042fb94b61b3c51542ef85ce074430a8a2b1e021e8439684b313450b9e1778a8505ce18dc17d81d11eee296a17dc2ef05f62a140e88615036209041ac88fb0b2646844d142fb93ae0bbc54282e70c6e0bbc542838503a219f43d6868916350b9e1738a4c85df0bbc52d84d114cd0bbe1738a4d03a2185417792c113450be682c823a85eb04fc2b7835d058615a42b3833b0df21302173c2e714ce07444d184cf14b61e1c54242ef94ce01b44eb42e789a6299a172c38f009d0b6e3f8823308a2360216bc53f1ede47445c98f6521be14e216ac84f1e910b468278104859f35648628d628593)) (q (ReplayFast.packedGroup 6 0x21403c809522664524040806b08720f8c62940798eee01e40bd408189a600241c8839d0106138418684ef079e02140378081087242848a4830f17561ddc0bd8b870c8a0b42042cd5d00f234aa041cb2500f22cc2040cd251a9601e621e849705a1008e00180090046452426990370dc2000c27780090722103c0c984ed00ee0644011830f061a0f3c00f8afb02a63edc17e804904a23442020c13f00ae08f2011c0030322064c276807709de074c011833b06720112011c4ef03a6134c294801f0a8e2f04054843c8007000c011816520b2113201ec16517c20cbc59c402389a644ac3388003803e00f40aa800309e62d5c14a81570a2a020c1b683f509a64504011926102360b641e680ab01f22d4403d8045173608242a3843d17820ad406b403d803e2d5c269800309e64504011926102360a5409e800906f20c34020800123de05ac184835916a2181c1c882bf04c600f409583370dee393439f87a70f3e19b408540418196075c1f482168047002400f800309e62d5c14a840d0106008c049916680670d740d540238012007c186800309e60cac8f78b57052a1034041814d01be00040b68b57052a026a001c003004600cc0b684d3003e2d5c2759121061a219c0208435038a000482f93090ec1010663981c5065e00048f74003804600cc0b6800309a6007c5ab912d09d604f418683ef03a60ab4065830923aa2d44000830d055a0c24930835900120de42698607057e04dc01ec9c914420cdc22981b30dea1bcc72487850c2a0602019c0030046007c0ac816b00024164004815909d6134c890803307b601241c88473081e0942019d059003e0564269843504a2320a001c023003e0c34221800302da05ac460865103ad000e2698b51088612b4275801f15f62d5c004830d038a00040018b7f072201f404e81a0804713ac00f8afb0012134c186813302aa055c06f85152612021401180fb00f6000432d80bb0721008e00f8afb02aa00240ab851516ae0c348b2830923aa0c2c27580df26122bdc2699121225a2d3c09984e100460ff47db9261123a1df425a807b07b2023444a8563160e1aea011c13309a60bb425a401f89a20c34342803d0046414c00f8153029e00cc2658291061a0bf41c8824506120f2a011c03d003e054c0a780330046010458c8dc523ba0d34126801103a6428403a8d26808300f400f8153229a053c01984d500820d3469a807500220c0403c854700a610f416a82bf01ae185428c40798102309a020c03d061a0a5c1ee403d8066007c26584c909aa05240208079069a093401e809b838a024e1b7839080f3008c00f80ed09aa01e4376901e80f3007c01182f701d9010601184d5003e010403c80e701da45d416a927080f300cc14840418066135400f84c9099605241268291007b0004219800308fe36541d440338296007e04d822d006613540118e15007a3d2400f8041012640dc5c54041a06a3be4656403d81360d3470a822d065a00cc26a802309760934234866122b60cd483492c3250a428c56e82a5013e02dc59d81eb00f241648a48c5b014e02f46878123007a010403581e901b605bc0a083e70d0d02de94291ed07da133204dc30d0d0a00cc011830d0136093432e8661000202dc05f80c7109a03040d780fc818f135405b80bf0066008c04d86610cba0004182824d061a037406380c10dda43e40f040c782ce2f840e240c187ba0a9205fc0330046026c32e800100ea2b7405f40b78066008c04d86610cba000403a8add013e02dc05fc0711a6902de03a8023061a01e40348112813f0a5c0d7807881373d2426a8023155d00ce26a90c3006608b45eb8dc51c2a029407e4033804600cc7a491dd217237142238ef6806713548618023069a09341c880c1000210cc09780330cb2365423f852905de0874206809b08e2031c09b8a21013e26ac5468c6d1545027e24a87768137008c26a834d072203040008659006609346ca843308fe0bbc10e840d06de04bc86180bf01c2087404d8be5013e058c05b81cf05e6069a070c6a70eed02fe18f90c31c7a3bdc0708267017e08ea060d0c302222f5c2078dc504d604c4060411f89860a1c266407989aa008c03c8092822732140e28c7307b901e677b80fd0dda01e4861826f0cc102ee0d0832f0111024e26a8023109e328a011c30d09aa12bc1a68dad20860354011809303a6044c2648f0520fe02ec0d181a0822713546d684af2086024c0e9826502660bb4608834d01aa008c23b840f071e498c06081fb1a0a02ea060c075038a0be40b14093861a1354257834d1b5a410c06a8023071e498c13e80c1065e09bc32881e510e604cc205809281831354257824d1b5a498c92e9043069a0354011838f081e11dc61a9149050209f412982ef0226304485980c11099044e210865b000201d40e281c70476069c0cb40d5866a0d1c1ad81d306161e42011c4d51b5a12bc0529043049a4974931834d04a60bbc011826503a604b432880d507220c8c07e40d5899203f2011c30d09aa12bc6d6834d186a0acc18582ad0722109c20584c7004641fa065c0b9038a230205ccc73188205b205ac1c50e31024e0b28be123d101a62ba80c300d1023606581d502250206000837280ef0644137811a80d33b341f6405b83ce10bc117404385ea46b4021806d0101010e17a91ad0436) (ReplayFast.packedGroup 6 0x2894036800280d301a402e8a31144601b400f406989c2247c02e8069146223b4036819d06d6010c10c830b020e0d344ca837900d60a6c06882ad06b614a45148277143d01ae1ea92cf07d101a666a8a1e80bb08bc035805d178a247c034900080bb01ac02e822f043e23b44ca90090f5a1a246c7895924b63cbc2188a2280d701ac02e867700e201e6154836b06de418c10c81070086106417d83c704f501c633b805d048208bc5a9813d1446074448f406b80d60e2c4ca406b845e185402e8c9708760d640d88a2280bb26544e4822f00ba1c044ac405d80ba2652034c7ad0d12420a02ec9c908ce0dfc1628639045e28b4949861511da4b341f28fdb144d016610a830b055209640dc8f81020e0eec02c81d9072a0dda02cc001078a0cd4193865e80a3450c11f8d3a809f00040508606808f09c400f403d87860cd41e0847d0cb100ee206811a806b06440c9804300ee014413784f1055e074a00dc049099e011c00d8e1d0101006e267801b008e44ac01d83cd006a000c01e8173016a01360458396807b011c2678a95099644ac01d83cd09e6006c01e800309c202d4114836f01c6203c0268516808f00d400d8853000603f407180ab099209a201dc035099e13ac01d80470ec1013668a81211a1e0ca405c40358092133c02684eb00762d6c01a80471e0a2132026c04900d2006c06280c906de020c055403580924164267803b19fe2d6c1768f0524ae011200dc4cf00ba00d4275803b19fe2d6c00d804700b206c2023c12d096a03a41ff83ee803713ac267806900e23c14051831906ea013c00d830922920a2c896852707c100d602e8047007a133c279828300d645d4026803500f101ae02e850f099e44ac01e804700ba13cc1418e1d10be01342668035008614aa02cc51d030d00d602e803b1a7e13cc08d81af0069011e02e80850076046c02c832b063a011c06c92e1089900ee02e8ca7099e138427584ad00d601a407481771876452408a83c903a64974147803a810b00f42678089034a0212045c3950689022624c87a10f3635d471b929d147628fc20f8a32810b43346bd8a1f1442125c76f87af083e1cb460340798096079c0828edf0f5e1cb420f8239143901c62678b5b014900f6001803d00e209041d28397069e34fa038c07100920214001803d045a01e454484cf0112448454a8395018a3c741ef81791ea902260388049010a000c1168089018a1b4a044c03d0092021427580af03a502160388083845a000c0408395166d020611684cf000644ac0b29059072a05ca03cc001099e000c08d84ed18d20e540bb4071807a02ac0a5804f00e2046c27684eb089a45240e940718006424a01ec07100ba01e419780c3007a42043b0403d865e030c0c3832107fe13ac2678003096a02040998089099600f203cc4cf0a52000c04180788077343c6538d631a3e30ec6a781ef00761d4a041cd0f099e01c489e84eb00ba000c2708641066a42041b48ca71ac6347c8348c0b05e2290c518842b0821020625a8b5b025a0294289885280e314a402e84cf000613cc2148333065601c403cc1db14a628c43d48a8880e3133c001834901220b3a035c761203e113202ec05d0296133c02e91e1229e13441ca869c80bb13b402e806b00e10176276805d00e301e4038829280f313441168fe900df3a3469f405d89da047c1fc8bb5023e0edc1fc84cf1eca019c032804909da13bc02e81b11a6a01d425391f503c6343c12785cf059a11ec21e405d80ce01840ae815f169a0aec926826306e2167c123910901862f7c6b18c63166a2eb468f8cd70116416a024c4ed09de0164024805d0362010c0c9819102ba388c08f806b07f2074c8bc83ce80d73df47c784cc80bb012402e84ef099e13440c98191076a0f3c0e983ef06322f0c1428e7702f9017602e815b099e012408f84ed09de01642708137144201ac24b8a2c80d735346308b3300de357a02ec049023e03aa024c14b029e13b4711804902a6053c27684ef00b201740358307077e0d040e98b0b015501ae03383b70156054c7d48c2680bb133c8f0914f01c61a72024c15109de01241dc83f9077a0184032843703a60f3c0cb815322f206d42204049829e03aa01ac343089900ae09f84570c620b1408b810106fa4404371872b0625008e00b8023005200d401581e70b82489c39d9297009500ae0118029005600d409f80170092017424b81df0a5e09b202ec06d004e31845ab80c507ae2ea46ab841d1abe13bc70e9270805700ac01a4049862207ca01ac10b005300a40368bc08047134c011802b9e920af4014c13f1b31008e0858a35002e183c26987ab26023d2200bca5d020a16144148a3e8007134c001802b00460094024801700d600a432a865717ae04e485984eb006a074a00bc0030046134c021805d00f211dc06e8e1d021e13cc0b2801722cd01e60128325009213ea02ec02b09a60c340528bc317ee029c030805f00ba006c237841a80d731f40358b871e3e04241068c4a80d705c40ba8c4b1c3a304a011c009000600ac269830d0322064c81b903509da13bc03b83cf00860ae4011807900920c945c5806b17a901e61b380ee80d705141438322804700ac81a9037029e3cbc02483251715000e001819309a6008c14f8077029e05740ad912b03220024270830d07220e7404184ef079e))) (q (q (ReplayFast.packedGroup 6 0x934410803b069a007c00e80110166351200ec0050006005413389d1000a0d341bc80cf000a000c01f8015800a007c02d801d049a01a41448821002a34649478829027e272a00ac005000200ec1268d35002a001c18a806100be013c71e83a11c450076002805b049a1854034834d06f2007401c803300ba272a00ec005049a007c33b8289003a01c447986ef133500ce01980ce8073001400f803900e101a6002805b00760d34126801f0046004400986cf05c9004601280110465016e002805b00d601a417a8367241a0b1c009807f001e10b408c8ba080d3001400187ab0c1601a4035405b80b601ae002801f00da28d202dc06b00b501c6002801f139d01b6367801280d7001430580030f5601a67b1801280bb20c44e9405b800a007c52e8005003e276409f82dc80af043408e804a80a306c40144047800a007c08540419a32042a01fc01f14a900ee0028003003e136201cc10b0f9e257a01bc137002500d60c9807680571d740854029800a136400184de804f00ec2794023800a010c0118003003200d410c800506d6041c10d810f05f601e41cc88528047010c10c800506d6041c18584db08460c341a6824d002601ac068835705d6008c290808e8047010c26d8005061a108c10c836b020e01ac068830b06ae0934175821b00463a0406e8e228047008c799804309b60014186842304320dac083806b01a20c2c1ab824b069a035426c8ecb10ce0e9c6f140238086136c002830d04320dac083806b01a20c2c1ab824b006e0d34301834b1c7203f200bc3050956046a006c55106a5002e3aa8fc6801309fc3ae400580560024005800514aa4cf43d187690e1e1e6c009803f00da273c2c28a350b5603d46d085cd25964b1403992948013004c00589350045001601f800b0056010401380230052005c0098615000a28d45f48a590806088452b83b3214e097c294906d1a1900160058615007e00ac0368041004e008c014801700120de40098585080a04fc0068033000219740028cb1146500167f187410d6e1cf438b870f0b0a101409f800d06b2399c59585ab085e03cc04b8eed04564b443a383ad007202648ab8213010e1a8403d8703000a06241cd80ff0305008e01f806d0056004c09589cf17da272a00bc0410056004c0058017126a291200bc047002e169c01f8041004e004c00585850c76008c0158013146a100c63f818b0a522ed452b40238c2a101409f802323cd011e2d3803f00da0104015801300161614217841717d228cc09f84050c2a479c31d8023801a0cc49034017805600fc03680130016005c011841709190106269803f8026002c367800b0b0a420c0158a610f3635d401f802b87e2004c00584cf09a2010497b802a8083004c0058041099e185496985d31331010626884cf148601041ac827f036202c40058a970352480c53b404180161854521866d04be1e8c1d9871714ee08ac1e080911ede424a015ca431c0628ca005c1e70016076c023804b0026016c201802b213a07e2015c05b0016076c023804b0c6e079c0098403071a088c02885a90056170c020828305ae26dc11b81ad07610106020810b00b6002c0ed8047009618dc0f3801308060e3411185c30b52090402b81ed136e1ec43d787170dca08ac1e082251382149a028c0410216079c00581db008e012c31b802b045a07b41d787b11d1e1c5c02882310026016c201822b071a0f0412182231eda06f42948ddf046d0146020810b0016076c023804b0c6e079c11681ed075e1ec410780130e2e079c00581db008e16a4015840304564a341e082431ede08da023c0470462002c0ed85a9044a36dc3d68e0d1b16014408586bd03da0174015819b05b5017611281c305820144085800b03b616a46db87af0c721d22028c00b03b616a41128db700ba133c034839500a101a63d884cf021a1ecc34687170296004c11f914303ce0a6462e81711b3d0176005828303b5011e00581db0082042c267810d002608fc2c3804700af0de45598278808f002c0ed82290b5200ac11a82271b962834274825b0f62124c1f5849f031a14a43b486590bae180c00086d9250a070c03a82a703d9010600581db0b52004c3cf873f0f6636dc112402b8056002e33b806d001500ae082802b021a076c0f38841002500ae08281db257600ac02587ad1c1a133c139810a8057076c0828aa1044900761288263097600741a68379019e04ac009400b83b6002c086800b2286002c01580470082009c6af8495009500ae085804100960894009840503da0df4015400b8012010402b8013044a04ac1bc84d1001500ae31f810100560172005c04b0016042c31f802b080a017608b81050be6131202bc4d10026161c164404189a6010411181ed021a004c2c3842503cd010600984d503ce16ac2019143047e171402b8587021638ec020873d0e1e10541d580130806042c71d873d18b218bc9658b5d046e33141184013802608ba02cc37100b1004e009805d146201a4511899509a2289407284d5144101a6009858500d2272409f928e8027017451880691392007c5118071123e004c4ca407180ba28c403489c9003e288c1af88ed00e20a24516407180ba28c400f8a2300d227241af88ed06de100471d873f0f4a0aa424d8f8706b20a7484a8a2680d301740348e15146101a602e80691462) (ReplayFast.packedGroup 6 0x2a008c201008a081c07c8300801b001c00281d30012002c1ac820109e606440c98125006e000e00280070012000c00c800d045a00a2006c005000e000c00c800b06b2002402e80e7000a001c00c905910a601240144003801201ac029800d00060024035800d178201b403880530026002c12e9330801700240fb801300221644006800b003a29744098a3e803b004400680130a6e004430580130b220034335879b1aea007403f827516e1007624d8011801a042c041800b8026002400580470cda1e6c6d4801d045a013c008803d1c8e017a00ec0730017007400480130016007c0f687390215007e002800703ea00940c982b0803b004c0058b71000a001c005801d003224543368bb7148900761c589151335002e003800500120064116800b139a07b44e5866d0f3635d403c9254801700140038009002200641c2801d03e2007c0058a331b62265a005c007000a002c647801918e2084c10787bf11e20b8c47b401f991e012c0f3823124aa100c2da820f1af90076002800700320074112804b03ce0664118401d800a001c00c8591003a265c50b8a32803b0e0c84f8c7080230014116837101020042004c005000e002c004801f0356252401f801b0e72257a004c0050016001c00481c3007e006c4af838912b50026005803f0386002400982a104a90056037805b07bd0046037805b1a450036002801b000d002e003800d0016011c0268031099e01fc00985911051002e0038005001a004400580150036291200ad2770095002e003800d002218b4267800b0216079c94e87ad1c1a09ca005c007099e0034008862d002a28d42da800b0a02273a005c0070b6a0b4c2678641001618b4308804311e6164c2f84015801a49dc008c007002200545278105147e133c52e8e110025005600280070032012c5198013003638445224011800a001c026801900b10036003800508f2006c0144007800a0054003814b09960034055836f0109003600a80070296018c22c807700f234fa003c03900c6005422c8069000e00040a1807721c62cda003c0050072018c0088033002a003469a800706aa004c33687a30e1e0074015803a803b004c00880330cda1e94346879b1aea1e8c38b870f0b2200e40168f9320022482006c01300ea007400f800c807710fc4ad401d8c2a3c043d2868d0f3635d43d1871700ea007c00e803b06c23e4c4ad4069800a00540318039010e06546e2926300ca04a433081dd066a3b2c0344087800a005414b80cd07da01a2042c06f00b634fa019c0330029015e0028661027609ba019c005002600e401981c3008e00440f384330b6a10b420181f90c6a015c22c822d00ee08940f68fd3071a1ec411192cb083208c2019c039006608a4042800d046d021601980110026277c0f340338462001418582d3008e090403a81ed058616dc111840f015a10641b7828d08120a540194083820a011c5dc81e6805f245422a8d8305a10036002833f0c4200bc184800d0cb6067c174911b037d01ae00282c7004a0d9c081806a80470b1c9428022807700c401d803f13be00f2001c00302c1020600182aa80ff000c530407b800602c203cc0031d1901de001826880e7000c173407180061172037c003069d01b6001909280d7000c1a840698006454a031c00309b9017e00189a880bb000c1ca405b80060e5a02cc0031511013e00189dc809b000c52940478006076a01fc00312d900f600189008077000c53b40398006005417a822d072a01ba019c003000a01340b940318006290a015c02b002600446c787a50d1a1e6c6ba87a30e2e0d842c98617006246847c989968063000c0158d8f0f461c3c2c99093005b000c0088013000a290c8ae83ab06a64ab453b402b8c2e0044015801d002500ae00980110c2e00ac0018005055500ae00e801f8482008a00ec00311de098448040119e92004400182df0006043400f89610c2e29b400e8f49005a00ac1208bc5054a00c470c8a64805b000c5368639133900ae001801f12c227441618249021a185c18d8a6c803f000c00e925b13a229b408680051e92007c4ce805911ea391c72687b51fa628da00fc003148e114c5368637021a18547a4801d24b627440008005133a0b147ea8a650e6200f200ec003124e29b400a801d045a27444ce8211003e1e2c51b401f802a007411682e114d2267449380050392072c1a38a64803b000c5368927021a258400e89d1005a201a00ec00312c200545368927021a09048cf88f4802b000c26d40118c8213645348011021a005400f80230166007200fc249003b245452a4015802a295422a85fb13a1005601187f10466114409e8a550c2a23d477d84be8023000c536400b821600ac6868043139d000e001800b0022005408240038006004402340038022079c00280030f56007439b8012801700441128011000a007c0058033049a0d341c7810b046208dc0f382230726101c33c40338022001400f810b001600140018011020a1eac22a80130f3e38a478c873b009608dc18481b70f7a070a005c01100a6001400f80110216004400281ed058a0934001813f006609447f7843308aa018c39d820f00160612019c13f058a00141a683790399007600880050006043200ac005003e0072008c0050006007c00a8f490022007601182888023001400180151e92)) (q (ReplayFast.packedGroup 4 0x2c1ac80090022005c07c82cb002613cc7b98307006a0814035801505a1004e002800700020044004800b06b2003400b80f90596004c00c80510109004e249800900160d64000800d0022005c0788003002604dc1d58d63166a104c035805500a5005e0038b0b060e2302008c00300260044002800700c20194006800122f20f3c03380170016002427980490036053c0358c6300f6007409f802f03d9006e004800d0002002c1ac830f184d00461fb8136801b0014005835900060e7c00480230109000600280070006002c1ac8009001a0b6400082570372082c183864e80030014003800b06b20024006800f0006004c008801b003a1e7c39d8723000205b427880348003001c00282d900120c0c19380190852004c00080f101f21fe4022826f026a06ec08d84931491006e002800705b20c0c1938019009205b4275912b00ad0046002800700360014005835900120034007807b002600740298e110a8d0036002800b06b2000c1fd83f5001200341638011161a3072008c005002600041e48d95026d0036002800700160d6400183fb07ea074c1f680090402003400c8017051e0f24183802701ee0bfc0e0907f00424884231400d800a001c0e9800900160d641008003001a0bb418380250022034c0b4807d0a2a133c5ad401d8082) (ReplayFast.packedGroup 1 0x7000a0034000800300160d64004801106060b6465f800f002e03e41bd820b0596080c0fe8421183a01bc02d8b2880230014003800d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26455 : (runProg 6 (evenMask 217) (s26455,get4 s26455 0) p26455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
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
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 63] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h46 h47 h64 h78 h79 h91 h96 h102 h103 h106 h110 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R (R (R (R Z6697 u46 46) u64 64) u110 110) u128 128)
  have u113 := (R (R (R (R Z6698 u46 46) u64 64) u110 110) u128 128)
  have u61 := (R (R (R (R Z6699 u46 46) u64 64) u110 110) u128 128)
  have u125 := (R (R (R (R Z6700 u46 46) u64 64) u110 110) u128 128)
  have u111 := (R (R (R (R (R Z7850 u46 46) u47 47) u64 64) u110 110) u128 128)
  have good : Claims4 f s26455 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4299,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1012 68),Z5558,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1871,Z7216,Z1871,Z1871⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z214 65),(R Z4492 u102 102),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1160,(R (R Z5647 u32 32) u96 96),Z1160,Z1160⟩,⟨Z2213,(R (R Z7443 u64 64) u128 128),Z2213,Z2213⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨(R u15 Z512 15),(R (R Z5126 u32 32) u96 96),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1337,Z6734,Z1337,Z1337⟩,⟨Z2598,(R (R Z7642 u64 64) u128 128),Z2598,Z2598⟩,Z3613⟩,⟨⟨(R u15 Z722 15),Z5414,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u15 Z1567 15),(R (R Z6981 u64 64) u128 128),(R u15 Z1567 15),(R u15 Z1567 15)⟩,Z2753,Z3833⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4362 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),(R (R (R Z5589 u32 32) u96 96) u102 102),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1998 u47 47),(R (R Z7264 u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z328 u79 79),Z4592,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1198,(R Z5687 u102 102),Z1198,Z1198⟩,⟨(R u42 Z2256 42),(R (R Z7479 u46 46) u110 110),(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3375⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1436,Z6831,Z1436,Z1436⟩,⟨(R (R Z2661 u113 113) u123 123),(R (R Z7732 u64 64) u128 128),(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩,Z3707⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),(R (R Z7023 u46 46) u110 110),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2788 117),Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4433 u32 32) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1105,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1105,Z1105⟩,⟨Z2073,Z7298,Z2073,Z2073⟩,Z3052⟩,⟨⟨(R u68 Z365 68),Z4658,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1239 57),(R Z5722 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R Z7521 u64 64) u128 128),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3489⟩,⟨⟨(R Z624 u14 14),(R (R (R Z5314 u32 32) u91 91) u96 96),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1475,(R (R Z6900 u64 64) u128 128),Z1475,Z1475⟩,⟨Z2697,(R (R Z7796 u64 64) u128 128),Z2697,Z2697⟩,Z3741⟩,⟨⟨Z913,(R Z5504 u91 91),Z913,Z913⟩,⟨Z1765,Z7071,Z1765,Z1765⟩,(R u117 Z2843 117),(R (R Z4140 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4455 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1128,(R (R Z5631 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u121 Z2128 121),(R (R Z7391 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1310,Z5826,Z1310,Z1310⟩,⟨Z2454,(R (R Z7577 u64 64) u128 128),Z2454,Z2454⟩,Z3572⟩,⟨⟨(R u78 Z695 78),(R (R Z5345 u32 32) u96 96),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1518,(R (R Z6931 u64 64) u128 128),Z1518,Z1518⟩,⟨Z2717,(R (R Z7838 u46 46) u110 110),Z2717,Z2717⟩,Z3787⟩,⟨⟨(R u4 Z973 4),(R Z5525 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1828 4),Z7173,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2898,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4317 u32 32) u91 91) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,Z5564,Z1018,Z1018⟩,⟨(R u117 Z1914 117),Z7229,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2946⟩,⟨⟨(R Z249 u14 14),(R Z4508 u102 102),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1169,(R (R Z5651 u32 32) u96 96),Z1169,Z1169⟩,⟨(R u111 Z2220 111),(R (R Z7457 u46 46) u110 110),(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3331⟩,⟨⟨(R Z541 u79 79),Z5165,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1342,(R (R Z6763 u64 64) u128 128),Z1342,Z1342⟩,⟨(R Z2607 u113 113),(R (R Z7666 u64 64) u128 128),(R Z2607 u113 113),(R Z2607 u113 113)⟩,Z3645⟩,⟨⟨Z758,(R Z5423 u91 91),Z758,Z758⟩,⟨Z1571,Z6990,Z1571,Z1571⟩,(R u53 Z2757 53),Z3840⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4374 u102 102),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1076,(R (R (R Z5593 u32 32) u96 96) u102 102),Z1076,Z1076⟩,⟨Z2030,(R (R Z7274 u46 46) u110 110),Z2030,Z2030⟩,(R u121 Z2981 121)⟩,⟨⟨Z334,Z4612,Z334,Z334⟩,⟨Z1212,(R Z5695 u102 102),Z1212,Z1212⟩,⟨Z2278,(R (R Z7488 u64 64) u128 128),Z2278,Z2278⟩,Z3413⟩,⟨⟨(R u68 Z577 68),(R (R Z5241 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z6855 u64 64) u128 128),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2666,(R (R Z7753 u64 64) u128 128),Z2666,Z2666⟩,Z3716⟩,⟨⟨Z864,(R (R (R Z5442 u32 32) u91 91) u96 96),Z864,Z864⟩,⟨(R Z1706 u113 113),(R (R Z7030 u64 64) u128 128),(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R u53 Z2808 53),Z3880⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4438 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1114,(R (R Z5619 u32 32) u96 96),Z1114,Z1114⟩,⟨(R (R Z2079 u102 102) u103 103),(R (R Z7342 u64 64) u128 128),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u68 Z372 68),Z4684,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),(R Z5730 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 Z2334 111),(R (R Z7538 u64 64) u128 128),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3531⟩,⟨⟨(R u78 Z634 78),(R (R Z5327 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1481,Z6907,Z1481,Z1481⟩,⟨Z2701,(R (R Z7807 u64 64) u128 128),Z2701,Z2701⟩,Z3760⟩,⟨⟨Z917,(R (R (R Z5509 u32 32) u96 96) u102 102),Z917,Z917⟩,⟨Z1788,Z7083,Z1788,Z1788⟩,Z2865,Z4162⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4460 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1134,(R (R Z5635 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u42 Z2145 42),Z7401,(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R (R (R Z3181 u46 46) u61 61) u64 64)⟩,⟨⟨(R u65 Z428 65),Z5107,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1316,Z5837,Z1316,Z1316⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z7587 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3579⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5349 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1533,Z6938,Z1533,Z1533⟩,⟨(R u53 Z2725 53),(R (R Z7848 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3800⟩,⟨⟨(R u4 Z982 4),(R Z5530 u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1837 4),(R (R Z7184 u46 46) u110 110),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R Z2907 u128 128),Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4324 u91 91) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1038 53),Z5573,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1937,Z7243,Z1937,Z1937⟩,(R u57 Z2950 57)⟩,⟨⟨(R u78 Z268 78),(R Z4522 u103 103),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1177,(R (R Z5660 u102 102) u103 103),Z1177,Z1177⟩,⟨(R Z2239 u123 123),(R (R Z7464 u46 46) u110 110),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3341⟩,⟨⟨Z546,(R Z5208 u91 91),Z546,Z546⟩,⟨Z1363,(R (R Z6792 u64 64) u128 128),Z1363,Z1363⟩,⟨(R Z2611 u113 113),(R (R Z7693 u46 46) u110 110),(R Z2611 u113 113),(R Z2611 u113 113)⟩,Z3677⟩,⟨⟨(R u78 Z797 78),(R Z5429 u91 91),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z7003,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,(R u53 Z2761 53),Z3859⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4406,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1087,(R (R (R Z5597 u32 32) u96 96) u102 102),Z1087,Z1087⟩,⟨Z2034,Z7281,Z2034,Z2034⟩,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z341 4),Z4628,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1224,(R Z5700 u102 102),Z1224,Z1224⟩,⟨(R Z2290 u106 106),(R (R Z7500 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3422⟩,⟨⟨(R u68 Z586 68),(R (R Z5245 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1452,(R (R Z6874 u46 46) u110 110),Z1452,Z1452⟩,⟨Z2674,(R (R Z7762 u64 64) u128 128),Z2674,Z2674⟩,Z3722⟩,⟨⟨Z888,(R (R Z5460 u91 91) u103 103),Z888,Z888⟩,⟨(R u42 Z1726 42),Z7037,(R u42 Z1726 42),(R u42 Z1726 42)⟩,(R u53 Z2818 53),Z3884⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4445 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1118,(R (R Z5623 u32 32) u96 96),Z1118,Z1118⟩,⟨Z2083,(R (R Z7369 u64 64) u128 128),Z2083,Z2083⟩,Z3092⟩,⟨⟨(R u68 Z379 68),Z4703,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1282 u91 91),(R Z5749 u103 103),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u111 Z2430 111),(R (R Z7551 u64 64) u128 128),(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3540⟩,⟨⟨(R u78 Z680 78),Z5333,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1496 u125 125),Z6911,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2706,(R (R Z7817 u64 64) u128 128),Z2706,Z2706⟩,Z3775⟩,⟨⟨Z950,(R (R Z5514 u32 32) u96 96),Z950,Z950⟩,⟨(R Z1813 u103 103),Z7098,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z2880 u64 64),Z4185⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4464 u32 32) u96 96),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1146,(R (R Z5639 u32 32) u96 96),Z1146,Z1146⟩,⟨(R (R u42 Z2158 42) u46 46),Z7425,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z440,(R (R Z5118 u32 32) u96 96),Z440,Z440⟩,⟨Z1322,Z5862,Z1322,Z1322⟩,⟨Z2498,(R (R Z7604 u64 64) u128 128),Z2498,Z2498⟩,Z3591⟩,⟨⟨(R u15 Z707 15),(R Z5361 u102 102),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u78 Z1543 78),(R (R Z6945 u64 64) u128 128),(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R (R u53 (R Z2736 u49 49) 53) u61 61),Z3806⟩,⟨⟨(R u4 Z989 4),(R Z5538 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),Z7192,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R Z2911 u128 128),Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4340 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1058 117),Z5584,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1949 u46 46),(R (R Z7253 u46 46) u110 110),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨(R u15 Z296 15),(R Z4536 u103 103),(R u15 Z296 15),(R u15 Z296 15)⟩,⟨Z1181,(R Z5679 u102 102),Z1181,Z1181⟩,⟨(R u42 Z2246 42),(R (R Z7473 u64 64) u128 128),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3355⟩,⟨⟨(R u4 Z555 4),(R (R Z5222 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1398,(R (R Z6805 u64 64) u128 128),Z1398,Z1398⟩,⟨(R Z2635 u49 49),(R (R Z7722 u64 64) u128 128),(R Z2635 u49 49),(R Z2635 u49 49)⟩,Z3686⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R Z7012 u46 46) u110 110),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,(R u117 Z2781 117),Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4424 u32 32) u96 96) u102 102),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1098,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1098,Z1098⟩,⟨Z2044,(R (R Z7288 u46 46) u110 110),Z2044,Z2044⟩,(R u57 Z3012 57)⟩,⟨⟨(R u4 Z351 4),Z4642,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1232 u96 96),(R Z5705 u102 102),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2294 u106 106),(R (R Z7508 u46 46) u110 110),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3470⟩,⟨⟨(R u68 Z592 68),(R Z5264 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1471 u61 61),Z6884,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2691,(R (R Z7783 u46 46) u110 110),Z2691,Z2691⟩,Z3735⟩,⟨⟨Z901,(R Z5478 u91 91),Z901,Z901⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z7052 u64 64) u128 128),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R u53 Z2822 53),(R (R Z3922 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4450 u32 32) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1124,(R (R Z5627 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u121 Z2121 121),(R (R Z7384 u46 46) u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨(R u1 Z395 1),Z4731,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1299,Z5796,Z1299,Z1299⟩,⟨(R u111 (R (R Z2449 u79 79) u103 103) 111),(R (R Z7566 u64 64) u128 128),(R u111 (R (R Z2449 u79 79) u103 103) 111),(R u111 (R (R Z2449 u79 79) u103 103) 111)⟩,Z3550⟩,⟨⟨(R u78 Z686 78),(R (R (R Z5340 u32 32) u96 96) u102 102),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1500,Z6922,Z1500,Z1500⟩,⟨Z2713,(R (R (R (R Z7829 u46 46) u64 64) u110 110) u128 128),Z2713,Z2713⟩,Z3782⟩,⟨⟨(R Z967 u91 91),(R (R Z5518 u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1818,(R (R Z7136 u64 64) u128 128),Z1818,Z1818⟩,Z2891,(R Z4206 u102 102)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4472 u102 102) u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1155,(R (R Z5643 u32 32) u96 96),Z1155,Z1155⟩,⟨Z2189,Z7434,Z2189,Z2189⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R u78 Z478 78),(R (R Z5122 u32 32) u96 96),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1329,Z6719,Z1329,Z1329⟩,⟨Z2576,(R (R (R (R Z7629 u46 46) u64 64) u110 110) u128 128),Z2576,Z2576⟩,Z3596⟩,⟨⟨(R u15 Z713 15),Z5392,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1553,Z6965,Z1553,Z1553⟩,(R u117 Z2744 117),Z3826⟩,⟨⟨(R u68 Z1004 68),Z5553,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),Z7197,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2921 57),(R (R Z4262 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4309,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1013 68),Z5560,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1874 53),Z7218,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z218 65),(R Z4494 u102 102),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1163,(R (R Z5648 u32 32) u96 96),Z1163,Z1163⟩,⟨(R Z2214 u47 47),(R (R Z7449 u46 46) u110 110),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u111 Z3257 111)⟩,⟨⟨Z517,(R Z5131 u102 102),Z517,Z517⟩,⟨Z1338,Z6740,Z1338,Z1338⟩,⟨Z2599,(R (R Z7651 u64 64) u128 128),Z2599,Z2599⟩,Z3620⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z5417,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1568,Z6982,Z1568,Z1568⟩,(R u53 Z2754 53),Z3835⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4369 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z5590 u32 32) u96 96) u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2000,Z7265,Z2000,Z2000⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4600,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1203 u32 32),(R Z5688 u102 102),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2267,(R (R Z7482 u64 64) u128 128),Z2267,Z2267⟩,Z3376⟩,⟨⟨(R u4 Z564 4),(R (R Z5238 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z6838 u64 64) u128 128),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2662 u113 113),(R (R Z7737 u46 46) u110 110),(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3710⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5439 u32 32) u91 91) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),Z7025,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2805 u102 102),Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4434 u32 32) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1107,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1107,Z1107⟩,⟨Z2076,Z7299,Z2076,Z2076⟩,Z3068⟩,⟨⟨(R u68 Z366 68),Z4668,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),(R Z5726 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7527 u46 46) u110 110),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3495⟩,⟨⟨(R u78 Z631 78),(R Z5319 u91 91),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1476,Z6901,Z1476,Z1476⟩,⟨Z2698,Z7797,Z2698,Z2698⟩,Z3756⟩,⟨⟨Z914,(R Z5505 u91 91),Z914,Z914⟩,⟨Z1771,Z7072,Z1771,Z1771⟩,(R u117 Z2845 117),(R Z4141 u102 102)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4456 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1129,(R (R Z5632 u32 32) u96 96),Z1129,Z1129⟩,⟨(R Z2131 u106 106),(R (R (R (R Z7394 u46 46) u64 64) u110 110) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3158⟩,⟨⟨(R u65 Z422 65),(R Z5094 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1311,Z5827,Z1311,Z1311⟩,⟨Z2472,Z7579,Z2472,Z2472⟩,Z3574⟩,⟨⟨(R u78 Z699 78),(R (R Z5346 u32 32) u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6934,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2718,(R (R (R (R Z7839 u46 46) u64 64) u110 110) u128 128),Z2718,Z2718⟩,Z3789⟩,⟨⟨(R u4 Z976 4),(R Z5526 u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1831 4),Z7178,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2901,Z4226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,Z5566,Z1023,Z1023⟩,⟨(R u117 Z1917 117),(R (R Z7237 u64 64) u128 128),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z250 u14 14),(R Z4510 u102 102),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1172,(R (R Z5652 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u111 Z2222 111),(R (R Z7460 u64 64) u128 128),(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3335⟩,⟨⟨(R Z543 u91 91),Z5185,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1349,Z6781,Z1349,Z1349⟩,⟨(R Z2608 u113 113),(R (R Z7674 u46 46) u110 110),(R Z2608 u113 113),(R Z2608 u113 113)⟩,Z3671⟩,⟨⟨(R u15 Z765 15),(R Z5424 u91 91),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u15 Z1572 15),(R (R Z6991 u64 64) u128 128),(R u15 Z1572 15),(R u15 Z1572 15)⟩,(R u53 Z2758 53),Z3841⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4376 u102 102),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1077,(R (R (R Z5594 u32 32) u96 96) u102 102),Z1077,Z1077⟩,⟨Z2031,Z7276,Z2031,Z2031⟩,(R Z2998 u106 106)⟩,⟨⟨(R u4 Z335 4),Z4614,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1215,(R Z5696 u102 102),Z1215,Z1215⟩,⟨Z2285,Z7490,Z2285,Z2285⟩,Z3415⟩,⟨⟨(R u68 Z580 68),(R (R Z5242 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1446 u96 96),(R (R Z6862 u64 64) u128 128),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2667,(R (R Z7755 u46 46) u110 110),Z2667,Z2667⟩,Z3718⟩,⟨⟨Z879,(R (R Z5447 u91 91) u102 102),Z879,Z879⟩,⟨Z1712,(R (R Z7032 u46 46) u110 110),Z1712,Z1712⟩,(R u53 Z2809 53),Z3881⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4440 u32 32) u96 96),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1115,(R (R Z5620 u32 32) u96 96),Z1115,Z1115⟩,⟨(R (R Z2080 u102 102) u103 103),(R (R Z7349 u46 46) u110 110),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u68 Z373 68),Z4688,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),(R Z5731 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 Z2336 111),Z7540,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3534⟩,⟨⟨(R u78 Z635 78),(R Z5328 u102 102),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1485,Z6908,Z1485,Z1485⟩,⟨Z2703,(R (R Z7808 u46 46) u110 110),Z2703,Z2703⟩,Z3761⟩,⟨⟨Z935,(R (R (R Z5510 u32 32) u96 96) u103 103),Z935,Z935⟩,⟨Z1789,Z7087,Z1789,Z1789⟩,Z2866,Z4165⟩⟩,⟨⟨⟨Z175,(R (R Z4461 u32 32) u96 96),Z175,Z175⟩,⟨Z1135,(R (R Z5636 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u42 Z2151 42),Z7403,(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R (R Z3183 u46 46) u61 61)⟩,⟨⟨(R u65 Z430 65),Z5111,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1317,Z5838,Z1317,Z1317⟩,⟨(R u111 Z2485 111),Z7597,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3585⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5350 u32 32) u96 96),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u78 Z1534 78),Z6940,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u53 Z2728 53),(R (R (R (R Z7851 u46 46) u64 64) u110 110) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3801⟩,⟨⟨(R u4 Z984 4),(R Z5533 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),(R (R Z7187 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2908,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4326 u91 91) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1041 53),Z5574,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1940,(R (R Z7244 u46 46) u110 110),Z1940,Z1940⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z277 u102 102),(R Z4524 u103 103),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1178,(R (R Z5661 u102 102) u103 103),Z1178,Z1178⟩,⟨Z2242,Z7468,Z2242,Z2242⟩,Z3351⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1364,Z6794,Z1364,Z1364⟩,⟨Z2613,(R (R Z7696 u64 64) u128 128),Z2613,Z2613⟩,Z3682⟩,⟨⟨(R u78 Z799 78),(R Z5430 u91 91),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z7005 u46 46) u110 110),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u53 Z2762 53),Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4414,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1088,Z1088⟩,⟨Z2035,(R (R Z7282 u64 64) u128 128),Z2035,Z2035⟩,(R u57 Z3003 57)⟩,⟨⟨(R u4 Z345 4),Z4630,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1229 u96 96),(R Z5701 u102 102),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2291 u106 106),Z7501,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3441⟩,⟨⟨(R u68 Z587 68),(R (R Z5246 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1453,(R (R Z6877 u64 64) u128 128),Z1453,Z1453⟩,⟨Z2677,(R (R Z7764 u46 46) u110 110),Z2677,Z2677⟩,Z3724⟩,⟨⟨Z895,(R (R Z5461 u91 91) u103 103),Z895,Z895⟩,⟨(R u42 Z1729 42),Z7038,(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u53 Z2819 53),Z3885⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4446 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1120,(R (R Z5624 u32 32) u96 96),Z1120,Z1120⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z7373 u46 46) u110 110),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,Z3093⟩,⟨⟨Z384,Z4704,Z384,Z384⟩,⟨Z1288,(R Z5752 u103 103),Z1288,Z1288⟩,⟨(R u111 Z2433 111),(R (R Z7556 u64 64) u128 128),(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3543⟩,⟨⟨(R u78 Z681 78),Z5334,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1497 u125 125),(R (R Z6913 u46 46) u110 110),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2707,(R (R Z7822 u64 64) u128 128),Z2707,Z2707⟩,Z3776⟩,⟨⟨Z956,(R (R Z5515 u32 32) u96 96),Z956,Z956⟩,⟨(R Z1814 u103 103),(R (R Z7117 u64 64) u128 128),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2881 u64 64),Z4186⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z4466 u32 32) u96 96),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1151,(R (R Z5640 u32 32) u96 96),Z1151,Z1151⟩,⟨(R (R u42 Z2159 42) u46 46),Z7428,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,(R (R (R Z3207 u110 110) u125 125) u128 128)⟩,⟨⟨(R Z461 u14 14),(R (R Z5119 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1325,Z5868,Z1325,Z1325⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R Z7608 u46 46) u110 110),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3593⟩,⟨⟨(R u15 Z708 15),(R Z5362 u102 102),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u78 Z1545 78),Z6953,(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u117 Z2737 117),Z3808⟩,⟨⟨(R u4 Z990 4),(R Z5539 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),Z7193,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2914 57),Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4346 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1059 117),Z5585,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1981,Z7258,Z1981,Z1981⟩,(R u57 Z2955 57)⟩,⟨⟨(R u15 Z301 15),(R Z4544 u103 103),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1182,(R Z5681 u102 102),Z1182,Z1182⟩,⟨Z2248,Z7474,Z2248,Z2248⟩,Z3357⟩,⟨⟨(R u4 Z557 4),(R Z5224 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1415 u32 32),Z6823,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2639 u49 49),(R (R Z7723 u46 46) u110 110),(R Z2639 u49 49),(R Z2639 u49 49)⟩,Z3688⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),(R (R Z7015 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2783 117),Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4425 u32 32) u96 96) u103 103),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1101,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1101,Z1101⟩,⟨Z2052,(R (R (R (R Z7289 u46 46) u64 64) u110 110) u128 128),Z2052,Z2052⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z352 4),Z4644,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1233 u96 96),(R Z5707 u102 102),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2295,Z7510,Z2295,Z2295⟩,Z3471⟩,⟨⟨Z595,Z5277,Z595,Z595⟩,⟨(R Z1472 u61 61),Z6885,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2692,(R (R Z7786 u64 64) u128 128),Z2692,Z2692⟩,Z3737⟩,⟨⟨Z905,(R Z5480 u91 91),Z905,Z905⟩,⟨(R Z1762 u106 106),Z7053,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2833 117),(R (R Z3923 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4452 u32 32) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1125,(R (R Z5628 u32 32) u96 96),Z1125,Z1125⟩,⟨(R u121 Z2123 121),Z7386,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨(R u1 Z398 1),Z4732,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1300,Z5809,Z1300,Z1300⟩,⟨(R u111 (R (R Z2451 u79 79) u103 103) 111),Z7567,(R u111 (R (R Z2451 u79 79) u103 103) 111),(R u111 (R (R Z2451 u79 79) u103 103) 111)⟩,Z3563⟩,⟨⟨(R u78 Z689 78),(R (R (R Z5341 u32 32) u96 96) u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1505,Z6923,Z1505,Z1505⟩,⟨Z2714,(R (R Z7832 u64 64) u128 128),Z2714,Z2714⟩,Z3783⟩,⟨⟨(R Z968 u91 91),(R (R Z5519 u32 32) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1822 4),(R (R Z7148 u46 46) u110 110),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2892,(R Z4212 u103 103)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4478 u102 102),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1156,(R (R Z5644 u32 32) u96 96),Z1156,Z1156⟩,⟨Z2198,Z7439,Z2198,Z2198⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z490 u106 106),(R (R Z5123 u32 32) u96 96),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1330,Z6725,Z1330,Z1330⟩,⟨(R Z2581 u49 49),(R (R Z7632 u64 64) u128 128),(R Z2581 u49 49),(R Z2581 u49 49)⟩,Z3599⟩,⟨⟨(R u15 Z716 15),Z5404,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1564,(R (R Z6967 u46 46) u110 110),Z1564,Z1564⟩,(R u117 Z2745 117),Z3827⟩,⟨⟨(R u68 Z1006 68),Z5555,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1862 68),(R (R Z7198 u46 46) u110 110),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z2922 57),(R (R Z4264 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4311,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1015 68),Z5562,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1879 53),Z7220,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z219 65),(R Z4496 u102 102),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1164,(R (R Z5649 u32 32) u96 96),Z1164,Z1164⟩,⟨(R Z2215 u47 47),(R (R Z7452 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z523,(R Z5134 u102 102),Z523,Z523⟩,⟨Z1339,(R (R Z6747 u64 64) u128 128),Z1339,Z1339⟩,⟨Z2601,(R (R Z7656 u46 46) u110 110),Z2601,Z2601⟩,Z3632⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R (R Z5418 u32 32) u91 91) u96 96),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u15 Z1569 15),Z6986,(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R u53 Z2755 53),Z3837⟩⟩,⟨⟨⟨Z35,(R (R Z4370 u32 32) u96 96),Z35,Z35⟩,⟨(R u117 Z1069 117),(R (R (R Z5591 u32 32) u96 96) u102 102),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2001 u47 47),Z7267,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4604,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R Z1208 u32 32),(R Z5693 u102 102),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2274,(R (R Z7484 u46 46) u110 110),Z2274,Z2274⟩,Z3382⟩,⟨⟨(R u4 Z566 4),(R (R Z5239 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z6844 u46 46) u110 110),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R (R Z2663 u113 113) u123 123),(R (R Z7744 u46 46) u110 110),(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩,Z3712⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5440 u32 32) u91 91) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),(R (R Z7026 u64 64) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2806,Z3878⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4436 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1108,(R (R Z5617 u32 32) u96 96),Z1108,Z1108⟩,⟨(R (R Z2077 u102 102) u103 103),(R (R Z7303 u46 46) u110 110),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,Z3072⟩,⟨⟨(R u68 Z367 68),Z4672,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1248 57),(R Z5727 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2321 u47 47) u61 61),(R (R Z7530 u64 64) u128 128),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,Z3498⟩,⟨⟨(R u78 Z632 78),(R Z5321 u91 91),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1478,Z6902,Z1478,Z1478⟩,⟨Z2699,(R (R Z7804 u46 46) u110 110),Z2699,Z2699⟩,Z3758⟩,⟨⟨Z915,(R Z5507 u91 91),Z915,Z915⟩,⟨Z1777,Z7077,Z1777,Z1777⟩,(R u117 Z2847 117),(R Z4144 u102 102)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4457 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1130,(R (R Z5633 u32 32) u96 96),Z1130,Z1130⟩,⟨(R u42 Z2138 42),(R (R Z7397 u64 64) u128 128),(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R (R (R Z3179 u46 46) u61 61) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z5095 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1313,Z5828,Z1313,Z1313⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z7580,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3575⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5347 u32 32) u96 96),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1531,Z6936,Z1531,Z1531⟩,⟨(R u53 Z2721 53),(R (R Z7842 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3791⟩,⟨⟨(R u4 Z978 4),(R Z5528 u102 102),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1834 4),Z7179,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2904,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1027 53),Z5568,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z1919 u102 102) u103 103),Z7238,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z254 u14 14),(R Z4512 u102 102),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1175,(R (R Z5656 u102 102) u103 103),Z1175,Z1175⟩,⟨(R u111 Z2228 111),Z7461,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3337⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z5195 u32 32) u96 96),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1355,Z6787,Z1355,Z1355⟩,⟨(R Z2609 u113 113),(R (R Z7677 u64 64) u128 128),(R Z2609 u113 113),(R Z2609 u113 113)⟩,Z3674⟩,⟨⟨(R u15 Z767 15),(R Z5425 u91 91),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u15 Z1573 15),(R (R Z6997 u46 46) u110 110),(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R u53 Z2759 53),Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4378 u103 103),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1081,(R (R (R Z5595 u32 32) u96 96) u102 102),Z1081,Z1081⟩,⟨Z2032,(R (R Z7277 u64 64) u128 128),Z2032,Z2032⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z339 4),Z4616,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1218,(R Z5697 u102 102),Z1218,Z1218⟩,⟨Z2287,Z7492,Z2287,Z2287⟩,Z3417⟩,⟨⟨(R u68 Z581 68),(R (R Z5243 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1447,(R (R Z6868 u64 64) u128 128),Z1447,Z1447⟩,⟨Z2668,(R (R Z7758 u64 64) u128 128),Z2668,Z2668⟩,Z3719⟩,⟨⟨Z882,(R (R Z5451 u91 91) u102 102),Z882,Z882⟩,⟨(R u42 Z1717 42),(R (R (R (R Z7033 u46 46) u64 64) u110 110) u128 128),(R u42 Z1717 42),(R u42 Z1717 42)⟩,(R u53 Z2810 53),Z3882⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4442 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1116,(R (R Z5621 u32 32) u96 96),Z1116,Z1116⟩,⟨(R Z2081 u103 103),(R (R Z7352 u64 64) u128 128),(R Z2081 u103 103),(R Z2081 u103 103)⟩,Z3076⟩,⟨⟨(R u68 Z377 68),Z4696,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),(R Z5745 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7541,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3538⟩,⟨⟨(R Z651 u79 79),Z5331,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1487,Z6909,Z1487,Z1487⟩,⟨Z2704,(R (R Z7811 u64 64) u128 128),Z2704,Z2704⟩,Z3762⟩,⟨⟨Z938,(R (R Z5512 u32 32) u96 96),Z938,Z938⟩,⟨Z1799,(R (R Z7094 u64 64) u128 128),Z1799,Z1799⟩,Z2875,Z4166⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4462 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1137,(R (R Z5637 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u42 Z2156 42),(R (R Z7407 u46 46) u110 110),(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5115 u32 32) u96 96) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1319,Z5855,Z1319,Z1319⟩,⟨(R u111 Z2487 111),Z7598,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3586⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z5351 u32 32) u96 96),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1535,Z6941,Z1535,Z1535⟩,(R u53 Z2729 53),Z3803⟩,⟨⟨(R u4 Z986 4),(R Z5534 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),Z7190,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R Z2909 u128 128),Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4328 u91 91) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1053 117),Z5575,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1945 u46 46),Z7246,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨Z281,(R Z4531 u103 103),Z281,Z281⟩,⟨Z1179,(R (R Z5662 u102 102) u103 103),Z1179,Z1179⟩,⟨(R u42 Z2243 42),Z7469,(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3352⟩,⟨⟨(R u4 Z551 4),(R (R Z5211 u91 91) u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1367,Z6795,Z1367,Z1367⟩,⟨Z2623,(R (R Z7704 u64 64) u128 128),Z2623,Z2623⟩,Z3683⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R Z7008 u64 64) u128 128),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,(R u53 Z2763 53),Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4421 u32 32) u96 96) u102 102),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1090,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1090,Z1090⟩,⟨Z2038,(R (R Z7283 u46 46) u110 110),Z2038,Z2038⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z346 4),Z4632,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1230 u96 96),(R Z5703 u102 102),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2292 u106 106),Z7504,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3462⟩,⟨⟨(R u68 Z589 68),(R Z5252 u102 102),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1469 u61 61),(R (R (R (R Z6880 u46 46) u64 64) u110 110) u128 128),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2680,(R (R (R (R Z7765 u46 46) u64 64) u110 110) u128 128),Z2680,Z2680⟩,Z3729⟩,⟨⟨Z897,(R (R Z5462 u91 91) u103 103),Z897,Z897⟩,⟨Z1735,Z7042,Z1735,Z1735⟩,(R u53 Z2820 53),Z3886⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4448 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1121,(R (R Z5625 u32 32) u96 96),Z1121,Z1121⟩,⟨(R u57 (R u42 Z2089 42) 57),(R (R Z7376 u64 64) u128 128),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,Z3094⟩,⟨⟨(R u1 Z389 1),Z4714,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1291,Z5790,Z1291,Z1291⟩,⟨(R u111 Z2439 111),(R (R Z7560 u64 64) u128 128),(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3546⟩,⟨⟨(R u78 Z683 78),Z5336,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1498 u125 125),(R (R Z6916 u64 64) u128 128),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2709,(R (R Z7823 u46 46) u110 110),Z2709,Z2709⟩,Z3778⟩,⟨⟨(R Z964 u91 91),(R (R Z5516 u32 32) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1816 u103 103),(R (R Z7124 u46 46) u110 110),(R Z1816 u103 103),(R Z1816 u103 103)⟩,Z2882,(R (R Z4202 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4468 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1153,(R (R Z5641 u32 32) u96 96),Z1153,Z1153⟩,⟨(R (R u42 Z2161 42) u46 46),(R (R Z7430 u46 46) u110 110),(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,(R (R (R Z3208 u110 110) u125 125) u128 128)⟩,⟨⟨(R u78 Z467 78),(R (R Z5120 u32 32) u96 96),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1326,Z5872,Z1326,Z1326⟩,⟨Z2560,(R (R Z7617 u64 64) u128 128),Z2560,Z2560⟩,Z3594⟩,⟨⟨(R u15 Z710 15),(R Z5365 u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u78 Z1546 78),Z6960,(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u117 Z2740 117),Z3809⟩,⟨⟨(R u68 Z999 68),(R Z5540 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),Z7194,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z2917 57),(R Z4254 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4352 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1062 117),Z5586,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1984,Z7259,Z1984,Z1984⟩,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨Z304,(R Z4548 u103 103),Z304,Z304⟩,⟨Z1186,(R Z5685 u102 102),Z1186,Z1186⟩,⟨(R u42 Z2254 42),(R (R Z7475 u46 46) u110 110),(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3359⟩,⟨⟨(R u4 Z560 4),Z5234,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1419 u32 32),(R (R Z6825 u46 46) u110 110),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2658,(R (R Z7726 u64 64) u128 128),Z2658,Z2658⟩,Z3690⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5436 u32 32) u91 91) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),Z7020,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2784 117),Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1103,(R (R (R Z5604 u32 32) u96 96) u103 103),Z1103,Z1103⟩,⟨Z2053,(R (R Z7292 u64 64) u128 128),Z2053,Z2053⟩,(R u57 Z3014 57)⟩,⟨⟨(R u4 Z353 4),Z4652,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1234 u96 96),(R Z5717 u103 103),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R Z7511 u64 64) u128 128),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3472⟩,⟨⟨Z599,Z5281,Z599,Z599⟩,⟨(R Z1473 u61 61),Z6886,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2693,(R (R Z7790 u64 64) u128 128),Z2693,Z2693⟩,Z3738⟩,⟨⟨Z908,(R Z5483 u91 91),Z908,Z908⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z7067 u64 64) u128 128),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u117 Z2834 117),(R (R Z4138 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4453 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1126,(R (R Z5629 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u121 Z2125 121),(R (R Z7387 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3101 u123 123) u128 128)⟩,⟨⟨(R u65 Z415 65),(R (R Z5060 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1302,Z5815,Z1302,Z1302⟩,⟨(R u111 (R (R Z2452 u79 79) u103 103) 111),(R (R Z7574 u46 46) u110 110),(R u111 (R (R Z2452 u79 79) u103 103) 111),(R u111 (R (R Z2452 u79 79) u103 103) 111)⟩,Z3566⟩,⟨⟨(R u78 Z690 78),(R (R Z5343 u32 32) u96 96),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1507,Z6924,Z1507,Z1507⟩,⟨Z2715,(R (R Z7833 u46 46) u110 110),Z2715,Z2715⟩,Z3784⟩,⟨⟨(R Z969 u91 91),(R (R Z5520 u32 32) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1825 4),(R (R Z7162 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2895,Z4220⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4482 u102 102),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1157,(R (R Z5645 u32 32) u96 96),Z1157,Z1157⟩,⟨(R Z2210 u47 47),(R (R Z7440 u46 46) u110 110),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨Z493,(R (R Z5124 u32 32) u96 96),Z493,Z493⟩,⟨Z1335,Z6726,Z1335,Z1335⟩,⟨(R Z2582 u49 49),Z7635,(R Z2582 u49 49),(R Z2582 u49 49)⟩,Z3601⟩,⟨⟨(R u15 Z717 15),Z5406,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u15 Z1565 15),Z6973,(R u15 Z1565 15),(R u15 Z1565 15)⟩,(R u117 Z2751 117),Z3829⟩,⟨⟨(R u68 Z1008 68),Z5556,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1863 68),(R (R Z7201 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2928 57),(R Z4268 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4314 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1016 68),Z5563,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1885 53),(R (R Z7226 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R (R (R u121 (R Z2945 u113 113) 121) u123 123) u125 125)⟩,⟨⟨Z228,(R Z4498 u102 102),Z228,Z228⟩,⟨Z1165,(R (R Z5650 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u111 Z2216 111),Z7455,(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3321⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z5157,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1340,Z6753,Z1340,Z1340⟩,⟨Z2602,(R (R Z7663 u46 46) u110 110),Z2602,Z2602⟩,Z3644⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R Z5420 u91 91) u103 103),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u15 Z1570 15),(R (R Z6988 u46 46) u110 110),(R u15 Z1570 15),(R u15 Z1570 15)⟩,(R u53 Z2756 53),Z3839⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4372 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1070,(R (R (R Z5592 u32 32) u96 96) u102 102),Z1070,Z1070⟩,⟨(R Z2003 u47 47),(R (R Z7268 u46 46) u110 110),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4606,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1211,(R Z5694 u102 102),Z1211,Z1211⟩,⟨Z2276,(R (R (R (R Z7485 u46 46) u64 64) u110 110) u128 128),Z2276,Z2276⟩,Z3412⟩,⟨⟨(R u68 Z574 68),(R (R Z5240 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R Z6847 u64 64) u128 128),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R (R Z2665 u113 113) u123 123),(R (R Z7747 u64 64) u128 128),(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩,Z3713⟩,⟨⟨(R Z859 u113 113),(R (R (R Z5441 u32 32) u91 91) u96 96),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u65 Z1703 65),(R (R Z7027 u46 46) u110 110),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2807 53),Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4437 u32 32) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1113,(R (R Z5618 u32 32) u96 96),Z1113,Z1113⟩,⟨(R (R Z2078 u102 102) u103 103),(R (R Z7306 u64 64) u128 128),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u68 Z371 68),Z4676,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1268 121),(R Z5728 u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u111 Z2332 111),(R (R Z7535 u46 46) u110 110),(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3527⟩,⟨⟨(R u78 Z633 78),(R Z5323 u91 91),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1479,Z6905,Z1479,Z1479⟩,⟨Z2700,Z7806,Z2700,Z2700⟩,Z3759⟩,⟨⟨Z916,(R Z5508 u91 91),Z916,Z916⟩,⟨Z1782,(R (R Z7078 u46 46) u110 110),Z1782,Z1782⟩,Z2859,Z4157⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4458 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1132,(R (R Z5634 u32 32) u96 96),Z1132,Z1132⟩,⟨(R u42 Z2140 42),Z7400,(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R Z5102 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1315,Z5831,Z1315,Z1315⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7586,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3577⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z5348 u32 32) u96 96),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u78 Z1532 78),Z6937,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u53 Z2724 53),(R (R (R (R Z7845 u46 46) u64 64) u110 110) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3799⟩,⟨⟨(R u4 Z980 4),(R Z5529 u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1836 4),Z7180,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R Z2906 u128 128),Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4322 u91 91) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),Z5570,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1931,Z7240,Z1931,Z1931⟩,(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨(R u78 Z262 78),(R Z4520 u103 103),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1176,(R (R Z5657 u102 102) u103 103),Z1176,Z1176⟩,⟨(R u111 Z2233 111),Z7462,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3339⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z5200,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1361,(R (R Z6789 u46 46) u110 110),Z1361,Z1361⟩,⟨(R Z2610 u113 113),(R (R (R (R Z7684 u46 46) u64 64) u110 110) u128 128),(R Z2610 u113 113),(R Z2610 u113 113)⟩,Z3675⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5428 u91 91),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1594,(R (R Z7000 u64 64) u128 128),Z1594,Z1594⟩,(R u53 Z2760 53),Z3858⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4398,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1082,(R (R (R Z5596 u32 32) u96 96) u102 102),Z1082,Z1082⟩,⟨Z2033,(R (R Z7279 u46 46) u110 110),Z2033,Z2033⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z340 4),Z4626,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1221,(R Z5699 u102 102),Z1221,Z1221⟩,⟨(R Z2289 u106 106),Z7499,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3418⟩,⟨⟨(R u68 Z583 68),(R (R Z5244 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1450,(R (R Z6873 u64 64) u128 128),Z1450,Z1450⟩,⟨Z2671,(R (R Z7759 u46 46) u110 110),Z2671,Z2671⟩,Z3721⟩,⟨⟨Z885,(R (R Z5452 u91 91) u102 102),Z885,Z885⟩,⟨(R u42 Z1720 42),(R (R Z7036 u64 64) u128 128),(R u42 Z1720 42),(R u42 Z1720 42)⟩,(R u53 Z2817 53),Z3883⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4444 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1117,(R (R Z5622 u32 32) u96 96),Z1117,Z1117⟩,⟨(R Z2082 u102 102),(R (R Z7358 u46 46) u110 110),(R Z2082 u102 102),(R Z2082 u102 102)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u68 Z378 68),Z4700,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),(R Z5746 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2428 111),(R (R Z7545 u64 64) u128 128),(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3539⟩,⟨⟨(R u78 Z679 78),Z5332,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1495 u125 125),Z6910,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2705,(R (R (R (R Z7814 u46 46) u64 64) u110 110) u128 128),Z2705,Z2705⟩,Z3763⟩,⟨⟨Z942,(R (R Z5513 u32 32) u96 96),Z942,Z942⟩,⟨Z1805,Z7096,Z1805,Z1805⟩,Z2878,Z4174⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4463 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1141,(R (R Z5638 u32 32) u96 96),Z1141,Z1141⟩,⟨(R (R u42 Z2157 42) u46 46),Z7412,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,(R (R (R Z3205 u110 110) u125 125) u128 128)⟩,⟨⟨Z436,(R (R (R Z5116 u32 32) u96 96) u103 103),Z436,Z436⟩,⟨Z1320,Z5861,Z1320,Z1320⟩,⟨(R u111 Z2489 111),Z7599,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3589⟩,⟨⟨(R u15 Z706 15),(R Z5359 u102 102),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u78 Z1536 78),(R (R Z6942 u46 46) u110 110),(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u53 Z2735 53),Z3805⟩,⟨⟨(R u4 Z987 4),(R Z5535 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1851 68),Z7191,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R Z2910 u128 128),Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4336 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1056 117),Z5582,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1948 u46 46),(R (R Z7247 u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u15 Z290 15),(R Z4532 u103 103),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1180,(R Z5674 u102 102),Z1180,Z1180⟩,⟨(R u42 Z2245 42),(R (R Z7470 u46 46) u110 110),(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3353⟩,⟨⟨(R u4 Z554 4),(R Z5214 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1394,Z6798,Z1394,Z1394⟩,⟨(R Z2634 u49 49),(R (R Z7708 u46 46) u110 110),(R Z2634 u49 49),(R Z2634 u49 49)⟩,Z3684⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z5432 u32 32) u91 91) u96 96) u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1603 u79 79) u96 96),Z7009,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R u117 Z2780 117),Z3866⟩⟩,⟨⟨⟨Z88,(R (R (R Z4422 u32 32) u96 96) u102 102),Z88,Z88⟩,⟨Z1093,(R (R (R Z5601 u32 32) u96 96) u103 103),Z1093,Z1093⟩,⟨Z2040,(R (R Z7286 u64 64) u128 128),Z2040,Z2040⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z347 4),Z4634,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1231,(R Z5704 u102 102),Z1231,Z1231⟩,⟨Z2293,Z7506,Z2293,Z2293⟩,Z3467⟩,⟨⟨(R u68 Z590 68),(R Z5263 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1470 u61 61),(R (R Z6883 u64 64) u128 128),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2689,(R (R Z7781 u64 64) u128 128),Z2689,Z2689⟩,Z3733⟩,⟨⟨Z899,(R Z5477 u91 91),Z899,Z899⟩,⟨Z1741,Z7048,Z1741,Z1741⟩,(R u53 Z2821 53),(R Z3915 u91 91)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4449 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1123,(R (R Z5626 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u57 Z2095 57),(R (R Z7382 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3098⟩,⟨⟨(R u1 Z392 1),Z4718,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1293,Z5792,Z1293,Z1293⟩,⟨(R u111 (R Z2448 u103 103) 111),(R (R (R (R Z7563 u46 46) u64 64) u110 110) u128 128),(R u111 (R Z2448 u103 103) 111),(R u111 (R Z2448 u103 103) 111)⟩,Z3548⟩,⟨⟨(R u78 Z684 78),Z5338,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1499 u125 125),Z6917,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2710,(R (R Z7826 u64 64) u128 128),Z2710,Z2710⟩,Z3780⟩,⟨⟨Z966,(R (R Z5517 u32 32) u96 96),Z966,Z966⟩,⟨(R Z1817 u103 103),(R (R Z7127 u64 64) u128 128),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2883 u64 64),(R (R Z4204 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4470 u102 102) u103 103),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1154,(R (R Z5642 u32 32) u96 96),Z1154,Z1154⟩,⟨(R (R u42 Z2162 42) u46 46),(R (R Z7433 u64 64) u128 128),(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,Z3211⟩,⟨⟨(R u78 Z472 78),(R (R Z5121 u32 32) u96 96),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1328,Z6716,Z1328,Z1328⟩,⟨Z2573,(R (R Z7622 u64 64) u128 128),Z2573,Z2573⟩,Z3595⟩,⟨⟨(R u15 Z711 15),Z5382,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1548 u96 96),Z6962,(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u117 Z2741 117),Z3823⟩,⟨⟨(R u68 Z1002 68),Z5551,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),Z7196,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2918 57),(R (R Z4261 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4354 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),(R (R (R (R Z5587 u32 32) u96 96) u102 102) u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1990,(R (R Z7261 u46 46) u110 110),Z1990,Z1990⟩,(R u121 Z2973 121)⟩,⟨⟨Z310,(R Z4552 u103 103),Z310,Z310⟩,⟨Z1195,(R Z5686 u102 102),Z1195,Z1195⟩,⟨(R u42 Z2255 42),(R (R Z7478 u64 64) u128 128),(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3373⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5235 u32 32) u96 96) u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1435,(R (R Z6828 u64 64) u128 128),Z1435,Z1435⟩,⟨(R (R Z2660 u113 113) u123 123),(R (R (R (R Z7729 u46 46) u64 64) u110 110) u128 128),(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩,Z3692⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),(R (R Z7021 u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2786 117),Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1104,(R (R (R Z5605 u32 32) u96 96) u103 103),Z1104,Z1104⟩,⟨Z2056,Z7297,Z2056,Z2056⟩,(R u57 Z3015 57)⟩,⟨⟨(R u68 Z361 68),Z4656,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1235,(R Z5719 u103 103),Z1235,Z1235⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z7514,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3488⟩,⟨⟨(R u15 Z615 15),Z5288,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1474,Z6895,Z1474,Z1474⟩,⟨Z2694,(R (R (R (R Z7793 u46 46) u64 64) u110 110) u128 128),Z2694,Z2694⟩,Z3739⟩,⟨⟨Z911,(R Z5485 u91 91),Z911,Z911⟩,⟨(R (R Z1764 u102 102) u106 106),Z7068,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,(R u117 Z2836 117),(R (R Z4139 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4454 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1127,(R (R Z5630 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u121 Z2126 121),(R (R Z7388 u46 46) u110 110),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3102 u123 123)⟩,⟨⟨(R u65 Z418 65),(R (R Z5075 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1305,Z5823,Z1305,Z1305⟩,⟨(R u111 (R (R Z2453 u79 79) u103 103) 111),Z7576,(R u111 (R (R Z2453 u79 79) u103 103) 111),(R u111 (R (R Z2453 u79 79) u103 103) 111)⟩,Z3568⟩,⟨⟨(R u78 Z692 78),(R (R Z5344 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1509,(R (R Z6928 u46 46) u110 110),Z1509,Z1509⟩,⟨Z2716,(R (R Z7836 u64 64) u128 128),Z2716,Z2716⟩,Z3786⟩,⟨⟨Z970,(R (R Z5521 u102 102) u103 103),Z970,Z970⟩,⟨(R u4 Z1827 4),(R (R (R (R Z7169 u46 46) u64 64) u110 110) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2897,Z4222⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4490 u102 102),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1158,(R (R Z5646 u32 32) u96 96),Z1158,Z1158⟩,⟨(R Z2212 u47 47),Z7442,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R u15 Z506 15),(R (R Z5125 u32 32) u96 96),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1336,(R (R Z6730 u64 64) u128 128),Z1336,Z1336⟩,⟨(R Z2585 u49 49),Z7641,(R Z2585 u49 49),(R Z2585 u49 49)⟩,Z3602⟩,⟨⟨(R u15 Z719 15),Z5407,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1566,(R (R Z6978 u46 46) u110 110),Z1566,Z1566⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z3830⟩,⟨⟨(R u68 Z1010 68),Z5557,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1864 68),Z7204,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R (R u57 (R Z2929 u49 49) 57) u61 61),Z4295⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26455 ok26455)
