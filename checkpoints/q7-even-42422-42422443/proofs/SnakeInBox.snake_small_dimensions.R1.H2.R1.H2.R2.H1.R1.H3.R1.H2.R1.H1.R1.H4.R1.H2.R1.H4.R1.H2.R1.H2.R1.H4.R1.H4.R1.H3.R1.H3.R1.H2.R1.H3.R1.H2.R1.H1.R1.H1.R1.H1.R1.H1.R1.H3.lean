import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s30656 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3252619) (lf 7969849227131725791292) (lf 90117)) (node (lf 3825541157) (lf 1135039056553410672) (lf 3825541157) (lf 3825541157)) (node (lf 14698504387) (lf 16912449614) (lf 14698504387) (lf 14698504387)) (node (lf 141303419117745) (lf 7674485122781442850828) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1384593) (lf 100064618266668) (lf 1384593) (lf 1384593)) (node (lf 1080961229026295952) (lf 131951999451238) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14564352149) (lf 124803965255692) (lf 14564352149) (lf 14564352149)) (node (lf 136905641107641) (lf 1153029266276384782) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1220629) (lf 837769595174993974) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 95664223141934) (lf 16711622809) (lf 16711622809)) (node (lf 50033349713947) (lf 124804904779802) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195149) (lf 1153022669743390742) (lf 3195149) (lf 3195149))) (node (node (lf 14832607381) (lf 139646903238734) (lf 14832607381) (lf 14832607381)) (node (lf 104466222612656) (lf 119858981978166) (lf 104466222612656) (lf 104466222612656)) (node (lf 8120999977) (lf 936845487771353136) (lf 8120999977) (lf 8120999977)) (node (lf 3506491) (lf 1153022670682914852) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1138823) (lf 3473791) (lf 1153029269497610302) (lf 1138823)) (node (lf 11745452195) (lf 1294380) (lf 11745452195) (lf 11745452195)) (node (lf 114912724033677) (lf 117654590095446) (lf 114912724033677) (lf 114912724033677)) (node (lf 111830139851395718072385586) (lf 6936723446222775697420) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11476787339) (lf 138547525812268) (lf 11476787339) (lf 11476787339)) (node (lf 33538661720085) (lf 12214255660) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098997070428668052) (lf 1022398488803180558) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2072701) (lf 1153006176934510612) (lf 2072701) (lf 2072701))) (node (node (lf 6715326495144419672198) (lf 1135007170716205110) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9224218816401005428890) (lf 1144009971320258606) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 191321265094732) (lf 124806381305888) (lf 191321265094732) (lf 191321265094732)) (node (lf 3162391) (lf 1153024869035114522) (lf 3162391) (lf 3162391))) (node (node (lf 122608365592727) (lf 1089636) (lf 122608365592727) (lf 122608365592727)) (node (lf 11953940561512800755716) (lf 1135009369000886330) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1958125) (lf 140752723574840) (lf 1958125) (lf 1958125)) (node (lf 3457359) (lf 6789194543922755797030) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1155205) (lf 95668115922990) (lf 1153043563685855302) (lf 1155205)) (node (lf 26941189349391) (lf 10603839540) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232104501263) (lf 16643981412) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007157) (lf 1153029266142167052) (lf 2007157) (lf 2007157))) (node (node (lf 1216014783430647814) (lf 95666437931054) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 105015777091751) (lf 119853613269036) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 140752723230734) (lf 119311441649815) (lf 119311441649815)) (node (lf 115457101795695841518534718) (lf 7674674278363839266836) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10268893333) (lf 1116994971229945914) (lf 10268893333) (lf 10268893333)) (node (lf 1432213954964701238) (lf 6845743156) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 69825364451407) (lf 846766896543399972) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162407) (lf 891813885987192864) (lf 3162407) (lf 3162407))) (node (node (lf 11476983971) (lf 16912523388) (lf 11476983971) (lf 11476983971)) (node (lf 963880284776317062) (lf 9372026955618059157562) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7584194637) (lf 140750105632828) (lf 7584194637) (lf 7584194637)) (node (lf 3490139) (lf 1153035864956862502) (lf 3490139) (lf 3490139)))) (node (node (node (lf 335877) (lf 10604306532) (lf 335877) (lf 335877)) (node (lf 8781505959783715651750) (lf 1080976071359070284) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131955422757008) (lf 1144046255204073572) (lf 131955422757008) (lf 131955422757008)) (node (lf 8523800663) (lf 7674584203072756809742) (lf 8523800663) (lf 8523800663))) (node (node (lf 1543675923) (lf 9060335668) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 1144046255204073516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691900403601495359512) (lf 1022435872601735188) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17249018097) (lf 1153043560330412052) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698111123) (lf 1135019265209892940) (lf 14698111123) (lf 14698111123)) (node (lf 105015911243935) (lf 139646433263668) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859779) (lf 1022420480646676518) (lf 1859779) (lf 1859779)) (node (lf 3309873) (lf 140751984590880) (lf 3309873) (lf 3309873))) (node (node (lf 88858040197222780681601030) (lf 139646433263623) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512069) (lf 1080976068271980620) (lf 13490512069) (lf 13490512069)) (node (lf 8523735143) (lf 140754334285892) (lf 8523735143) (lf 8523735143)) (node (lf 3359083) (lf 7010609525898806263864) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 155655) (lf 3219847) (lf 8191237177614407335996) (lf 155655)) (node (lf 466985) (lf 1144050653250650117) (lf 466985) (lf 466985)) (node (lf 42336231399437) (lf 138546787418190) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445818464107209818288) (lf 8191020978444014092300) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1646761) (lf 1089580) (lf 1646761) (lf 1646761)) (node (lf 3959873587) (lf 1144046257351671920) (lf 3959873587) (lf 3959873587)) (node (lf 16443482329) (lf 1022418279878557708) (lf 16443482329) (lf 16443482329)) (node (lf 9445854497302812229816) (lf 1153035863346249742) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1243022086067363844) (lf 100064618463286) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 34638576115755) (lf 9298122879135705120814) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584816600607743361050) (lf 1022418280818081818) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162383) (lf 1153025968278323222) (lf 3162383) (lf 3162383))) (node (node (lf 120958896783508) (lf 14362402902) (lf 120958896783508) (lf 120958896783508)) (node (lf 140750106329264) (lf 131953610063926) (lf 140750106329264) (lf 140750106329264)) (node (lf 13282196226605524254760) (lf 140749300523056) (lf 13282196226605524254760) (lf 13282196226605524254760)) (node (lf 3547567) (lf 8191201135623248773156) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 95666437472263) (lf 1153042463637340222) (lf 1204363)) (node (lf 12550758539) (lf 139648580960300) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132676) (lf 1135024762163871830) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007251) (lf 7674638245168773726220) (lf 2007251) (lf 2007251))) (node (node (lf 7453250302387237781643) (lf 819750798618968110) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025196665124454420) (lf 1080966172666970156) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106587159) (lf 1022407284896333838) (lf 48934106587159) (lf 48934106587159)) (node (lf 114852565098911132447113276) (lf 140747420729364) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7896026205551422750854) (lf 102263507501114) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 68723570860085) (lf 9372062977818008420398) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353243) (lf 124807320944672) (lf 16980353243) (lf 16980353243)) (node (lf 3326231) (lf 747687700647411744) (lf 3326231) (lf 3326231))) (node (node (lf 999903581552459926) (lf 1089638) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 918844288368394372) (lf 8855419042361449857082) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941675) (lf 1022424880169648188) (lf 1941675) (lf 1941675)) (node (lf 3244369) (lf 6936804525309719674918) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1105927) (lf 100066162434102) (lf 1153043564356943952) (lf 1105927)) (node (lf 25841409253391) (lf 837769596852715574) (lf 25841409253391) (lf 25841409253391)) (node (lf 1712209) (lf 16643981414) (lf 1712209) (lf 1712209)) (node (lf 8389566565) (lf 1153040261258608652) (lf 8389566565) (lf 8389566565))) (node (node (lf 711647915559436422) (lf 1116988374025961518) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 135802102669463) (lf 835628) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976533143) (lf 124804502126612) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445881521099734106334) (lf 7969840197942238478356) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14563877013) (lf 1144016568994218042) (lf 14563877013) (lf 14563877013)) (node (lf 12819325103) (lf 1080983764853276724) (lf 12819325103) (lf 12819325103)) (node (lf 122610245099679) (lf 1022425978070679588) (lf 122610245099679) (lf 122610245099679)) (node (lf 3309863) (lf 140749836845088) (lf 3309863) (lf 3309863))) (node (node (lf 55528894341157) (lf 17046683655) (lf 55528894341157) (lf 55528894341157)) (node (lf 117661100425350) (lf 13690847308) (lf 117661100425350) (lf 117661100425350)) (node (lf 8389501005) (lf 1022424880303865918) (lf 8389501005) (lf 8389501005)) (node (lf 3514795) (lf 1153022671488221232) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598057) (lf 131951999639664) (lf 598057) (lf 598057)) (node (lf 8781505959233624260750) (lf 138549069316174) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107619411) (lf 1144046255204073574) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 7674593210272011567118) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127763) (lf 1105972) (lf 1812127763) (lf 1812127763)) (node (lf 66524279136309) (lf 95662746533934) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564384921) (lf 124804636344342) (lf 14564384921) (lf 14564384921)) (node (lf 3260675) (lf 855766396733489174) (lf 3260675) (lf 3260675))) (node (node (lf 102815008776339) (lf 119855827861582) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200551833759) (lf 139646433280052) (lf 140200551833759) (lf 140200551833759)) (node (lf 6912794663) (lf 936839988602601510) (lf 6912794663) (lf 6912794663)) (node (lf 3522869) (lf 7010510435711887654948) (lf 3522869) (lf 3522869))) (node (node (lf 100617059360931) (lf 136347495743493) (lf 100617059360931) (lf 100617059360931)) (node (lf 14564270277) (lf 117654455763022) (lf 14564270277) (lf 14564270277)) (node (lf 8523735087) (lf 140752723689542) (lf 8523735087) (lf 8523735087)) (node (lf 3506539) (lf 8191201146618365050936) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 548875) (lf 3441021) (lf 8191291220809935880252) (lf 548875)) (node (lf 11879653541) (lf 1144052852743716988) (lf 11879653541) (lf 11879653541)) (node (lf 51132727140365) (lf 8855419057754612645974) (lf 51132727140365) (lf 51132727140365)) (node (lf 958547) (lf 990868890009731084) (lf 958547) (lf 958547))) (node (node (lf 1812045835) (lf 6845464583) (lf 1812045835) (lf 1812045835)) (node (lf 12282388643) (lf 1144009971319816236) (lf 12282388643) (lf 12282388643)) (node (lf 16443449493) (lf 1022424876948422668) (lf 16443449493) (lf 16443449493)) (node (lf 1024123) (lf 1153043559927758862) (lf 1024123) (lf 1024123))) (node (node (lf 10256632912558071889926) (lf 12214919222) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 94905178124558541550600218) (lf 9298140893534214635566) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610245001371) (lf 1022424877887946778) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 1153042460952985622) (lf 3293455) (lf 3293455))) (node (node (lf 87421577519247) (lf 1144031962022789206) (lf 87421577519247) (lf 87421577519247)) (node (lf 13624713411) (lf 1144014369366769718) (lf 13624713411) (lf 13624713411)) (node (lf 893003) (lf 1022421581366280248) (lf 893003) (lf 893003)) (node (lf 3162439) (lf 1153025969217847332) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 9060532229) (lf 1153035866970128452) (lf 1597587)) (node (lf 26941055082509) (lf 11678236718) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 131956025983066) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023635) (lf 7674674273965792755724) (lf 2023635) (lf 2023635))) (node (node (lf 9887797121270128132100) (lf 918829990421299246) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339772698647) (lf 13690830892) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641470487) (lf 846754801915494414) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445872513900345000124) (lf 6789149498030877360148) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3825410071) (lf 12482723847) (lf 3825410071) (lf 3825410071)) (node (lf 16980091067) (lf 12482723892) (lf 16980091067) (lf 16980091067)) (node (lf 16980353243) (lf 124809065988128) (lf 16980353243) (lf 16980353243)) (node (lf 3211553) (lf 999889283538255904) (lf 3211553) (lf 3211553))) (node (node (lf 19327623192) (lf 16107217008) (lf 19327623192) (lf 19327623192)) (node (lf 56630687899719) (lf 131953878499386) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958059) (lf 1022431477239513148) (lf 1958059) (lf 1958059)) (node (lf 3490135) (lf 7231970444888118886438) (lf 3490135) (lf 3490135)))) (node (node (node (lf 581639) (lf 10604306510) (lf 581639) (lf 581639)) (node (lf 91277957943849737030778894) (lf 12483543098) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396716465226540220488) (lf 138554572243056) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2040053) (lf 8191020979543525720078) (lf 2040053) (lf 2040053))) (node (node (lf 9731956877) (lf 1144009971790233646) (lf 9731956877) (lf 9731956877)) (node (lf 105015642742935) (lf 17046683692) (lf 105015642742935) (lf 105015642742935)) (node (lf 8191327264458147414166) (lf 1022418280415428628) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9408965512754617893054) (lf 1153025968144105492) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1270064574753816586) (lf 13690830855) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12819292319) (lf 16107044916) (lf 12819292319) (lf 12819292319)) (node (lf 122610177982622) (lf 1022438072698765348) (lf 122610177982622) (lf 122610177982622)) (node (lf 3522861) (lf 882809985133166624) (lf 3522861) (lf 3522861))) (node (node (lf 92370051022980) (lf 131950321729636) (lf 92370051022980) (lf 92370051022980)) (node (lf 5973286983) (lf 13691043916) (lf 5973286983) (lf 5973286983)) (node (lf 16175177933) (lf 140752723623998) (lf 16175177933) (lf 16175177933)) (node (lf 3539301) (lf 1153025970023153712) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1253511) (lf 138549069406332) (lf 1253511) (lf 1253511)) (node (lf 1369121227842879528) (lf 1294436) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1794259) (lf 9372081028500401651824) (lf 1794259) (lf 1794259)) (node (lf 17114783959) (lf 1153018271159943182) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013707411) (lf 9060532276) (lf 12013707411) (lf 12013707411)) (node (lf 11511308765289750265880) (lf 95664357146670) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16711884953) (lf 1022418280549646358) (lf 16711884953) (lf 16711884953)) (node (lf 3383707) (lf 6936714444521079078934) (lf 3383707) (lf 3383707))) (node (node (lf 10403094669) (lf 9060515918) (lf 10403094669) (lf 10403094669)) (node (lf 17248542909) (lf 1144050653250650164) (lf 17248542909) (lf 17248542909)) (node (lf 6913040457) (lf 1022418282294476848) (lf 6913040457) (lf 6913040457)) (node (lf 3473719) (lf 6936768495413189017636) (lf 3473719) (lf 3473719))) (node (node (lf 819750800968704134) (lf 138547525812326) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 5302231115) (lf 119853479051342) (lf 5302231115) (lf 5302231115)) (node (lf 17114718383) (lf 1022439175163199568) (lf 17114718383) (lf 17114718383)) (node (lf 3408241) (lf 1153030368606601272) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 8191345264005464424508) (lf 1138821)) (node (lf 3154485291) (lf 100066161770540) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947140) (lf 131955757547606) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974899) (lf 6936714439023520940044) (lf 974899) (lf 974899))) (node (node (lf 10403029131) (lf 131950455947308) (lf 10403029131) (lf 10403029131)) (node (lf 837769598262853778) (lf 6711312428) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16443285653) (lf 1022438071088152588) (lf 16443285653) (lf 16443285653)) (node (lf 2072827) (lf 7010438369321756573716) (lf 2072827) (lf 2072827))) (node (node (lf 118208171548823) (lf 1080963975053443126) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015911276699) (lf 136351119769646) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224362949183415074970) (lf 1022438072027676698) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227925) (lf 1153012774407028762) (lf 3227925) (lf 3227925))) (node (node (lf 122606218076303) (lf 119855693725786) (lf 122606218076303) (lf 122606218076303)) (node (lf 1613893) (lf 9372062982216054931510) (lf 1613893) (lf 1613893)) (node (lf 909355) (lf 1022431476971077688) (lf 909355) (lf 909355)) (node (lf 3342663) (lf 8191291207615796346916) (lf 3342663) (lf 3342663)))) (node (node (node (lf 106501) (lf 10604290092) (lf 8117504250012521594950) (lf 106501)) (node (lf 90673421238059478307651596) (lf 1135002774213197870) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535523106831) (lf 9372026973210245202010) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859795) (lf 7674701295563557027852) (lf 1859795) (lf 1859795))) (node (node (lf 918813498284261508) (lf 11678031918) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93696104730988573316399126) (lf 139646433083436) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038389123694614) (lf 936826794463068174) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14093884496544902529118) (lf 1153018271562596372) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5972893717) (lf 102263641915450) (lf 5972893717) (lf 5972893717)) (node (lf 34638576148527) (lf 1144016568389681204) (lf 34638576148527) (lf 34638576148527)) (node (lf 16980353229) (lf 17181728800) (lf 16980353229) (lf 16980353229)) (node (lf 3195173) (lf 140748628738080) (lf 3195173) (lf 3195173))) (node (node (lf 1335331) (lf 16644087928) (lf 1335331) (lf 1335331)) (node (lf 98531217821732469624815622) (lf 1080966172667314234) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023323630321834) (lf 1022438074309378108) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3277145) (lf 8117423167627042734118) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1630343) (lf 1294469) (lf 1630343) (lf 1630343)) (node (lf 105015240155279) (lf 1135009371282964538) (lf 105015240155279) (lf 105015240155279)) (node (lf 132505178579089) (lf 139654889193596) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121147495) (lf 828740400520101902) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 102263507337268) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925158) (lf 136347495743532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 1022424877485293588) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249067249) (lf 1153030366190682132) (lf 17249067249) (lf 17249067249))) (node (node (lf 10671579275) (lf 112157031759877) (lf 10671579275) (lf 10671579275)) (node (lf 17114325151) (lf 6845923380) (lf 17114325151) (lf 17114325151)) (node (lf 827491) (lf 140754334023716) (lf 827491) (lf 827491)) (node (lf 3178801) (lf 990899676335603744) (lf 3178801) (lf 3178801))) (node (node (lf 11275640964) (lf 138547391594596) (lf 11275640964) (lf 11275640964)) (node (lf 598085) (lf 139651667968076) (lf 598085) (lf 598085)) (node (lf 7584211047) (lf 1022438074846249028) (lf 7584211047) (lf 7584211047)) (node (lf 3211625) (lf 1153035865627951152) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1253509) (lf 95666571690028) (lf 1253509) (lf 1253509)) (node (lf 11879702673) (lf 16912728188) (lf 11879702673) (lf 11879702673)) (node (lf 14698569923) (lf 1022395190134030348) (lf 14698569923) (lf 14698569923)) (node (lf 8121147449) (lf 7010609502809062080526) (lf 8121147449) (lf 8121147449))) (node (node (lf 14161207443) (lf 136347495333895) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 102266258800686) (lf 16711622839) (lf 16711622839)) (node (lf 51133398278171) (lf 1022425977131155478) (lf 51133398278171) (lf 51133398278171)) (node (lf 3260681) (lf 1153018271696814102) (lf 3260681) (lf 3260681))) (node (node (lf 14832328845) (lf 131950455947342) (lf 14832328845) (lf 14832328845)) (node (lf 12685090993) (lf 8855355989767643299894) (lf 12685090993) (lf 12685090993)) (node (lf 8121016361) (lf 1022424879364341808) (lf 8121016361) (lf 8121016361)) (node (lf 3359035) (lf 6936804524210208047140) (lf 3359035) (lf 3359035))) (node (node (lf 3288670247) (lf 139647037456486) (lf 3288670247) (lf 3288670247)) (node (lf 5302214667) (lf 819278) (lf 5302214667) (lf 5302214667)) (node (lf 141303419363505) (lf 140752723837016) (lf 141303419363505) (lf 141303419363505)) (node (lf 3391859) (lf 8191345261806441168952) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 8191210156016643063868) (lf 155653)) (node (lf 335909) (lf 1144046255808168048) (lf 335909) (lf 335909)) (node (lf 14698504331) (lf 17046683726) (lf 14698504331) (lf 14698504331)) (node (lf 1153054011731837136) (lf 1152999579327774732) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1646737) (lf 102263507337260) (lf 1646737) (lf 1646737)) (node (lf 1466419) (lf 136350046027878) (lf 1466419) (lf 1466419)) (node (lf 14832787605) (lf 1022407284762116108) (lf 14832787605) (lf 14832787605)) (node (lf 141303956054201) (lf 8117459183229922230286) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1243006692703223812) (lf 837769595309211702) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1116994424628641944) (lf 1135002771931119662) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 104576584825608357357961290) (lf 1022407285701640218) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244301) (lf 7010609507207108591638) (lf 3244301) (lf 3244301))) (node (node (lf 14832607373) (lf 139647037456462) (lf 14832607373) (lf 14832607373)) (node (lf 140750240579768) (lf 8855419040162426601526) (lf 140750240579768) (lf 140750240579768)) (node (lf 8121098281) (lf 1022438073504071728) (lf 8121098281) (lf 8121098281)) (node (lf 3522875) (lf 7010609514903689986084) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204359) (lf 3506559) (lf 1153030369009254462) (lf 1204359)) (node (lf 12550791339) (lf 10604019756) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301325) (lf 1117010363385938006) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023669) (lf 7010510422517748121612) (lf 2023669) (lf 2023669))) (node (node (lf 13624270987) (lf 139646903238700) (lf 13624270987) (lf 13624270987)) (node (lf 64324987297813) (lf 981886979388424236) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269451923604) (lf 1022399588314824718) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 14020088513050675347548) (lf 828743699054985236) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7895918115861830975622) (lf 1144014369836744758) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9224227823600260169882) (lf 1135002771931316270) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 191323345494106) (lf 124806918242336) (lf 191323345494106) (lf 191323345494106)) (node (lf 3211543) (lf 1153025968546758682) (lf 3211543) (lf 3211543))) (node (node (lf 122608365592719) (lf 819207) (lf 122608365592719) (lf 122608365592719)) (node (lf 13490495683) (lf 117660227125306) (lf 13490495683) (lf 13490495683)) (node (lf 1941731) (lf 855787289937690684) (lf 1941731) (lf 1941731)) (node (lf 3490127) (lf 7010555472807673069606) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1220741) (lf 10604290100) (lf 8117540284307098763344) (lf 1220741)) (node (lf 34637904994343) (lf 1294388) (lf 34637904994343) (lf 34637904994343)) (node (lf 61029271330831) (lf 16912449636) (lf 61029271330831) (lf 61029271330831)) (node (lf 8389599349) (lf 1153030365653811212) (lf 8389599349) (lf 8389599349))) (node (node (lf 96216999387275) (lf 95666572148782) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015777091735) (lf 1080983764853276716) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415255) (lf 140754333843470) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304358756543) (lf 7969822183543728963604) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12416393367) (lf 1135009369605242938) (lf 12416393367) (lf 12416393367)) (node (lf 1432213954964701230) (lf 138546787237940) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 69825364418639) (lf 1022420480512458788) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211559) (lf 936849882931986464) (lf 3211559) (lf 3211559))) (node (node (lf 12013854883) (lf 16912449543) (lf 12013854883) (lf 12013854883)) (node (lf 109964519030918) (lf 9298276008120105762874) (lf 109964519030918) (lf 109964519030918)) (node (lf 7584194605) (lf 140752723607612) (lf 7584194605) (lf 7584194605)) (node (lf 3195229) (lf 1153043561538371622) (lf 3195229) (lf 3195229)))) (node (node (node (lf 598021) (lf 10604290150) (lf 598021) (lf 598021)) (node (lf 8781442908838841073806) (lf 1135019266887614540) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131955422724240) (lf 1144050653250650212) (lf 131955422724240) (lf 131955422724240)) (node (lf 8523800631) (lf 8191093037137563779086) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812111379) (lf 119855693643828) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 1135043453861691436) (lf 1515577) (lf 1515577)) (node (lf 1549304248486395928) (lf 1022439171136667668) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 1157564759124410608) (lf 6789095455934860443670) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 12550627467) (lf 1144026464464650316) (lf 12550627467) (lf 12550627467)) (node (lf 140200551866527) (lf 131948912361524) (lf 140200551866527) (lf 140200551866527)) (node (lf 1859747) (lf 1022421580158320678) (lf 1859747) (lf 1859747)) (node (lf 3375413) (lf 140752253059104) (lf 3375413) (lf 3375413))) (node (node (lf 88859811084653856798556166) (lf 139647037456484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399367) (lf 1117004865827815500) (lf 14027399367) (lf 14027399367)) (node (lf 7449927759) (lf 1022431477910601798) (lf 7449927759) (lf 7449927759)) (node (lf 3391851) (lf 7231970454783723536440) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548871) (lf 3375485) (lf 1153029269363392572) (lf 548871)) (node (lf 11342766245) (lf 1144050653720461432) (lf 11342766245) (lf 11342766245)) (node (lf 51132458688525) (lf 138546787434574) (lf 51132458688525) (lf 51132458688525)) (node (lf 1153054011731607728) (lf 1153002877862707212) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 7379454317793767374980) (lf 360455) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959840803) (lf 1144050655398183032) (lf 3959840803) (lf 3959840803)) (node (lf 14832836757) (lf 846753702403866636) (lf 14832836757) (lf 14832836757)) (node (lf 1121531563521802424) (lf 1153040261392826382) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1220755) (lf 963870384741597238) (lf 1220755) (lf 1220755)) (node (lf 34638576115739) (lf 119858445107246) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584825607806998102042) (lf 846761398985261082) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211535) (lf 1153030366324899862) (lf 3211535) (lf 3211535))) (node (node (lf 120958896783500) (lf 117656670470230) (lf 120958896783500) (lf 120958896783500)) (node (lf 4765294659) (lf 136351656640566) (lf 4765294659) (lf 4765294659)) (node (lf 909421) (lf 140754334122032) (lf 909421) (lf 909421)) (node (lf 3195205) (lf 1153024869706203172) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335435) (lf 100064484048903) (lf 1153043563148984382) (lf 1335435)) (node (lf 837765199679471754) (lf 95668115243054) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8117504253868195217548) (lf 9150666042126304673878) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007219) (lf 1153018271025725452) (lf 2007219) (lf 2007219))) (node (node (lf 1155085) (lf 819750798753185838) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 1116994970222805036) (lf 1499191) (lf 1499191)) (node (lf 52232775721031) (lf 1022408384407977998) (lf 52232775721031) (lf 52232775721031)) (node (lf 141304224522429) (lf 6125057704176870785044) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1253401) (lf 102263641718842) (lf 1253401) (lf 1253401)) (node (lf 68723570860077) (lf 12214255668) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810651) (lf 124807723647008) (lf 1810651) (lf 1810651)) (node (lf 3162395) (lf 792723697592205344) (lf 3162395) (lf 3162395))) (node (node (lf 999903581552459918) (lf 835591) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630279) (lf 9298140900131284402234) (lf 1630279) (lf 1630279)) (node (lf 1958115) (lf 891816086956720188) (lf 1958115) (lf 1958115)) (node (lf 3260753) (lf 7010591501604692099110) (lf 3260753) (lf 3260753)))) (node (node (node (lf 122887) (lf 102265185673274) (lf 1153043564893814872) (lf 122887)) (node (lf 34637770743823) (lf 12215107638) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523156041) (lf 16912449638) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389566517) (lf 8191345237617185357836) (lf 8389566517) (lf 8389566517))) (node (node (lf 783705509597364358) (lf 1116988374160179246) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015642841255) (lf 16107044908) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804653068439) (lf 1022407285298987028) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445881521099734106302) (lf 8191201126827155750932) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14564139161) (lf 112159112151116) (lf 14564139161) (lf 14564139161)) (node (lf 12819325087) (lf 1135026961187029044) (lf 12819325087) (lf 12819325087)) (node (lf 140202699612319) (lf 936838889090973732) (lf 140202699612319) (lf 140202699612319)) (node (lf 3375405) (lf 990895278289027104) (lf 3375405) (lf 3375405))) (node (node (lf 88253503491431971867082756) (lf 17046757502) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 117661435084876) (lf 1646665) (lf 1646665)) (node (lf 8389500973) (lf 1022425979815510078) (lf 8389500973) (lf 8389500973)) (node (lf 3375461) (lf 8191201142220318539824) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9740205152083657146372) (lf 136350046134392) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 1450033) (lf 14362591318) (lf 1450033) (lf 1450033)) (node (lf 5839151171) (lf 1144050653250650214) (lf 5839151171) (lf 5839151171)) (node (lf 17114800375) (lf 8117315068041846112270) (lf 17114800375) (lf 17114800375))) (node (node (lf 3422740499) (lf 8926298164) (lf 3422740499) (lf 3422740499)) (node (lf 66524279119913) (lf 963865983540690990) (lf 66524279119913) (lf 66524279119913)) (node (lf 136903762043081) (lf 1022407285433204758) (lf 136903762043081) (lf 136903762043081)) (node (lf 3416479) (lf 972859988789952534) (lf 3416479) (lf 3416479))) (node (node (lf 102815008776331) (lf 1089614) (lf 102815008776331) (lf 102815008776331)) (node (lf 140200551768223) (lf 1117024657037197364) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563297027211302) (lf 1022435873809694758) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359031) (lf 7305658340891777351716) (lf 3359031) (lf 3359031))) (node (node (lf 6715398561535624495238) (lf 136348368306278) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14564335817) (lf 117654589980750) (lf 14564335817) (lf 14564335817)) (node (lf 7449731119) (lf 140754334302278) (lf 7449731119) (lf 7449731119)) (node (lf 3539307) (lf 1153024871048380472) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 286739) (lf 3473789) (lf 1153035866433257532) (lf 286739)) (node (lf 12416524453) (lf 1144052852877934716) (lf 12416524453) (lf 12416524453)) (node (lf 59929625468997) (lf 9298140915524447191126) (lf 59929625468997) (lf 59929625468997)) (node (lf 958515) (lf 140746883858444) (lf 958515) (lf 958515))) (node (node (lf 1812062219) (lf 9060532268) (lf 1812062219) (lf 1812062219)) (node (lf 12282388627) (lf 112155286732844) (lf 12282388627) (lf 12282388627)) (node (lf 16443482309) (lf 1022425976460066828) (lf 16443482309) (lf 16443482309)) (node (lf 1040507) (lf 675621310113693716) (lf 1040507) (lf 1040507))) (node (node (lf 10256777027746147745798) (lf 100064484425782) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178115550791936065562) (lf 11677761582) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224371956933029675210) (lf 1022425977399590938) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326223) (lf 1153043560464629782) (lf 3326223) (lf 3326223))) (node (node (lf 105014032031895) (lf 1144031962157006934) (lf 105014032031895) (lf 105014032031895)) (node (lf 13624729795) (lf 1144014369366786102) (lf 13624729795) (lf 13624729795)) (node (lf 892971) (lf 1022424879901212728) (lf 892971) (lf 892971)) (node (lf 3211591) (lf 7674728330355460833316) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597603) (lf 136348502523909) (lf 8191345268403510935620) (lf 1597603)) (node (lf 33538393350157) (lf 95668115636270) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854109071898083468) (lf 136354072559706) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023603) (lf 8191183108030599725068) (lf 2023603) (lf 2023603))) (node (node (lf 1207006484530044932) (lf 95666437734446) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 34638307581975) (lf 112157031759916) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 1022420479036063758) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445872513899808129212) (lf 7010510426915794632724) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 5972893719) (lf 12483354682) (lf 5972893719) (lf 5972893719)) (node (lf 16980091067) (lf 102261292744756) (lf 16980091067) (lf 16980091067)) (node (lf 16980353229) (lf 124809334456352) (lf 16980353229) (lf 16980353229)) (node (lf 3244321) (lf 140748494503968) (lf 3244321) (lf 3244321))) (node (node (lf 2359329) (lf 16107044871) (lf 2359329) (lf 2359329)) (node (lf 56630687948871) (lf 136351925076026) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859787) (lf 972880880249536572) (lf 1859787) (lf 1859787)) (node (lf 3178841) (lf 8191201136722760400934) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1171591) (lf 117658348478550) (lf 1171591) (lf 1171591)) (node (lf 97318524510351) (lf 102265185402938) (lf 97318524510351) (lf 97318524510351)) (node (lf 1513271052884099144) (lf 139654083887216) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2072821) (lf 1153002877996924942) (lf 2072821) (lf 2072821))) (node (node (lf 11879456911) (lf 1144009971924451374) (lf 11879456911) (lf 11879456911)) (node (lf 135802505322647) (lf 131948912345132) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571222) (lf 846758100450377748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249067261) (lf 7674728321559367811092) (lf 17249067261) (lf 17249067261))) (node (node (lf 1270064576834265106) (lf 13691314252) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 17114325175) (lf 16643981364) (lf 17114325175) (lf 17114325175)) (node (lf 1144036915530088606) (lf 1022439172210409508) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3408175) (lf 891817184522125344) (lf 3408175) (lf 3408175))) (node (node (lf 92370051022980) (lf 136348368306276) (lf 92370051022980) (lf 92370051022980)) (node (lf 598087) (lf 131955086458956) (lf 598087) (lf 598087)) (node (lf 16980484301) (lf 1022425980218163268) (lf 16980484301) (lf 16980484301)) (node (lf 3408231) (lf 1153029268558086192) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1384583) (lf 139648581017726) (lf 1384583) (lf 1384583)) (node (lf 1369155862660497448) (lf 1294438) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1728707) (lf 9372081032898448162936) (lf 1728707) (lf 1728707)) (node (lf 17114783927) (lf 6936804512115580141582) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161191059) (lf 131950321729588) (lf 14161191059) (lf 14161191059)) (node (lf 11511308765289616048152) (lf 1144009971319865390) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1117012018962432152) (lf 846759199962005526) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3178761) (lf 6936723451720333836310) (lf 3178761) (lf 3178761))) (node (node (lf 12684845205) (lf 8926314574) (lf 12684845205) (lf 12684845205)) (node (lf 12819308721) (lf 1144052852273938484) (lf 12819308721) (lf 12819308721)) (node (lf 6913040425) (lf 846773493613166640) (lf 6913040425) (lf 6913040425)) (node (lf 3227961) (lf 7010555471708161441828) (lf 3227961) (lf 3227961))) (node (node (lf 819750800901554310) (lf 139646433280005) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6107537483) (lf 119853613269070) (lf 6107537483) (lf 6107537483)) (node (lf 1974385) (lf 140752723771472) (lf 1974385) (lf 1974385)) (node (lf 3457393) (lf 8117504242315940200504) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1153042463503122492) (lf 1204357)) (node (lf 3959791659) (lf 102265185058860) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 136353804124246) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 7674584201973245181964) (lf 811091) (lf 811091))) (node (node (lf 11476770955) (lf 136348368306220) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286629) (lf 131948911951916) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098999269854691524) (lf 1022439170599796748) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2089211) (lf 7674521155976508391444) (lf 2089211) (lf 2089211))) (node (node (lf 118209782161559) (lf 1080963975187660854) (lf 118209782161559) (lf 118209782161559)) (node (lf 9224227824150620029098) (lf 138550143057966) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956382669815962) (lf 140752723329050) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277077) (lf 1153018271965249562) (lf 3277077) (lf 3277077))) (node (node (lf 122608365592731) (lf 119855693742170) (lf 122608365592731) (lf 122608365592731)) (node (lf 55530505183301) (lf 112162668904506) (lf 55530505183301) (lf 55530505183301)) (node (lf 811083) (lf 1022435875017654328) (lf 811083) (lf 811083)) (node (lf 3490125) (lf 1153035864822644772) (lf 3490125) (lf 3490125)))) (node (node (node (lf 172037) (lf 10604306476) (lf 1153035867104346182) (lf 172037)) (node (lf 90673421238057828838834188) (lf 1144009973467955246) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232238784527) (lf 9372081016405773746266) (lf 52232238784527) (lf 52232238784527)) (node (lf 1859763) (lf 1153025967607234572) (lf 1859763) (lf 1859763))) (node (node (lf 1171471) (lf 11677319175) (lf 1171471) (lf 1171471)) (node (lf 105015777091763) (lf 14362001452) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311441748119) (lf 1022431474152505358) (lf 119311441748119) (lf 119311441748119)) (node (lf 14093884496544902529086) (lf 6936804515414115024916) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3825475609) (lf 1080966174076698682) (lf 3825475609) (lf 3825475609)) (node (lf 69823216705591) (lf 13690830900) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826911) (lf 1022408385884373028) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 140749299908640) (lf 3227941) (lf 3227941))) (node (node (lf 2617548835) (lf 16643981319) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 1135009369001066554) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941613) (lf 999902478013808700) (lf 1941613) (lf 1941613)) (node (lf 3359067) (lf 1153025969352065062) (lf 3359067) (lf 3359067)))) (node (node (node (lf 204807) (lf 1294343) (lf 204807) (lf 204807)) (node (lf 131403519221903) (lf 1144016570537721914) (lf 131403519221903) (lf 131403519221903)) (node (lf 131955422757064) (lf 131948912361572) (lf 131955422757064) (lf 131955422757064)) (node (lf 8121147479) (lf 140747018076174) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027202705) (lf 102263641554996) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 138546787434540) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 1022425976996937748) (lf 1777753) (lf 1777753)) (node (lf 141304224751857) (lf 8191291198819703324692) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 12550660251) (lf 112159112347724) (lf 12550660251) (lf 12550660251)) (node (lf 105015911309487) (lf 131948912345140) (lf 105015911309487) (lf 105015911309487)) (node (lf 843875) (lf 1022413883576811558) (lf 843875) (lf 843875)) (node (lf 3211569) (lf 140750776483872) (lf 3211569) (lf 3211569))) (node (node (lf 1368103) (lf 138547525812324) (lf 1368103) (lf 1368103)) (node (lf 5973352521) (lf 112157031956556) (lf 5973352521) (lf 5973352521)) (node (lf 8523751535) (lf 1022439174357893188) (lf 8523751535) (lf 8523751535)) (node (lf 3228009) (lf 1153040263674527792) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1384581) (lf 8925904940) (lf 1384581) (lf 1384581)) (node (lf 16174686383) (lf 17046945918) (lf 16174686383) (lf 16174686383)) (node (lf 14698569875) (lf 1022398488668962828) (lf 14698569875) (lf 14698569875)) (node (lf 8120901689) (lf 1153024868229808142) (lf 8120901689) (lf 8120901689))) (node (node (lf 12013756563) (lf 138547391594548) (lf 12013756563) (lf 12013756563)) (node (lf 136901614297257) (lf 9371783754641110941742) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398212635) (lf 1022431474689376278) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293449) (lf 6936804516513626652694) (lf 3293449) (lf 3293449))) (node (node (lf 14832607387) (lf 136348502523982) (lf 14832607387) (lf 14832607387)) (node (lf 17248526521) (lf 12214452278) (lf 17248526521) (lf 17248526521)) (node (lf 8121098341) (lf 1022425978875985968) (lf 8121098341) (lf 8121098341)) (node (lf 3391803) (lf 7010591500505180471332) (lf 3391803) (lf 3391803))) (node (node (lf 3825541159) (lf 1135039055815114757) (lf 3825541159) (lf 3825541159)) (node (lf 13758980291) (lf 835662) (lf 13758980291) (lf 13758980291)) (node (lf 132507191877809) (lf 1022439175968505948) (lf 132507191877809) (lf 132507191877809)) (node (lf 3424627) (lf 1153043562746331192) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 1153025970828460092) (lf 548869)) (node (lf 3825606697) (lf 1135043454465704056) (lf 3825606697) (lf 3825606697)) (node (lf 1679437) (lf 6845923406) (lf 1679437) (lf 1679437)) (node (lf 1153054011731837104) (lf 6493920523659648335884) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1384601) (lf 9060335660) (lf 1384601) (lf 1384601)) (node (lf 3691421747) (lf 138549069316198) (lf 3691421747) (lf 3691421747)) (node (lf 14161584277) (lf 1022408384273760268) (lf 14161584277) (lf 14161584277)) (node (lf 1153058410315284696) (lf 1153030365788028942) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10182836929063844724740) (lf 918834388467810358) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1531963) (lf 117659421818926) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 1022408385213284378) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260685) (lf 8191201127926667378710) (lf 3260685) (lf 3260685))) (node (node (lf 103364428988556) (lf 981902375437156438) (lf 103364428988556) (lf 103364428988556)) (node (lf 140750240579760) (lf 12214632502) (lf 140750240579760) (lf 140750240579760)) (node (lf 13282196221107966115880) (lf 140749300326448) (lf 13282196221107966115880) (lf 13282196221107966115880)) (node (lf 3162431) (lf 7969840206738331500580) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335431) (lf 3539327) (lf 1153035866567475262) (lf 1335431)) (node (lf 11745452171) (lf 10604036140) (lf 11745452171) (lf 11745452171)) (node (lf 121509793800333) (lf 1080981565830119510) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056437) (lf 7674593209172499939340) (lf 2056437) (lf 2056437))) (node (node (lf 11476885643) (lf 139647037456428) (lf 11476885643) (lf 11476885643)) (node (lf 93091568025198314593337380) (lf 12482723884) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269854576788) (lf 1022401787338113038) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 14020088513050675347516) (lf 972858889278324756) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7896026202252887867526) (lf 1144014369970962486) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548349) (lf 1144009971320274990) (lf 1548349) (lf 1548349)) (node (lf 191323345494092) (lf 103360737280032) (lf 191323345494092) (lf 191323345494092)) (node (lf 3227927) (lf 1153035864151556122) (lf 3227927) (lf 3227927))) (node (node (lf 855771350710796430) (lf 1106020) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13758931139) (lf 9150548933142830039098) (lf 13758931139) (lf 13758931139)) (node (lf 2056429) (lf 1022421581634715708) (lf 2056429) (lf 2056429)) (node (lf 3178833) (lf 8117360117232259432486) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1351813) (lf 10604306484) (lf 8191345275000580702288) (lf 1351813)) (node (lf 26941189316623) (lf 138549069316148) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465414) (lf 17046683748) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8121131109) (lf 8191291194421656813580) (lf 8121131109) (lf 8121131109))) (node (node (lf 96217938911371) (lf 1080959577006932014) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802505339063) (lf 1135026961187029036) (lf 135802505339063) (lf 135802505339063)) (node (lf 122609976631447) (lf 1022399588717477908) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204310257855) (lf 1153022669609173012) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14563877015) (lf 1135009369739460666) (lf 14563877015) (lf 14563877015)) (node (lf 1432213954964668462) (lf 14362001460) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1576312102422495310) (lf 1022421580024102948) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3227943) (lf 972878680487821344) (lf 3227943) (lf 3227943))) (node (node (lf 12013887651) (lf 16912539772) (lf 12013887651) (lf 12013887651)) (node (lf 963880284776317062) (lf 9372062984415078187066) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8389501029) (lf 140750105829436) (lf 8389501029) (lf 8389501029)) (node (lf 3162463) (lf 6936804530807277813808) (lf 3162463) (lf 3162463)))) (node (node (node (lf 335897) (lf 10604306534) (lf 335897) (lf 335897)) (node (lf 8781505959783715651726) (lf 119857371365454) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1080978823225868432) (lf 1144052852273938532) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7986798679) (lf 1153011674090078222) (lf 7986798679) (lf 7986798679))) (node (node (lf 3422724115) (lf 425989) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813353) (lf 1144050653250650156) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564384969) (lf 140752723279892) (lf 14564384969) (lf 14564384969)) (node (lf 3162371) (lf 747680004065984534) (lf 3162371) (lf 3162371))) (node (node (lf 14698111115) (lf 117656670355534) (lf 14698111115) (lf 14698111115)) (node (lf 105015642808479) (lf 136347495743540) (lf 105015642808479) (lf 105015642808479)) (node (lf 6778560549) (lf 1022424878693253158) (lf 6778560549) (lf 6778560549)) (node (lf 3424565) (lf 140752387293216) (lf 3424565) (lf 3424565))) (node (node (lf 88859811120682653817520134) (lf 131950321729638) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270279) (lf 9372026965513663807564) (lf 14564270279) (lf 14564270279)) (node (lf 7449927727) (lf 1022435875957178438) (lf 7449927727) (lf 7449927727)) (node (lf 3441003) (lf 7969840217733447778360) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 155659) (lf 3391869) (lf 8191246184813662093372) (lf 155659)) (node (lf 11879653543) (lf 1144050653250650119) (lf 11879653543) (lf 11879653543)) (node (lf 51132727140421) (lf 1135043453861691470) (lf 51132727140421) (lf 51132727140421)) (node (lf 1153054011597390000) (lf 1153003977374351372) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1138699) (lf 8926298156) (lf 1138699) (lf 1138699)) (node (lf 3959840787) (lf 11677319212) (lf 3959840787) (lf 3959840787)) (node (lf 16443449541) (lf 1022420478901846028) (lf 16443449541) (lf 16443449541)) (node (lf 1153058410315055288) (lf 8191345238716696985614) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1253525) (lf 12214902838) (lf 1253525) (lf 1253525)) (node (lf 94905178124558541550665770) (lf 981880382990008366) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610379350171) (lf 1022420479841370138) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244303) (lf 8117504223624242528278) (lf 3244303) (lf 3244303))) (node (node (lf 990895282450497676) (lf 117656670486614) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 5570601027) (lf 138550679928886) (lf 5570601027) (lf 5570601027)) (node (lf 893027) (lf 846777891659677752) (lf 893027) (lf 893027)) (node (lf 3227973) (lf 7674701308757696561188) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597579) (lf 102263641554949) (lf 1153030369411907652) (lf 1597579)) (node (lf 33538124898341) (lf 918829992099020846) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707800064226900869260) (lf 14630551642) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056439) (lf 6936804511016068513804) (lf 2056439) (lf 2056439))) (node (node (lf 1206988890263601156) (lf 837765197128482862) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 34638441930791) (lf 1135009369000722476) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775720983) (lf 1022413881966198798) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445872513900345131228) (lf 7010501419716539875348) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1677910037) (lf 12482723845) (lf 1677910037) (lf 1677910037)) (node (lf 68723570810925) (lf 1135007169977434164) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103053766861) (lf 124807857881120) (lf 139103053766861) (lf 139103053766861)) (node (lf 3277083) (lf 855774093314916384) (lf 3277083) (lf 3277083))) (node (node (lf 999903581552427150) (lf 1106022) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 47834058006599) (lf 12483067962) (lf 47834058006599) (lf 47834058006599)) (node (lf 2056431) (lf 1022425979681292348) (lf 2056431) (lf 2056431)) (node (lf 3342673) (lf 1153022670817132582) (lf 3342673) (lf 3342673)))) (node (node (node (lf 188423) (lf 102265185689658) (lf 188423) (lf 188423)) (node (lf 34637770711055) (lf 918836589168787514) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434573) (lf 17046683750) (lf 62127843434573) (lf 62127843434573)) (node (lf 7852564533) (lf 1153042460281896972) (lf 7852564533) (lf 7852564533))) (node (node (lf 783713206245908614) (lf 1135002772535476270) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 105015642841239) (lf 16643981356) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804116066455) (lf 1022408384810631188) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099733975230) (lf 1153024868632461332) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 972878684850667668) (lf 963882479369502796) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 17114325179) (lf 819252) (lf 17114325179) (lf 17114325179)) (node (lf 140202699579551) (lf 1022431475628900388) (lf 140202699579551) (lf 140202699579551)) (node (lf 3440941) (lf 999902477677985824) (lf 3440941) (lf 3440941))) (node (node (lf 88255274378863047984037892) (lf 8926314596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899528773) (lf 119860458373196) (lf 4899528773) (lf 4899528773)) (node (lf 7315497005) (lf 936853182742134846) (lf 7315497005) (lf 7315497005)) (node (lf 3424613) (lf 1153024870511509552) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1106053) (lf 136350046150776) (lf 1106053) (lf 1106053)) (node (lf 62125695688749) (lf 14631026778) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839151123) (lf 1144052852273938534) (lf 5839151123) (lf 5839151123)) (node (lf 16712130775) (lf 1153012773601722382) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 6711312391) (lf 10134659219) (lf 10134659219)) (node (lf 66524279119897) (lf 981880382318608430) (lf 66524279119897) (lf 66524279119897)) (node (lf 136903762043033) (lf 1022408384944848918) (lf 136903762043033) (lf 136903762043033)) (node (lf 3482023) (lf 140747554947094) (lf 3482023) (lf 3482023))) (node (node (lf 120409073901723) (lf 1105998) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819341497) (lf 1135039055815114804) (lf 12819341497) (lf 12819341497)) (node (lf 7584145509) (lf 140752723427366) (lf 7584145509) (lf 7584145509)) (node (lf 3408183) (lf 1153012775078117412) (lf 3408183) (lf 3408183))) (node (node (lf 783718705347707014) (lf 136348502524006) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 972891882211819716) (lf 1135024762163740750) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 17114734831) (lf 1022435876628267088) (lf 17114734831) (lf 17114734831)) (node (lf 3285391) (lf 8191210153817619808312) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548883) (lf 3506557) (lf 8191327249606954909756) (lf 548883)) (node (lf 12416589993) (lf 95668115193900) (lf 12416589993) (lf 12416589993)) (node (lf 51132458639373) (lf 14362116182) (lf 51132458639373) (lf 51132458639373)) (node (lf 974947) (lf 6125057699778824273932) (lf 974947) (lf 974947))) (node (node (lf 2885804043) (lf 131950321729580) (lf 2885804043) (lf 2885804043)) (node (lf 12550824099) (lf 119852807651372) (lf 12550824099) (lf 12550824099)) (node (lf 14832672917) (lf 1022431474018287628) (lf 14832672917) (lf 14832672917)) (node (lf 1007707) (lf 6124994653782087483412) (lf 1007707) (lf 1007707))) (node (node (lf 10256777044238889312262) (lf 100064484442166) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 94905178124557991190806554) (lf 11677777966) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956933029675162) (lf 1022431474957811738) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178773) (lf 6936714446720102334490) (lf 3178773) (lf 3178773))) (node (node (lf 122606218076311) (lf 14630821978) (lf 122606218076311) (lf 122606218076311)) (node (lf 14161600707) (lf 9298239977124063477814) (lf 14161600707) (lf 14161600707)) (node (lf 909411) (lf 1022425979412856888) (lf 909411) (lf 909411)) (node (lf 3227975) (lf 8117450188125295378468) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 136348368306183) (lf 1153042464039993412) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 1080959578684653614) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523139599) (lf 138553095848026) (lf 44535523139599) (lf 44535523139599)) (node (lf 2056419) (lf 1153022669072302092) (lf 2056419) (lf 2056419))) (node (node (lf 13758472331) (lf 95666571952174) (lf 13758472331) (lf 13758472331)) (node (lf 93696104730989123407855654) (lf 1080976068271767596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65427317907479) (lf 1022424877082640398) (lf 65427317907479) (lf 65427317907479)) (node (lf 9335178535360133824700) (lf 1153012774004375572) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 2214797333) (lf 102263507681338) (lf 2214797333) (lf 2214797333)) (node (lf 2072765) (lf 1080966172666970164) (lf 2072765) (lf 2072765)) (node (lf 1810637) (lf 138003473989664) (lf 1810637) (lf 1810637)) (node (lf 3277089) (lf 828753594659684384) (lf 3277089) (lf 3277089))) (node (node (lf 19327623192) (lf 16107233392) (lf 19327623192) (lf 19327623192)) (node (lf 98530627489893313900199942) (lf 138550948364346) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859755) (lf 1022435875286089788) (lf 1859755) (lf 1859755)) (node (lf 3211609) (lf 1153024869840420902) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1237127) (lf 119857371734106) (lf 1237127) (lf 1237127)) (node (lf 105015240155303) (lf 1080966175754420282) (lf 105015240155303) (lf 105015240155303)) (node (lf 1513271052884082760) (lf 138555109113976) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 2023543) (lf 1153003977508569102) (lf 2023543) (lf 2023543))) (node (node (lf 14026940559) (lf 100064484048948) (lf 14026940559) (lf 14026940559)) (node (lf 135801968320663) (lf 139646433263660) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 1022420479438716948) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304358969585) (lf 8117450179329202356244) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1270064576834265098) (lf 112159112331340) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 12819226783) (lf 16912449588) (lf 12819226783) (lf 12819226783)) (node (lf 139652943790238) (lf 1130525563267301412) (lf 139652943790238) (lf 139652943790238)) (node (lf 3440943) (lf 999903577189629984) (lf 3440943) (lf 3440943))) (node (node (lf 92370051022980) (lf 136347495727111) (lf 92370051022980) (lf 92370051022980)) (node (lf 5436416069) (lf 136353133035596) (lf 5436416069) (lf 5436416069)) (node (lf 138554573168844) (lf 1022431477776384068) (lf 138554573168844) (lf 138554573168844)) (node (lf 3424615) (lf 1153030368069730352) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1646727) (lf 139648581034110) (lf 1646727) (lf 1646727)) (node (lf 1369155862660481064) (lf 16107421808) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 1728659) (lf 15234719776) (lf 1728659) (lf 1728659)) (node (lf 16577650871) (lf 8191183109130111352846) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403111059) (lf 131950455947316) (lf 10403111059) (lf 10403111059)) (node (lf 12416639145) (lf 100067235512366) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 1022420479572934678) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 7305658333195195957270) (lf 3211529) (lf 3211529))) (node (node (lf 14832328853) (lf 9060532302) (lf 14832328853) (lf 14832328853)) (node (lf 17248542905) (lf 102266795671606) (lf 17248542905) (lf 17248542905)) (node (lf 8121098343) (lf 1022420481317765168) (lf 8121098343) (lf 8121098343)) (node (lf 3277113) (lf 7674638258362913259556) (lf 3277113) (lf 3277113))) (node (node (lf 1384489) (lf 139646903238758) (lf 1384489) (lf 1384489)) (node (lf 5302214723) (lf 1080983764853276750) (lf 5302214723) (lf 5302214723)) (node (lf 7583965233) (lf 1022438076188426328) (lf 7583965233) (lf 7583965233)) (node (lf 3482023) (lf 8191291218610912624696) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1153043563014766652) (lf 1335429)) (node (lf 3959808043) (lf 10603839532) (lf 3959808043) (lf 3959808043)) (node (lf 112713566560397) (lf 138552827412566) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 8191093036038052151308) (lf 811059) (lf 811059))) (node (node (lf 13624254603) (lf 136347495268359) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286613) (lf 138546787024940) (lf 33538930286613) (lf 33538930286613)) (node (lf 990910679371776148) (lf 1130525561656688652) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2056411) (lf 1153003977911222292) (lf 2056411) (lf 2056411))) (node (node (lf 118208171532435) (lf 1116992772072472630) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150620029082) (lf 139649654702126) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810525) (lf 124805575901216) (lf 1810525) (lf 1810525)) (node (lf 3293461) (lf 1153022670011826202) (lf 3293461) (lf 3293461))) (node (node (lf 105014031999119) (lf 1080983766396960858) (lf 105014031999119) (lf 105014031999119)) (node (lf 11953832472922519257092) (lf 8855355991966666555450) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 811051) (lf 1022438074040942648) (lf 811051) (lf 811051)) (node (lf 3408207) (lf 8191345250811324891172) (lf 3408207) (lf 3408207)))) (node (node (node (lf 303109) (lf 95668115193861) (lf 8191345269503022563398) (lf 303109)) (node (lf 1433647) (lf 102265185058868) (lf 1433647) (lf 1433647)) (node (lf 52232104534087) (lf 835684) (lf 52232104534087) (lf 52232104534087)) (node (lf 1728691) (lf 8117450174931155845132) (lf 1728691) (lf 1728691))) (node (node (lf 1215997189164187654) (lf 11678048302) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 101717107957927) (lf 1144031961552699436) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881991) (lf 1022435872199081998) (lf 122610110881991) (lf 122610110881991)) (node (lf 14093884496544902398014) (lf 7010591491709087449108) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5972959257) (lf 1080966174210916410) (lf 5972959257) (lf 5972959257)) (node (lf 69823216705583) (lf 112156897542196) (lf 69823216705583) (lf 69823216705583)) (node (lf 52232909938767) (lf 1022413883442593828) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260709) (lf 846777889042399264) (lf 3260709) (lf 3260709))) (node (node (lf 11208532131) (lf 16644104312) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 1144016568390025274) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584194661) (lf 1022439173821022268) (lf 7584194661) (lf 7584194661)) (node (lf 3391835) (lf 1153030367398641702) (lf 3391835) (lf 3391835)))) (node (node (node (lf 335879) (lf 1294471) (lf 335879) (lf 335879)) (node (lf 105015105872015) (lf 13691502668) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912656949392) (lf 139646433280100) (lf 114912656949392) (lf 114912656949392)) (node (lf 8121147447) (lf 6125057700878335901710) (lf 8121147447) (lf 8121147447))) (node (node (lf 936845489248256140) (lf 112159112134708) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 9076626847213796245654) (lf 139646433280044) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882121) (lf 936830092997951508) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249050873) (lf 1153035863748902932) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698143899) (lf 1080976069681348684) (lf 14698143899) (lf 14698143899)) (node (lf 105015911309471) (lf 136347495727156) (lf 105015911309471) (lf 105015911309471)) (node (lf 811075) (lf 1022418281623388198) (lf 811075) (lf 811075)) (node (lf 3244337) (lf 990906273405468704) (lf 3244337) (lf 3244337))) (node (node (lf 30239724216359) (lf 139646433263621) (lf 30239724216359) (lf 30239724216359)) (node (lf 663625) (lf 1080976068271964236) (lf 663625) (lf 663625)) (node (lf 7584211023) (lf 1130525565414785092) (lf 7584211023) (lf 7584211023)) (node (lf 3260777) (lf 1153042462697816112) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1646725) (lf 9060122668) (lf 1646725) (lf 1646725)) (node (lf 16174686377) (lf 131951999451236) (lf 16174686377) (lf 16174686377)) (node (lf 14832836819) (lf 1022399588180606988) (lf 14832836819) (lf 14832836819)) (node (lf 13872496543863466033208) (lf 8117423154432903200782) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14161240211) (lf 139646903238708) (lf 14161240211) (lf 14161240211)) (node (lf 136901614297241) (lf 112161863598126) (lf 136901614297241) (lf 136901614297241)) (node (lf 52232909905947) (lf 1022435872735952918) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326217) (lf 7674674279463350894614) (lf 3326217) (lf 3326217))) (node (node (lf 12684796045) (lf 138547391594574) (lf 12684796045) (lf 12684796045)) (node (lf 17248526513) (lf 117659958689846) (lf 17248526513) (lf 17248526513)) (node (lf 7584129097) (lf 936845486160740400) (lf 7584129097) (lf 7584129097)) (node (lf 3440955) (lf 7231952429390097743908) (lf 3440955) (lf 3440955))) (node (node (lf 335911) (lf 1135039056419192944) (lf 335911) (lf 335911)) (node (lf 14698520779) (lf 16107044942) (lf 14698520779) (lf 14698520779)) (node (lf 141303419347121) (lf 140752723869788) (lf 141303419347121) (lf 141303419347121)) (node (lf 3473779) (lf 7305766440476973973564) (lf 3473779) (lf 3473779)))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 8117450201319434911804) (lf 90119)) (node (lf 401449) (lf 1135043454599921784) (lf 401449) (lf 401449)) (node (lf 51132458688581) (lf 136347495727182) (lf 51132458688581) (lf 51132458688581)) (node (lf 1085498367919390896) (lf 7674512144379207122956) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1646745) (lf 360453) (lf 1646745) (lf 1646745)) (node (lf 3959857203) (lf 139648580960358) (lf 3959857203) (lf 3959857203)) (node (lf 14832836805) (lf 1022413881831981068) (lf 14832836805) (lf 14832836805)) (node (lf 1153058410315284664) (lf 8117504219226196017166) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1243022085866012676) (lf 100064484245558) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 34638710399003) (lf 963865984480493614) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584825608357357895706) (lf 1022413882771505178) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326221) (lf 1153024868766679062) (lf 3326221) (lf 3326221))) (node (node (lf 120956615032972) (lf 14362386518) (lf 120956615032972) (lf 120956615032972)) (node (lf 140750240546992) (lf 12214648886) (lf 140750240546992) (lf 140750240546992)) (node (lf 13282196226605658472488) (lf 140752723509296) (lf 13282196226605658472488) (lf 13282196226605658472488)) (node (lf 3350935) (lf 8117414159328276348964) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 10604306437) (lf 1153040264614051902) (lf 1597575)) (node (lf 12550758563) (lf 138549069316140) (lf 12550758563) (lf 12550758563)) (node (lf 130305886822541) (lf 1117010363385954390) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007267) (lf 6789194529629104635916) (lf 2007267) (lf 2007267))) (node (node (lf 13624369291) (lf 95666437521454) (lf 13624369291) (lf 13624369291)) (node (lf 93091568025198314593337364) (lf 102261292744748) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 124804099473422) (lf 1761367) (lf 1761367)) (node (lf 14020088513050138345532) (lf 999880487445200916) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 7896026205551489900678) (lf 918836587491065914) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 33539064504365) (lf 9372026949020989390894) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832853197) (lf 124807186710560) (lf 14832853197) (lf 14832853197)) (node (lf 3277079) (lf 1153042461221421082) (lf 3277079) (lf 3277079))) (node (node (lf 999886538786652302) (lf 835589) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 13758963909) (lf 119859250413626) (lf 13758963909) (lf 13758963909)) (node (lf 1941707) (lf 882808887701962812) (lf 1941707) (lf 1941707)) (node (lf 3211601) (lf 1153018272770555942) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1613957) (lf 100066162417718) (lf 1153042464845299792) (lf 1613957)) (node (lf 34637904994319) (lf 139648580960308) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644899552838074382) (lf 16107044966) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121131061) (lf 1153035863212032012) (lf 8121131061) (lf 8121131061))) (node (node (lf 6420178585566483398790) (lf 1080959577141149742) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101717107859607) (lf 819244) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 1022401787740766228) (lf 118211661586583) (lf 118211661586583)) (node (lf 140203773386943) (lf 7010609506107596963860) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12416393365) (lf 1144016568860000314) (lf 12416393365) (lf 12416393365)) (node (lf 12819325111) (lf 14630469684) (lf 12819325111) (lf 12819325111)) (node (lf 140202699612375) (lf 1022424878559035428) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260711) (lf 999900278654697504) (lf 3260711) (lf 3260711))) (node (node (lf 29140078338083) (lf 17046741118) (lf 29140078338083) (lf 29140078338083)) (node (lf 117661167575174) (lf 9372080998813587701818) (lf 117661167575174) (lf 117661167575174)) (node (lf 7315693613) (lf 140754334220348) (lf 7315693613) (lf 7315693613)) (node (lf 3318163) (lf 7231952435987167510576) (lf 3318163) (lf 3318163)))) (node (node (node (lf 598041) (lf 131951999623280) (lf 598041) (lf 598041)) (node (lf 8781505959783715618958) (lf 1294414) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 1135039055815114854) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 7305658328797149446158) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570207763) (lf 1089588) (lf 5570207763) (lf 5570207763)) (node (lf 31339772813337) (lf 1144052852273938476) (lf 31339772813337) (lf 31339772813337)) (node (lf 16711885015) (lf 1022401787874983958) (lf 16711885015) (lf 16711885015)) (node (lf 3195139) (lf 828744798566613014) (lf 3195139) (lf 3195139))) (node (node (lf 14698373275) (lf 119855693643854) (lf 14698373275) (lf 14698373275)) (node (lf 140200551833775) (lf 138546787434548) (lf 140200551833775) (lf 140200551833775)) (node (lf 107598678076771388835266596) (lf 1022425978204897318) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473717) (lf 6936723459416915230756) (lf 3473717) (lf 3473717))) (node (node (lf 88859811120685952419553286) (lf 131950455947366) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399365) (lf 14362001486) (lf 14027399365) (lf 14027399365)) (node (lf 8523735119) (lf 1022438074980466758) (lf 8523735119) (lf 8523735119)) (node (lf 3457387) (lf 8117414170323392626744) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286731) (lf 3416479) (lf 1153030368875036732) (lf 286731)) (node (lf 12416524455) (lf 1144050653854679160) (lf 12416524455) (lf 12416524455)) (node (lf 44535388872717) (lf 119861129461846) (lf 44535388872717) (lf 44535388872717)) (node (lf 974965) (lf 1153006176397639692) (lf 974965) (lf 974965))) (node (node (lf 1006739467) (lf 8926314540) (lf 1006739467) (lf 1006739467)) (node (lf 12550856883) (lf 95664357097516) (lf 12550856883) (lf 12550856883)) (node (lf 14564237461) (lf 1022421578413490188) (lf 14564237461) (lf 14564237461)) (node (lf 1153058410180837560) (lf 1153042460416114702) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1237015) (lf 12214255623) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 8855419035764380090414) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245066907) (lf 1022421579353014298) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 1153035863883120662) (lf 3260687) (lf 3260687))) (node (node (lf 120958896734348) (lf 1080981567373705302) (lf 120958896734348) (lf 120958896734348)) (node (lf 13356277955) (lf 139650191573046) (lf 13356277955) (lf 13356277955)) (node (lf 1007725) (lf 1022420481854636088) (lf 1007725) (lf 1007725)) (node (lf 3342661) (lf 8191210142822503530532) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335443) (lf 9060515845) (lf 8191291225207982391364) (lf 1335443)) (node (lf 33538393350181) (lf 95668115456046) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132620) (lf 14630568026) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023651) (lf 7231952416195958210572) (lf 2023651) (lf 2023651))) (node (node (lf 1207006482449645572) (lf 837765197262700590) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 34638441930775) (lf 1144016568389681196) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106488855) (lf 1022418280012775438) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445872513900345131196) (lf 1153011674492731412) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2214797335) (lf 12483338298) (lf 2214797335) (lf 2214797335)) (node (lf 1548475) (lf 981886979388424244) (lf 1548475) (lf 1548475)) (node (lf 14832853197) (lf 124808529051680) (lf 14832853197) (lf 14832853197)) (node (lf 3178785) (lf 990882084149297184) (lf 3178785) (lf 3178785))) (node (node (lf 19327623192) (lf 16107044869) (lf 19327623192) (lf 19327623192)) (node (lf 56630151028807) (lf 12483084346) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958091) (lf 936852083230507068) (lf 1958091) (lf 1958091)) (node (lf 3424599) (lf 7010609516003201613862) (lf 3424599) (lf 3424599)))) (node (node (node (lf 319495) (lf 10604290126) (lf 319495) (lf 319495)) (node (lf 91277957943850287122169894) (lf 102265185222714) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1513254010252525640) (lf 136355548954736) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16980582645) (lf 6789068429939049660430) (lf 16980582645) (lf 16980582645))) (node (node (lf 783713206178758790) (lf 1135002772669693998) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 100617327796375) (lf 16912449580) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 1022413882368851988) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445881521099197104318) (lf 8191210134026410508308) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1269787) (lf 13691297868) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 835636) (lf 12819292335) (lf 12819292335)) (node (lf 139652943790294) (lf 1022435873675477028) (lf 139652943790294) (lf 139652943790294)) (node (lf 3457325) (lf 140750105313312) (lf 3457325) (lf 3457325))) (node (node (lf 88255274414891845003001860) (lf 9060532324) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416071) (lf 13691027532) (lf 5436416071) (lf 5436416071)) (node (lf 16980517101) (lf 1022435875420307518) (lf 16980517101) (lf 16980517101)) (node (lf 3457381) (lf 8117423173124600873008) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1187975) (lf 138549069389948) (lf 1187975) (lf 1187975)) (node (lf 62125695688745) (lf 1080983767940464730) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761491) (lf 9372063014101892137072) (lf 1761491) (lf 1761491)) (node (lf 16712130743) (lf 8117360104038119899150) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 8926314548) (lf 10403094675) (lf 10403094675)) (node (lf 11511025036863824265240) (lf 11677368366) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16711885001) (lf 1022413882503069718) (lf 16711885001) (lf 16711885001)) (node (lf 3514795) (lf 6125057705276382412822) (lf 3514795) (lf 3514795))) (node (node (lf 8043618172539877081226) (lf 8926298190) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819341489) (lf 1144046255204073524) (lf 12819341489) (lf 12819341489)) (node (lf 8121016421) (lf 140754334040102) (lf 8121016421) (lf 8121016421)) (node (lf 3424567) (lf 6789194542823244169252) (lf 3424567) (lf 3424567))) (node (node (lf 819747502366670982) (lf 138547391594598) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1663051) (lf 14630469710) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 1022438075651555408) (lf 16175194287) (lf 16175194287)) (node (lf 3375473) (lf 1153025970560024632) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 1153040264479834172) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 10603626540) (lf 1400875) (lf 1400875)) (node (lf 59929625468941) (lf 14362132566) (lf 59929625468941) (lf 59929625468941)) (node (lf 974931) (lf 6789140486433576091660) (lf 974931) (lf 974931))) (node (node (lf 9597722763) (lf 131948911886343) (lf 9597722763) (lf 9597722763)) (node (lf 12550824083) (lf 426028) (lf 12550824083) (lf 12550824083)) (node (lf 16443482261) (lf 1022435872064864268) (lf 16443482261) (lf 16443482261)) (node (lf 1007675) (lf 6789077440436839301140) (lf 1007675) (lf 1007675))) (node (node (lf 100615985504407) (lf 100064618659894) (lf 100615985504407) (lf 100615985504407)) (node (lf 103916399648923) (lf 131953073193006) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029609626) (lf 1022435873004388378) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195157) (lf 1153011674895384602) (lf 3195157) (lf 3195157))) (node (node (lf 105014032031887) (lf 14630838362) (lf 105014032031887) (lf 105014032031887)) (node (lf 8338874188302428700867) (lf 9372026953419035902006) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909387) (lf 936849884207251512) (lf 909387) (lf 909387)) (node (lf 3260743) (lf 1153030367264423972) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1089541) (lf 138547391594503) (lf 7969930297422576746566) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 1116988375703683118) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232238784583) (lf 139652607492186) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056371) (lf 1153024868095590412) (lf 2056371) (lf 2056371))) (node (node (lf 13758505101) (lf 981880385204600878) (lf 13758505101) (lf 13758505101)) (node (lf 93696104730989123407855638) (lf 639020) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 1022425976594284558) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089087) (lf 7674638249566820237332) (lf 2089087) (lf 2089087))) (node (node (lf 3825410069) (lf 102263507697722) (lf 3825410069) (lf 3825410069)) (node (lf 1564735) (lf 1135009369000722484) (lf 1564735) (lf 1564735)) (node (lf 2072797) (lf 124809468690464) (lf 2072797) (lf 2072797)) (node (lf 3326241) (lf 855775192826560544) (lf 3326241) (lf 3326241))) (node (node (lf 19327623192) (lf 16643981317) (lf 19327623192) (lf 19327623192)) (node (lf 98531217785703672605851654) (lf 139650460008506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1663147) (lf 990895278759051324) (lf 1663147) (lf 1663147)) (node (lf 3227993) (lf 7231979452087373643814) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1368199) (lf 1294341) (lf 1368199) (lf 1368199)) (node (lf 97318524477583) (lf 1116994972773449786) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178579145) (lf 139654620758136) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523817079) (lf 1153006176531857422) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456909) (lf 100064618266676) (lf 11879456909) (lf 11879456909)) (node (lf 7010591510958326464662) (lf 131948912361516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 1022421578950361108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249067257) (lf 1153029266679037972) (lf 17249067257) (lf 17249067257))) (node (node (lf 10671579283) (lf 112156897542151) (lf 10671579283) (lf 10671579283)) (node (lf 17114325167) (lf 17046683700) (lf 17114325167) (lf 17114325167)) (node (lf 139652943757470) (lf 140752723410980) (lf 139652943757470) (lf 139652943757470)) (node (lf 3457327) (lf 140750239547424) (lf 3457327) (lf 3457327))) (node (node (lf 11074289796) (lf 136348502524004) (lf 11074289796) (lf 11074289796)) (node (lf 5973286981) (lf 138552156323916) (lf 5973286981) (lf 5973286981)) (node (lf 1957999) (lf 1022435875822960708) (lf 1957999) (lf 1957999)) (node (lf 3457383) (lf 8117504237917893689392) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1187973) (lf 95666437472300) (lf 1187973) (lf 1187973)) (node (lf 11879702697) (lf 16644292728) (lf 11879702697) (lf 11879702697)) (node (lf 14698602707) (lf 138001326563388) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 1153022669206519822) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 136348368306228) (lf 12013723795) (lf 12013723795)) (node (lf 12416639129) (lf 837765193437495342) (lf 12416639129) (lf 12416639129)) (node (lf 52233044189211) (lf 1022424877619511318) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227913) (lf 1153012774138593302) (lf 3227913) (lf 3227913))) (node (node (lf 12684845197) (lf 131950321729614) (lf 12684845197) (lf 12684845197)) (node (lf 17248542897) (lf 112162400469046) (lf 17248542897) (lf 17248542897)) (node (lf 8121016393) (lf 1022421580829409328) (lf 8121016393) (lf 8121016393)) (node (lf 3309881) (lf 1153018272636338212) (lf 3309881) (lf 3309881))) (node (node (lf 2751782949) (lf 139646433280007) (lf 2751782949) (lf 2751782949)) (node (lf 6107553867) (lf 1135026961187029070) (lf 6107553867) (lf 6107553867)) (node (lf 13577312605488510795824) (lf 140751984681048) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3359091) (lf 1153035866164822072) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 7674728344649111994430) (lf 1597573)) (node (lf 3959775243) (lf 117658348077100) (lf 3959775243) (lf 3959775243)) (node (lf 121510062301381) (lf 139652339056726) (lf 121510062301381) (lf 121510062301381)) (node (lf 679987) (lf 1153011673955860492) (lf 679987) (lf 679987))) (node (node (lf 10403045515) (lf 138547391594540) (lf 10403045515) (lf 10403045515)) (node (lf 31339638464533) (lf 139646432870444) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269854691476) (lf 140752723214348) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2056379) (lf 6789095454835348815892) (lf 2056379) (lf 2056379))) (node (node (lf 118209782210711) (lf 1135007170581987382) (lf 118209782210711) (lf 118209782210711)) (node (lf 9224227824150619963546) (lf 95664357539886) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605901) (lf 124805710135328) (lf 68725718605901) (lf 68725718605901)) (node (lf 3326229) (lf 8191201130125690634266) (lf 3326229) (lf 3326229))) (node (node (lf 122606218043535) (lf 819205) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953940559313576148996) (lf 12482887738) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 109412288176133264657432618) (lf 1130524465097834552) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3440975) (lf 1153043561404153892) (lf 3440975) (lf 3440975)))) (node (node (node (lf 565253) (lf 95668115906606) (lf 1153042464174211142) (lf 565253)) (node (lf 26941189349415) (lf 112160789856308) (lf 26941189349415) (lf 26941189349415)) (node (lf 43435743043599) (lf 16107044964) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224480056518695862450) (lf 8191237151226128269324) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1216014781350232070) (lf 95666437914670) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 101717107957911) (lf 14630469676) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610110881943) (lf 1022438071222370318) (lf 122610110881943) (lf 122610110881943)) (node (lf 14093884496544365527102) (lf 7305739396888977145876) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5973155865) (lf 1116994971095728186) (lf 5973155865) (lf 5973155865)) (node (lf 69823216672815) (lf 639028) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364451415) (lf 1022418281489170468) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309861) (lf 855785088431357984) (lf 3309861) (lf 3309861))) (node (node (lf 12013838499) (lf 16912449541) (lf 12013838499) (lf 12013838499)) (node (lf 118210990497987) (lf 9298239979323086733370) (lf 118210990497987) (lf 118210990497987)) (node (lf 8389533805) (lf 1130525564877914172) (lf 8389533805) (lf 8389533805)) (node (lf 3440987) (lf 8117504232420335550502) (lf 3440987) (lf 3440987)))) (node (node (node (lf 598023) (lf 10604290148) (lf 598023) (lf 598023)) (node (lf 7010555477762724118670) (lf 112160790052940) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1080978823225868432) (lf 1135039055815114852) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8523800679) (lf 7010501416418004992014) (lf 8523800679) (lf 8523800679))) (node (node (lf 1204243) (lf 8926117940) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 1135039055815114796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549287205854838808) (lf 1022431474555158548) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 17249050865) (lf 8191345242015231868948) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550627475) (lf 1117004866834595916) (lf 12550627475) (lf 12550627475)) (node (lf 140200551866551) (lf 138546787418164) (lf 140200551866551) (lf 140200551866551)) (node (lf 811043) (lf 846767996055027750) (lf 811043) (lf 811043)) (node (lf 3260721) (lf 140751447654432) (lf 3260721) (lf 3260721))) (node (node (lf 56628540203047) (lf 139646903238756) (lf 56628540203047) (lf 56628540203047)) (node (lf 729161) (lf 1135019264605716556) (lf 729161) (lf 729161)) (node (lf 7584210991) (lf 140752723673156) (lf 7584210991) (lf 7584210991)) (node (lf 3309929) (lf 1153043562209460272) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1253521) (lf 100064484048940) (lf 1253521) (lf 1253521)) (node (lf 16174686353) (lf 139648580960356) (lf 16174686353) (lf 16174686353)) (node (lf 14564352197) (lf 1022401787203895308) (lf 14564352197) (lf 14564352197)) (node (lf 136905775325369) (lf 1153025967741452302) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7748434236364146507923) (lf 139647037456436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622825) (lf 11677581358) (lf 16711622825) (lf 16711622825)) (node (lf 52232909840411) (lf 1022438071759241238) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 7969822184643240591382) (lf 3178765) (lf 3178765))) (node (node (lf 14832279693) (lf 138547525812302) (lf 14832279693) (lf 14832279693)) (node (lf 17248493745) (lf 963870382527004726) (lf 17248493745) (lf 17248493745)) (node (lf 8121000009) (lf 1022431476434206768) (lf 8121000009) (lf 8121000009)) (node (lf 3473723) (lf 8117396144929766834212) (lf 3473723) (lf 3473723))) (node (node (lf 3288670245) (lf 1135039055815114759) (lf 3288670245) (lf 3288670245)) (node (lf 13758980235) (lf 16643981390) (lf 13758980235) (lf 13758980235)) (node (lf 132507057660081) (lf 140754334498910) (lf 132507057660081) (lf 132507057660081)) (node (lf 3539315) (lf 7674701321951836094524) (lf 3539315) (lf 3539315)))))))
set_option maxRecDepth 524288 in
private def p30656 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb6289ac4e7099d44ce3fa87ce8e13012c4038709017d44c639a81b48def200437b806aa25f1eb40d887870e6d44b63e68805102124e60a1808a84ab09540f6480f8f661c8640387208ff3203c3fc862090fb0ca4195887c91e324e419488f08df31be4035512b83622d7e5af8724a2531ed438bc8090e2d449e28f8bd8a24b0ca45525123953e0ca4557512187ae138a88fca990de9447639981b6a22703840894dff8a9e37fc34d91132237446c601853d183d446e29f854117cd444e34e869b214330dc5f78543181d37ae0a281208e0306bc8508700965b0a1c1448b2c8edf20143b74de18c9a356640287fb0c411ede40087b698271cbc5fbc8070e112fb60d887b716bf20043994aa78f4e2a6640487008b5b16b429f8bec8b5b304c2a18bf683a32a64553862d0b5a189430286030d0e446c10a80db03a23564045909900b22d7c4f841d183a2356602280471ab215946f04d6f86560ca443d41d181b618943168687042a446c34d869f01164264012805906f20be41b981d116be24e44fc88f1122e224c0e4832906763e0a5afcd6f0ad237aa0e8c21503a12a9e31685ad0c4a180c1f586849533444c34f8c431b8e2a645538b3295330ca45af832b1531446e31686250d0a052c3434aa7865a2a9a889c6250c5a444c3435119809a1c8c08951179342269404546f98df2040c3f6871aa15301ac85487b8a22b1edc40087a8a22716b41bc8604a223014c134473b90021cea4f1c9df13c6022a887c3790d0d443606a808aa217052c045510984f60e1a5f6c54117d9441e13f827d0115129634c853720ad127624e8629094942c634e85292161419634c865320c91ebe40287aea09b11c482647e38bba11342cf87e3088944163e487a2a16b036c04547838f121e0a3ebc7f50fad206634b833b21691aee40c87790d261aec30c830ca207420440550e58da6439285cc55b2171440619790e8a1ff197c2f086b88c2316cc31c85188a0b184428250fd8c560a5424d83a50069433e2e786df0d5d414e1fe84710a4e1462828c69f20a20c848298295052e433a395c8070e5543ee0d883d121f31cd487bd0a900d5414634f85b7044e08a482850f58e661dce4008772a1e70cbc86d50b7851e42da3f1c7e3101e1e723bbc7c70eed43c62ed86b8a1df17bc30447e78fce167a876c5ed0d91433633886c8901b1a7c31e8295052e433428d46eb8dd62032875c44d0bed430634a83f30b924302378c6f110161a92874c69f04460d2418f50e7844616e286dc15b21b5432e315863d093d1eee40d87ba8a0b1a5428385050b2e432a35fc6930d7d4396199869f21c7194c29b86b0a1c3179c35f507b8d3e41ea86fc5ed0d9d1ef633186bc8c231a4440c881d0de21bac40587bd0c211dd6035877505e5184628385050b22184435150dd8ca6127a86dc69f051e0d7418e50d988e611d401a44d78cea047c17044d189ae18c426850d78bd21a4c331833f0d7515ae2ad856aa1ab0d9c36550d38ac607b23f0c6f10fc2167a3e0c59f1016206c3f046ef8dde1f02838c5c90a3e11862a0869308c21a8c40586f10f76206483844618a820fdc2f386930c1e184435c84610a05434640787bca19f100c866c40100690fee1ff83fb0069118623087bc8fab1f5440f50cb8c2e1ae2864c5610ac600d2863c6610a861ae2862c8210d71430e10482031ef51fbe82c87eea183207437587bd10321bc4405851f0d46184428150bf8d261aea3bdc675023e0b6a3a9d0ad103109462ad859f0fc61bac3a987d3103a09442b584410d811bb62ad877b0efe1bac37687530fa61f9c128856b087e167a85ec28f065e42da3eac8050fa942ee10c826d049d416e82d859ea1730ecc2b550b78b6216b41a3831aa16b0a2418650b388ee19d42a4811f09b11ae634986b8a163194c35650af8f7642b640d880a8eaf1fd43ab50ab85e201ac3bac77521531fb437c50a7871e0f0a852c047013a107405c41d3808a082c0e950a38e2e4286404873082ab11dc28a415382aa00340a940f381e603c431f509f8c6618f4267509d8086051c04541d3837a074a1c9c0590725426e195830e87270e4c1e0509580ae425284cc057041e022a84bc3fd0b7142560f780330789424e2fa8f5e8e73202439c50918416015c0de81eea11f0954846c057041a07c23c8c8070f21422e34d866b211317c41ab86caa10f0bfc180808a8b1b16342c98621061a42163fd88050ef91e6e3cd859f0dde1fa2841c4770d3a146c20083c2a103206c3bc507f8d260a24331831520da1aea230c6eb1039116e22d808308c111ee23d851aa0fb1a4c19e85e9043a1afc8368310a0c7156432685c720c541ee18e831f0c5616a435a50798e4a200438650778cea18fa83ac26b046d41ce08f81a8a0e31a4c2f383f70d72185c281506f8d32174c1fe86b50c521462834c64b0b960cb435250618d264182187c69320d21bc4405830f0ef61bac40e90618d7a1afc307858b0d490c3e187861320c141b640e906b901e1dea834c6930ef2206418786190d79419e143830ca0cb14dc35650638392159a830c3110b261a9282fc69f065e0c6a82ec6930f761ef437886eb10162074351858b0d71416e40787e2a0b3206c40c50578ca61ad282ac6ef1045414e28c863d0641414628c847b88f211ec01a504f8ce61b42826c5290a25) (ReplayFast.packedGroup 6 0x7c602b81f08a2f1a7428b45158d3a1452191c69f0645146e34e851a8a271a7428945198d3a1462826c69d209914b6296906e8d631a6435843978ac20e5a065c0530195033e02980ce82470154091412580aa0492094c0550251049e02a8126819b014c06640c780a6031a064c053019102e602080b88243015409041d9808a07620eac04503a9075e02281d68753011c1d4431b8d3e0c6a18ec69f06390c7e34f831e86431a7c19050698d2241a235ac6990d691ace34c86b28d5f1a6435746ad8d321ab28afc05322bd4536348914c98771a4461d50538d3a414a4a5c0451295184634e8610a1a7015c869508b8dae422a70fc233045e387a372c6e5002d028e05185b8a2df17d47e043c5878a15841ca863ea2d718fc07f91658b6a16cc05490c8a0ab063c0c4809901711e8e82a87a2a2bf03548af51638c4e18bc342515f814603223b5c2850d2619340e482a50ed21d8c3c4881b104a1ffc3b586c10c4212c415b514d8d2a1a5c5d551418b8e072411b4c3b8d2a1a4c61d507580b213427dbc65109e21a22614c65f0cc230a217ece7f048a3eea17dc2fd05f53eae600854318393e8e7ce856520653e4633684d30c521a227a3c66d0ca2139c344468f9eb21594797468d8d1a188c3474f3187ca0fa41cb4ea7828a050c3444e5d8ca211c431f42fb85f6022a711cf311d4e0a7c7a3494b80e600940ea492380aa015c17048cd8ca213bc34246f18d221bc2036d13b00d9218e1a7838690570cf419c89228d4b21fc43b8339110501b60e888cd10c63eac03691610d4a229c47588d911fa171432487fb843a1d3a3bcc66f22811a960e8806d22c223344318fab0c961de42e586a5117e24d44ef82190e9f0cf47db46a5919a07444318fab00da1de48b081c90d4a1d3c45688d1067645923a7c7fb10551a960e888cd10c63eac036877903921d3c45488ad05f2086c352474f919a07448b08fab10561d3c19e8923126f194489c474f8432072448082f90d4b172c32586910d4a204c3fa874f20ea0e1a415c04503923e423fdc339067e251a3bcc87722c2218c7118883067a228a036c8cd03a2218c7d58691066e20ac03688a711d6236447785c5043a0a2418681df0cce179437688de80db074446688631f5620ac19b86911f46172c03688bf126a273410c906703be199c2f286ed12dd01b646681d110c63eac4158fa30b960a1432583370d22010c023855900da22b4460821b061a199c3bc877d1036201440587fb22e501b60e888cd10c63eac4158fa30392156400e80190b96192c036807b055607ac19b869100ee010400f8045008e01f410c893720ce1de440d87cb0e96202c8af856704761aa42d785ed0a3a105406583c30862256c4a58e5d12c524de0e48045229a24da7d5cd6f11b20cb4441482b866e218c7d585cb1056229c47588d511b20864324835311fa3ede2f486bb8d221aea415c5cb066e1a4401b86770c963edc4808913105622a410e828720ce15640e4877910361f2c3a587630ace08dc15282a922b3081c1ec813721553ede19b86911f6e22fc49a90670ef2206c40590689f6f19bc32583370d2207247db88ad050e086c1868779103619448b64fb78392006403b806d06a2031c17c801d00f607b40228e6522b20dbc7b682451eed3eae43d8fa3866e388e431864b0d2221dc441888d20ce1714378486380da01ec00e916303d60114020886322c245bc7d18fab065a229c47e88ef067e077c7b482351c453eae021804510ee228c43d888f067e077c7b482a11d653e8e036807b003a07ac022804722e245ac7d188a711d623bc19f81df1f6e15947b44fa380da01ec00e81eb008601040229175117e273419f81df1ed23ebc7118eb304620a7c7d183791f5545d62e581c9050a192c331806d00f600740f5804522ca45d415282ad1ed945d62ac86910086011c3b48789102e1ffc8b9c6a90c4214742338651094545ae02288d111fa277c4fa81c922d545c643b88a3111e0cfc0ef832f1f5d45be48988d5115221fc2e281c904320cb48b79171046d397e7b482451cbd45c6454806d00f600740f5804522ca090c7b6516f8d221d443c4881720d145960228f9090c701b403d801d22c60d2c8b2886310720cb442148638696217c03d801d00da458c0f5834b1072210c0e48862a2db1d8c15282e30d0d218e1a58045107e218c8b5c1df065e3d9a8b4c6490b8a459e34886a4a2cb0d2c42351638cde0a3c0f69144a2c319ac8a1515f8e9608dc13586049de33de477882b11ecd45763b3915b8fea1d3a8acc043008a3e2c766829f1fd5455e0e48f80a0cf0874833515583923e2a856c20921551aee35290ad0d751e863fa87a0a2a714fc35c46f18de21de28a8c2990c7d453e34b821d06720c323e7c7cf0fea1d9a8a6c1df1ed9452e3ab877ea10b421431051498392350a88fd11f00d5451e035911f0165451617c834705b1450e2f686caa2830be41a882d8a27f0be41a883869cbb08642e381c91cb9233632888cc92fb153487648cd83a22334508866b0bda1a1c30283730d952336466897ca27b11c429584a2919b233489dc5ef04f61812466c9d9113e27bc03d806d003a07b403e801f0786171c4668219003201dc06580452272247c72e81c911f5397632f85e70d260cfc0ef8e5d1ed610fc128513985f219bc3435137851e)) (q (ReplayFast.packedGroup 6 0x137a394c7990e51496e1ce87870e0d496604284f2a4af036c232525580fe13ca929c42308c9494606c8462a49f044400981e0a49b19443358686a4971944343524988e214ac923c15d0a2945ee1fe917aa48b188c318849ea48717c41b586cea48316842d7842ea47f1e1c38f523d8ada309a91dc0890102118a16fc3d30ded0b5e16f863305ad48e623f848d0c7d482e068920aa46f03ec31f523580620f02919c0e1020548c6082800d015948be2608804a45b0b2415f863ea4570b3c31f522981c6040a913c4c90781487e14f921ea44b1c8c38b8102a4470034057522181c2040c38a87210fd9487e0338069039e042439fc73f0e39487615881bb03c9486e04780bf0e162a640575219812e034406452178c7618bc16e52158c2a1874909d0bf242341b4186520f84260752906c66f05b1482e04b80b8a41314fc61646198c320c32903c1f903ee3dd2902c093017d480e6f285691ad51f1e16181268b131bd43e38588a40318cc8ffc63d09a547f61f08804839706ec0e551fb8a6a127a83bc69f051e41da8fcc5e90d8147de3b282a6a3eb080c87b4347851e0d1c18e51f3869a0cbc18e831f0c6616c436551f18e0a1c6a8f7cb51187e072456551ed81ea048a8f5c28f0c7d47a614783470635479e1a382f9065e0e0a8f2c3290fe5478e2f486be8feb19cc2f887f4a3c319646ac51df852207b28eec1c90549476e32882f90d1147661fb85eb088d473632585cb2399475e2e48bd2a3ab0c8c0bd831aa3a71b5c8e8c66b0d99470e04b8034a36717c48d94c6f8cc6197463751878512470a82ec5c9230d141682e8504a39f050409051cd865a1aa28e5c55b0cce3562404c5eb10114726114831ea38f1f6c40550f9a1f206ba8e2c38f0941470e1428b34a383051409351bf83be3eba8dec083075146ee1d4849ca37311bc24f4507a15e141a8dbc3a50935463e8c786d0a36b0ddc36851b386ae1b428d8c21b050e0c4a8d7c3fd0a5e14628d6c5c50c921a8a8d5c5390d6946a605080ce8b2f0d248c64591a0ba140c2c885970d461d4c35c51a7866a1aca8d2c4710935468e3a99166a34306fc0ea519f82ce0cbc828519d81aa09927afc5d50b710896237849a8187089406182649eb73d7c7ad84391cb5466e8688502a3330e743c3806aa32f1fe440e5195813e031a8c9c65109de1a228c8c1430241463e2d8831e84430994133822103dd4636111831aa317461c2834f61813e033a7a4cf610cf63d228c4c6f50ec209ca8c3d0af0d51461619a90c6a3071b9c38551818e421ba28bfc09f019145f62f882798cd61b2213bc27904ee022a8bdc52722f311c4289517786ae45d62f886cea2e7172435151718ce241ba8b6c5c90a3e435485786a2a2c30a1c6ac514781aa03328a2c5390ba61aca889c4bd09e543f62e985390d594356234851f21770fcc28150838422076283fc3f70a05419e07a81209cbb1bd43b0827492fb0cd435747af8b8a1aa218ac21d06291e7e10881d4896f1e7c3d784b69037034c066480984321f9a403cffb0cf6412a402c38f07811dae330876a900719348b642518bd60942400c29721f91bb62f586ec8fc700e48a3458f87e21f8a23dc69d08f516362c7858c8fff016484147fd867641fa3fbc69d1cb91fd634d90d48fe71a5c83347ed809a444a3f5c69b12f9095602b82548fcb0a3c8a245df8bbe42ea3dec6930f791f761f5845c86231a5c18841cd807a07320e7c03d039d072e01e81ca873b00fc1ce439f807e0e7a058c039016102b601c80ac815f00e405740b3807202ca089c04d0225045602681148223013408841058076041205ec04b017902fe02580be8183012c06041e3809e078a0f2c04f03c9078602781e0821300ec08443a1807e0e820f3c04f03cd041e01d8106820700ec08143b780a20eda1dcc05107710ed602883b4877b01441de43bb80a20eea35ec6930d791f6e40d87e4802f1fb400b47478fda1d1a39ec7ed0e791c163f687048f931fb43ee475f8fda1d7a387c7ed0e1d1eae3f687aa8f2f1fb43cb479590021f6a3c6c8010f191d1640087448e4b2004392471990021c623c4c8010f291da63c487688ea31e243a847b18f921ec23f3c7f50fcd1f7e3fa87f28f9b20144014765900a1d923c7c8050f991e1e3c3878e8f5b1e1c3d647998f0e1e623e3c7c70fbd1d863e387608e931f1c3a4473f8f8e1cfa373c8090dcd1f0e40487c28f1720243c546e5900e1b923e2c8070f891e1640387848e83201c3a046218ffe18823f4c7fd0c411f963fb86208b3f1fac2cf46fd8fd2167a37dc7e50b3d01ae37e806a8deb1bec03546f38dea01aa374c6f300d5005e37480168dcf1b9c00b50e18d264382186c69706190c5634b831486271a5c18946a38d221a8a354c6910d511a9e34886a68d831a4c36045078d2a141a285c6950a15140e34a85028a131a5428445678ab2159a798c5611e6137ae02a8deaa2871a6c8b050ed8d36450a0e8c69903a1437e34d90dea19f1a6486750e38d3643b2866c69b2199415e34c9056a18f1a6487150a780b2429a844c5e7218d055634e8154a0df1a6c84441eb80ae07aa0f6c05703d907be02b81ee83e7015c0f943c980b20f221e1c05907850f0602c83c0878f01641e346cd8d361b32365c69b0d951b3e34d86ce8d931a6c36446d18d361b42827c69b209d) (ReplayFast.packedGroup 6 0x4e061269380a73310dc9b85397837607829cac03f07aa43da9c9c701015d4e461f2808aa71f024c998538d80724d060979340a717014487c53898f3201aa9c3c3d921f14e16018937ca707035406453818ad2079a9bfc09126ed447e048911f26ed4df626083c08f270ee43c9839ea6f70f8c1e05379884211729bbc40f015d4dd604880aea6e704d49ac5371879e0ed29b7c4f714d94db6097936ba256044a9b4c52b244b11c428c4b5d825a48945ae5367811e02fa9b2d27902454d8e0d790f505e14d8638b935aa6bf052c84c42cd859a0b4c31f51438daa450a9aec3e507814d6e39881b6a6b303849865357881a0e729aac19126514d4e25983b4858b03b40ce812285770b1415d863ea69b2a643c5934ca6a319cc366487588e21452439c87510e6022a9a7d22d02494d3620a839d002202ba9a5c05105bd4d260df8298a68f0064010808aa68b0f3c21b844ea673065499c5231953248c292dc015001a105492d80aea68710540575341809a43e21c8c39107511f4e3fc87d30ad54cfe028838b23314cf65e78c2d0a3e310a99dc1352451027604d809d0b714ce625f9328a66f00ec0db87310e661c5c37b800902054cd621d80bea667093405e5331887202fa37cc03b0df14cbe01d813907b61be2996c19723294cae32986b0a65305148f6532788de1362992c3eb08c94c8e1e6838b076a0e743c9c78b0f25096e321916684a7094c12d85b8a64306548f6531f895e044a20dc0d90836027405c531d81c60a7c082531b828a12fc09151f5807a04cc02683df23e94c6609780e922560442894c139020644a426f44c5898a03e4091531781ea37aa1e4c3c70792020c01680caa62b11bc2738651094148860969220a6271e5c87b800507694c46231845d0ba210c2987c0a104a6032a986c1b12146040a985c03f07ae43da984c09301794c1e666856919b54c1604f90c8a607015407a90c902b20482980d2f31a7e363c1508cd0a5ff17d469752fd99924bee09c8d30968315a45a052f9825a2d76070811096b32d645ae857516b5072e15081caa5ef04f409a8ce0a5eb0b1c0f7523d81a2025c0634c2b812202b2611c5630f3d2dae615923d18452d965b58b64a5e74bcc66a829b19954bce14e829f1a854bc66b0829d19994bbe10181fd1a754bb601f803d1a8d4bae1ee83d91ba94ba697486f2a4631c5c91852e98e2e0422655c04f009632aa973c09701954b9610381fd1ab54b3e1f292ce9bdf1c9c0894c278fce1dfc1894c259bde17d46c14c219842309c2bd8c24901f044c40784de96d715b45b552e397ee02f2970c0910e0202b296fc563241d37d66ce867b1be94b7696e8c3d0af6311a96ec56f0aea30fa96dd0810ec54b666848d03053e331a96bc5651a554b560978112a5a701440268cf8a5a318bc31c8561078613526fccdf90cf63682967c561097a0f02966ca9901594b2e20f92c987ce0ea2854c04321514b1e2a683eb24aa118a1d0c06b0f0e0e82962c3e701b2108423252c3935a26942b689b4a583268c4d5856d1365494e06c9252a57f036422e52bd8e821ba295dc54314cd4ae66918d1d053e3322854c0ef0132432284ac0db08c5330e0b28161006933062ed8657217d275629f8ba280b7013402d8e5491f342a426f44cd8f2e1ee202dc04f1cda014474280551986330402d82d5059e0b1c73b89d50982133474581d311f239924eace77009e39b40288e8523fa3a044ea81d31cca23e42b28e8b11da124495c49d580a23a148fe8e77009e39b466183c501120f948c98e8b25663a044ea8e6480b7013c73680511d0a330c660805b03de00bc0e192bb099a425409252bb80a23a140278e6d00b607bc01792b71d164244732865124ce39dc47cc65113aa19ec74088f909324ae614f8e52a56f0514260812480b7013c73690911cca01447428089010a016c74584c1078200c4092405b809e39b41078e77010a136c33d868d11f20a7c72980ed00b6396a4eac67b0aca2752266c4c7099a18fa915c1b50e621c5c0825095810e02141e09095072a0b54915405f841e07ba02dc0511d0a016c02f8125094e13040d78e8b0e664ad63db84dea56706f40ea50fd8ca643f2958c295044e0c6a94ec66b25394abe06d8384a55b0e0c300838088f705b4406816d08f60c8a406c63d101911ee2db8227045211ea955d0870d194aa633190bea54f0ff428952a584260762951c19b0aa943562508425093d417686a851f20b94a862e5929fa3461ae2306c331219d182e30685a10c1542be35190af20fd4a761a6929b8dae1b2a94cc02f03d5151e2a386d0a52f050c093480d8a36100c40651538cc2454a94ac66f23d54a4e2999056a3d71a7c8f548258f06209485f529184e202b454c875aa51f42fc2cc830ca51b17b4866528b8fce1fa2944c2850fb51e861d990890a8620843d08444a50f086c1865285837a07aa941c3fd08020ea2940c64b0652459a3f7c7ef0d7149fe23b91aea4fb09340f0527b824a49e607c80f70c7d49de00a800d087202fc1da92758f321c4a939d2650dd149c60a284c1024549be0708104886716842d7842c885710cc2d3842aa25f44bc227526d852a089c190526b820a1c7617787770e3949a62b481e2a4cf050c10782c7060549963908110a4c700e437452618072013407086f8a4bf01a4032925d97da))) (q (q (ReplayFast.packedGroup 6 0x86c41254b183be1df43b782b4a95f207c36054ad82325182a55c3350d6552a62268b9ea94f150c5cf54a5865a468aa51c1430249528610e8b5ea8070ccca01541b87e2506a23dc54b08f5527e2f386b8a93b195c878549b8bb6454aa4cc2e3070d525e3e782a8a5b70a1c10d81c906264b6c15450ef84f643ba909c33d0bd2087490954958a822f22a49c5c30b822ac2a48c6930ab6178494546b38b9e1b7c359548f903a41ac39654398e5e06d25afc5eb07e21f8221ec3f728710fe633983f58aa21b3212fc27b04bd0c26147832f0b2d0a365af8114851717842ad833d0fae0c24146828b0fce0fe41fa843d0dce15ac3a181fd03c152362f3948b8b964ebaa44d2930355521e3759068a84f156ca1347b1865e1ec22b5c5e10ad51d3e195821b0b961d3aa42c53f14d5520e8c692b103d952060b3947f865e0d1aa3ec57b1879471e14391c7250151ee2de87e6a8f3172c9fa54778312063c04c816ea8eb083414054738ce60d4c9d2547197ae30042268c50a8db51b459d546f8cea11dc08f854909a550961489424a8d70574a35546d96a2113459f546b8a920552a34c55b0bc61f022a3c5f10ce2151a9fec14127f9519e2f491a2a8cb20548b954638b924fd2a2ec1df0ad516563498594a5770ccc86d461d8d2e41ac30e528fa57629aa310c5e928b916763be859c8b2b16543108d590f06167640f928e8b2b16742ca5461835a06a4a2fc09f019551762f38afea8b70fdc404545994f629b42a08a66a8af15045cf50e78d3617c487353ab8ce60da49d554558a9a1b32a29c15b0aa151461b486730d95187630e87f8a89f0da482750738a9a41ca944c1a50d86069a569cad30ade2b5a3cdc65d251110663cd8418a2331b9c096911886d719c42f8854d06d551362f8836b86d61b42a25c55b0bc60fdc3f35449a41606128f0c55b23c11da63b48816a88f1c643d454458b6618fa30ec59d0c3a0c32a21c6290a31510656a856d15b950fe09d90f8a87b0fc43f3543b8e8a0792a1cc5eb0fcd1d1e0f087470e4d50de04481eca86b2a9c2275433837a07b2a18c0bf285f304c0d8539381224e4a915c135245512e6332855b07ee14f41d984b90df9508e2ad9422a2a3156c332928a806700c40199150a85b045c0a6542b8ab6178c3f3542988ee18faa13c5e30fc150961498034a84719946ac43678be20d9c8274bdf8b8216f45ef5421806205baa0fc0fd02dd425e2e89096a83b035c05c541b8b9a1f9aa0cc0f52745505e1fb850aa1d717748755415883a109c2dc54138b4216bc2145411831e035c82a518d86b64632a07c06b0f5a113aa06c20f03d9502e2b68c6ca813051409154078aea3172a02c05500a606b2a01c15b063d1ec60ad831c89731ec425c5401851e0d74191519b84460d841914771a2a611a429f919b10391d5e10e828903be0ad412787570ee14ffe0a18122a7fb03b4091447988f21004289450787e6147c28391ac984f1a5c61353e5901616649f2518b87e6147c8c553fb8d661ac42d086230d954fe6196821904da41a48a093f78ea2205a8d1d1a3217d4fd6940910323c94a1e1aa83848e5b0a1c1939286802f005c39681508ed715643b542518d2609423e9c55b0fa54cde09a9336a5571b8495548018c7a20029f3c5bf27cd4fce09e925ca67f0f3499f531380a24c4a9f8c135261949ae09b926a878b01641e2458f8b82163a412c66310490bc609f82f0a79b0f7c9e6536d81d24db29c0c1fd27014ebe32b93aea7df04bc0d849d593aa2e9a930c12f24c14fb609d81ae8f43179c3d0521587ce11722cac59524294fa614493e8a553176c95453db828a4f6a9ebc14327ad4f2e1ef93caa79304dc9e4531d826e4c7298fc133263d072e0fb81caa7d704bc97053dd826a040a934c1fd24d1476e33791daa61f05149ee42c582820b12913c3e3244d1f1e0a187c6a3af16fc8eb47ed825a1fb23f5c6710fd5095610682548fcb19bc3f252e384e64b8c3ac528584164a12973c0d3261d016e025805aa527034497345a58ba64a4a0e8c5a503a1429e1f090a6904b0cec4128818a7d3086c19d830ca7cf468c95450e38cd6438a9f2d08106194f8e19a90ce8b17162c2c99212a7c3056c874510b842a442a9efc3a9005a02e29eec4c302494f6e16384bb02494f661f183c6a7af0b24181866d0249121624284990c7d45fe0c8917e899b12ac9eb84cd09bd4f5e255843707690bc633d82f0a28f067c8a353d5809a04cc37b41cd83fa15940dd81cc8147034c065930f01454f4e06a93d1833245fa9e7c0e30272040a9e6c209027e1bda9e5c13f0cf6138a005c03f0f1a1bdc005839ca32b034c8ca53c9853e0422384c72f001a1c229e3c245261148de202845c814f036491b40a5814e02942dc53c5883e063a9e1c0d508b94f062e885b8a77f19c487650e38daa438a9dec5f106d61b2a9ddc16302be432220cc3f108314ee62b086390c5e133c9dbc3e307854956006811084cf020c92a425f84ce16c412f45d98ab617643f053b5902644cc2b3518d851e46329d9c62b05b54ec62df9280a75f190c94f53ad843a1ff29d5c54b0d992d760708b5ca7530f541c5843726a548ce0969232a74f132409153a58db243b29d1c143058604829d0d0f709c31ee4270539f95324dd291bc421017103f607e9236a73b10449cdc08f015d) (ReplayFast.packedGroup 6 0x1baca37514b86764aa23c0c78118aa452c627881529a711ec5d9946fa7622d4a411c82318361ffea3790b30a921ffa411d08917fd1e065a99583229646146278c570bb655ec411878108f62ecc566872d064e4fa419b8313171629dc0a794d30d7214ec0d4811f17fe422460d558388f62eccac0c21b159946163699184a7cb16fc8b3514ba7ca452cac08bd50ba244eaac0cbff2b0211ec5d98acd04361a5c2e683f10dfa156c62455818bc631229f2c78108f62ecc58c958117160ce49f255818f0211ec5d9947318ae0cf49f2d3e5159955ee23d8bb3050e2d4aa7ac5e717fd452e8a58acca8b730cc8598c1aa2971b7c62a881520d22d4a127c339229e077c8a5824ea37f16fc9fa4f698ca61aba3aac28723ca0ca432594f48bbf11ec5d986d32762315223dcacd08f655ec19790e924da0d1c58c8b8b0bbe315c1a690e518aa2d4c19691be8bbf55ec19785df0c56516c18e45dfaaf60cbc1a38b8b16a60a148748b191892077c331847b0bbe1dbc15a945b05c62d4cabd832f21d22c641a38b8b1892077c93681f308f63ebc14d8f690f3e0e022efd57b065e43a458c8347171631240ef926d03e611ec56687550bbe516c6278faf219e0cb462a4295852a089c191545b869629da8dfcc4903e646fa85cc1c91a8920362f190b888f72d4c53b958118aa192c3d88283051e2e2c4068c5708f641a456649bd82b647ca23dc9bd137211ec6198acd18aa172c34888131022516c8e58c48901b1ec4ac08bff051e2e2c3318c550c962b3419685cb137a26e42f3880d0bce0a3c5c5866318aa192c566832d0b9630cc2a0929e901b05b4406853b253d164629f86610b21516e2348c1b0c360dac58c945b17fd56068728c572b022c6419f8b8b21e629daac0c3370446500c53b45098a1255fe1fb8bfeaafb026401a557b82b629daa14c69d285155e61a7826104ee046c17b82d6a9a7197c62453e58e5a2d4a2c5c58b29a64f948b3557786522d4a3edc2890d221f6c4059166aaeb192c5a95573a206540a138c23104e155c6192918ca57b156495e54a18d2e5282ab7c429030610b2ab6c6030c0a036c22e556b8b6e10a2ab4cfd30aca3ddaaadc15d0aad1ffe1f287fea57b171c40450f586e6182a57bc5e70bd22bda3a9c13b2ab50bbe87a82ee83cf4af40f346bf8ea61afaa68c32b29a1186635f86bd0b321862ab3c34d274955960ae91aeaac7171c3f350858d260a248428818aac3176c35f50af8b8a42baaafc66329a15576028804f0ad5556e17795598ee64472aabc359274955562f385410d71554e32886888a8f0d5c2a3504d8a5621d482681732aa3169c2525189840e4622aa7c6dd23090fe61a983f8aa9b139c2a8541f814a507aaa5d1f12465552636c8554aa8f10e47875545841243e2aa1c421093955061a99350aa7f1984878553d82ba414aa9dc359228554e61ac91d086d30da49a8516d8a7a45b2a9bc6570d7154d619a85a4aa67173c83255318b9e1b7c832552f838a0a62a96c487086554ae23784e709a5493e3928745249d54a604780bcaa4f049c090866d24f1549632786acaa470fa4023805301a6442aa65d1cd065a0724a658810a8cb1bbca32552188d214f483f551f87320404251551d901e000c47c551b8a7a4172a8cc0e10df154361f987e688f70d8c23d50978d3a425a178c20905e149de1e79276a9cf1b64a8653db8cc2539a2b5c65f0ad51ec61a587b097bf16fc5ef40f981f24f6aa8bc1bf241d49ce0279272aa2b174430255138ade3182a88d46101a606b2a58c2892962453aa87c1250052032aa86c3590a96437a51dc3391475542e2e88602aa130c9c57355078db2437a5adc5750ade2d6a20cc3f10831541619c8af2a8ab19c41ac9454a29f0a248a75503843a0c32875c5c121d5540682685a720ad51ae298946aa9ff0e3c1d454fd8a5621d2407c133101d2d0e1e990f88b2b053c0c542b7856e16541948b43152d53b60ae8188a87b1724a1e42b7856e53b456754fb8752128aa76c2b70676197460085e7217e207483594ec96870cac2ca42b7856e15ec563833b056e523c2bd8b4c856f0adc86386df067630fc56594f7168553e62d78430a9ef191414482e903921cb419394f5a9961df2280c61b0a021a5c10d85c30fcd53ce294932aa9e353b456754ef87d2128aa76c72d16a953ae0a781a6a25304341814b4396a22a7632990ce8f9b14aca35467d87be1bda15bc3250b2a0adc19a8325153a086c5a188248b3b0d5413045958cba190ca6842b78c8e0c9432e833b051216542ce87cd0ede1d9417482a70cfa0adc07083df095244a25a1c5e7168553a62e786df2275538e10d94e2a9cf179c2a186c0a9cb0d540d454d185120cec2c5916729a2534aa71c5db104953862d385af0c09537e040807f060553761718388a50f09ec94354db834e06a41aa9292a75b17a49d654d982b203140d554d7816a05640c543ff816a0ffc21754ad80fe52b2a6ac1410249534e2c591a2a9a3202c2cc90811031533e39781b2a99b0c3488186a8a7cf176c9f354cb8eca0a92a64caa520d22cc2a63c5bf0d4553161968a42a8a7059ca2954c3842a42728d5c5d32355530603f8280a97f176ca5ec5e717f952ee02a8053034947de8fb8810a97341648448beea7f71b4c9fd548fa91e3302a5bc1c91ef552d629894aaa967)) (q (ReplayFast.packedGroup 6 0xde41bd8604a247448cac6c32d06562ce286ad0d50751562e6468da9081e36c2893d12718b14eee46888d3277556266408d2104623472ac3c8a511464eeaac2cd031a0e08c463f5583902241a2ac0c20d21a532666c18d5104623262abfcd711a7e08c4644557b8402081469e55778ac609f413d81ecaaeb060424d52179a8a364414f8cd6a16351ac31390b1242d54de6ae85691b29548621083a8a6fb15849be54f5a1a60b6290bcc45242e0a2c2b78c4c95cb2b942b78adca9a74eec1905217a8d6189c6328c6d0ade42c463942558c5e18ec2b182db04aa485a96bd2d71a3953360ce9164a817502c6324ae7978e52d457383271a8552d663281c915cd51ee2b181d6a4d70a7c935546ba8d63112a37c03d040243e2893d127186d17662d985a30bb151ae629856d189950062b18561280151a60cf931a96c32d842b68b68a8b7378c6e9840f19254e8609e93a0a88b04f487c5443850e0ca415254179aae361c1188c9ea80f355c6d0829f19c950066618610a7c305cc085817d22c94e469c8857b0ada31aa9c8d40718c54e162fa8d86897311a425c52ffa5fe34829a7c2870c9a086c0e4914122ba0a9298bcd510aca3762982c6390c4e4aa61f4849ea54f00349ee521183922b828e7cd490aca374a8d5c0f52609469e1f5846296e32dc45b0856f16d1460e09a81aea2c308a40b59400a2b33b4475c82471ca515ae26984d50a760eac2b5510d87d644322b5d0ff0faa15aa12dc5cb04b5454e7ec8f9b0462391a1aec15b06ba0a3c08f919b00ee006406581a4a07b139c3424e8da08a3a3421c903ca2a33a24220903a9d23412482084391d21452e23b92a6a0ff01c403a90e309e619c4237907e8d5b1b7c35651098bce54da71cc56d175d38c61f29385256d38967128e391c620b0410781eaa17f041400981cea1631b8489c507f80aa016426c497792f225dc01a5073a30602fa62bc66f0fed31560479430989f052407684bf090212449a74c49882210ec90d4c4181da473a619c0592721306ea6f838097ff0cbc31e831c97ab064c98b4bb382864c825c5c81d20d6207c3b2882122b644cc2e3821b050e0c9c32681c9103208dc15282a922b2159a58cc535031d2b363db84e2849f179412746158c2a1f9a53bc32b04360cf43ddc5e90d75186e3dd861b20fd26ee19793e0936f085414048238b9652923edc51f22e51f0616c819305b91e060ef821d0dd9166640e85990d811bee23494168de30d5c8844613850e192ca6645d38c26459a296c6651019111e05d844688f711ec61986fb0a5a29da28dc69d288a146a296c47b186614ac23d8c330a5a174c62a452d88f630cc3788bd5066a14b437dc15d14ed1bc623d8c330d321b4ca5a8c57189e29dca358c1b17fe0fc422687a118911a6634c8a768d4f199ca58469988f630cc0ae84fb18aa14ac2e9c8750a960a2a2cdc72d0b1f41b49ed44fb8a6242c419a85a728861ac223dc4fb18aa0cd42cd8c1b08de13ec62a86530b1e315c34c847b17661a5c2d290cf17aa313c1f985db0b8214dc2528acd0b46086c62085590de2167c37d88210ea21e3c8a58b8b0cea18fc5a98291064e19340e481d71f0e08ec20a85668b372b3427d8c550b3654c4627459b88f62ecc10d858f18ae176c8a9881f0cc211a427d8c5508f62ecc34b83350ba6166c1f98bd523562d4c32091608ba7163c62b85db22a6208423d8bb30d2e1bc4620458f97fe13ec62a86a70ba62f541f98c410ab211ec5d98acd0436173c62785bb0d2e177482d87f10b1e306c53b836b163209b4875458f8d4e13ec62a8c410ab2174c5ea847b17661a5c566821b0b9e313c29e858f07663122378c55928f51a9e5ff84fb18aa1b4c3538c1b28aa29da353c4fb18aa1e0437795210a3a469a30fc6d312f9176605a84308a1315642e287c122d113ee27d847b17662b343ed8c4f0b960cac10d8c492afe11ec5d986970bb2202c35344fb959a1f6c62785cb08f62ecc10d850909f6312423d8bb30d2e176440589ba8a1311ec5d9850917160a2456685cb0656086c1898783102e26ea284cacd0b9611ec5d9832b04362d4c143864b0a12177e37883128a132b342848b530c9611ec5d9828705161f6c62785cb04361a5c27d84f914ee2ffc2ee85df0a9a306c8a88c488bbf0d4c23d8bb30d2e4d442ef94691891142614583530b9611ec5d9832b04361e043778509029e29dc5ff952120e6306a284c7810dde11ec5d988230626187c28447db851611ec5d9947317160a243ed847b1766086c195830d0f06205c2e589b68fb70a2ca398b8b0db217b42e5847b17660cac19b86cb277e19546248c1b2aea156c23487da90471e0c40b86a685170a2c2e58acc851711ec5d995771046313c62b847b176642fc62489b70cbe11ec5d9833d163217bc13d8a7706762e2c19b881310161f5c82c90810516085c13081db17fe15acaaa90890756516a145c47b17660cec14550bf98ae53d462b847b1766560435d49bb88f62ecc4dbd28116a5208e62b882315991aee35d89b70c264842411c47b17664aa423d8bb30656086c2ed85bf104626de85f860f0d75208ea37847b17660cac2df94d31026202c8408c4908f62ecc10d828b97fe43fc32f847b176629dc5c58697137626dcaaa828b18660c4c0a78822a8df176c23d8bb30676198c85f92a9903a) (ReplayFast.packedGroup 6 0x27842b883370b6a18ec57081df064627d4a6948ff91fe158c85881f303ae27842b88d3b065e4f8c52d81c9155d23fe2b190b103e625f44f08571066e16d431d831b141223fc6b04a5b977a0ce45904a3b96e22d8454886e116dd28a62b889e116d229fc19b83492162291c5438a5b14762c9451481c91a7e0ba42b68a9115161b845444b698ae20cdc2da863b20bd2bce4f98af2965316ac2da8b2780a6015c1344b258b5616d48488c2304c12776118929092fb189c2d189dd12f92bee1598cf08aff2abc5de83490ac6075c2bf8b3893c342c45c74571a1622e3c4f0857106de0df46e849f78c5e189c343459d8ac608340f743618b3a015c2d585b506c244442cec63b233515c64fb83492162158c2b0857106aa16746c881ef212255ec0448d45078600f46e58d2900a20f4ca1f45718ae2291a573c0430ac6158404f80ef00692b762df85c518c115c64fb89e10ae20d242b181d715220dc46bb92171a8a430c0be8173191e343c118809125212a461a4862f0b46189c89d86872a2527dea3d857113c216ac2d18af313e63514acd83710c0927ce59081c9152127862b889f713e627846d24ad5a85e02f24f0c9e115e60d5452349e18692363c4f090b10ac60b9456a8d6103e609748479091196635d46a1930115ba34348548c8d0462023c9484add81264b8c2b6835514fd2b561a48d8f05ce42c42b182b119ea2b7456a8085028207549794add8692363c2b1856101da4bcc0ea80890ad20f0c6d64ad58242064c0ce8d0d1a4e32cc54fd42f2611278602a805713c127ce2b889f3141b16d431d8a090b2e4eec1904a09a2462f1ca848b7293f333b42b48cf88b3b16ac2da859c93ef27cc6368571164a27dc56e8c5d0ac6075c8a48b6893ef18ec2cb8afb175d27ce2d186270d5e277636f86dd2a2515fe0e48d3e8ae3158c858823d03e615fc6b6857103be0cbc4fa90b1047a564ca3545718afe15c42b190b1047a07cc47f8d6c8aff15c42b190b1047a07cc2bf81df1ac60ddc1b88bb71ac2356c2da863b0642277464282332b0d27766b083491aba158c4ee81d7153e08bc69d49dd82e24bc22bfc57113f227d45d7857f13b9278667a82b11ac1277662e856316d22b740eb90b8932716d431d837706fa0c6a2bfc37128d515c62b190b1047a07cc2b88d6d0c5e189c1a485710d0e2b5411e90b103be4c1c62e94f716e115c611e85710cee1b743708c710afe077c4c98c5c8aff158c85881f3069235746b1820906e2347c6b0813b0652556417945718ac642c411e81f30692544c9c886df15ce35746b1820906ee0dc46ad8d1f1ac204ec2bf89dd1412318c5068c730ae22c9a4eec56f0aee27744f08b2718c915fe9c889f313ee31746358c6d0afe2c9e1958e5c95cf077c62e8c6d132717149fa8b68869342c402f834906ea2b9c5938b290672264c6b14b298b560d241bf85b52162017c1ba82612b362c9459086e10ade2ca2593c63b06920dec2da837506362ef45d7856f0ada2f143708bc093272b9c31d834906f616d41ba831b0b560dfc858805f04c2264c5708da513262b9c0ef85ab06920dfc2da90b100be0dd4130863b06f60c6c47f8b272a2631a436e940b06522d82593c34906ea16ac1bf85b52162017c130863b06f60c6c4c98ae703be23fc31390cf18da2bee1958adc95cf0d248588b91172615bc2b68b990dc22e5a570c33911fd264e2d5834906fe16d4858805f06ea0984acd8b2516421b842b7930691ff2ebc0ef8afa869342c402f85ab0b4644a41a488ff0c0a31a45cb81df25be484469d48ff869244a46c382e3216216d431d826b06e60c6c47f8c69172e2f043abc6670bca0ce43ab48ff842a264c0a590b1060618ec6c385b506e60c6c13586270b461abc17185ab0c0609fc03683eb220e278c50988a52b1a23fa1a4d129069218ec6c385b506e60c6c10a826b0c4e168c357899302960b8c8588c2315ce0c0c5938c6117822dbc194934f15c12c9e31385a31b0e1abc4c985ab0c0644ec13f806d07d6234c8434349a252189c2d18d870d5e42c402f85ab0ac61814a898c71164e0bfc1a481d516de2f0419492111a8544a66c390b100be17cc894959b0692189c2d186af2882502a894cb610c4e168c6c386af281616d431d912906e60c6cac783291c722ef2ac7cd871b8551068918dc2a2535104ace832d1ae9361e858805f22520db41bc958f2b3635b46c38dd098e3502c638559d84da5102acdcb25164e15b459049938c5e189c34289932a254c1e6358b9903be2ca2894c5ab0b6a0de41b68260869316ac2da863b0b2e0d241bc82609327168c2d5860504fa189c3178685216218e44c991290941264e2d185ab0c06181406d827d227642c402f86390ac2189c1f392cb093e42741e189928f6b480c27187b50e2e04149835597ab2e34b2a89d39108f6544c634559987be0f746f652cb8ac24b2aacbc5691a3d4ed62e28649276a46b2acac3d907be375a02fc56300bd37a66b685691bd1466ea69919aab2724944fc81df11a554166ef85651aad534e0b4816b21914846630921116dd51ae2da863b29a54f8ea828b3895cf2b9c5b94993a162015449289f911a64b440ef89931ad633b42578d669b0f090c6c350b1a8d642c431393e295cb1d4411d48ff91fe4d3c4a44ad595ca2b52ac8cd21045e349aac7c5ab0b46)))) (q (q (q (ReplayFast.packedGroup 6 0x28340ab8a649477147431c85b3029e146404980bb079e011c2b08627147610141d4807507d2127c99887130f5a114c53f851f0b46189c9f086b5181215b46054a7f97e215b45f94a3b879e113c3d2883b97ee4e3a3aed3851be51d66257880e8ae315841f395208a27015407a8a0c820b0f949be4013820a33642898013094e1d746eb85710992374c1e8883b02ea06040bf8d111b5234ac648813d0eb230ac4f9d2b50e0520ee3ae82ee8ae315c43aec75d00ae359428992cf1ba615a44d6475d9a56041466c8043021643240098513097e33dc253875d26da34423aec10519b205cc0b881591b5232443ac8a2084cb4b7423d4013820a336400993fd19ee0994021875d280218440b981711b5232443ac883a8ebb144c00985508ae333dc13282ef8c72189c24d4265820a33640ba8d1114fe34aa009c513020a336402185b30c7216d42b18627002601540a080ed264204940d0819f219234ac68882ab22c23724054817f02fa36a41838baf0936075c9678d471ba609941638d9302764fb4100829b05dd09962b48d64802733dc13280131a210996289810519b2010c317863b01de2a2c0ac819b219232d46e4805712462ca46b28571056622aa009c513020a336402186390ac615843138d2b025e29fc009817d1b5209946ea81b10216126c39792cf17ee374c9c78cb500a6470a132d319055604bc0828cd927b2374c0d8936d0e6612bc3b98dd7157219dc1328d9325be017c97692ef26950996155812f056208246b282f321220a6c6a340139a5629fc0a785131922062c5739319055627cc6c982b1002635943ae826493e727cc51d401385560abc00981a31b912b9e9f58c9094ff04bc0828cd9030205fc6d48a7f19212b863009256957b091c9714ab982922abe1f584f2952303b48644a8781da51a247fc19f09a9144e2d98a871bb6376447f8d1109ee18e4289856303ae351c6168b4703922afa47fc10519b223fc0b88c9091ff041466c8a8b196a376c69588ff17ee533a543c10519b22a1c6eb8175030205fc6888da91a56324409e8a7e9517014c5734a898ac24dea543c1050916336253fd2e10eb308d41198758941b158c2b080412af925f6106825721a51d86345857f8cf611ea082cd2b020a364c09b81af020a364c39983c51a8e04146c98c231af2081409b803b0ac615840ea808926961d821e2c7310e2e4f22082cd2b026a06bc39981051af2081c6958135078a00ec4be86f683e7081c9a54105941a07cc38b85630afe324402080990f3e05dc6a38da9054234ac09a810501be0384864805519ed15fe53f81f325be351c6958135246208d42bf4a7fa5be351c150857e94b709649964a0d941a34aa1e2c04f078a017c6b24a3b86f235e2514c2c100bd283668881f30e2e4cea4f9c5630462483c6a349e183ee43e22bfc3791b5107ce39181f30afe017a0f9c03b1aca013c0f98cf7025a07f4379897d8ac20f2c1e987618786374a0f9cd6512fa35e40fc804f007607cc3b086f292fb0dfc6ef4761826a34aa3accd47184635e22bfc2c705564be467b43c5809e01346b282c719ed07ce1e5959507a64df46e94013996a07cc0098d6483e7158c0f98265047a1d64138cbf72a51004e65a808f0096004c392813b007215840fd86f707964fb43978bf7017e4ccc47f8dc91bb60f0c0d08dd319ee0eb496a42658ac607bc0f990910b3a07d411e8270802732d404780ab0096158c00982650ec2064c0cd8cf71bb634ac070812f19b223fc386870b15321d141e28d6503e608f42bf48ff811e158499a80bf1baa11049db8dd2878b00e41e28d9302e64b7c6d48d47046a02b21e2c7250c5e18ec31a862703f60ac40f286f7022a0f2c25383b1078a374a3b0c0df1a22038c0748cd919ee010c02a91648aff32d4a9487110ec2158c0f790910b3a07d4138cd4704e235e2132c5ab0b6a15fc134859d04c915fe65a8dc90ae2037c2b181f31aca15fc67b80e90566344445588a9101915fe65a8dc9011e15fc5fb872f01be02ac02a88ff1a224594071804319b123fe02a8d2b11fe010c8c18cd891ff037c406c159219115c62b1823d049a15c22bfc563017a4ccc11e857183e635921b0c5ab0b4655dc302434980864f82173c2f900bd09862b7847a818b158c858857113c228a40eb88ff047a03141a187850e5e09841a48a5b03de01ec1b08b39177a2abc2bf82e7039206bc68e434991fe08f44be83251419098606288ff145227842b88337069216ac2da863b03b60acc15682690afe33c40c88322818b23fc4be89e10ae20cdc1a485ab0b6a0c1450480c503b60ab413089f31b1d031647f8a3b145225f418283490ae2278450490b114b616742d588ff0b6a0cdc132856303de02242b083c3165201ec062803503ea075c4068d3f1a92347415782e700a20f4c67590f901da00ec665480d92fa52d42b8833711fe2ca42b0856321620c145048a5b03de01ec51485ab0b6a167413280c5006a278431c863b02ae29fc07f811d189a199c62291690392204c55c8abd0fae203253fc8ff0ae20cdc59485610ac642c40f7807b145216ac2da859d04ca0314085803494b723fc2b883370b5616d41308d6113e70df454848ff8ac6075c4f08571216207cc52d8d3b11fe0c1419c89f327c5296e2b181d713c215c41a482ad1a7e2bcc85895931452) (ReplayFast.packedGroup 6 0x80c2b9c4af11f1041e87c801481cf16ac2d180e70c0e004c57389f90ec20054acc92dd25824b0c38283e1020e297c6238c3f135e15cc57d8b2123de3522590c43907664e8465e4afb9bc637b41d993a094bf2bec6f68d4d027a00f452f4afb8bea32b421c8d7a820f2fe45fd856d17f9039e08385ab0b460dfc0734af380a2013c6b34761820e1d840298013008e18e4313849f02162a2c864837b012e062a3b0c5ab0b46039a083c01315ce27e431786270d161d8408386999bf21a62573c08900e61c124fcc56303a91d8600a8ad32b32004c3b08caf1952082401e90f900a2012465b83e10e091d863b0801515a6566402589f915ce2bcc68b8d03041200f487b87b927952bceacc801515a61d844fc8ae7009605c452d954495cf012c6cc8d9d1a1234fc1018171007a1bcc6448a9927392b4e09e8ac18276366a52fc20321f1296e01e8039190527e6025801500262a7c0d8823d0e5e1cd45fb90a713d243dc01e8d4d271e35224f4c1f521a64bba4eecca119b6337c407c439225d0b7601d803d1995041e00980530e0a4c14545801300a61c1404490a7008e0054317863b0ac615840858035101e041c0f681ef04ba0b6a083c0970316158c04481d525de297c2d585a30c0e18bc31d82dd0c721354313868b2b3227740838b6b184215bc5bf41078c5e189c345810708f5277631786270d1602cc969863909aa27741b88a5b027627e417489e921f1297e04b837d0315296e6ae8afb1b2127e690189f9095e0abc6e54107820e296c33d8d95095e33c252dd31919f927760598b6b18420ba4a9b480f9516014c2b085630026011c0858035012e062c046870501120e9c04390a7101e067c62083710556158c0ea862f0c4e1a2cacc85ab0c76168c16c897d03da181c11e89dd15a62b0452d826114bd2b4e31786270d1637d423d49dd992a35fc6a6820713b92b062088c93192e32246418051027e082433d803d2155296e5f08be30af62f6a407c62f0c7218ec26793fd024a0b14a6c94f48e0b011c31c85a30ac2189c1d4849f07fe042c864458787a633e2083cd170cf63422059cb5915ce09842bd8b62816303a440740159a7200540098ca7020e02c430083e701aa118a058c3e70ae24b2ca3d86390c4e562405880b3093d02c62b88c8128f656248538d2d07a601442b083e7075210149658d3301aa347410180470b6618e42478a8b1a6202c468085191a4602440a387e3015e426409987031a3e565c67487450376078c560823d09ee451c69b4107a8f63474101803d00a6011c2d585a30ac634bc1ee8107091e34c438292ff0c0e161c52d93d519d203b486480972b122b5c569820f25e92b4e2d185612b2e0f8424a83ff0751296e02980470f521254699810b08aa4324208809719011c16a3d897d020e347c027848f1a6234bc1ee8d1d040600f438290f70f720dfc9e58d228e0b123c698813f06fe348a083cd2f07ba33240838705026e04e469195231a611c16a3d8d1d12fa347c0278203007a011c37987170e0a48a4680470592fa347c06980530ac6158404f91ab006a33a406f92730566296c69441079a5e041c66483dd28f63474101803d00a6011c2d585a325fe181cac488970e0a46ac53f8ce88e0b225c6408cc91a0230ac38181870dee121c97d41079992014c02385ab0b46158c2b080d1012e00d406f8705026e04e46918d3107d2548c1d48d2125fe181c0834705a8f634741018d2f07ba1c1402985610ac6011c04b803501be1be466447618c72189c24f47058c7215843138051009a34b467483e126fa43522c3cd230c5e189c26d8760816315841f383a9080a15c464092cb0c72189c698849f1516340404880b10e061edc9e540b3891e15841d484051902011c2c3871b0e0a02ca2c3ccc900a648cc67491ab030d041e2028d2f07ba081c22a87a90e321e540838103246604ac09b8ce90116348c9be820f0426565c68e8c5b0b0e07245694ae796ca2d62073c60322c6099200ac013002a429c6968439088234bc69b856107ce0ea4202857119024e6c3818719259618e431380e71992127c0c39233267233a2073c571190200e496580470ac6123c69883d101ce33a49ea81f503aa080c68e40e78216320401c80bb00aa43248b2815901cd00560098015214e34b2406c157101929968538de2802b004c00a8a6494ff04b4a8c47118e921c42532c5611a5e0f9c2b883a91902101490d4969858e017a073c3d30e8a012c31c862709b64f3424f8d2325be347410193d519d203b462093a305560b1c69493811a3d00561d5804b002618bc31c83cf12d234cc2438d31092a00546648ce909aa04e4257951917d215cc5f54015802625a469983ab090e34c431785630ac2189c29a83a901120054602959703de0b1c691868b0cf6301a00ac56100260eac4b48d330a6a0ea40448495199214dc2438d3118ea012c31785630c4e005460595970ade07bc60682c70d15005609c803b079e19248d693b51022080c997806b002a039c0728799076e508c9b84a3b8a6a0ea2354c32b0d5125a61d583cf002628ec4b44a0d8c72158431392a9075125a668089691902023c2089435015d25a628e80470b46189c0bb86b512d225fc506815714d125a62898ce902e233242b1856114ca330c4b4851f2466511c2274a6580ae565c4ba496992d2)) (q (ReplayFast.packedGroup 6 0x25c86480df27e1041e02f817701ae158c3cf80130ae2000c1f48015008e041c88587590ea61d8467385630f3e004c001848f01ae011c1f4910b00be05dc96c85711a2a05149be808b041a3414689843916811d8607193f08ea7005409a801300060fa46578ca5197632a4651820126fa32dc02883cf1521041e00a813500aa01643a993730026000c243848f141a101400a8cf919460f3c407405f81ae158c3cf80130ae2000c1f4804700be041ca91910b00aa01643a9875919f2328c6758cf508720a844704759a6e600523a9c01526e633ea2bfc3cf21ed041e009800300be005409a85630f3e123c980806a81871cc40d9406ba6c2042202fc0130006123c2b1879f05ba035c2b883e9002a011c66f805f00aa05149be910b0116336c66881f500a20f3ca1f405f802a004c001848f0ac61e7c6658cc500be09549808cd10b3a080466682b10ea5017e00a812f0026000c247857119be121c06b8a0d080a0fa402395232216016466d83cf13b9000e2bf800300be4b7c035405f9062000c2bf801301864b2cacc80150ac61584103820300be10941d483e1020e25a43ac879f19de35ec257925e8eb3332c6758d4901c21d62083c56325ca1e7c977405f800615fc08388310006080c2bf81f5040e1bdc4b4805e8def4b7c69e405f8ac607b411e805f055625f496f8ccb190633ac654952905a341e497c4107a5be4bba035c2031a9d000e00980c3092a000c4a58de5002a4bdc670803b269627ca002d39f0de5000e2bf801301864b2cacc894b01ce005409e82e300060b4487c40038186004c9659599129600142028561075201d424a857f002a04f40238179030614dca359337198e33540358003137e24b44cf89a706520c1c2b787b51452335a035c0e7288900160618013259656642bf894b000a039c00a813d05c6041c37b82d10f121bcc0358a990f5a4dd43b08cdb02ea344a3b0d2cb0ec228ec0ba84550bea346c1bf8d068ec3337c6638455087210dc2fa8ca119c6333c06993d08def005409e8013092a10943b08cdb0e661edc37b84df076625623c4c0e7002a04f417182d100d61eb43c441078186004c96595990afe252c0738015027a00ec08349f38e661d823c4c0132596325422a85f5193e0dfc6434761836e0052168c03d00721d82073caf312d24b4a002c015027a004c965804701ce27cc22787a90f5a1c643db84e305a2001424a8cdb00764cec0358d1300964b4c8d58cb6800b1e249a58005076e15bc4cf49f3894e005409e80132596378c02884ab095e37c467d814326423454548849519bd039e09e84df0f72039c9898de29297004c4f980c291f300e487c457f8026030c545894b002a2b4c96595990ac212542bf8d9b19123344212803b07520f846ca805111f21bcc257871719e24cec2898d088aff030c00984951516252c31786270d16005456992cb2b322b9c2bf8ce1192e05e437c80e31a2d2b9e00985610c72189c061849523f60ea41f0862f0d1601442bf8de49523038c37c4a8b8ac607d4104820303aa34fa4a5c01301864b2c4a5801500722b4cacc89f3271636524a5c62f0c4e1a2c00980c3129615fc24a8ce094b7014466d4a3b99be05d468a494b802a18bc313868b15a6004c06192cb2b3227cc2bf894b1bc927ce2b083e11475252e10480390ac6014437987172792075c6a7483180261254061482f8b5616d42b1820f03da07bc84c82c101b646723b0cc8325be3222382c4af09bd0b4602482d10ade15e4417806a85a301244e788310b0201aa162c0551521039e1ed844f222a137a061c013008e039c2b886390c4e0f9c24f810d02161c1416882ab0ac2158c02a8035011a0ea420280150186019409e8ad3192e4b7c16390a7015e353c6b592030e0606eca1d40c38026011c07385710c72189c1f3849f021a042c38282d1018615842b18055006a02341d48405058a1d84545880d197a31e49fe83df015e129c4f947618ac2004c023805507ce0ea42028571002a459406a90a70116297c0fa876103a6296c87c80511a264e4c64947618c5e18ec16c92df14b62bcc87c42d180aa4c0c090812522ca067c9dc42c580aa004c085810d0ae2011c1629303299a0482162c05500260f9c0858571008e18bc2d586390b6a0aac16182d10ec2459485382c5099e55e48a34761951632f463c8caf19560f7c01c867b2159030e00980e707ce18e4313849f021615842b180470e0a015401a808d075210140868571002a02ec1a4916529ae4c0c0eb93fd094e030c3b090a714bd1d8652d804b0ec24e6c38186ff0dee2fdc09e8ad328320b1c6e793331ad5030e02a85ab03ea4bbc4f4808b05a2036c061476194b6325c641813d15cd1c1607385630ec2075c00a801307ce4b448fe8a5f135e4b4c2b88a5b1296325c63e8c930e0a320a573c20311f1252e009857114b615841f383a9080a023c9cd87030dfe1bdc5fb89e9047a02f23b0c01301ce0f9c96891fd0c72189c24f810b021a15c400a856312962a2c0eb876092970054009857107ce18e4313849f25a247f452f8afb008e2b9c3b0894b22c92b9e00a803900260f9c96891fd25a6011c02980d5011607d45734afb98f2325c63e8c93151612bc0588c7e95cf26bc87c4a5f87a60f7c6f249af827a04bc67e476194b64b4c65e8ca9194632dc1ef813d0e0b) (ReplayFast.packedGroup 6 0x14ec3ac852722951eb619685cb06ca22cc2f4874f275e24a442787ac924f190c32588f68fcb0dac4d886a106ca007403d86e100da174448288b10e9e249c0f687e492b30cbc8f4490b850a214a483c11f05ad1dc633194d08a674734896906286cb14cc4c889c106ca1dc4446436b8c96239a1b2c77106ca45a4192918d1ade220a1b2c07b00f201dc03e836506d6202c82c90ff111d1dc64ac804700864c5403d807900ee01f41b2836b0ee243fc4c6908912e51dc640e86eb20d223ac2e5864922d255c44b345338a6626823a3c04d14fd1b6e3a3898a8a67241c486804712b2010c98a836b130e242c28e91ad138214cc36d894f132a0fcc3b885e11351242e023895900864c544dc881d121526e6023804312b21944251846706d6198c2ac86931372270432487f9050a239a4dcd06b21a2011c02189590ca2128c238899506d64c5439b8467008214cc4a783f30a16053c0c68325066622249f4892e9323553c4ac4907920e25640238043262a202c82c890b86d61eb41b586630d7243fc2f38972920f25640238043262a202c82c836b1216422448349858bb616fc94f49818cc642124b7c041008a011c7be8e2f04623f1a4b3d06922ce0cac46c473f87e6147c3b847378d6e1cdc39f496585d20a141524959934211ec2b789a8909f213c1ae890690ab15d44e645278a3a149c23089948db711c402180470ca625621b5c36b138d14ce03b8041008e01f429990fd08561b6c23148538ab237822a3c0790086011c03e862310a50dae84589b906d618c42a3853b289a21622a3c8551382190c021804700f2422c03e836b08de13cc24e851d0a8e25921b5c967211601e4021804700fa1284279836b10b1259e2a388551382422c03c8043008e01f4311864110b20daca2684f30a76127428e8965930e26544b589a108d242ba2a3d08b0086011c2a3852b0939151e03c807d0a8e13ca4acc5290945252e02180472279215684580790086011c03e86530da641bc429c6310ce213cc25048318b92462a407c6230c62128a3dac63d09411e2609d8ec28e97118c21544778ab21f843a5914086cb0d9404587890eb20d94045801f08ee1ed41e190b28f6b1e241b2808b0f5b25ac2a189868f130d94045853b06ce271a3acc9950a8225aa3a3c9e30a8625ba39fc9850a86259a39bc73f0a7e1cda39fc9910a82259239bc53d130111de1b2885901150d9629d836708ee014c02a836510e509a602b80530b6e16bc134447780a6015429d84770e6e0d961b281ac8e6f214c2a1885088ef016402b80550a7619d426c863d08ee0b841b288510a822152389c0d328e91bde1f094fe8ae3032c016802b286e0f0a217c73f26390bbe24084910c7d0b7e00183990c72189c25142dd80060e6431c8627094107ce317863903e61352138c00307320bba0f9c3e325a1041e2b093b680bf0e2c1da40158e8e0442009c2070412080c37b8d708007005408381350076017c0098003090e123c506840505be15c416e82710e621ccc2178c8703e6324a2c3d35b085f2a6438b92a7015d0b7e16f805f0b0e10bc10482071ae1161e00983dd07a62992217c107266e005216fc2df0b56168c02f860704c90b7e00186831be6004c00184e723fa168c2438683029616ac02f8607091e28342d9842f07d2011c9c28c47016e42646f44271802a460c083c013214e004c0018487091e2834202801519b6041c66f83cf04e211543d68737036509c602f80130006123c2fa8cce820f004c001848f0ae231ec243805f199e283420283e9008e0b7c668814b105e041c66680d519424e6c12282710dfd0b7e1e9805f0026000c2478ccf040e15c463d8039002a0144a1f410787a6017c0098003091e333c103857118f600542438051141a1014023814b020e3284029910d0426332c11887e3030e04bc8d58cc4820f004c001848f07d2052c0239099199a15a463d848700be333c50684050b5616d405d939b048a098c38188c30e8a022c93482130376332a02fc0130006121c2478a0d07d2011c2d985a300be10bc06d810705ba336c16f820903fa33449af8ccc85bf005408380130006123c16f8cd10276017c63d803900a22d0a16fc01500be004c001848f020e31ec01c83e90b46121c50685b3085e036c20280472a46442c6508055009201649cd8cc519b61c0c09782de820f041c3898014820f004c02f8789020e429c64941078f121d6400a81350026000c1f48487091e28342028047020e02bc0468007001a1be49b9858700aa4df486480f51a25161e85385868f13014400a81350076168c0098003090e123c50685b300be10bc06d840507d2011c1e9875914fe1bcc37c8717001a02bc63e8c2300aa320c88593c919111d662d180130006121c2478a0d0b66017c21780db07d2011c104820303fa1d64644935f19091d660098003090e123c50684052736308c977897d19511c4e09a870085bb429c0094107a67647c49ba405f80be05dc00985710006121c2478a0d080a00540838cdf198e0b7465087590e262fdc3d6872f0362019c22790a70872336a3acc0130006123c9c790a719b50b762b1879f0026000c2478107199615c466f805f02ee0b741f48015008e18e431d8053012e25f4a9190c9199a334407f804f03ee04ec9be8cdb0ea70f3c87c410780260054023810700a6))) (q (q (ReplayFast.packedGroup 6 0x1dfc3be81c92266456c3b2856705521d5411d83d9026e0b9492d86f88d4b0aac4c8818d0d4a28444a385c510564fd2352c65d05d226443528943067252c44f746a58db20ba402291570b8a0d9415586a527ea220a1b5c36b11ee23bc2b788ea86d7063436d4037831a00dc1b586db91fa19ac36d436b93221b8403685a1031a1cdc1b5873f1422227c94e832712851cfe0c68d6f065a220c94e88a28e6f51cc1c6436b93221b8403685d106ca0dac48f88a910fe244c48289150d220864204c5e506b90dae03d8365003a07ac023804506d621dc447888d03be3d9c2b28fb086d701ec1b2801d03d62644370806d0b42063403c80770082011403e836b13c6273445f929d03be24d47108f670462093a1b5c045081100de0228991031a0d9403c801b003a01ec01b8a0b11ee226c50286d928e60cb40f58303123a274c0e48ef1024a51540904037831a01e403d803711fa1b64a39830311aa264447d818d11fa1cdc6b788d906d6210a39bc07b06ca00740f5807900363fac7da82ad056240147838359024100de022899106ca01e400d801d00f6191c1c6947303d60c0c2a395572ace00dc09089351286220c480832d0dbb0724778438d831a271a063c2e91fd500de1b2801d0db243b419b947300f2006caab812100f607ac4c88037123e22a4a3c887e806f00641b28077018e0ba432e8839050e1a5c19b8043008200dc0228047064e1cb47788e2d1fc63aec6c68fa91ce63bec3be81c71ab2013c04780e1071a1b9438a93dd1e791b6eaab88428d7719cc1a986ca8b3f3f3471582351eed093e10e824e8b030bb442a44778c9a4772176c57b0ade27920c6c18d0b020bb444d86dd0db6431a176c40705da167c39b818d0b021aec0e4847b0dba11da39bc8f304da21ea2cfc2ed031a160403b836500f60a0402080450e6e23dc43d86dd1eee38ac11a859e8e6f01dc176836500f60a042c0818d0086011439b889b0dba3ddc75c829f05423f247e6836d05f20cc43528fd08e6f101c176818d0b021aec03b836500f60a0402281c91eee1b7436d8f71064e24fc1b5886a8db70cd40c646bb80ee0d9403d8281008a274444689d311d609b436e8f770e6e167e19a8fcc8b030634176840706ca01e403b8041008a01ec33b859f05560c0c140858106621aec4e8888d11d609b41748fc51ede08d471346bb85da1aec2bd807b00f219dc155830300820114479889503920ba47bc82331c2d1aee03b82ed06ca01ec14080790cee0aac181857b11e6225417486ba8b3f06342cf86db0af6244c95d885e8e6f010c02082350542381236dc2ed1232219c95d818c8b3f167c32b82ed080e24ec47983ef064e22522cfc59f0af622322cfc4070af624d4475833d291d160617682b7127615ec49a42ed85da06360c689c088131b848aa42ed85da167c02086df0812160411883351c6d16062cf82ed0dbe11de2048045066a3e2a204c041008a387a176c2ed064a2a740c688fb031a0bb4192859f064e250c1b5886e85db0634a9882ed13b10fbe143921285db0634a9888fb106e101c2cf82190bd21a4c0218037008a171c0e4914108ee1d343c7906307b20fbc1768f771d5e0de47c08f33026e5512176c18d106e00dc02286e106f60df45028f6f1e56160417690f887df0fbc0208045008e3e2c7b88e190c0217f4204842d12c11aee022896f0aca3dba2cfc18d2a62227a203c36511710ec6194828a86d7010c020815b03090a2e19e86ba831b06344a7853506d506360c685db0d6e010c02383b10516194498a89870e7e252c4ca43b186ca22e41b5851d031a190ca63880b20b2330486b833d121a2164879892e86d7063403c807700f601f41d8836b08f50ec61d88043008e06343289315094611c439b84072a7e261a203d0c113290ec64a7818d0be601dc020804700fa1d2a1b5c57b222d0d7619685c90ab207241ae906306d64734409915b0ed61f9a1b5c407082a2b942cf435d865a17243e587d10f1e1f843a888110476102c8e6418d86d60ec41b2874f06ba063445b90711165063602180410a56059c197818c86bb22241b5874f0762172402180470eb223ac1969069101641641ae86570cc2274c98a898a86bb435c48985e90d6e01e403b807b00fa4a7c42f835d0db51d6610c85e90762172434985590f5a0cb43dd905b0fce207440990d70fb61d623ddc3f111bd1eb610c85e907621a4c8b4850910260fc489987ad0812418c46f47ada2d2202c82c90d71026456c1d882190bd21a4c28483f30b9208ec0e4875991c6520446a474f876217243ac87ad11061d3c49a47ad9ade1fea3a7c5590bd21724349821912ce1d3c40988d92266456c3f3832d0392418c3b5c40904751d661d885c906ca00dc41488a710ee22fc456832d20d2072410d828710262044899915b0eca418c11b944305520e6c09b918887630ec444446bb843a1eea293c32b0d750ec62e583650a4e198c1d888c511e60cfc2f4864b29490ec603d8365003a0aac0f586a100f2010c020801b003e0114023807d0eb21b8403685d1116223744aa895b262a0cfc2f4832d0392077c092894d078238547778eab0ed63dac17283b124c23ca23acc365124e11ec4739069050a0ba4196881110161d9482c82a521ae072445f45278fca249c473894f20d2202c82c85cb08f61eb48449109130e) (ReplayFast.packedGroup 6 0x14d4233846f183a23cc28e88eb103a434447748f38a7e30d2477cc3521762f5a475d0891801239ea77849e91c7139c23d47698ed24472382c13307a21c122c9c3290b25237e0748150802b00ec09a86e8801f07e4927870d017a0034007801491bb0abc08a40c18876030246cd42f2a51235619e91f891a30f8c9e148c9897a153a223c3ab088d231617c88c186a20e0a1b3c3670a8231321b3c36718961b4c29d836914e50d9e539853b17f60fdca2785d706ce2c548798baf169e08741948509187922fe36b847a9173082ca194711813a02e20f0d3090e22078245bc6952a1922ce1a6914291633e5c2b48f6c88bf036422f48ad87ce117a453c03f114e401a296c33f0a5922a6a4b9062914f00e401f803b1c7a05f476a482f8552457411d45678b8a45a4896803d007e19242b3473d848e4c220e5c1cb05421cf438d8834896f19941d985e30a7a0fdc23484b70889006600c882e901b006440642c580320b12451c0192219227e00c91aa91370064a35489580325002447c0191865223600c94249113006488548838032467a43fc019255509de00c827690f7006482a4877803245aa437c01922c90bee00c82fa90d70064883480180322002433c01920a10fee00c83fa90bf006486c48598032432242ac019213100d600c803481170064045452d83be14b23eace3704623e2a3d7c6490f5d14b629687d527b5213e13393248d7f1afc9f2484b8be207b2423c7f503d9210e00c83eb216920fe0698c1a8973178c25c457f80a215fa3b4c2b30ed10d76348835c8a131a4428448398c96532a41bc327269d1aa62e586a88d4f0ce43534803864e200a41ac12d24dd017e1e6805e8e27095c389482b83ee4e5a3ddc46f0f75094632f82509053197ca4848038c9a4b6a21ec69508791e6e323879a8ff700fc99f401b871e4dea008d42f2669002e207800b0e0602bc003801100351fc609680e109660ed46f745938dd641ac14392810b260c323f2c64f0d690d9623784e706c91f6e2ab917a8fa3103c7ac47cb92124eb445a47bb80b20154273866d09a91eb65128a1d0766287a3b5c1a102451da612181f9249d1d6625f91c08eab04f40db4751828613149168121024e132c93c474f846630aa3a5c019210d02868af80cd0192118c22e80a10bde4f0239fc4b326d91cde1f4922e800b00e400243c5826e0f140d7470f9c6a19ec72443b58e1e1e5c05f801107691b6e1c583cd073d1a9610781c3053244040f5461387164d5a2e0c6750c62188c8fe83c707ca126a2c0c66f0d15151e237866d2269101e33a84cf09aa047c2aa438d85ae477c16d43658ca2127a1b1c3eb15c10bb612382451f710b067378e6b048639f2151c66d0ca240f2125c32704360a1c0e4864d0b8e204c408880b2266456c3b2908120c608dca2182a906260f641028241826e2a4211fd0690ed20a14174847680fb064ca0c407b8266044a023c019008d01de00c80db008f442c343404582e60692021cf431cb210e47a040418032015449c40378872030200fc2af25f1007600c94110709006e01f840f07aa466200cc019008600dc2c0801f003627ac2b689d2803700741c680370035007e4ad856d12a900761c6899106b221bc1c6834d06b2212c00c85bf003e00741b588e6803f0e341ac8365107d00761c6835306b2211a00cc38d006e00741a980191231007601b89d1071a0bb423d804312ba006e03b8041008e01f40c68463086500661b28037118a0e344f281df0cce26444fe89d10b8a1a4400e80190036007c4bb88e7066e0d3449d821d0dda4792021c96b080e08fc01b82c100ee00dc1b2807b050201f4202845f0032032c4738041008609b4120823104963802021c5cd043201dc01b836500f60a042f583f100fa101422f88e71322010c0228d811d6e3dd46be82a30542416ca0d87f1102617dc8b389fc847f00dc4c88895047e227a160c44d1361092e1b28043008200740228e071c3638a414f8247048a3892120c037132227f42e488e70c961a442f5807700fa101422f838d00320d940658041008a011c6a58f931cc2386c20a886722e6204c405943d2942092c49d83631f1908fe22685c100ee01f401b840508be239c0218045008e1a44325823f22ce1a8c12084151f260a847694241808601040228e070542386a11fc44d0b8217ac03b807d006e101422f801906ca032c473801d00f6204c40587df0bee090465c8b5f047e07b47344241889a17041b28043003a011403d8247048209145af8d691b9a33746a581eb05820a7c6cb44098c96531a1b5c33927e90636335929a80f319cc1af913680db1cb40e49081100500de4c8818d00f201dc03d807d06d6151c370806d0ba200dc15594730db6284445189e312c61a4410c835d0bca27d201bc54706d600dc32886e1132201b4192832f129627041b285d10b76222445c8991229a08643098913122a10244824613929e08644c8914d0d4a0d742f28baf0c26266a352c9351332184e19c851f0c25151e01b832f031a151c352947313bd1a962a3836b006e0c9448989d306ca0ba432e88bf126a0ce4a5889cc8a8f1a941c69473108e151caab46db831a0d94468947311511a961b286a511920d942b788c08d4b01ec03c82ab06060dac142864d006e0c944c886a5106a281449f85c5043a453c19c86131136)) (q (ReplayFast.packedGroup 6 0x16cc21449e38b4616cc21843fb87f6278c5914a0ba56205a45054cc1849a3e9207fc63b0c7203fa65ec0ed29a9113652e844d14cd003e158800e9097051459041bd837a212a65dc14b06052f6e0a28bda9973022492c42ed85da0b023bac13b0ee932d6238847922f653ea659cbf9089a2f3a539ca7304c229c25edc69b024647043399278978f15ec2ba8bda96d72dac5e34af187ca0f1a576d23908552bae10d8c2695d32bc45768ae9096e2baa657cefb1fc20acc7d4403388fe00cc1d44ae394360ca45134aab95c60ca45554cad826a43e2591c03510be0e5a588d0a326752c2629a8431085202dc2314b0396062c2459184b716212a4609a8a909953192c9f24ca582764d8a63ec051009e012c733402b805631f20f7c20f057a07ba5e3cbc71d2604c47514ca38be651b2597c48d07d2121c2478b2e9927082410382031edd2b662bd8ad88577124424082ba87230e6400183911ebd0b2e01694208387070c165829899234b5cac48ac6991f000c6438d7512aa34f2644d301016532161f2911297e708245f94c7f855e0acc79a4c7b94ba31ec5364c7d805e05ba63dc51f14f111d623a847128ed31e62d4956a98eb04bc09d8efc98e719cc1c64c718af611ea635c093286103fe07f8858806715840194c69929a26c42794c638dae2f8a630c3eb24a130160268c04838b0714a0a4c5d855a3b92619c47b184315ec5384b6b826a2daa146c12f051a06ba38ec29f0e39027e04f9382981b023c0d78ad50e6209b49664c0b814a00d251dc1f5256628ea604c22f158d301e01f90f892e725cc0b743a1807a15941ec83a0980b01440278ef497e7080c7bf4927924e3cb25f8c057041a022a5f5c4a723f9284650884d497d300ec974478982721e22477cbe900d63b5c74e8eb51db223bc09781fd0ff52fa67548eed1e722e647ab4be396c611ea5f0c08f26692f1e09b8135025a3b9a5e2c3071fa12ce672d8e13011e2ce24c8c05313212f0678d8e2b26fe3f4a5ded34701712e661598b5c97233f7c2568ef896ff11345024b7387ba0f4c81d4b7189ee14825b7c12f11b12dae09d812f1d2d2da602980d101152d968d9929296c715d4a3e40a787ce029a4faceb91df238ac4fa808f1ce12d86324951a96bf3cec75c8b418ec23c6a59cce131d5227d477640a781b2029a597c4bd07812ca61838946964f381c74d8ed3007201340979386964b050c1638124929f38345928e428ed304bc3b442318462253a592c3d30e8d0f068fe83c1072b0e5425140a7a68e029a590c0f502492bee29a845a95cf2a6400380ac95cb091c56a406b826a01aa38ec1370e3a0422570c96116ad2b4e27984a724412a761f284c1152b05142794a8b87aa447a53fc5a30b6610b2169c2d3261d29de21c938f24ea017a532c569134d28ee103820903fa3e82514c2c3294516e614e82a11ef514462dc8511283d287e91f86da943b04eca374a11832a133a506c257041a07aa505d1c900690ad617481df0569003e122800e940b2fec5cf8aff0d4e2dea4fed2252a9927d6aa580ac8df304dc37c47f188821fc24f9c9f313ea39342068e4093eb103c208903493e740c47238415208d27be73884391fa927ae748843b086e3a123eace030872390a005c3d50015167e2cf8e1f0fa927962a6836893c70e9401a49df823205324dbc0d7136d174e195821b0b96174c18645278436149a4eed54f08f526aeaae89aa904b176c41249d98b9629da412c21b06562092451c053114519fe33f923893a70f3c9a949d187b602c209cc139027a04fc75149cd826e0a7c85f479981b20f9c9bc47078f321c1a4e3c0f527fd270607092d493731a448e349b1810a53024d4caed0a9628aa4b9c02b12e507be0e181ee93433c4c1578ffa93373e342b2901e93332664552496792ce2afa4b5c28712d526665508339151926561ed84e29323034c045495d92ba29ea4c6c98b131a264414f8edb08223b7a4c8cff908223fd24c6cf9908223e724c5ce091c660a7c70e498781a60e1a115c05500ae0b5a0e2c1c5045625ce014829892df15b45e8496b850a2dd20dfc1bf03ad01b6143832700d9259e29f8aba92c7065c1c24961968e14fc5a2495da90a29b24adc44d156d1f3e23b87cf20c5255611a894f8aca2b1a4a6c08301120a024a5c66d2a55251e5d88943a9522e6a49fcf1b0bea3c9249dcb870676313249cc5a90b422c9a49ac935176e2e3c19c8b1c926b24d457c833f16e924d619e833b15e90ad633182b4925f4a3c53d4929a2364282493c5651ea1247e0d394e5019516262b283d90b11165605585948c1b194c306491d8c960ca4aaf49199f063f8414f8ec68803100420180348623087419e8310922b0fcc28549138a96492224dc63f09360e640014169852e05a418e490d8bca5172482cecb053e3e22479d54f11e524062d488fd8696500a479c53711e523ee60d80b891e723cc8728c4491e711ec2bd83310d66439462948ef9c16103c76e446791f623cc477846708de14d42958bd9186e2edc5ab864b0652446c82e48fb8a6e119c62c48f388ce18f43d88a7a91df119c2378c1e91d70f5c1cf4591952a0cac597446791d614ac23784670a6a147447788f3168e164447bc649169923ce3258591179a45cca5c880a91df2f2c607907117cd23ae295853711d5214e143885291d7) (q (ReplayFast.packedGroup 6 0x5c417f43f582ea05cc3584317808a05cc00e42ff85fe318c335801d09221a1c1b9801d008a318c17f817502e61ac42f985d5003a0114363819b18c619ac248868701de1a6c2f9845b0aa2514c3ae87f70a220aeca9742ff98c6011400e866b09221a1c0b9869b091e120417185f30d9616ac31f845b2a2e514c1c2826b106e40c48098f9b12aa391a17eccbb071107c665d8986803b00745f1409996e643e200ec5f3003a0fac9288098838b2a649a140fd85623c2a06ecb1b1616147c57e40998ca219ac63186872116553c89c82ff013203741b9836d069a2c645ef81d90839037604c8c630cd6194434382ff2272553c84582e3008a00741f593390d3617cc1fa86cb03e213d4287850d0b56116c2319095145a18fc957839905060c9418b80fd01ba09b44d487cf146503765118a27142a285c50d8a190b7a0daa04ccc630cd6194434382ff2272422c1718045003a4f4c1f5844926721a6c26d85f30336152c22d90950d960e1404c93d903e216842d7832505062c241cc80dd01fa09b457487cf163e2c3458084b7160d03f67e88ef91f4e2e6475c40dd958e2ce44fa80dd0ada2a3a06ed15905fa091c137857d129e498472a40998b56194433f863f08fa28b2019c0fb12e5007602280dd0132422c00e866b18c61a6c3288687227200cc47786c7069a0dcc1b6875d01fa05e40b784750fee071425148ef808a318c2f98177136e0e1206ec01d0cd6011463186510d0e154428680dd16fe00ca06ec36d031d00ce3358651008a1a6c00e85510a1a143c2518c6322722334a298032803b19ac0228c630be6066c9de86cb003a03740bb8a6281bb54b4920401d808a03740bc804501ba318c0cd817700390376022866b18c6066c36585ab15e24ef499c869b0ca21a1c17180dd08fa121c31f951702b605ec1c282ff015209ac0f8883720263e6c76e82a111dd20de4a18cb3194620dc4ad856d15650376631866b0ca21a1c466804503361b2c2d081990a9654940c7837912de0374462874a96ff0fd4365850d24812c9e0be838494c70e144db8382947f210443281df109107ae609938e838307040f5487787fa1542129ca45142e0cac51e4045808a414c1298550901f2ae4213c48f085510762cf8a19142a289c50d836b142d0a66313863b0c7221da129c359008a14d42f98299258e32e46318253091e504c215945102fa0ffe65d838284a714d434d82df07fe0fa42798187028a052c20e8427034a4a4c129838687ff504c40786ca8533011463185f309de14d41ff8a3f08c6298c247829908552c0e097813b1e01298e2f980450a6a318c1ff8188949b3e9c2b48fd4947f02dc0c543ff8a6a13c427786510cd628fc23183ff091e05f421543ff8a6a0b7c1ac8535277a1a6c36585a10b5e4904ab783ff252648e41d294bb19ba069251fc5350cd602dc0c3848f145a0d643654a2d8b4253e249fc2b305623fba3d6cf091dee0ab478040a985f20d4c4cd4045808a318c054848b091211f429587ad1972154434d8359030a0e0c0a583030fea514494985ab245a06923d6c0a90a56122c0228c6309de06142a8829986b252ec1c2838301ae2222054c0a9053230ca1c9cc7b12dd0a660548cb9008a06240a4818b18c61a6c1ac838306061fd4a2892930b5624fa079cbc708f502a60798651145a184433587f709de48941c98c63015201140c58189021647cc1a982992692009402385f308b611348098fd920763e6c11787ac945b03cc2a849fd99b23f5a462c953138a147c4cb40f386b219ac63186cb0b5601149de84f10ca21a6c0c58189252603cc0d288c502491ac632786b0808f035c02342a797be27cc15340c39532030a4cdc7f518e524fe62781a489f701d403884f2819f033c75c42ed927e336c3b08b5f019f17d476e40a98d960fd42d79224808b2f8c1768c630302033c3358181008a48942d7836f0d950116247866b008a0dbc1fa404582fa120432881490cd61a6c1ac86cb008a16c42d785ab15e22a1c177839701510116277865129760e4402240cf8be6116c06742a794c628fc52693f51459033e17682a727fa19ac631899b13fa48942d784030d9605f466d866b1fb241bc1b680cf18ea13ea4fec99b18c6411caa782a718f5266e153844c92df411c2fa8fdc854f553c17684810ca2042c192896f06b21a6c3358c630be6116c3ae863f0a9619ac6318283091e17cc22d93bd0202136c7ec913f23e60e1c9a482e30d4a45bc4cd8b0315d2192c1538765102232a24cdc26d0486266c563496f86b2318c33593bd064a44fc8f9838705c62dfc4b78cb2926f0d641c344fb9c8e3034744439181a6011a176cc6305da154427d84710be613bc328869b0a5627f425185b70b5e0e42176c3590be6318c22d866b09e213bc49b8b2700a6022c17f82ec964f17cc631845b126e19ac36585ab09e213bc328869b29760694023913f24f524de3358c630d9616ac9de84f10ca21a6c040893703e249ec0d2929301a6061c2438cdb127e1d8475c916f03fa2c9a176c4ef0ca252ec023838685830bb41608cc11f9d02a6a5d81a50152337693c888d0249336e8498f3a95db2bb4244847d090e29fc31f4aed85be2bb2593c5f5164d33667868ff31f7e3a1c007c131001d33360c993289993026405c4cc7998605fc53f4cc5a4f247ac0924cc38b46) (ReplayFast.packedGroup 6 0x27ac5db44038a9e155c1a88c0d0316489482985a70b5e100c20d941d0c0e31d2654cb9b17b20adc5bb4c9593620e02649c3810bfa0e0a63ac381070a0be43714c73982641f24e9c9d3176d31a632b8a230d7241f440e8a8d290e2c6a62acc1316aa2cc45ab8a9715de172c1454c33968e147c59d4c139866304c196912498672d54598832b152d304e56783271769285e32b8a16981b556c2a745df8c960a1c2ef4c0b80fe118a5efc29d00d52f6e099813f1dcd2f1e09d812f1dfd115e0c4818b197a05049fe835103560e0417a82f90dc6115c90546378c5a18dc16d4a738bfe29ca5ccc33d062911d623a849e87fb0ff422d4b83aaa248925bfcaa9065a2cd25b2c575175d2ce61e99036963f155c8bc4b0d82623baa584c94d24ad2c1e2968bae87df0ca41f7494f8b96253a0e0c20f03812c0617b82f501151f6ea9e87da95270ca41958a9290cf05b44334ae9832a062a429c69710a52ace239849d237a21ea547c15d0a31116632891a488af116422b808a810719448d29225214a020c941458984061622539c0d90e2129a64ea8bb694c72884533948d14f125ce4b98bb4949f3b3c7f6829f1f1d291e2d385af0c11291600183a10ff63522520cc45175a0adc5c2497392e631624cdc35313360b5c10683869477314c5d882b717111ab62e786ac94670d2c0d44a2f800610542068c94945b207c3b2882122660724515d0632a3e0aa2050c0d5014109e613c8b9a859741042b48fc2805700ac16580f51815274e62c8b5713a62b42513c5cb136d288e5da8aa5291a2e7a50cc5e7275d285e35e881d20d61bac50b94f10b26174c54b4a17a9922ed24fac3eb0c0d27ae5ab8ad1171e2c742e5836a93a7190c2e58287136f086c2ef49a987d64f0a131c3e904c5261e1ec800292e70adc5c6430daa060c3410d8a1492df1a4c32f919721fd259e83688d48f031e048a7494f8b8a2b1a4a1cba906762e0a477cde9139d0e4602983908d9b139427493468ce319c436648df856e2bd246ed36d1e35227e3c883b890ef1cbc39887211532488c089484f81d24daa41bc0e925a9203e4f98bc88d7f176c35f47f7826a315225cc69509711e2609a87888fe31a54a2546a5825e2372078c0f10d491fbe0259262841707dc90e41bd841606f23e8c053113d1d1e099951c80ef0fac03b46cf85563292363d2952a4d1ac62738be28cff06b4a0280f50069193e028804b1d05175694985d48bef0dc436845d5834a12fc0d544339dc210cc7fd45bd83260e1a2becfd11df20abc7e445179476324a288c09311bd143e79d84a38ec23ae2219c29f1f3d10764b38ad088030fd48228e4b081e40ca1fccc15241231121fac3f51c7e103472243f588221054817439383a6468416c43198b4a482a17ec21103a646843bc42ed88024892153c7d11c2109e65d3851f1769033e3f785f6808b291c50b8a45147a27645154033a7fa0da465e401d803a0114619401d80660114631801d24860da465e82ec808b007463191d10066033c02241c3838640e2067c66b09220dcc34340458066033c0bf8c63003a09e42d08033019e05f417e80450b5e17cc24784ef22f249445848392819f00cc2458033008a007463180cf04f2168434d85ab0cd647448be9525066e123c2488481145a18fc18c82a6819f007463182790b5e145c2d09525006601142478a2d0be6116c63d844d208d00ce01980cf18c600741fc83f518c6007401980cf06b20fe69a891752382212ca4443f586a64702067c3f5019e29ca1fac03307ea0fac06c85f308c50fd6631801d006619ac5b28af123a245f4067834d2a9e0cdc07b8a2f14d2293c8df8a4085fb193c35740f793d6454474840cf8066318c00e835924864a4c0d64033803a318c34d80cf05fa00cc8e094090ce603dc36485ab17b616ac91c8489145900ce631801d0066033c17e814509e60fac1f4843306b21b3a17ec033186600cc00e8c6324860bb61ac841c819f007463180cf05da55048e042ed8be60bb4631801d22ee00cc63442ed819e00cc63185f307ea213c29582ed19720fe40bd82fc87eb318c00e917715e2033c01985f3030e3d8442783f488633be4215d3731d710fd622683f483e31d1c37c8f00819f318c00e8369248600cc2f9835908b6033c4259461035a02040f840cf98c600741b49243035206ac0a281250052037c06580d3019e4fc466d441d84ce51821facb731e1e3b7481d90490fe23a2218bc20103f63db207ec0fd1f790bfe21b89d2854f17cc22d82a6857704d409d8ec483871104743403380662c64631801d0cd6474432881c28067007463191d10576194413c85ab0cd61a6c022834d06a60bfc0c7847d0a5600cc31f42ff803a318c8e88353069a09e42d082bb008a41948be866b0b561a6c2f9845b0b5e0cdc0bd9179006648e415342bb803a318c335865123a206140e1c36d0d0d011600e8c632a710076022801d02e20bfc022801d02ea070c407426387d610aa0e1c5f3008a00740ba82ff091e10ac277909527a619ac6318a2d0d96066c43b84310b521a6c24889e3090218fc07783190386098c91d91a10b7605cc1fa86870576107217fc2ff062e152c619431789460c5c631801d0d8a19cc17f814919720c0c1c144a3803a01140b985f305fe01146318267197215440cd93bd05020e1217fc045003a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbcc6b8957f1cb9338668e8d2712aa320266ec13f027a348a66dd57b1ae13366698813319d13306027804d19d932ce0ff81f91a75119603a806f08c932be0cc8474995311ec4d2856f13592416a829417158d1d262d585a31209082e68f8ce9000600fc96986f50e92565c1054ca7994e348c0988ce8994f04bc09d8cf0990b2af46534c7583424ff261dc72700f51eb63d682af1875241625f89f515290b6e48282da98e707b416b4c699e7e0ac479b493f9f7624fc7844847810e022418142f586a60bd43398846978f108c95f4b0d8d860e02540c4e9029929fe53f8bc7161a3d12226c44d14e928d6358801c908f211c17046a7946a2a043538a5492cf188c4b3416b941605ac01a4c5d8aca30fa47fc65d11fd315601d803f1dad30ee1598fac984320dc7904b99973232bc78182b11f5d3056a0380b2981b11bc31491c509a129de53b8fd89817139c7c84bdb8b9e3da253bcfd51ce23f4c53b8f1a974b08241018f78973332bc15782ad1de52e4e01f803d1f292e0e31491b895c7137c88a845295673a5c75882b31d79135623784d491ff19645c9438d8cea0e3204ec2dd0942189404e46298c4618a42694747809a1d1a3c4c8ff099d070e0e1843708763a0a09cc11f06a206b209bc789027204da53fc13d17b529ce33a8a72826f3d1409b813b1d4913b627684eb011529ce08f91ff0ef529a623d8b5716560adc5984a6398ba3b9a2dcc5b91d5a0a6c75e4a339fca3b2414f8f84924f249c7a98f370ad2316a11dc1c90b8e08ea360c54f0d81288e10d8697284d285e3268a2c8edb194434242b983be0cfc2f0855b050a198450b87f90fa61db425982b8921719a44854a178bd20cfc14291cb295d20262e5880890bf194442f929492df156c4b749d38cc21fca4dcc1ad164206aa4dbccbd24f6259e31884a092b7050c93d49478cae19845d24915849a4762188c33d062111ae2ae846b1ab12416a0682e091ef405c78384ad2039126e317849a91e745a48b385cb158d235632589b890ff192c47b44298b4e10a2417c14919091fce19e89670fe50c4618893da900b23548368b98900714f45fe475f920a3fa2188d06d06211b06494901c8d670cfc5c445af926a40aa2d3c5a70b5e180a345c6330d0d188631486310d0d14a62948b828b5b52fc9d74395a6ba47f41ca459580060e6453f449b8c4e18ec31c849a8a4b021c60545218c4e18bc34542538632094a254d26d063e08a41fd4479a70600b49bd447584f6465220dc5fb14e50fe606b871086332b8c193832d14b109ce2a78402810709ccaa7847b0632020ca8090570b7610741fc864508f211d45348ae10202086c19382870392200c2ca882e863309ccaa7847b0d660c6420d907b0696138a20dc2730632053c44185a52a9e11ec47986570d6627ac40e90d10952285a18cc2730106106c0c4818b0a420c642014521aa9e11ec35984e394e215ec53a441b883609ccaa7847b0d66053c2d28ca908ea0404659949d103a4344254c57b182a30b448a8bce88eb169455990dc883709cc5c182732a9e1acc0a7815d08e909ce0418273083611e6441895d02b643cc0c48cbd1465116642f91b70069106e1398083110630ec20d90e9068e062465e8a3314f629ac5368a311496198423485e9067e1b0440f8a7914860ff432582851b76356220dc2730106106c0ad83fd2031106e139815b02c6220c63d841b1002165a20dc27302b6106a22bcb3f168a14b45a7441b94f229ec5358a21148628c41fe86610b96192c2f4929e87fb29e4a628a2084e7020c13983fd10ea24a2201c1ab034e0d4465e43fd8106304c7a69015027a09cc0c581b30e661edc1fe8677202a2654271912120220f2c80480d910fe4b121fec18903163c7c7a683fd10ea06cc39a87ab203211ec23c85f30806101405a80b729b632f41a881ab01964a1c13d8457083640441e584548807482c201835103550ff609e8dbb27fa3c140748a7914f629ac5288a21148606cc32584a904361cbc4c0926484e70ff40a78c1304e629a4570841d050e086c1898783102e11648348c5888b341a42d642739826020c7a681b30e661edc39887c3202a04f480c8459080a0ff461d814f0a4a14844a38805182636ec3218273183e2edc6018b5708d2196c1fb82871ab231d2139c5f303661cd43af8c13144641f41398c130c4231a462a494781063d3480a813d08f219dc402d12109c640241e583d1100a403223cc6e3203911661fe80831252304c0a79019202a3d3409e81b30e661edc22c845b202211e433b899488b306cc39a875f04f2449c60985f318e60374139c27b1f9609cc0fc81ff1f66074c7c443fd82ba1164041814f182645e48bd83fd125e40444a3946d28e2256c14391d70c9626da23cc6e3203a41244a3946d065251c222cc14f010645e4497917b08f211644e9847a88b316bc2d386e108b24b2430149d39826274c6098a628107020c6068b830a9d11d623d865308ea04046108cb397622d445658803187d32a660f8bb7186e2d5c5ec8c450cb611a41f9885318eb1efc2854a17983230c45e9891588d224524f5d4bf0d71256e558895b1595106e1a88b010701020e04188830a9d020e041854e880725cc893827919520adc28f8b808107155c60684030a7606248298cbd0316482c04181a508f60cdc1aa8973142e) (ReplayFast.packedGroup 6 0xbcc5ad42e78ac6075c16e82e706f6060c96789870032000c1cc85ab0b4607fc64885610c0e1d2422f456180321b8c51a817b130e2d4429cd2d90a270c843b08a5a85cf060c0bd92cf130e14840e992e515e60b9a275c50d101a5522216cb0d0dc510761968ac687431bd44be4299a5be0dfc28b40b580060e64ac58ac100ee255c05a42738c063052119c5950032000c1cc958b00ee03cc5ee420b80321a62062c0c51b7907ce570841d064e2752062c003193625546a9404599322b1a00cc2330032011402b80ff00b201546538c23018a04764c380ff194e348c1058d1c818b261c001803f009243e203bc0030aca350a022c1f300ee08cc062811d03e622541198c2300ee0a6400186d7008a09cc406855509ce24a464d8d5312aa36f2139c045053204740c54045846601dc1bb8993023a000c1cc8cc3008a07cc0a482990b461f9400c863b01ae05c427384ef17e248349058273197a33646dc411d83e6122c02240ff841207f46ae40c581b618048d340b58006323468683d90009011600c823318460a6403b80450b4602d43f2818903e60d8c44d840500060e644f18513194e09542ce92ef198203144068252818b000c1d08d42816b01dc11981f3008a14d41b1404585be03fc29c8003073216cc2d180ff085a00641198c2305324c040f980770dae264c05a852f008e21640a280df018a13ac08e82770089031606289610a9e34dc9158ce281ff07cc03b800307324bac00c823318460a6498086770ac24c549ae886f0dc2000c01f946d0f1236646a682010ee901de317862700321a1a023c0b502f203fa00cc23303e618bc31386830296085496f804707d6036c00c8077111e000c1cc950511dd011e0f98683008e16ac2d186032585011e0f9862f0d06189c119829909de4b7c02385168beb11346d845b5a5be05fc28bc0031b86327c4aa8d5685e7370c67282a11aad08ce2b181d705e6000c1cc82330bea07cc2da8517080a17641628ca70ac2139c9ae92d3148917d617982de8b6b07cc17985a30d0616ac302823300060e646618c6113c5117e544810725a50bce29a823385e6117c119458980060e646dc8d831aa24c5c60442f38ac6075c0f982330d061584273935d05320bcc33b858904e6323c5178231045e2ac2139c1f309ce0b7c14c85a30fca05c490586110dae09cc63d4589800600fc6998d9d184a379c6a8813b00a21622179c23305e6117e370845a85e707cc24581f300060e642b18561262a4d740eb82f28643000c01f89e085e7000c1cc81f304661a0c14c851725d6168c2d586070cee4c04190920b030a320464787d1120a4b4c5f482f30bea337a190c7770f1251b44828be919bd08ce0f9862f0b56168c31386050d0e4b7c11983eb08be1482119c9510b6a168c14c82330c5e189c34385ab0c0a1abc31d875d135e0c840018c1317a636e42068db0935f4b7c0b8852092a308cc31786270d0e4b7c0bf8520846707cc31786270d0e25441f585a30b56181422f89ae845f08bc1198c8292a30b7c31786270d0e25444d7d2df0a4125460f984e70eba189c2d585a30c120a6435785b50c7605e4190852b17a630fc60c8c511862304c5b08bfc85330a641be82990c5e189c88742998532000c1cc89af13ee0a644d7817d03e625441a4c3eb00060e642d99311135201bc1a44a89994e25f24fbc17d13c526be14c82de92a3553c4d7829900060e6466182df02fa28bc1928bd7179e25444a98895065e45a459d827904962ac24d7c003053215840f984e726ba19dc01f85631a66379c6128051135e1a0c6ce813b0b12075c6a849af9bfa0a660c089af05321b8457d49e1920a43e214cc29913ed26be14c89af0c5e189c1be8686935f000c1cc85b30b4655bc0c1856103e60a64273935d0ac6145c0eb8c91135e0144a2d91cf12ad26be482800307324bac6034905826a04ec668429982f60a62290c0030732241214cc1f325be052c341856105320fac00c84e725de4d74073898705cf34e46728a911a350a660f992df0d061584273935d01ce060c173829925de000c01f8d391be6339468d8c9f026a2a2a173c1f30d0616ac2d1860300061d746ab856518b60b9c6f441f383e614824becc07000521be3bb897d15e51e2669792b928d907ce16e8cdb03e509c668e92d72b222b1a0f9c27105ba27840bf92df22c60dfc17382f90f1226bc0f9478981da1e220f9c1f319822a2452f8ce68f1318bc31c8055197a310443781070f11278616e8cdb0c6a126caa782dd25be33ac4f08181190216d431d83212b320b9c370837f18264b045608c869903338400149e180060e642d985a319d610b496f8ced13c234bc68e8c811a4e103c11a8ab093c34b7c67685a30c4e1abc2da863b06425664001803f05ce304c6b08ac11a86013c4f04ced83020b72675c2dd0c6a05fc24d4231800632341188d4299d301d4037845c99cf4bbc001803f073243e46484cdda77224a23e3c1a10f8d336e31a8175093533660d28252996f000c01f86f321f22a646978d0126fe3202659c0030732349cac58c8d27263432643c003007e06dc87c873119662a646438d7f26fe341a560cd27027a36d20ffccdb2af607fc69f49af935e33624b4ccdd158234c23bbc051009632da14cc62f0c6a015c4be896905311bd697b92fc85e7000c01f86f50eee)) (q (ReplayFast.packedGroup 6 0x62023c5e9008d0d7610c835c86f70f449f940038006256a1b1c003136d0d86001885e8693000c1fc42cd80060b32190c003083500ae001802a85df000c9b242e7800649ea16fc00319890b760018710858b000c3a840a18006028215ec00324590ad600182ee8533000c62742758006315a139c0032851029600180a484e3000c87342678006425a130c0030909028e00180a284ab000c93c4233800648e2118c00320ed08be001863e8287000c237869f0ca23d1c4a581430d8d07fe1c583b882d716a42d88602823b1f24270410b8c860cac4184107a56205aa082c64b0c922cf207fcb79056e2e7200cc3d5003103c619485de812f0a1404b40e78cae23fa062c2bd01e102d628f90c121e2183c1f9861728ca140a059c05b013102a633f81aa812f0cfc15a408d87960e7203bc6d70151011e2e58526808b08044e64019881e4ddc55384548007011c0014013913e1ba2001c01300060e6400c85d910b2042c00982de8033006402280770026225404685a30c4e025c35a818b101a31ea04bc01306920b7a03bc019008a28bc05940458026006416f889502fa226c2b181d70c4e004c2d186b5182601dc99e4019811a004c00c8003007e0e6469982df02920f6402284051986278c1f58ab901b242a4253808b1a3207d404b8cff009a04bc8c08836812f129c0098003097e04141628dfb1bce025c9918441197d0116009808d05be158c05a80c5008a05f40eb8588818b004c1b18dfc808b158c0eb801300060e6498b8044816b004c699800300260f6400c83990b56168c13286070c06308c1bf93171aa236744d18a1c8167006423d8bcf0ade2f42046c6350936004e0098047803232a2009c5370c76189c31c80470c5e004c0ba851b030205fc04680190b5602d424580b3003218bc2d586c90d324b7c66e80c4816b004c0bf80e681671804059408d8a6e02d400985630302226c0eb808c81cf004c0ba81811136122c6098ac1196502d60bf80138a6e02d40738047002618bc2d58185101a08cc07f8c23190224148da8c810032000c1cc86e308ea09ec300958113d24bac655897c81ff004c05a829901cf004c61180e706fa0472073c379002502d600980d7020e004c0c180b50c4e433c02380130ac61e7c0c18179016a16ac2d1860300060e6497580e71136035c16e85352416507401480ff04fa0ddc36681ab2812336207fd3011a4e350c66a8d0d00ee363c10088ed1521039e00980e704160b72073c013030609ca05ac5630f3e006464485630f3e0dfc13340b3a36a1b8a009c003007e03fc059947b04e2323c118822f158e0f6400980e70aca17cc6418ccb04ea04d43ad8ae71cb902cea3d80b501fe16ac2d180b30c0e0364083c4230fba0b72059d301003202ca05ac04702f203fc44d80b5003216ac2d181070c0e036421180b9241600a436f837503560b741f5814b160237ac66c8cd515a633d2083c0b5008e18bc00c85ab06ea1b4429b86e281ff02d40238003073216ac2d186ab01fe181c0c1817b04aa098464881ff020e261c29c8a970a265612130c5a30b56011c05a86ab01fe181c4fc8089010214d422e425586f602d207fc0190c5e16ac2fb86e2816b16ac2d180b50c0a51ec13340b58306000c01f8d3919ca14841ec801303a635b40278cac808f011c05a80ff02fe0604119860115f508ce611851681ff03fc02380b50032308c119837d0c023222119c0ff008e308c08ecd391b42355c1e28ce481ff011c1bc837f0b6a011c1bf80b506f2082c083898710de158c3cf826706c24bbc1d08d38816b14dc0238c2300060e64023823311360b9c07f8cc702ea05fc2458c13174a02d207fc00307324bac611811d030a320416e92cf267221bc12a859d01fe0c8208ecc23260209841bb801900060e64975862f0c760b74967886f016609ecac089e905b204740a284bf0a6a0494179c02928390476190811c85cf08cc023827302fe0a62139c37f0b56168c3018c2304cf006400183992a0a0bcc5ac4233808e308c0c080190b56168c119837d04e5098600c85ab0b4609ca119c379008d082e06d83eb1111011e29b804681cf0064563826115b22b5a023c0470916011c0bf826702ea226c00c85630416041c52f80e712d20e2421685f303ae000c01f8399191e07fc118822f158e397402891ce81cf011c133817f113605d4105810714be000c01f92df01ce09c46478207046208bc57d85f304ea39743ad813d1532345c3a78c968417006400183990b56168c6638607046610b410542338b4616ac303801925be09c46478233040e08bc22f86e30d8613ac173813d1a2e37b45948dce89d7006444b88910aea227222fc5a30b56181c3ae8aca85cf566465b427180060e6413842678302011e29b8046811b323c6098230808f0b7402385a30b56181c4fa845f05ce2f1c2758184808f117c1738019085a4b7c16e845f05ce2bec0238185191e08cc1178ac70a1a053c00c86e30a7618bc31d863515da318c56f8ab50a0e2b0a023c2dd0ac20b9c16e92cf0032117c21680e70dc61b0c4c38003007e0e6402384bf24ce14d4631826725ca482c05c808d0b2a32b46908c85124d16566678cd7157a3282023c1791136011c9058cd9034a17d222fc2e707120b9c16e92df0a2e168c2d5860508be1d742b0c3eb24a5117e00c847b188e) (ReplayFast.packedGroup 6 0x3b42478fdf1e3632f495b8e711fa6129c7ea8a4d0d52110438383ba822b3cec71582131eee00f40408089010a21547d381bb009e07d47e886a71ce2045477c819f03223c6c048824f1fb61b1435781351d72123c7e986a90e061bfc39d872b039a167c0c08fdd24b60542362c3d907a63f4c35ac7371fa91abe7d386ab809e43e2127c13d07be43e208ac1f501020224042885504263ddc7d381bb007a3cec7158fd10d4e39c409782b30d563f6c8fa8727022a093c2568f1b0d5b06647ef46ab825e3f440408089010a21547d3821303ea1aac9ac8eb88d573ddc01e804f091e3f4c1ec90f70de61c9c39c824f039a3c6c0b9859e8d5338ac0488c2b2686167c0c08fdc8d4f3e9c027808f049a4ccc386874524fa078c15582b3149a3be47188fdb0cfb04f433e46a5814239c20a8cf1b1fbe13dc0a84699857e0b2415a46898e660bac5664687a41639c2341c181070919fe0ba88dc8ccb12547e9463f88563cea31dc48f24663ae231cc171085517d61e884af27e5168625393f288173f74715813d03621cc431d8fd30e661edc3978bf70a7636246c285f51e360b449c992e11fb2101420b840b07ce4f0c7388a9f26ce17ac10c905b0f3a11141e8870527e6168477c45f58c723be49fe84a7099217d47ea463b87ae4d3231cc13d03621ccc3db87051faa2fac2da44439fb63f7c2218ef9095a16d2221cfdb01ca110c75c93fd094e16d61ef93f2888703942218e710b6a18be90c8e2a8b6b03947ee8fdb088639c409e85870822027c7ec4443820212747ed8fdf027a06bc9f8872f001a2fdc00880bf1fb211041f387991faa38ac1c78587080a46ea072c0e502e23ae40bb93731df2064c1c240e59fba3f6c09e8e2b03621cbc3988bf71532110c0728fdf0c5e39c40479367268611042da8fd281cb38ac2218fdb027a3f740d8873115321cbc390819527a6066c77c8e711fa203940478fc926861a947e98635894e12bc8fe8fd48c5f1ccc3db81911df21c142568fd510ee101446844439fb604f47ee81b10e622a647ec83db273a4fcc738819903222e42072c2e31fb604f47ee8e2b03621cc438b8a9902b6053c6c28385064a05cc75c93dd0212161c9b9800d01ca105c20584151df202b43e7819503223f7c73887f708862bac5d646278e62185e38b92328c2305e4715460f9d7205c4715460787b60f3c1ea8fdb1faa2cbc7e9460580d63ae22fbc17b071117d602885e302e238ac01c925f21f517c61eb83d11fa63f541c792268bc7362c09e813b025e04d47ed8fc91df23ae462093fd05920afc24884bb045d177e24790fb1fb517660be83888b6b429c7ea45a1894e4ff22cac4af016113b6346880708f50d362958882861b17c436542d188224e4a127c0e905660442093c2b305a24cca063c4ed018e0dcc1b7835906ae0d4c1bb834d04d60cdc186908f0b2a049c7a390cd0b423da4127459584d6438c5ed824e824f26c409384e30cd6553c328868904a600742ca86a689c7138c23d424f84a6093a2d9c2dd03150c361a6830d06b20ddc1b78bdb04a61b142c683730b1213b4063835704d60cdc12745a3821a2a02186c0c709da0dbc1ac835706ee0d3419b85a30512253418645ab9cda0ac472a430d9036154484a94f304a60c348098e7b1b821dfc53c8a311442299c21a85628b47031c276828906e60d641ab8377069a0cdc7a38a75230a29e42df8253061a1e0c40b859da2ce096e321847a849f0a241868783102e16741278a83150a096c512459d946e28e412d8a1484ab09546f544ed86b20d4c52540c786b20d4c1a68a4909da031c1b9835906ee0d347a3866b14aa0074aa944ed8b1a031c841834d06a60d641b78373211e09f413f84ed018e0ddc1b9868c89db553c27691c11436294c51e82530db9031e1a6835914ae0ddc2ce86a106e60dbc51e8253018d16768c28359069a29622c6c359069a21341b7835906ae16342ce85910b4601bc03989f10ca6433c14045a390da15bc430459daa9e21c42c8c329108916361ac835704d616442c688408b2b3c1c1588fb48b230d4c1ac88488b1b093c43245899f6e464c43542ef9d4e0bba2b2c5650b220cb41948aa28acb2eac56283271695158e348880888bf0cb423b42378b96117c9fb82368ac3015483a453987ae4fca242c6650909146e85e86ba8a2f1534281847b2a9e145c62c45038a9a146c281953118a6149e2bd8c448a07195c28d853b0a06194c2378527167e0a1c29b8ab70d5a0c9c5fc8a2d13d5149e28d85270ca614dc3568b4d0af62d42293c2870a76442428d865308de14dc3568b63159630fc1938a168a37140c29d851b0cae149c6008b3f06522adc2e5929f0bc22fea293c51b0a761524281852687df0c141a8835514d22e341f78af48a4f0c1460985e72212208440e86eb0d2e23cc61a8acf18860fdc10d85592ac5146e2a6851b18b114862f1855b07ee1a5c2e5821b15d6288c945880b09f21aa228dc54d0a2f2d5c289cc45065227248b4850784962b42281c6450c8e2d32275c3350ca6433c5e943a18dae15441d044e1867e198ca33449b8cda1944237822e890b0ecc2ad869708d20fdc3fc87d325161e7448a858c88eb192c834832d23ed117e2e59166885b194c8268cb4884717743f0441b88720ed21fcd3fd03090f1613b886287430d348e84019811e))) (q (q (ReplayFast.packedGroup 6 0x19475c805302fe4fcc253803302fa020a093c0111ce2067c7ef8f3b00ca3ae40a08053000a035404583cb07c63f54044c4ab27e5019679d81b31e760044738819116223c6a008c0111e363cec04481931df207ac79d80111e3602240c98ef900ca02ee0ba842a80cb3cec0088f1b0112064c77c86391e76004478d808903263be409781af0e622a6403280bb031d03162478fd28113004478d808902e60e12044c0111e36031477c81951fbe019479d8eb901121cc454c838501f305ec0bb8fdd1c56023c9a187f71fa6110435a40c59e76004478d81eb070902ee0ba8171091e3f747158fd3011e4d0a057c7ed1d7101960088f1b1e7603940bc8e2b011e01947ef819b1fa2065477c8fdb027a05d40bd8eb91f9a03840938ad524563e9c11e82a111723dda032cf3b1fb604f40088f1b01ca06bc3978bf700ca2f8430840659e763f6c09e81af0e661edc3988a990e5e2fdc0088f1b01ca14746c48d851fb205e4715808f015e02b446c93670b9a08642f5844108323f541eb83e309be129c1e340119e76004477c812f029e02ec0d380c500ca0d640d7854f0e5e13d4395851080cb004477c8f3b025e129c4274011818a143c0a780bb1e76001402a80ed00ca04f409d8fdb1f920b0c51484a70022427427394de80cb03140d08fdf066e143c032814f1e7603e47ee8875035e13dc39787310e561f0c0a98b710a46518c5a340f981da050479d8d8b092e120c2458495059a3f6c7e9812507ae1682062c50f00ca053c05d8d8b1fa206941268fa7070e03b40628b250936499a044d1831e75019679d930900ca3be4097942e80cb019479d930917ee1cbc0a78d8b027e02240ab8fc9018a0544076849101f20b4c117415797ee1cbc9f68f3a811304fc0328f3b26122fdc397814f017606ac04480ed1e762c9425f81518eaa3f6a09fcf3b26122fdc397813e80cb3cec9848bf70e5e0224984806502a20aac5fb872f028e3cec0028303035e04bc09e8ef91fb6139c65e415197ee1cbc79d813fa3063ae208ad3ef1df102269f68fc880cb3e9c79d930917ee1cbc0d793090e1a1d144158f77000a01940f081b903a900461f583e907ca29da002c00529320452002c0111d7204540028fdb027e054478d819303363cec77c8fdf095a44ac4e04011800a054478d8f3b02ea0392002c1511e3604540028e2b02ee5372002c005022a055c2608ef9026200140ab84bd1fbe130477c84a702a23c6c79d8213032e39c404780111fb2020404481af246e21da0abccb90cee055c0f88ef882af054478d8157000a04540fa92b70d9e3cea0f8c11505c6054478d8f3b071207ae0b9842a82a33cec0a88405022a04ec0f593931c5507ae0f58151000a045417181f11df2176404280891d722b4c29a865109ce0e520f8c15103d6001408a82e30112130454e85350ca217641e041eb82a2101408a82e31fb604fc0f88e2b03d61cc438b93cf0bb23ae20f8d3931e7507ae3aa8f3a82a3001408a808101123cec09d81f11c5607ac7ef815111a23f649c982d10362103c7ee87311fa61c5c24a933b1d71054679d80911ce200440a841eb83d607c47158f3b000a07d4468819f1fb23be4303938c83d73cec0f88e2b0072045409d81f500b643e47388f3b010202240d78c6b0e622a6422e81eb26e907c608a8f3b027600140fa8089257e3f640d887352416016c9ca90a71fa507ae2258fd8800b001479d415188ba3f62002c0051c5600e408a813b1faa01440fa8b42800b001434381150276054478d8fd503d63f643cc8fd3079a07c20f5c1eb036107c608a813b00a207d46034151822a0b8c0a88e2b02ee0e220a8c2fb022a3f540f88ef902623cec0a88fdd00a207d401c84151fa6177c21542fb83e23f540bc8f3b1c563be408a82e305f63f7c0cd857d02ea2d7475c42fb9df212cc10981971ce211049b3870d0e4a27040ba8eb88427045477c82e30afa0a320f8c11505c616f2002cfd5022a0b8c00281f10b7a3c6a0f8cf3b022a04ec20281f51e764e4c0d88e2b0e5e1cd45fb87ab039a3f4c3cc8fd9271e4d14738819f1fbd0736028803f079a43e2002c005080a3f5477c8f3b02a23c6c0e6873f1fbd073608a82e3080a3be40988f3b02a23c6c0e68e7103460e1a0e6cef926da3be4074805103ea12bc7ed87fb1fa618ec24787151d722fdc0f883ad2409054679d8ef9022a0b8c0fa8085011203940a88fdf033615f4652828d0cee129c27941519e76045409884b3035e189c43b860e800b3cec0a88e2b007210147ea8051022a07d409d81cd1fb2107c7e983cd000a3c6c0ba8cad1d71073601c8fd500a20f3c0028f1b281e3f544f784370d5905462028fd5022a10947e98f3b027607d43fd411583ea021404080891f9221541098f3b022a05440e68a4d1eee00f47d3804f21f204f409a8fdb1d72123cab48c3c839b3f2479d811502a2084c7bb803d0102022404288551f4e013c0fa90f9010201cc044812f027a04d477c8fdb1d722a7407682fb256d06ee0b88f1a82a30f741ec8fd90f323f4a08acfc91e76084c7bb803d0102022404288551f4e013c0fa824f1fb605441ec8fd3091e04542438186822b123c08a8f3b032610c20a8c1f51f920204044808510aa3e9c02782131eee00f479d811521f23cec033812f027a04d477c8fdb1d72068403e82c3033a) (ReplayFast.packedGroup 6 0xccc046c4a514e2173c53a954f18e101965218a21065a172c325806514da1a54197834721d249b45258a31050a023423d8a7103ae15640e48f15013e147427c80a10ece1fa4154866902020d9453540a18ab2086421e8a66813f0724142832d0c96216c8e6853310723e1c40882e50a6a1d9452e82a907360902046ca21068e292c9368a4314da29c41748285065a1a542ac81c91072117c0eb87631e2a13e43cd406590ba0d3200fc01f00ca39ea00fc01f1cb501f650f8102803f0094039807d00aa395409780591d0a015c736807100e600f40fb809f1d0202840468e53003e1c6c053857f1d11023602c8e8500aa39540b8808d091e395c2ca8e8a8143027c74080571cda07dc01e80551caa04bc02c8e8500b6380c11a81cb1ca6023424785731d15027e02b8e6d03ee00f402a8e55025e0164742805b079a027c70182350fc61bcc0e584151532394c7478c2b02ea395a04fc0571cda07dc038806f00e601d45de805500b23a1472a812f080a1fea032ce5b00ca39dc02b8e6d00aa39541b683791cfe1da4002408d879a0f44740848f1d1501f60ea8e6480cb396c032805700aa16ac1468e5480cb015c02a85ab1222015472a80591d0a12bc74584a705c613ec337924a803f0a8441a4005800a3cea008c22b1091001600280111fb60194715807d1fb2023400f851d08222974213818e803f3f740088fdb003e3c6c0ba8eb900fa3f640328e2b000a178c2438fd3081e161a046c01f1e3605cc75c807d1fb2019471580050bc605ec7ee84110b0d01f6002801f1e3601f404f8e7080fb0194715801f1e3600447ed80050bc6023c03e8ef9267203d49388fdf1faa1104a18407d803e3c6c05d80111fb60fac0328e2b000a178c6c581b10e622a6403e8eb9011a4e6c352408d9fba019471580111fb61054062407d80ca00142f181b10e622a6400f8f1b00223f6c1f58d8b0202063c9b98ef926723f7c07c86a480cb001490c80111fb60014738807d011a01947ef843b088251647ec8fd507d649449468af0811b01f400f8f1b02ee3f340b88eb900223f6c002816702c202341f592bf228a0c64035408d9d7200447ed80051fb227bc93880ae80fb00145334065803e3c6c0b88eb900223f6c99c80ae803f00447ed80050bc6128c00f8e71012601947ee848f1fa601f40d8817d0e620714715407d80ca00147e6932b07f901960088fdb0916128a00fc4a300223f6c245801f1fb200142f18fdd05a218ba00fc0111fb600146c583eb0141004600880651d7100460088005003e034478d401f80fa004400285e3003e102c3aa87330f6e44847e98799132a3f6200fc17f1c56007c00285e3035e1cc454c8c2b0b3e4a941c4407d803e02340728f1b00fa0e12072c0651d72004400280d182ea05c4205408d803e0e2203ec0651d7219dc00285e3028e01f477c885703624db498c873309ba0aac9ea81f5060501f607693a280cb01f40328b4080fb007c1c2406580ca01f40574065803e3f345ef8fc8803f00440028065003e0604205401f9d72007c23d808d015f4dcc77c408d80ca38ac01c8011000a178c42d93f10b0e01ac0718f1b02f63f742088fd90be24fcc87c84a705d6271c7e4406582fa05dc5af401f80ca007c78d817d0945019600f8f1b00ca06042514065802200142058186803f136c0028d8b02f605cc75c93731df249141b2865105dd00460028011094e3f7c2568ef927fa136c2518f1b138e17dc2214011811a136c0028a6b0022178c895801f1df2131c0328eb9015e3c6c0bd8fcd070a01f47e4829d0c0902be0028a6b0bc644ac00f8ef9098e128c032c0051b1631040c08175092e08c41668fcd1e362f14528401f8cfe02ba008cfdf000a3f74221815526de3c6a002cf3b002239c40328ef9000a3f6c0688fd9003e3c6c0cc80e51fbe12b408a88d1083e14e47e94115800a3f6c0328ef9002239c400f8f1b03323f7c2568f3b011b0dec7ea401f802239c40688fd91e760234715801f153200147ed80651df204bc0749375080a23447ea912b263d0346046801f153200147ed80651df2034478d8bc10c6a2742068c0051fb60f6c79d80651df2004473881991fbe12b49f9408d811a129c0088e71000a3f6c0328ef9095a3f7c949823d03463f440cc8f1b1e7604bc029842b036205f40bf872f1f9a020c3c283070d6e0d0a046cf3b00ca3be4097912b00ca3be479d87ed106e06ec75c401f9e761cc40328114800b019477c80111ce200140468fd9114605240a58eb91f92034400f92f91fa20ac47d3825d024e1fb40d18fd509663f7a093c0d50ae10346390872f00ca3be49f78f3a811b019477c863f1e76019477c812f002239c40468fdf0332068c24781b10e622a645938bc0811b0044738808d1e3605cc4b1408d82923cec0328ef9025e02347159393081e0312046c0651df200447388f3b000a03445b4888f07d23f547e984b327521ca441b4065802239c4002819d033e3f7c0328eb90282049c4518fd90d063f7409f80d116d2223c1e583e91faa3f4c21b838b081a113c3d4878d011904fe0088e7103223c6c0ce80651d72049c79d8141000a228c7ec86831fba38ac20880c326e9049e0328eb9002239c40c88f1b1e763f6c09e81271fb204fc71582d127263f742078664827f3f6c0938fd907b60044738819f1e76)) (q (ReplayFast.packedGroup 6 0x55044f288f5133a0a0c29d898f12f20ca407c4077826222f4499833908f601540398077122104fe2ba8974826704cc4a2893d175e15d4aa78940826704c402a8073026646144678a07067201dc490413380e604c40378281026615d4461889304da0012099c33714020cd41c24131866e24e418686230cd6187c0988a0113e215d45034131866e0c343358131026624f45d78575128104ce19b830d0cd619543fa847b027e21f4099413f922e055415980fc8267190c19b85751236226414488690a42070c4ce413192f2029e4ba857512f500660328019014e04c409990ed0ce6068c09f8909116a0ce44954133930604cc0dc88b482670cf44288157125504c600c8065204a029c0988ed100b2408c1e785f302661ea4229413380aa3c2438c923282630064032902500b2408c1e78053003e015478480a70be605840989021091e409c257813315c5058622887a50f4e2fdc54c920527363c8c0b88e3a82631034207902902fe38ea07ec053003e016402a80fc814f006403280a681fb551c78540a782aa014c00f805900e209340dc88bc80e3409421c90228033019400c805900a614ec0b0401980ca03f405381310bda00644bf85cf00e1006603280fd014e04c42f680190ba201c60638608803301c4037807500e62ef401383a9004a075403280fd014e04c42f98019032e54cc4504197818e454a00cc053003e016421c87d5003240b2098c0652a66284a053c0fd00e201bc0398075032e21cc0cb813100ca0cdc053815500a6007c09f858d000a091442040a78cd625c42e2864928e604fcab38909116a24ac4428289014d065e098953b032d06ee5d7890303be22ba0cbc0fd13060d54032815506a2564a0aac053003e016402b8fbd08723f02098c0fd066e01c4037807300ea04c4507864310e60d540ab8351032d04c603280c70c1503f6032953300ca0cdc4b690e1104220740e2815501fa276c2b789f081fb1bac03281bb0dd6179c3498053003e016402b805516e6269c4e7855922d2171410480fd20763c3c7e0843f0562416c48b824911860d6c47840fd80a6007c02c80570092015421c84351e163ef407e905b026209240f341bb8c861a4c0328053003e016402b856f037640ec21a88f300b2015c0128073129e0754563942b045a22c20ddc4390ad23f020aac06502aa071419b90e1103a1bac038806f004e01cc03a8a0713ae46b428e89ed037617444af83a9177a27ca0e2c053003e016487a818e8377055403281bb21de232a0ddc33721c220843eb820905c620cc32f805900ca014c02480551eb62c0c87c8ca5075e24320cdc1571081063e7fb84391fe10556032805900a605540b0c0f712d9055635b81bb0d6e0194038806f00e601d40e281610a3a2174238819b0a32291c1b7815482c3019435b81c500a6007c02c80550f76155c0cd852b1e4e40fc7888f63208e024c09784392861034687f90e112e902e6147892280cb019445f89cb01a205840c789b50d421b8c05c81bb837607163dd854e837754f442e40b98bb614ec0dd80b92ac21ae419b86630386004642482f90021070e0ae94ba817301bc01081c30a3a21740ae94bb06e202e40c541c3903a1bac204885d00ae014c02a815d29760ddc1ba852b194627f20ddc53b0f7606ec40e953f131106ee35088c50dd6102447441a382ae21420c7c0650dc211ea032c1610d42034402980550cee063c37186c300ca152c2a681a502b626d42df89ad132e2624499855b0cb211a446a88e880cb1a84032418f81a2068c42e86d900a601540d2815d02b6063a0dcc05700a6097a0d1c6d902c2034429d833710ba0d2c1a883550c86065c32b86bd103a41ac3758933056e174c44041979292234c49288a50512172c053416182c2271436983352a6a034403780210a6e129442e80b90b5223f40c5815d031f153c281893282c327744e241578696056ca5d4155977a062a0a8c2b711ad051e489808c81a303440a1c9a5135a15b465486d513690346029805512da050c1fb80d10a7a051c4e540d1939626242b0805300b20154068885d280a069c0ad932711c61eec4998655056e0fba0a3d08908d22074868885d29d6142a0a1c9970a5621d40ae885c81a31b4c4b6833500de0164010802700a601d44e585372a6a034421681150172254c4cb854107e904fea3985ed00a601cc13d83570441049e922849d0dee133a08ac1c31d19029e19580a68207156c46a40f9843a1212072c4d10c52429c11240d18b4a0ea2062c3350a5102ee15f84d2815f095426191c0814f55cc8b3408d80ca0cd4046406594e201945288a791442171442d8a430143092c940409f90224a02032ca4314420284525828500ca059c19780a72a9e29e4325832d0b9602bc53a80bb013e1b5c151409f9486192c032816714f6198c2ed809e817729b434a8a6b074225742a984690cd229eca9f8dbb232d02be521954f14f2192c032816714da1a540b1814f10ba1b844598a71015e20c452e8535017629ac234890b0f7e1bec53340bb8cee1a7c24d88e3100102be29d814312b9029e51080a11496290c23d84e30c1a29c453c832d047d0286521806502c6059c42e828f065e165c4ac8a310b52089c252836114f2192c19685cb014251cc53a93f914e1028623d8a7914f6195c2f4809fa8b24a7a032c06514f2) (ReplayFast.packedGroup 6 0x334c21781ce83af00f40b040459b66067c0448dba801301146af81fd001106e61f380db00810026155855f0ab601146af81e50e821cbc0048cd323063492004c0091b4e06e416482bf18ee0982004c0451abe07f400441cf8abe156414f81ce83733634155855f0ab601146af81fb03ca1d0439781b88397019c0db40098556157c2ad80451abe07943a1878b001236cc2ae855911d501160048db30ab2157416782d518ee01141308da707ae0e7c0e2c78b03771cc40dcc067035e3492022c2c71b1a00246d980450fb2066e2ad85590cf608241ef8584808b334c6c685590e2e1ce402281c4832f15742ac839e82c313046d5805100ce05841e9938882af083403240099a4a00240cd8741299d0026692815719a60aac2af855b0ab2369c00482c70376357c0dc81e50e861c5c3c593dd0db6037c9388daa8013369c692815719a60aac2af855b0ab236340e580090c4618ac0cb8d5f05b207943a187170f164cec36d8d0b1b56130466641978556074c38e8d408013369c00481cb055631dc2af855b032e15742ac87430f1607561ec839e839707ec1008d5f038b074c6a040099a4a019c2ae8559001201a41cf81c38f164d6a004c4bb08e634940ab8cd30076019c2ae855903860e7c3c587870e3e4f7400486f283870f541e68daf26f636aa0ddcd2502ae334c155855f0ab60b0c1638da31abe06e40f287430e8a1c5c386933b27ba342c0068191266632c20dcc1f91ae6068e1bf8dc083370aac63b855f0ab6123423f82bd1b1a08240cbc1e51abe0b3c16a822e82c315742ad84a7098236ac1e983b882af055c0cb8d2482af055c6c68c7703f605846af41978556019c63b855f0ab605846af81e5031f1d04a1c4161859e0b5415a415798ee1a62033cc771a4a04d409e813b025e334c6d98d8d19e61a64692812f19e604d466980ed027a36cc033855d0ab6156465e92b7094e123c6d587931b4d055636b91e6814f05a405341518d2a0fdc21141478452058c18f41438a6e0234198890120ad04fe09f908b0db211ec5b28bb0827f422c23d813f2486152c0a18baf29d215d45d8413f828e04fc1ab833527f504fe09f84a70a6215448bb4147828e050e5d3847b176a2e7c321916d027f45c45d141338db21bc2098c623276504460ae87fe820f0cac10d823681fb0c949d740eb8c8e195c41140d1828a0192007c00f0b11033e007834c8173003c1e240a7801e041a04cc00f0415025e00784a8812b003c433408b801e530a041c00f08b101de00780828057003c0154075801e0bb2039c00f141501c60078b2280df003c1fd4065801e210a02cc00f1119015e007888880ab003c4414053801e09da024c00f10d500d6007909c804f003c01a4025801e022a011c00f0e95007e00f8c7f18d1007e5318ee88023176c067400f8022262400f8023132e003c224896d07ee1e844d640238022007c35b802280230154008801f00a602340ab8139034e50144998911029e0d549d688bc8023003c037807508c6009400889c50092009c4b64049829e14ec00f816702ba21340248591061d012600f8337067a06e44204027803e004401289c5029e14ec35b92a30aaa06e40ad802712660cf445e4027803e438440e906b126606e400f80572136009c141828909ae2442013c31510f10046008801f001e01bc029805500ea06940ab833706aa0d442318025009201643dd802680b31eec0ab853b003e034440e847b00b2240c2c988d680b3007c02b8055056e20b45d781bb0aee3bdc79c857926810126007806f00ea118c012801f0dc2009c23d83370a76007c068881d103e1dbc0248903175e22bc04b88da80930cdc00f859302a1009e4908945056e281a012c6df0049004600f86b7002249fc2aa4025801e43f43298335219e119200fc9cb0286007a011c00f00de01d43ed845c803f007c4e54021818e4efa00fc00f00de01d400f84630fd6023200fc9ad001e112403780751312118c4b6801f09b641fc25b89970a96023200fcca9003319ac3b6401199d2003e03b8019001e280c0118021004a009c43489770bce0252007c0a700ca014c00f80590bba055407e8095001e01c415980110265003e039806f0bba025403280fd02aa014c00f801900b201240c782b1001e2124002834f050101262ee809500ca209c07e815500a6016402483731eb6001409781f90131025603280fd02aa01dc05c853b00a6007c02c81571eb604bc0d7872f17ee1c84098807106a20d5407582b1031e0dcc0028245278e02f446988af012a1ff2075c12f035e1cbc3909319051a0444492890311561984075880482630acc92a9332814f019403b8053003e01544c188510bb6055c49581312976053c09f890904560be4053413f86761ff47848f57043e04bca18413182ae24ac1a88355121222d415b897b2a9e25fc2df836b11c102e603780590042014c02a80f7130621440ab892b280a247c1a88355029e1f2a03bc96d00ca006403b805900a6007c0aa807106ae0d641a98a3e80ef01dc05c815710d102e609880770172055c099c8650aea21b205cc3370cd602e40ab886510a221240ef815482630cdc03b819b04d224e41384077826201dc09988c70aea230a099c0770266190c0298161027e007c126815482c30cdc012805513ce24f42f28339123621a411593ab05ea)))) (q (q (q (ReplayFast.packedGroup 6 0x4ec01890170012013c0cf91fd08f248649fe900b202638dc014805d0015013e022900f0062405c0048f4f1fd604ec00d805b005232f415581b10e661dcc1784031808a403c00d814526ba00c43b5838280970f940cf92352635011602293391e42012c76680e327e23d3a025d3391e42051400d8dc718ea2a1c8028e7b0532024c7a78feb027631ac56a8ae5087209347e6901302ae3ed2022c01b1e9e405c09e804502824ff463a8cbd2642067c80282ab1e4206c473d8733153e1dcc1268fb5058e0bc47f54045a02e0f447a7805100363b340148bb3006f1d8479040299d9a405c7a7803b027a43e47f58f4f027a06dc344806a80373d3c25384bf202e13241bd900e80130f6c0049227202500561e88088802747f4807400987a20f5c807838f2015001e237812680030004679801519a603840038db3005201ec391800119e6005430b8cd2800f005400380131962006c0048da7278a26a2009c55d0abe0004679801519a60384009804d0036322c04786e70e461c2c37280451b56001c03380370fda4be4a9483ad055608f43f781dd1abe4a146a08207040235cc04c8d8c806f0004679801519a60384009804d0036322c0478036808b006c645800119e6005466980e1002600246d3804d0abe15741c7935d094e0114658808f223101160048da7071e006c645800726ba129c06a9215080a0004679806710ee4fbc692401b8012369c3cc8006802b00246d3848f1b6600a42da8d24802700246d3800119e600ec030806319a6123c6d980130e8d001e0048da7002a36cc003803b0035001e6d78d250012369c0008cf300ce15740038dbb0096334c07081b10e5e1e4439082ff008a4b52025c0091b4e00542478db2800f001c02581990119001e0258cb1009e334c0008cf301c234946588daf0012369c03381b10e5e1e4439092d5094e073c1e78006809f34946d7806702e205d46458db70e024e72025cdaf000233cc68580e9009e32c4049804a809f34940008cf31a1600246d3804f0122322c9b69319094e073c6d78d2500ce00246d380151b660fa40008cf3009a1d4c0fa820716d235cc949814b04b2095c5cc404f800233cc074804d0abe157437381ba802b0054692404b8012369c0008cf3009a019c2af855d0dce00dc3918439022601165f58daa806f157c2ae9072805300246d38001002633ca00acdaf07b600246d3800119e64fcc009c4a7095e073a004c1c50aba15640ea40078aba156c21c83b6800300046d380071b660f5c69280670386065a003c1450012001c65e8cd3024a037c0008da7002a019c2ac807c800f34940008da70ab6129c2608dab079a07fc3c8872f039500060338d252262001c0008daf001215743cb801323821d6425384c11b764e646d540138f2e00240038c4119a6349401d80011b5e01146b980670aba156c6d983db005236ac00983b91b1a129c94b4029800200da003c0451ae600046d78067000e06440c981951a4a32c46d18dbb048e50bc0604007808a35cc0338d0b000e36ec0cf81a11a4a32c46d1942f0e79001e0148dab0002001c01bcdb31a4a36bc1ed8067036a1ccc3db8beb09bd00a60008daf000e36cc1ed80670aba1332003c0291a16001c00d4029800236bc0228d730012157499c80f517aa212c0c88dbb256e368c2538cb11b56091c9cc9275006d001e01d8d2507d205140008daf00ce00a40038093012232c46458b6903ea43e41e787371b5500a60718d2500760024033855f0aba06c439786e500a200567188daa800334940008db3001231dc00a848d015d00560008db3002a006e2478cd2802b00546d580011b66019c0d887310e2e1cbc3c88145001215742ad93f12676037c6858125267206442538dbb196211041de4015800236cc260801a8027081402883d1002643dc253871b0252037c9ee400187ce000401480150119004e2ae855b07a2004a014c03b0072334c645814101b2009200ac3df008a35cc10380011a4a0f9c00a8dab071e4dec08c802501aa32c4025824e802b014400480670aba156c87b86e90e6a1e441dc84a7197a460c6694001808a35cc692801503ea019c1ef80011abe083c6c6819b0f2a4472000c0670abe156c0008cb1033a368c121818f03c50006027855f0ab609140f187410e8a1ba43868001017900560fa8085010234941f380090abe157483381211882342c01480df19a6022c01d8d8d10aa357c1ef804f0192005465880930dc9022e6698d0b03361f6438b93ce808b34940228009011632f46698067023a101421085871915047602280db1b821804456408b808a04746c68161011636ca0b0c0d103ea08440eb8d40823b08540dc408b808a0f9c04584a7023a058403384de82c3334c2af85592106487c6a0411d80ce2fb2045c4a701b6019c0a0808b004a36340fa82111a82075c6d9867b07be04740cd404582c201142538daf1b660f6c6d98d2500ce4972022c0451962012c0048cbd19a600ec69281611b66068c6c68067279a4472022c009197a334c6928daf02c236cc1ed81a31b1a07840948045039d078601d8009005e28346af804f03f632b20e7d1fd1b5505860d18d8d1b5e0fa40a2800900ce157c2ae820907ba073c6a08211004a264406b8cb11916012c01c9263011e058437280df0249073e1048009007a05844258cbd1a16) (ReplayFast.packedGroup 6 0x2f4841805d00ce098c63c826702e2003a033c0670d3a05742d94067a956035403380c701b9019e3278b9317e6032403380d7287e34d47978f5d0d1e0b7414d82a71679035e6cf8ff905ba2ba206aca09224e229c3278bf301933f9ca1f8f4a80bb01740d240c1829232f44dc80238046069205fc14904fa01942d3808d017e120454740bf818209f40a4806504fe223c024808d07d2002c05e9083017e24a42a781151f462fe2060c27f029209f4032804907d20304a55808d04f6002c06e80bd018e02fea398359017d031e494854f224e100c0a78cc902b6100413c8c1317960c445e440c1a826542a05fccbd034a05cc4238382817b13a427280488163031ca8340af80161b841c340ad8b9603c2049d3fd23da0612047c08d0dc2002c89f408baa760232005c00b018e450a044c2bb21f1020618b81fd1f5901f6315868a80f7191c4b24069852600bc07a82da80cf1adc0f9406382621602030c6930571017e34f82de801709fc13e800b004b13bc278802480bb5444011c15d0a9d002e370800b0d19003e2a781aa80171b8413f8023001605ac2d3837306f2003c958831b063e18ac319863d01f61a14798805182c6009a007c6e106f2553c6098008801709fc011830106e60de4028800f0dc2074413e827b2a9e01942ff85fb07ce01dc051805d00ee1944466836312ce05d40d2855704a6002a02ec8cd12ce18cc0ba831c80a31b84151400f85f21b84337800e809f4ac48c68c72809b3fec1568fc28097268481540458f5a24fa01bcab3006e3acc1588e98806f0abc1568e9480673fbc33d9026806318ac3da40298b72246200dc353209d005636b924c80270f3c20d400980123c1c0068ecd01c204b49868f4e801b3d3c00684a70026404c00a900b091e006c80b40158026404c0068f4f00160024783812f0066405c24584bd2036403c206838b0029004e00684a71e9e002c01480091e0e04bc02680d90062402c01f80330026405c0a484e5004a07d4374872102e23082018c7990051004e1eb83cd202e12f4807400d8026405c245901b091e402c0a48f4f00520024783812f036205c439887351e421e2c3d5800d03ea01a4018900f0c26404c06c83eb004900c603481f500123c1c09783e5111e2da406b80d91cf600148098a9f081a09bc22a400d9e9e0024783812f0026405c247900b007e013400690f8802700a4019900b0062004c1ed87992025004e0048f0700261d1a019c0330063080c0fe8030806700247838f4f025e0134985913080633e2c0e98fb4805300a40ba8029092a402c71b8031081e404c245901707ae00247838f210162129c25793d9201d00c60148e3700123c1c7a7812f02ea4e4c79040299e9e38dc005853b00123c1c097901b0062405c0c581b1011a1cc40cc8a991cf64e7401440319c6e406c247900b082a3d3c00580091e0e04bc0c581b1011a1cc40cc8a99273639ea014c0091e0e3d3c0978dc5000239ec5b7808f03621cbc3988bf7153202fc9cd80ad07e217ac20b82190dfa44142fa8444802b0f540e1839c802712bc009400b8016123c805848b2656120480e8f4f00123c1c00a84b50962406c0048f07025e06c4398802902e238dc006934c80531cc43e1872f0e56406c80e80011e42145427b8b71168e30d40a9841311a900567a780091e0e4db400a81711e41005680d80091e0e3d3c0978e3727de105443b400d891e0f64805400b801223dc01440099b8e002400a800d001600cc65e8077092e120c018400b9d9a3d3c0069017027a002c01b8e7b035e1c249f840379e9e3b343b08f2103220232006c0151e9e003465e884b006e3b32006cf4f008a0b541648fb51fd607ec09d81b3001a3b34247848b201607342e0900e808b3d3c00a80450362013c0068ecd11824ff2006c7310e2e1cbc5fb801500163d3c9f8933b001a3c8405f804a809f3d3c00a804503621cc438b872f17ee371c16382bf05863ed480282b51d9a4fc499d800d1e424ccc025d3551cf501167a78dc7027604d47f58ecd057e0ad200ac015202e3d3c09e84a7008a402c1eb925c808b0114853900e808b00241d580450a8e11ea022c4a7002a405c1e8800b1e9e04f426f87b30f220eec3dc85792625005600a84c1201e129c0058f4f026a3b34247900b00be1e44a6740158982403c253808d00163d3c00a81b120361cbc243879100be402a00ac00b1e9e002480e81b10e5e1cd43e2854509ee3c840c88e7b07a60ed2005c0151d9a3d3c01b800b011a002480e819301ea06440ae8e7b0d8210ec1b490df20261494092400b811a129c0058029a02e16d47a7400b823e00547668f4f001639ec0c88036802b002480e80ed011a0054245901b0052047c260800b201e39ec21b819d0322404c80286711e4221d44d484f7012e2e045d3833b186d00a60048033005100c615e82cd070500560468009002a047c1b48029a4921b0200acf4f202e002480e8cbd094e00549f9900f07ae429c805401b827a0f6c92e400b801240742208e31201d002600d8f4f1b8e0114807800917661f1c79090050016012c73d8029026a0a647664029953e09347da82c71c61002e7a7801b00122ecc79087c7200a405c09e81b10e5e2fdc0058e7b01262a7c39e9333047a3f347da8215058e4a64592400b833e48641fc4009808a403c00d8f4f1fd6)) (q (ReplayFast.packedGroup 6 0x15d403840c394d2031423d827b126a00fc8418a4105d252da038c1dd0c862ebc0738c4d1276162a003c36f000e0194069837d06f20c9427386b108f602f427284e90342314c0aa8bf10c86195c58b8acb011a17a42e589070d66468a003c07102e605ec23780bd093a491400384cf074a0e9c1e1407180e20234054c19100a501c61be837906de302c23d808d035a0cbc0b9817b0e262e0c16b86b1147501ae8bf94fc80a70dbc032817701520df41bc8325065e05ec0ac815d02e60844038892900ca01ac2d7811705fa083c0294071865e0dbc032817302ba05dc0bd821101520df41bc8071109602e649484ec816b06345708b5116ae2d1c05a8b3a80e309ec197817302b205740bb817b04220df41bc836f022e02e402984ef23b501ae032815d00d6045c107820d00e21014584898c80d724d47678a4f00d63d52054c36f00ca03d41be867122ee5504097812880e301c44c58e2301864e6a029c117032206540298a95155e2a741f4826301ee203a029c227093a074c054805304560832054c94d074607a4054420faa82002c13d8049041e11ec4948806841f0fa41318aaf125210041074211832a0844272849d074e001a108c37d06de0de40ca8671023201240298191032a083409781ad129a26c41088139126a40ac73f8e3b2052312484a902484232c84108822b925210ca113d24521961f02108c21105fa0e4c2799244825f51540589541136226e2090cbaf025e0c9c090421f843e04b2111c541221108861958a26840311b410042078436081a10fcab10a3e2afa10ad4d7010500862a880210aa9084e23d82ab05d224d47f7403f88f600fc0ee80c516ea27645c7419b821a50b2023c19b1392222c45d8931008e272445d833d1261083e57e8bcb17b22cec4e98b9a841b06345778b3116ae276454b4029926a00a4534420b83aa0022103c33b0b1e2062102c593103a0ca430c910320c1080e08f86750272111c26c420183921e3c3b2906308ee0aa410483d90df107fe1a580a7005a4ac40b4815b0f6203040c4831f0c56507463c848f010507f61a5815b291203020f6cb53065a0c9c0d141cd83f2559a0d3c32b0a410556029838681f3179403cc3290c960a1c07c406f83c2002200dc30906be146c19792b100de006c1bf8079041a07b2037c35f051e1ec40d3401b92b208a4a3f815f06be0cbc95880270b6e42dc00d828f0f621a6c037838105ee055416284c5274e124c1cb415586be4ac414781f905b501be1af832f25620a3c0fc82db02aa2564114947f02be0d7c19792b1216e006c14787b129024ce40fe82f7241e499c9d3806f18fa0734226845b0582410c7ae8fbf240e20f412741fd865e0d7c1c041f98c6607c20fbccbd093e239c54a41f3a11a01120d3c1a71ec20c8a0f8c7b1011907ae32586491665079e2fc80a280eb057403a403b80760c7a0ddc1bb02f9079661888031831069e11191a881db1a7c0ad80ed034d078e34e82c50a92000a009ce791e0640047fe80131ffd0006000856483c3000412941dd800225ca0ebc00128e107560008c1283a3000413c41cf80022aaa0e6c00118f5072e0008a08838b000461441c3800245320ddc0011f5506e60008b2c836f000462141b5800227ea0d8c00118c906be0008ba0834700045e141a1800231420cec0011869066e00089c28333000459b419780022eaa0c9c00116d9063e0008b8c831b00045aa417f8002312a0bec00118b105c60008bb482cb000460e4161800229620abc00117ad054e0008c008297000458d4149800231b20a1c001172904fe0008c5e827b00045df41358002319a098c00113fd04be0008b66825b0004567412780022ab2090c00115b504760008ade822b00045dd4013895e004a089c3dd07be2ce2009c01324ee30ea07dc3f7239a204c405861b0ac503c60e4864d115102fe05f8b9a81db051417340758a5609d4149829100e903a60ae936881931a5c2ad865f105225bc6ac80c881c7047c4a5405982ca0162070c33b27d241b43de40dd8ade2eba06cc1c90f1e1d9451540d58a82035206bc67504e502fe09f8af8815b086c056403d82e602fa000c143000200f4a988bb0807b000406b865313ba0cd4a9a84a509d6433c2dd8c3f16a22b2c193808d007a30c41f994bf01b1000619a80d70b4a524c2ed89dd0cae1a4c5b2857b179e2b1c5a6821b064e191c1438001011a00f461683f3116e4a2c613882109fa527206cc21b050e156432386570d262bac94587e709fa431206bc0d7230a149c4ee40d7aa62461462940d58fe2208487f40c595a211ec55082b7154901c673a8e51053e398a01fcaf911be2c7201ec15d018900ee2db8229044e01c201cc03b007a00fc7578c55133e074c75a80390dee299476c4039807e00ec62a80391c16109487e89bf0ace0c9406c403f8072035c01f8e4101aa123c346870f08f5035606a80d791ca05f40bf80d681ab00e401f8e41092a035406cc8e501af002499589bf065a221a06ac03911ca0b8c01d81731c1e0db419783351c76221c49689bf061611d2064c77d09fe0c4a05dc63d0175031e35d818d108d03060ad818a817f05d403b40678ba20fa421440658356023202ec48b011a02fc1be83770db202f406090db04fe09ec13e8149111e019402483cb07d2023405f837d06fe0ddc2fc86d90bfa) (ReplayFast.packedGroup 6 0x1140028019183100160029143188e0066022801d0031001602380450cd61b2c8a1804b0766013481180192496007434d866b009a1a0446680051f7a07bc0de82331f2e317481640058486093400283911d09013646683c680972ff42b68bf8808f011c335830d162a15b458940478cd60c348a18b16808b47442a6808c808714d4a24403786961b840058384805f0d2447d401f8696056c197831f045216dc03987b10c7a18cc31581cd137600540d581a5003e132408c83970a6a12541d1818527be012460d401f8a9e078c65e852f070250740c24015907e032a008c94f0d45001e01b832f005e004413d800b002a001c29d826b064a11ec32b820d0fe6052c589801f151900de197802f0022001c192853b001609ec57c85e900861a4c01b8549007a068c09381af032e44241fb8821257a045201ec03d0b962a92021ca1b14ae522c0b0403784f62be42f4853b0016251c35c882122b600dc13d8af90bd214ec00589470d72207437581eb11e500de13d8af904d6049c0cc821922820452008c015006e05f400a808d006e0044003847b0086307c28b80448087001c00a84a70a9e023401b804304d60c9432193e510261f7c601953d21d62f62022c32f176d010e00a8c52806f004401b81a1064a001c29d847b0cae190c56594bf254100de00380110a760c9401b85db0b7e00f69d7847a806f11ec2ba817e80230df41bc8f4706f20df40038015011a00bc01b803d0a7609ac2a7953d292607140eb8010807b0c947a3803d10fe4f9201ec53b04d6204c40587df20b254fc310803d179643ac5f3403daaca153a01bc02f000e14ec01b803d06fa479c09e81b5026219dc08e8193026a43fc5c5813e807b00bc003853b064a2d443258c470cbe17844a7929e806f0cbc003853b006e0c945c4866300722aa459a85cb0c9652f494f403981c2247454d403782860c94197811d01c204f2017c015065e2b445ab8bb702fa09ac622801f8c9207240834015802a023200bcaa502e22cc41ae8bac802b0df4a2a8015039a0dbc1bc813328e6423413e95570016001c2a5853b08f60094017851d02f606040c18535002e007c5b5803703661cc438b810924664cec1748ee2802f14ec2a5802508f6070c32a85ed064a067c00b8af1261e034406f86030b7600e41748aef16622cfc5a780330f0100e6502804303664fc43978e9f1c9e3afc41d8ec0802f11ec84685ed008e04dc8fe8c7d002d00ce57783391661005e8fe83990066266401c85ff022600f42bc8016807b05fc5a78533187900e630183e72ad900be00a800b2aae18c4311947306fa51540fb80070a760df41b794550a960de400a813328e607340f98025970e2e040c78b2b16fa2dec57a80f916e900561bc8015065e0df4a2a80070a960c9401e847b0cba009400e8bb1230e0132012c37d007211ec01e82ab004a016ca2a836f06f2012c02989b1129a42341e380451e92044c65e8125011200bc3cf808080a70df4a2a804b007a11ec32e80390556009402d80070a960dbc35b8379064a08f49de804723fa2dcc7a4803303661cbc3c28343051201342c180b3011232f4581404b81b648ec84a83e70502011c9de403d86fa0094003854b28aa0dbc29d8379064a00f44cd87f50d76045c087894d0bae13cc02d86b708f63d2401981b30e5e1ccc3c28345068208740258c4717fa30640d08c3100f22d42025c04b025a05940ce815302fe170c25c404b8072190c2df857527ca2fec61785830cfa202c6fb8150807b11ec5c3857517110096003837d28aa0dbc35b8379033e1c4c4cd8025047a422c022847b009600f2026cc4717fa06845658c310c861482025c01d1711011e31886232aea259a01ecf4900660d143c294ce804b0df41bc8007033e515438980d3252626c44a683c90502425460281f5002a13cc53f811308f6005e38788f91e91001e1be836f000e19c405891772a820234a88812f1362034ca874007811a0df401c8017004a012413d832f008e0f2c026800706f202a4a7e89291ff63d94104943e802f0094003837d06f20dbc192808d065e00f4054805301a61c4c00b806b0072012c1e589291ff63d947e1813b03f61aaa025c713009613cc05c404b80fa1de200bc71304d6049465e802f01be1e7c025807f002e2d5c5988a9716a220940c64017807225ac2198017176e529c5d14017802e04b448e8ad0802f005c0be94e30341005e10d86970c96172c834891d046e204c40889c9183e071c8ad8669047211ac88d8091002d01fe5958b8f16fa10cc2a18b7a80973c6478e8ea11e463c5c0fd82ad24d500f6046832f06fa0de41b781ad03521c4c0a782d7008a2dd40c78b2b015a2a82012c08d007a0514026807f010a001c1be837906de0cbc0d681a90e26053c0ae82d71252009423d8a69018a0774025864712d608845ba404d86de09eca88808c807b001c1be837906de039c01e827b065e0834026893503360232026c04d033624bc815404d842600fa01ec00706fa0dbc026902b125e24a401e94fc809b02341be80e7007211ec095800706f20dbc197803d03360194a7e8a690e2624a4026904b1ff63d944878b7d09ba0bac87c40e786fa0de4346407182e205f419d818e807b001c1bc80a9007a0532003c08d065e001c1b7837914e60df41928f4708f629a44b580c31476))) (q (q (ReplayFast.packedGroup 6 0x9ca408bb0804f009c0d089132a7a2d448eb8c53065216b2013c53b2491002e2a68359065e056c005402396920cb45614019871200641c140058dae0d640024021961e422c61c401d96fe0ca41958a9a801b1534006401389ce15aa006d1d32a0e0992005c1f9231d0026879801e800f195c23d4001800e09ec13e8019000202f400680090046002c1c6801324020c7400e40138032002c1c185f90002324c009800d001e11bc13f85550d3a46bc29585b28017008c00080bd0012004c006846f00160dfc423867509a613541f180210b4e4da2011c00900260034005802306fe211c1a3806e804700641c185f919264ab40048013001a000400780bd04f609fc0118c41068e009c0c5923d00ca13241f690a526d21552013c52b28b203342aa802a804711bc0c281890a6a14aca0e82dd013a18b42aa83e1099d00260068001017a11bc13e827f00320124004804102820e0c64985f9030a062429a941d005a0ea404e4009809209f413f802306fe00d4009800d003206140c48535283a026c004831f03c1008e2d180008027003400080bd04f6004c01180492526009c08689de804f09f413f80350309008e006801300324b9c18f802306fe082a011c00d0032004c000802325ce0c7c13d800f001609f41c680c28047004c000827b0016006408f88470706324c2fc801d0d3e028a00ec0190016211c000800f0185004e00680190002003c05e800b034a06ac08c811f0992012442392ad07da0e8c05380c2801b09ec13f945f00320004007802306fe0034009820a801b006413f827d001609ec00080bd001e0034011837f00520074072803101ea4f5c8c880bb02d60c6c105401d82ea14ac00e820b2562057c0b18027077e01046064031a95a04e418140298bfe17ec1f1956d006a14d4aa18b188047000401180258f9a0232011c0190002003c13d800b003a023400c8001001e02f4005815b14e6030a00ec47b0a761554009850303aa2edc0b88af70079003613e800108de02f400c800f001a4ab401180130039008e26884cf01ea4f5a00ec0190002003c00692ad0c0217ec2ff80bd001609f413f806f08de152450884070c46211cab6803523f5003e36c93be801b00340074013819e056c2aa400d803209fc13e800b000202f4006837f01de11bc086804907da12641d1801301864ac40284013880e016406b400d88de0e0c01a8847080e52040ea800c801f003c00080bd08de004c50884d50aaa143400080bd2106127413d800b04fa09fc00c816710f60e9c0248041023600a2009c00f000202f413d80190cea132c922850d0aaa056c0ea89350025003e00080bd08de09ec005827d0032427c26884cf01ea19d49eb800f03b207c4014400f84f6002c00c8c4102ea07f4061400184f6002c13e827f0032000426d8025011a00c400e8a9d152a0fa48418023001e05749aa805d125200ec43d805306fe00ca01dd33912522a541f4884b09b611f4244817900f20af4019c1d5008e0832007c0010016023400c827d004a00cc0c4852b0086003a019c00104f6122c019805c8047056c0b4803a803b0004018808d001609f400c801d00b6013c00f81fe803b000400c827d0016009400e82ab1976008c245801900160aac13d90830051008e00c808d04f6544400c800b04fa000400e82ab19760e0c2fc8c93011a009413d854f0d3a53b4051805c803b000413d80230916017400e8caf00674a4c0c54023800200c4046827b04fe008c019837f00ae014c43d804302b2032a019c0330046006413d8383192618dc0f340338002006413e800b004a09ec01f40318032026495640238002006413e800b004a023401181ac804b1b64a3983fe800309ec005827d04fe006413580670a3a14d429580010db243b405881cd28e601ac1c186230c6214ec1718035008212848fe93df030a053c657845d08f60754012804d00262814019804b0672266407d81708003019c0058001009200c40468045003d00c6018808c805707540328dbf005500c6000804900ce14ac018804585ee066a018c54f04f600640ea89351252400a000c0670a6a021c018806900e6000459080448003019c04380010a6a00c4034837f210614ac87980770a9e09ec00c81ab02ea24a40ea875f041901de03b827f04f6032a03bc0670a6a021c0188069000217e42fe8073210614ac13d801902b2061424a854f035624a403c80a280e714ac29a801902f2482c007406982460bcc049403180e60072000c0670a5600042a7801d811a09ec00c95108003000400580190706211c033801907060afc0b591d50415000603b800b00320e0c423808700ce119c29585350a3a09ec13e827f0bfe17ec1f183e7094200c44b389290a9e18943208321030a053c052806900fa048c592815b001200740e580010596195c282812080fb01a4a3082e1290605ba03bc00b00320e0c03b884680f337746aa8dbf12aa327203bc06702ea125c00c838308ce14ac03b8dff057901de00c807303520232039c0670a56153a033c01900ce0434024807700d71b642f680c70705019e92293a500ed016e005827d06fe32ec04c816b23d1014e29a8066809b02fc546814b1616042c57e404b974e2e043ab8c2e803b07b400e404794664ce43af4045997a061200ec1cf16a50066046837706960dbc1054005a286) (ReplayFast.packedGroup 6 0x2b245fd836707ee011a009c0210056003c33780128073003c0db8021005600ec2df802d0c9600540ea916710164164a4d82872102204c2ed8abb182e086c8d88501019100d6002800f036e0084015803b0b7e00b41d8864b002a07548b3880b210241645858abf069e46c4617808d029e43fc29d81a9023e24a2016c08d005600840168075168d00b60db8021005600ec00785bf002a2cc454b821b169e035459f400f800a2d5c0028021005600545db808d001e00140db8021002a2edc015803b005a30dc9d88811050e192c3488c1f08d2508c626402d80420104015c005188a2b1c0108015175a2d3414381b708f6190c046869120d20884408880b20b230f48f090ff0a7613f49248c2c804300140db802108f62904622800900862c4c56385e901d62d32011cc03189a199c0d34019804600ac2e586630d22192c1968019182e2c145f3821903be1bb412891e507ee2e8c02a8c0e80330014014801915fe2fec030846917de03a458f4019850a166c9ed881f0eca0a941718019065e2c1c57c402b88ae2bba011cac9156e2a342968aba804300145c28021188a2d340db8045123a2eb2010c005004231145a681b710fe10749f34021800a3114004833b17590046002817d02e20754008401d800a11ec06781dc801b06740c7818d037206dc0b2800d0cc6156432684690c3a16644c0400f8a2e038a006c1bb000b0034002802b007200b400780350aa200140118001004224dca6f8847003a00c422e401d800a0084000801c800b02340028be2802300fc096400382ae0044046800500060004010802b126e537c423845d0039000e046801112260044046800508f62f340248bcb0cb600442df8003173611a459d810317a10126008808d000a0d64079800e80232f64046801100921a7c0ad8015065e0d2c0a3831f006e16a42d8801f005e062a008c04b009e055c082804900121afcab0881d0dd60044619832d043d012e067804980922e6c046804b009a0444027847b17a22f245e6846f0a06088c2f083f70f46080a027d495179901365e5815700962e6c23d8b3b065201345e485e7275e172c558404d8a862f22025c0490096023419b8157009a013c5e5811f09ce0be4031404f8cc20124046807502ae2cec325803b130a14fc5e6404d95262e6a025c1571736012c0268bcb292a00945e6404d97922e6c0ab85430097081459d40499736055c5bb891d1675011e32583290d2641a410d85cb1026185494f4045865e00dc046404180ea0232003c007293d002604690f3065e023419b8045000201041c28029063e08a42d885a9063a0a5c31592b10086000c34f8009031601540178215012e23240fe4045808a000c021808d0016011c0a4856d0361011e19f818e808b000c021808d001601140238c4d0ada3112023c33f170a4fe4595404595420cfc568404393760232016c02d0119006e4dd801a8083056c046403fa966063a006c35901190026004800c803f007c0064037806e0032007c00f00190006000800c807b02bc006403b811e003201cc08b001900d6a83800c806753840064031aa2a0032016d4e7001900aea39800c80531b8400640278bde0032011c5ed0019008636c800c803b182c0064003839a000a005c01b00160cbc01b401b82b6002c34f834b0f620cbca3f8009052a18ac3198297028e0c7c0c480c10b5216c401780b7042a025c06585d5105e03b2005c32f019e0d2c0ad831f042e000c0068b1d02962c2c58a85bf01aa2bfa001c08d0016000a00ad0f30119003600a808d00360d64006401b8036009c0108c5303422d4400e906915950076011801c804f006c23d808d21e600740d0802918a62d445d892810cae008e40590592aaa2ff2010c47b0cae31bc5cb401b802a006c62984e70ca2089428e8029003a06842308bfc803700540468c5309ce006c2378b51003a13d40d08bb1123a2e2485384068037006c4dd8b16803700a45a88c530342192c87985e91712198c19f91a3065a2b2a00ac0210119000e0fc8359000a1a6c00d815b137a26ec3d8832f063e18ac31e8229002a4a2402f80031929008600e84f503423064234802117a6147c0118c530a7e42ec377881522e6192c05a4023834200740108bd30a3e306423484f503ca42ec37788150342007428f9173000a096a010cc191366068461f802100462ec40138b5104962b2a013c02903424a045a84023987e007423481a10d22006c5c48acb16a2242cac1402198320074629853f00422b2c0ad8c3f0a6a06841a589bb0f6243cc5ff8b170c560a0c5a88b89067e478c1968a168043314c33081a1187e156400e846900522ec446a8b50803b02340108c31003a11ec01382ab0342244c295815d29fa314c51d809517fa14ec2f380fc804330c4067802103421724530801d186211ec01382ab01fe244c5f24021804230c48bd90530342171400e847b004e05b42a58bb9056e2b72010c1a10b8a29f200ec01d019e008200ec08d0042057400e800529fa14ec5d88c53004e00e40d0401d803a0682010c02100460682010ca6f000a30e40108a6f175226ec587802703422d243258ac30b961382010c02b182200840168c3916922fd42cd8ac2805b00145374021860a009c155894306720082015c0251861009e0138c30805306842e28c3e804f02345c4807508f6)) (q (ReplayFast.packedGroup 5 0x1a7c00a832f0696056c3d8801f02d2051c9588381063e18ac06094df0b5216c401780cb0106025c71881a48013002c0008007001e05c400a800900860cbc0a5808d006e0d2c0ad87b1031a04b40a38381063e06fc0e494df03823dcc0658e5e8017001c0058e39001d002e021808d0016004c008800f27f215b45a74013801e15b45644011801e15b40bf400d800a000c61b8007174e010c58585e9002a2e043318009001e06742e28649157e52945a34007800a000c003800d033a30dc48e8b46801b0014007800d02fa1924003828900462b42006c00d001e19240038771123a2a5a006c007056e11ec1558305001a00a42ed8010801b001c15b847b031a194419d82ab060a000c007812d03aa01b4336800c800f001c002800f000606740be812d0436171c0bf80d502a5001e003801300062d1c182800f03aa2a5c10d8b3f07ee179c2844013800a2d5a003c007003a00845508007003a00844878012804300941a78020804b0ca400791690b8a0a2c45d824b15190086194800f22d2204c3eb80211356092a010c32900062afc007916910164164046802108f6088c55b402185f22aec08f84e700c500760028512802700840074007800a003c2e280071392028456840078652003c2e280030ab219848b488d5101611a4a5c4003800a004c015821b060a00940ea8287001e193400e800708e214ac32880d90e9a1df4408823b23621cb4055814f00e2061c82987af0202000c20a80f0805700140098305004a0754007864d000e04b4568955f154100960028007004a004c18281d516562d5c5a28a97040e2cfa00ec005000e004c1828a69000a001c00e8013060a0314195800f0b8e11ec3228025050e0724015876500f611dc2ce867916fa243c016402b8b8e027a003c02b007611ec003800f0ade05fa016c287102208044294007800a00b40098305005600ec0ea800f0b8a167400389c90a0d001e00785c500260c14015803b03aa16744059059011a492429d800721fe2fea016c02b0076003c23d856f169d00ae0208be2804317140504013802614ac23880208027001401580cf176e003c009801d0b8a11ec29d81d514322e7a015c0cf011a00ac0148001006603a2015c00500262dd45db8663001e05c4324808d2492075429d8984802f005c0014021a48e0232009c013001e005406e847a802700540078e390075003e010802b0082008400a8035174e02340108015001e06dc015803b0b7e00b432581d522ce202c82c949b17460be41a8811f0ef6241c31e81db00262eba01ac0350042003c01681b7005600ec04683510bb60be401c811f0ef6241c31e81db0026) (q (ReplayFast.packedGroup 2 0xec49a800716ea2cc45db8029001200040078535154a072401982a30031000e005800d0076001c598896b0052023400480010006003c0138355007a2a94171883900620742006c47b011a001c007800d00360372006c00508f6003c00485c5001a001c11e8011176e17a40ea9457275d0046046800b0002) (ReplayFast.packedGroup 1 0x1602340068001065e00da000c005001a001c5db800315f217a400b80050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30656 : (runProg 6 (evenMask 217) (s30656,get4 s30656 0) p30656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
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
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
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
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h8 h15 h48 h52 h64 h78 h80 h86 h90 h96 h103 h106 h112 h114 h115
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30656 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,Z7736,(R u1 Z4 1)⟩,⟨(R u4 Z984 4),Z4716,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1914 117),(R (R (R Z5736 u48 48) u103 103) u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2905,Z6725,Z2905,Z2905⟩⟩,⟨⟨(R u68 Z169 68),(R Z4132 u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1231 u86 86),(R (R Z5047 u15 15) u115 115),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u106 Z2166 106),(R Z5970 u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3094,(R Z7015 u64 64),Z3094,Z3094⟩⟩,⟨⟨Z440,Z4314,Z440,Z440⟩,⟨(R u96 Z1439 96),(R (R Z5262 u103 103) u114 114),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2313,(R Z6234 u80 80),Z2313,Z2313⟩,⟨Z3373,(R Z7247 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z697 78),(R Z4550 u103 103),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u96 (R Z1653 u80 80) 96),(R (R Z5481 u48 48) u112 112),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R u52 Z2681 52),Z6471,(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z3595,(R Z7521 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3884,(R Z7775 u64 64),(R u65 Z24 65)⟩,⟨(R u117 Z1062 117),(R (R (R (R Z4914 u15 15) u48 48) u86 86) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1963,(R (R Z5802 u114 114) u115 115),Z1963,Z1963⟩,⟨(R u57 Z2929 57),Z6808,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4184 u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1305,(R (R (R Z5095 u48 48) u86 86) u112 112),Z1305,Z1305⟩,⟨(R u106 Z2186 106),Z6030,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3158,(R Z7067 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z540,Z4364,Z540,Z540⟩,⟨Z1498,(R Z5302 u114 114),Z1498,Z1498⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z6302 u80 80),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3422,(R Z7361 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z750,(R (R (R Z4650 u48 48) u112 112) u114 114),Z750,Z750⟩,⟨(R Z1738 u42 42),(R Z5540 u103 103),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2737 117),(R Z6530 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3684,Z7567,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4056 u15 15),(R Z7831 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1132,(R (R (R Z4941 u15 15) u90 90) u103 103),Z1132,Z1132⟩,⟨Z1995,(R (R (R Z5840 u48 48) u112 112) u114 114),Z1995,Z1995⟩,⟨Z2946,(R Z6862 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R Z306 u8 8) u15 15),(R Z4234 u115 115),(R (R Z306 u8 8) u15 15),(R (R Z306 u8 8) u15 15)⟩,⟨Z1372,(R (R Z5167 u86 86) u115 115),Z1372,Z1372⟩,⟨Z2224,(R Z6098 u64 64),Z2224,Z2224⟩,⟨Z3237,Z7122,Z3237,Z3237⟩⟩,⟨⟨(R u68 Z574 68),Z4412,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R (R Z5368 u90 90) u103 103) u115 115),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2415,Z6361,Z2415,Z2415⟩,⟨Z3498,(R Z7437 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4666 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1813 u103 103),Z5583,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2756 53),(R Z6565 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3739,(R Z7622 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4100 u15 15) u114 114),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1177,(R Z4998 u15 15),Z1177,Z1177⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z5859 u114 114),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 Z3011 57),Z6953,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4272 u90 90) u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1393,(R Z5189 u86 86),Z1393,Z1393⟩,⟨(R Z2267 u48 48),Z6150,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u96 Z3308 96),(R Z7171 u64 64),(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨(R u78 Z632 78),Z4506,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1593,(R (R Z5407 u90 90) u114 114),Z1593,Z1593⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6410,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3550,(R (R Z7482 u64 64) u80 80),Z3550,Z3550⟩⟩,⟨⟨Z938,(R Z4691 u114 114),Z938,Z938⟩,⟨(R u68 Z1848 68),(R Z5698 u115 115),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2817 53),(R Z6628 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3801,Z7688,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3868,Z7745,(R u1 Z9 1)⟩,⟨(R u52 (R u4 Z990 4) 52),Z4725,(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨Z1931,(R (R Z5741 u103 103) u114 114),Z1931,Z1931⟩,⟨Z2909,Z6745,Z2909,Z2909⟩⟩,⟨⟨(R u68 Z173 68),(R (R (R Z4162 u48 48) u86 86) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1248 57),(R Z5053 u15 15),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2174 106),Z5986,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3101,(R Z7026 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4328 u103 103),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1458,Z5283,Z1458,Z1458⟩,⟨Z2320,Z6250,Z2320,Z2320⟩,⟨Z3382,(R Z7264 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R (R Z4596 u48 48) u112 112),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R u96 (R Z1658 u80 80) 96),(R (R Z5490 u48 48) u112 112),(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨(R u52 Z2692 52),(R Z6491 u64 64),(R u52 Z2692 52),(R u52 Z2692 52)⟩,⟨Z3620,Z7528,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3907,(R Z7793 u64 64),(R u65 Z28 65)⟩,⟨(R u117 Z1069 117),(R (R Z4920 u15 15) u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1971,(R Z5809 u115 115),Z1971,Z1971⟩,⟨(R u121 Z2933 121),Z6823,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z225,Z4194,Z225,Z225⟩,⟨Z1313,(R Z5111 u86 86),Z1313,Z1313⟩,⟨Z2193,Z6046,Z2193,Z2193⟩,⟨Z3183,(R (R Z7081 u64 64) u80 80),Z3183,Z3183⟩⟩,⟨⟨Z545,(R Z4378 u103 103),Z545,Z545⟩,⟨Z1507,Z5311,Z1507,Z1507⟩,⟨(R u106 Z2380 106),(R Z6314 u80 80),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3430,(R Z7398 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z4654 u48 48) u112 112) u115 115),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1761 u114 114),Z5562,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2741 117),Z6538,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3691,Z7578,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z88,(R Z4064 u15 15),(R Z7841 u64 64),Z88⟩,⟨Z1141,(R Z4952 u15 15),Z1141,Z1141⟩,⟨Z2030,(R (R (R Z5844 u48 48) u112 112) u115 115),Z2030,Z2030⟩,⟨(R u57 Z2951 57),(R Z6877 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z329 u103 103),Z4242,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1377,(R (R (R (R Z5173 u48 48) u86 86) u112 112) u115 115),Z1377,Z1377⟩,⟨Z2233,(R Z6110 u80 80),Z2233,Z2233⟩,⟨Z3258,Z7132,Z3258,Z3258⟩⟩,⟨⟨(R u68 Z587 68),Z4420,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1581 96),(R Z5393 u90 90),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2440,Z6374,Z2440,Z2440⟩,⟨Z3505,(R (R Z7443 u64 64) u80 80),Z3505,Z3505⟩⟩,⟨⟨Z882,(R (R Z4671 u48 48) u112 112),Z882,Z882⟩,⟨(R (R Z1817 u103 103) u115 115),(R (R (R Z5656 u48 48) u103 103) u112 112),(R (R Z1817 u103 103) u115 115),(R (R Z1817 u103 103) u115 115)⟩,⟨(R u53 Z2761 53),Z6570,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3763,(R Z7642 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4108 u15 15),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1181,(R (R Z5010 u15 15) u103 103),Z1181,Z1181⟩,⟨(R u57 Z2095 57),(R Z5865 u115 115),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3015 57),Z6965,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4288 u48 48) u90 90) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1398,(R (R Z5197 u90 90) u103 103),Z1398,Z1398⟩,⟨(R u106 Z2272 106),(R Z6174 u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3323,(R Z7193 u80 80),Z3323,Z3323⟩⟩,⟨⟨Z637,(R Z4524 u103 103),Z637,Z637⟩,⟨Z1598,(R (R Z5411 u90 90) u115 115),Z1598,Z1598⟩,⟨(R u52 Z2623 52),Z6425,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3570,Z7492,Z3570,Z3570⟩⟩,⟨⟨Z954,(R Z4697 u115 115),Z954,Z954⟩,⟨(R u68 Z1859 68),(R (R Z5719 u103 103) u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2821 53),(R Z6650 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3808,Z7694,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3876,Z7756,(R u1 Z14 1)⟩,⟨(R u68 Z1008 68),Z4730,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1939,Z5792,Z1939,Z1939⟩,⟨(R u57 Z2917 57),(R Z6789 u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4171 u86 86) u115 115),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1276 121),(R Z5072 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z2178 106),Z5998,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7035 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4344 u48 48) u112 112),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1471,Z5290,Z1471,Z1471⟩,⟨Z2336,Z6262,Z2336,Z2336⟩,⟨Z3388,(R Z7289 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z742,Z4618,Z742,Z742⟩,⟨(R u65 Z1692 65),(R Z5498 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2724 53),Z6498,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3642,(R Z7538 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3954 u115 115),(R Z7807 u64 64),(R u65 Z32 65)⟩,⟨Z1088,(R (R (R Z4930 u15 15) u48 48) u112 112),Z1088,Z1088⟩,⟨Z1975,(R (R Z5819 u48 48) u112 112),Z1975,Z1975⟩,⟨(R u121 Z2937 121),Z6833,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z253 u14 14),Z4206,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1349,(R (R (R Z5131 u48 48) u86 86) u112 112),Z1349,Z1349⟩,⟨Z2202,Z6061,Z2202,Z2202⟩,⟨Z3207,Z7096,Z3207,Z3207⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4395 u48 48) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1530 96),(R (R (R Z5333 u48 48) u90 90) u112 112),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u78 Z2384 78),(R Z6330 u80 80),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3470,(R Z7408 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R (R (R (R Z780 u8 8) u14 14) u15 15) u48 48),(R (R Z4658 u48 48) u112 112),(R (R (R (R Z780 u8 8) u14 14) u15 15) u48 48),(R (R (R (R Z780 u8 8) u14 14) u15 15) u48 48)⟩,⟨Z1773,(R (R Z5568 u48 48) u112 112),Z1773,Z1773⟩,⟨(R u117 Z2745 117),Z6546,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3722,Z7589,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4080 u15 15) u103 103),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1155,(R (R (R Z4972 u15 15) u48 48) u112 112),Z1155,Z1155⟩,⟨(R Z2053 u8 8),(R (R Z5848 u48 48) u112 112),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6898,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4250,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1384,(R (R (R Z5177 u48 48) u86 86) u112 112),Z1384,Z1384⟩,⟨Z2237,Z6126,Z2237,Z2237⟩,⟨Z3263,(R Z7144 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4487 u48 48) u112 112),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 Z1585 96),(R (R (R Z5399 u48 48) u90 90) u112 112),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2449 u103 103) u112 112),Z6386,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3534,(R Z7453 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z4678 u114 114),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u4 Z1827 4),(R (R (R Z5688 u48 48) u112 112) u115 115),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2782 117),(R Z6598 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3783,(R Z7659 u64 64),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4116 u15 15),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1203 u8 8) u32 32),(R (R (R (R Z5036 u15 15) u48 48) u112 112) u114 114),(R (R Z1203 u8 8) u32 32),(R (R Z1203 u8 8) u32 32)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5871,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z3037 121),(R Z6981 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4296 u90 90) u115 115),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1419 u32 32),(R (R Z5203 u90 90) u115 115),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 Z2284 106),Z6190,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3341,Z7205,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4532 u103 103) u114 114),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1636 96),(R Z5416 u90 90),(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨(R u52 Z2669 52),Z6450,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3577,Z7502,Z3577,Z3577⟩⟩,⟨⟨(R Z968 u115 115),(R Z4704 u115 115),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R u53 Z1874 53),(R (R Z5726 u103 103) u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2847 117),Z6662,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3827,(R Z7717 u64 64),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,Z7763,(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),(R (R Z4906 u15 15) u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1945,(R (R Z5798 u48 48) u112 112),Z1945,Z1945⟩,⟨(R u57 Z2922 57),Z6796,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4176 u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1282 u90 90),(R (R (R Z5082 u86 86) u90 90) u114 114),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 Z2182 106),Z6014,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7044,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z526,Z4354,Z526,Z526⟩,⟨Z1485,(R (R Z5295 u48 48) u112 112),Z1485,Z1485⟩,⟨Z2346,Z6278,Z2346,Z2346⟩,⟨Z3415,(R Z7331 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z746,(R Z4626 u114 114),Z746,Z746⟩,⟨Z1712,Z5507,Z1712,Z1712⟩,⟨(R u53 Z2729 53),Z6510,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3651,Z7554,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4050 u15 15) u86 86),Z7819,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1100,(R Z4935 u15 15),Z1100,Z1100⟩,⟨Z1984,Z5834,Z1984,Z1984⟩,⟨(R u121 Z2942 121),Z6850,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4226 u48 48) u112 112),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1367,(R (R Z5147 u86 86) u103 103),Z1367,Z1367⟩,⟨Z2215,Z6077,Z2215,Z2215⟩,⟨(R Z3232 u64 64),(R Z7117 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4404 u115 115),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1564,(R Z5339 u90 90),Z1564,Z1564⟩,⟨(R u78 Z2394 78),(R (R Z6346 u64 64) u80 80),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3489,(R (R Z7422 u64 64) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z811,(R (R Z4662 u48 48) u112 112),Z811,Z811⟩,⟨Z1789,(R Z5573 u114 114),Z1789,Z1789⟩,⟨(R u117 Z2752 117),Z6554,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3729,Z7601,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4094 u15 15) u48 48) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1163,(R Z4977 u15 15),Z1163,Z1163⟩,⟨Z2072,(R (R Z5852 u48 48) u112 112),Z2072,Z2072⟩,⟨(R u57 Z3001 57),(R Z6935 u80 80),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4258 u90 90),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1389,(R (R Z5184 u86 86) u115 115),Z1389,Z1389⟩,⟨Z2241,Z6138,Z2241,Z2241⟩,⟨(R u96 Z3299 96),(R Z7157 u64 64),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4493 u115 115),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u96 Z1589 96),(R (R (R Z5403 u90 90) u114 114) u115 115),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6400 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3545,(R Z7464 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z916 u86 86) u90 90) u114 114),(R Z4686 u114 114),(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨(R u52 (R u4 Z1834 4) 52),(R (R Z5692 u48 48) u112 112),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u53 Z2807 53),Z6614,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3794,(R Z7677 u64 64),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4124 u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 Z1216 96),(R (R (R Z5040 u15 15) u48 48) u112 112),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2126 121),Z5954,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u52 Z3061 52),Z6992,(R u52 Z3061 52),(R u52 Z3061 52)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4303 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1427 96),(R (R Z5228 u48 48) u112 112),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2302,Z6206,Z2302,Z2302⟩,⟨Z3355,(R Z7237 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z687 78),(R Z4540 u103 103),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1643 96),Z5450,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u52 Z2675 52),Z6462,(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3589,Z7512,Z3589,Z3589⟩⟩,⟨⟨(R u4 Z976 4),(R Z4708 u115 115),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1887 53),(R (R (R (R Z5732 u48 48) u103 103) u112 112) u114 114),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2894,(R Z6686 u64 64),Z2894,Z2894⟩,⟨Z3835,Z7727,Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,Z7738,(R u1 Z5 1)⟩,⟨(R u52 (R u4 Z986 4) 52),Z4720,(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R u117 Z1917 117),(R (R (R Z5737 u48 48) u103 103) u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2906 u116 116),(R Z6730 u64 64),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4134 u86 86),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1235,(R (R Z5048 u15 15) u115 115),Z1235,Z1235⟩,⟨(R u106 Z2169 106),Z5974,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3097,Z7018,Z3097,Z3097⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4316,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1444 u90 90),(R Z5266 u103 103),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2316,Z6238,Z2316,Z2316⟩,⟨Z3375,Z7248,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z698 78),(R Z4552 u103 103),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u96 (R Z1655 u80 80) 96),Z5484,(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u52 Z2684 52),Z6478,(R u52 Z2684 52),(R u52 Z2684 52)⟩,⟨Z3596,Z7522,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3885,(R Z7781 u64 64),(R u65 Z25 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z4915 u15 15) u86 86) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1965,(R Z5804 u114 114),Z1965,Z1965⟩,⟨(R u121 Z2930 121),Z6809,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4186 u86 86),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1308,(R Z5107 u86 86),Z1308,Z1308⟩,⟨(R u106 Z2187 106),Z6034,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3179 u64 64),(R Z7071 u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z541,Z4366,Z541,Z541⟩,⟨Z1499,(R Z5305 u115 115),Z1499,Z1499⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),(R Z6306 u80 80),(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3424,(R Z7369 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z751,(R (R (R Z4651 u48 48) u112 112) u114 114),Z751,Z751⟩,⟨(R u106 Z1740 106),(R (R Z5552 u48 48) u112 112),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u117 Z2738 117),Z6533,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3686,Z7569,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4058 u15 15) u90 90),Z7833,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1134,(R (R (R (R Z4945 u15 15) u48 48) u90 90) u112 112),Z1134,Z1134⟩,⟨Z1997,(R (R (R Z5841 u48 48) u112 112) u114 114),Z1997,Z1997⟩,⟨(R u57 Z2947 57),(R Z6868 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z310,(R Z4236 u115 115),Z310,Z310⟩,⟨Z1373,(R Z5168 u86 86),Z1373,Z1373⟩,⟨Z2225,(R Z6100 u64 64),Z2225,Z2225⟩,⟨Z3247,Z7123,Z3247,Z3247⟩⟩,⟨⟨(R u68 Z580 68),Z4414,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R Z5371 u90 90) u103 103),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2418,Z6362,Z2418,Z2418⟩,⟨Z3500,(R Z7438 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4667 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1814 u103 103) u115 115),Z5584,(R (R Z1814 u103 103) u115 115),(R (R Z1814 u103 103) u115 115)⟩,⟨(R u53 Z2757 53),(R Z6566 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3743,(R Z7631 u64 64),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4102 u15 15) u115 115),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1178,(R Z5000 u15 15),Z1178,Z1178⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z5861 u114 114),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z3012 57),Z6956,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4282 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1394,(R Z5190 u86 86),Z1394,Z1394⟩,⟨(R (R Z2268 u42 42) u48 48),Z6158,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R Z3311 u112 112),Z7177,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨(R u78 Z633 78),Z4510,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1595,(R (R Z5408 u90 90) u115 115),Z1595,Z1595⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6414,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3563,(R (R Z7485 u64 64) u80 80),Z3563,Z3563⟩⟩,⟨⟨Z940,(R Z4692 u114 114),Z940,Z940⟩,⟨(R u68 Z1851 68),(R Z5699 u115 115),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2818 53),Z6630,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3803,Z7689,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3873,(R Z7747 u64 64),(R u1 Z11 1)⟩,⟨(R u68 Z999 68),Z4726,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1933,(R (R Z5745 u103 103) u115 115),Z1933,Z1933⟩,⟨(R Z2910 u116 116),(R Z6747 u64 64),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u68 Z174 68),(R (R (R Z4163 u48 48) u86 86) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1253 57),(R Z5055 u15 15),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u106 Z2175 106),Z5989,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z3102 u116 116),(R Z7030 u64 64),(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4334,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1459,(R (R Z5285 u48 48) u112 112),Z1459,Z1459⟩,⟨Z2321,Z6253,Z2321,Z2321⟩,⟨Z3384,(R Z7277 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4598 u114 114),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u1 Z1663 1),(R (R Z5491 u48 48) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2721 53),(R Z6492 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3633,(R Z7530 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3915,(R Z7795 u64 64),(R u65 Z29 65)⟩,⟨(R Z1070 u86 86),(R (R Z4921 u15 15) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1972,Z5811,Z1972,Z1972⟩,⟨(R u121 Z2934 121),(R Z6828 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z228,Z4196,Z228,Z228⟩,⟨Z1341,(R Z5112 u86 86),Z1341,Z1341⟩,⟨Z2194,Z6050,Z2194,Z2194⟩,⟨Z3200,Z7082,Z3200,Z3200⟩⟩,⟨⟨Z546,(R Z4380 u103 103),Z546,Z546⟩,⟨Z1509,(R (R (R Z5320 u48 48) u90 90) u112 112),Z1509,Z1509⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6318 u80 80),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3441,(R Z7399 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R Z755 u80 80),(R (R (R Z4655 u48 48) u112 112) u115 115),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1765,Z5564,Z1765,Z1765⟩,⟨(R u117 Z2742 117),Z6541,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3692,Z7579,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4066 u15 15),(R Z7847 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1143,(R (R (R Z4959 u15 15) u48 48) u112 112),Z1143,Z1143⟩,⟨Z2031,(R (R (R Z5845 u48 48) u112 112) u115 115),Z2031,Z2031⟩,⟨(R u57 Z2953 57),Z6878,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z330 u103 103),Z4244,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1378,(R (R (R Z5174 u48 48) u86 86) u112 112),Z1378,Z1378⟩,⟨Z2234,Z6114,Z2234,Z2234⟩,⟨Z3259,Z7134,Z3259,Z3259⟩⟩,⟨⟨(R u68 Z592 68),(R Z4470 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1582 96),(R Z5395 u90 90),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2443,Z6377,Z2443,Z2443⟩,⟨Z3527,(R Z7449 u80 80),Z3527,Z3527⟩⟩,⟨⟨Z885,(R (R Z4672 u48 48) u112 112),Z885,Z885⟩,⟨Z1818,(R (R Z5673 u48 48) u112 112),Z1818,Z1818⟩,⟨(R u53 Z2762 53),Z6574,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3775,Z7649,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u8 8),(R Z4110 u15 15),(R (R u4 Z158 4) u8 8),(R (R u4 Z158 4) u8 8)⟩,⟨Z1182,(R (R (R Z5022 u15 15) u48 48) u112 112),Z1182,Z1182⟩,⟨(R u57 Z2097 57),(R Z5867 u115 115),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3026 121),Z6967,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4290 u90 90) u114 114),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1409,(R Z5199 u90 90),Z1409,Z1409⟩,⟨Z2276,Z6178,Z2276,Z2276⟩,⟨Z3331,(R Z7197 u80 80),Z3331,Z3331⟩⟩,⟨⟨Z639,(R (R (R Z4526 u48 48) u103 103) u112 112),Z639,Z639⟩,⟨Z1599,(R Z5412 u90 90),Z1599,Z1599⟩,⟨Z2639,Z6430,Z2639,Z2639⟩,⟨Z3572,Z7494,Z3572,Z3572⟩⟩,⟨⟨Z964,(R Z4698 u115 115),Z964,Z964⟩,⟨(R u68 Z1862 68),(R (R Z5720 u103 103) u115 115),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2822 53),(R Z6652 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3809,(R Z7696 u64 64),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R Z7758 u64 64),(R u1 Z15 1)⟩,⟨(R u68 Z1010 68),Z4732,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1941,Z5794,Z1941,Z1941⟩,⟨(R u57 Z2918 57),(R (R Z6792 u64 64) u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4172 u86 86) u115 115),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1277 121),(R (R Z5076 u86 86) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z2179 106),Z6002,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7038 u80 80),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4346 u114 114),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1472,(R (R (R Z5292 u48 48) u112 112) u114 114),Z1472,Z1472⟩,⟨Z2342,Z6266,Z2342,Z2342⟩,⟨Z3390,(R Z7291 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z743,Z4620,Z743,Z743⟩,⟨(R u65 Z1698 65),(R Z5502 u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2725 53),Z6502,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3644,Z7540,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3962,Z7812,(R u65 Z33 65)⟩,⟨Z1090,(R (R Z4931 u15 15) u114 114),Z1090,Z1090⟩,⟨Z1976,(R (R Z5820 u48 48) u112 112),Z1976,Z1976⟩,⟨(R u121 Z2938 121),Z6836,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z254 u8 8) u14 14),(R Z4210 u103 103),(R (R Z254 u8 8) u14 14),(R (R Z254 u8 8) u14 14)⟩,⟨Z1358,(R (R Z5133 u86 86) u115 115),Z1358,Z1358⟩,⟨Z2207,Z6062,Z2207,Z2207⟩,⟨Z3208,Z7098,Z3208,Z3208⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4396 u48 48) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u78 Z1536 78),(R (R Z5334 u90 90) u114 114),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u106 Z2391 106),(R Z6334 u80 80),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3471,(R (R Z7410 u64 64) u80 80),Z3471,Z3471⟩⟩,⟨⟨(R (R (R (R (R Z782 u8 8) u14 14) u15 15) u32 32) u48 48),(R (R Z4659 u48 48) u112 112),(R (R (R (R (R Z782 u8 8) u14 14) u15 15) u32 32) u48 48),(R (R (R (R (R Z782 u8 8) u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1782,(R (R Z5569 u48 48) u112 112),Z1782,Z1782⟩,⟨(R u117 Z2747 117),Z6549,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3725,Z7594,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4088 u15 15),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1158,(R (R Z4973 u15 15) u114 114),Z1158,Z1158⟩,⟨(R (R Z2055 u8 8) u48 48),(R (R Z5849 u48 48) u112 112),(R (R Z2055 u8 8) u48 48),(R (R Z2055 u8 8) u48 48)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6900 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4252,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1386,(R (R Z5179 u86 86) u114 114),Z1386,Z1386⟩,⟨Z2238,Z6129,Z2238,Z2238⟩,⟨(R u96 Z3294 96),Z7146,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4488 u48 48) u112 112),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u96 Z1586 96),(R (R (R Z5400 u48 48) u90 90) u112 112),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R Z2450 u112 112),Z6390,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3538,(R Z7454 u80 80),Z3538,Z3538⟩⟩,⟨⟨(R (R Z913 u86 86) u114 114),(R Z4682 u114 114),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨(R u52 (R u4 Z1828 4) 52),(R (R Z5689 u48 48) u112 112),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u117 Z2787 117),Z6602,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3786,(R Z7666 u64 64),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4118 u15 15),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R Z1207 u8 8) u32 32),(R (R (R (R Z5037 u15 15) u48 48) u112 112) u115 115),(R (R Z1207 u8 8) u32 32),(R (R Z1207 u8 8) u32 32)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5872,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z3038 121),Z6982,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4298 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1420 u32 32),(R Z5207 u90 90),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2293 u112 112),Z6193,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3351,Z7217,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4534 u103 103) u115 115),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u96 Z1637 96),(R Z5417 u90 90),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u52 Z2670 52),Z6453,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3583,Z7503,Z3583,Z3583⟩⟩,⟨⟨(R Z969 u115 115),(R Z4705 u115 115),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u53 Z1879 53),(R (R Z5727 u103 103) u115 115),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2859,(R Z6670 u64 64),Z2859,Z2859⟩,⟨Z3829,Z7719,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R Z7765 u64 64),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),(R (R Z4907 u15 15) u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1954,(R (R Z5799 u48 48) u112 112),Z1954,Z1954⟩,⟨(R u57 Z2926 57),Z6800,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4178 u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1299,(R (R Z5084 u86 86) u90 90),Z1299,Z1299⟩,⟨(R u106 Z2183 106),Z6018,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7047,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z529,Z4356,Z529,Z529⟩,⟨Z1495,(R (R Z5296 u48 48) u112 112),Z1495,Z1495⟩,⟨Z2347,(R Z6290 u64 64),Z2347,Z2347⟩,⟨Z3417,(R Z7342 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z747,(R Z4630 u115 115),Z747,Z747⟩,⟨Z1724,(R (R Z5525 u48 48) u112 112),Z1724,Z1724⟩,⟨(R u53 Z2731 53),Z6514,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3677,(R Z7556 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4052 u15 15) u86 86),(R Z7822 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1101,(R Z4936 u15 15),Z1101,Z1101⟩,⟨Z1986,Z5837,Z1986,Z1986⟩,⟨(R u121 Z2943 121),(R Z6855 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z281,(R (R Z4227 u48 48) u112 112),Z281,Z281⟩,⟨Z1368,(R (R (R Z5158 u48 48) u86 86) u112 112),Z1368,Z1368⟩,⟨Z2219,Z6078,Z2219,Z2219⟩,⟨(R Z3233 u64 64),Z7118,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4406,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1566,(R (R (R Z5356 u48 48) u90 90) u112 112),Z1566,Z1566⟩,⟨Z2401,Z6350,Z2401,Z2401⟩,⟨Z3491,(R (R Z7433 u64 64) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4663 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,(R Z5575 u114 114),Z1790,Z1790⟩,⟨Z2753,Z6557,Z2753,Z2753⟩,⟨Z3733,(R Z7604 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z4095 u15 15) u48 48) u112 112),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1165,(R Z4978 u15 15),Z1165,Z1165⟩,⟨(R (R Z2077 u103 103) u112 112),(R (R Z5853 u114 114) u115 115),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u57 Z3002 57),(R (R Z6945 u64 64) u80 80),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4260 u90 90),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1390,(R (R Z5185 u86 86) u115 115),Z1390,Z1390⟩,⟨Z2242,Z6142,Z2242,Z2242⟩,⟨Z3301,Z7160,Z3301,Z3301⟩⟩,⟨⟨(R u78 Z628 78),(R Z4494 u115 115),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1590,(R (R Z5404 u90 90) u114 114),Z1590,Z1590⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6402,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3546,(R (R Z7473 u64 64) u80 80),Z3546,Z3546⟩⟩,⟨⟨Z917,(R Z4688 u114 114),Z917,Z917⟩,⟨(R u4 Z1836 4),(R (R Z5693 u114 114) u115 115),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2808 53),Z6618,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3795,(R Z7681 u64 64),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4126 u86 86) u90 90),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1217 96),(R (R (R Z5041 u15 15) u48 48) u112 112),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2128 121),Z5958,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u52 Z3072 52),(R Z7000 u64 64),(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4306 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1429,Z5234,Z1429,Z1429⟩,⟨Z2304,Z6210,Z2304,Z2304⟩,⟨Z3357,Z7238,Z3357,Z3357⟩⟩,⟨⟨(R u78 Z688 78),(R Z4544 u103 103),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u96 Z1645 96),(R (R (R Z5457 u48 48) u103 103) u112 112),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u52 Z2677 52),Z6466,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3591,Z7513,Z3591,Z3591⟩⟩,⟨⟨(R u4 Z978 4),Z4713,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1903 117),(R (R (R (R Z5733 u48 48) u103 103) u112 112) u115 115),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2895,Z6690,Z2895,Z2895⟩,⟨Z3837,(R Z7731 u64 64),Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R Z7740 u64 64),(R u1 Z7 1)⟩,⟨(R u4 Z987 4),Z4722,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1924,(R (R (R Z5738 u103 103) u114 114) u115 115),Z1924,Z1924⟩,⟨(R Z2907 u116 116),Z6736,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4148 u86 86) u103 103),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1239 57),(R (R Z5049 u15 15) u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2171 106),Z5978,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3099 u116 116),(R Z7021 u64 64),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R Z464 u42 42),Z4322,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1447,(R (R Z5278 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2318,Z6242,Z2318,Z2318⟩,⟨Z3376,Z7254,Z3376,Z3376⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4590,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u96 (R Z1656 u80 80) 96),(R (R (R Z5488 u48 48) u112 112) u114 114),(R u96 (R Z1656 u80 80) 96),(R u96 (R Z1656 u80 80) 96)⟩,⟨(R u52 Z2690 52),(R Z6489 u64 64),(R u52 Z2690 52),(R u52 Z2690 52)⟩,⟨Z3606,Z7526,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3886,(R Z7786 u64 64),(R u65 Z26 65)⟩,⟨(R u117 Z1065 117),(R (R (R Z4916 u15 15) u86 86) u115 115),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1968,(R Z5807 u115 115),Z1968,Z1968⟩,⟨(R u121 Z2931 121),Z6812,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4188 u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1310,(R (R (R Z5108 u48 48) u86 86) u112 112),Z1310,Z1310⟩,⟨(R u106 Z2188 106),Z6038,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R Z3180 u64 64),(R Z7077 u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z543,Z4368,Z543,Z543⟩,⟨Z1500,(R Z5306 u115 115),Z1500,Z1500⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z6309 u80 80),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3425,(R Z7387 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R Z752 u80 80),(R (R (R Z4652 u48 48) u112 112) u114 114),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u106 Z1743 106),Z5556,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2739 117),Z6534,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3689,Z7574,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4060 u15 15) u90 90),Z7837,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1135,(R (R Z4950 u15 15) u90 90),Z1135,Z1135⟩,⟨Z1998,(R (R (R Z5842 u48 48) u112 112) u114 114),Z1998,Z1998⟩,⟨(R u57 Z2948 57),Z6871,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z321,Z4238,Z321,Z321⟩,⟨Z1374,(R Z5170 u86 86),Z1374,Z1374⟩,⟨Z2228,Z6102,Z2228,Z2228⟩,⟨Z3256,(R Z7127 u64 64),Z3256,Z3256⟩⟩,⟨⟨(R u68 Z581 68),Z4416,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R (R Z5383 u48 48) u90 90) u112 112),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R (R Z2423 u15 15) u48 48),Z6366,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3501,(R Z7439 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4668 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1815 u115 115),Z5585,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u53 Z2758 53),(R Z6567 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3750,Z7633,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4104 u15 15) u115 115),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1179,(R (R Z5004 u15 15) u103 103),Z1179,Z1179⟩,⟨(R Z2082 u112 112),(R Z5862 u114 114),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z3013 57),(R Z6958 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4285 u48 48) u90 90) u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1396,(R Z5191 u86 86),Z1396,Z1396⟩,⟨(R u106 Z2270 106),(R Z6166 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3317,(R Z7189 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z634 78),(R Z4518 u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1596,(R (R Z5409 u90 90) u115 115),Z1596,Z1596⟩,⟨(R u52 Z2576 52),Z6418,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3566,(R (R Z7487 u64 64) u80 80),Z3566,Z3566⟩⟩,⟨⟨Z941,(R Z4694 u115 115),Z941,Z941⟩,⟨(R u68 Z1853 68),Z5704,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2819 53),Z6634,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3805,Z7692,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,Z7751,(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),Z4727,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1935,(R Z5750 u103 103),Z1935,Z1935⟩,⟨(R Z2911 u116 116),(R Z6763 u64 64),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z175,(R (R Z4166 u86 86) u114 114),Z175,Z175⟩,⟨(R u57 Z1254 57),(R (R (R Z5066 u48 48) u86 86) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u106 Z2176 106),Z5990,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z3103 u116 116),Z7031,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R (R Z4342 u48 48) u112 112),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1469,(R Z5286 u114 114),Z1469,Z1469⟩,⟨Z2325,Z6254,Z2325,Z2325⟩,⟨Z3385,Z7279,Z3385,Z3385⟩⟩,⟨⟨(R u78 Z703 78),(R Z4602 u115 115),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u1 Z1668 1),(R (R Z5492 u48 48) u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u53 Z2722 53),Z6493,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3635,Z7533,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3918,(R Z7802 u64 64),(R u65 Z30 65)⟩,⟨Z1081,(R Z4925 u15 15),Z1081,Z1081⟩,⟨Z1973,(R (R (R Z5817 u48 48) u112 112) u114 114),Z1973,Z1973⟩,⟨(R u121 Z2935 121),Z6829,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z249 u8 8) u14 14),Z4198,(R (R Z249 u8 8) u14 14),(R (R Z249 u8 8) u14 14)⟩,⟨Z1346,(R Z5113 u86 86),Z1346,Z1346⟩,⟨Z2196,Z6054,Z2196,Z2196⟩,⟨Z3205,Z7086,Z3205,Z3205⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4393 u48 48) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1518,(R Z5325 u90 90),Z1518,Z1518⟩,⟨Z2382,(R Z6322 u80 80),Z2382,Z2382⟩,⟨Z3446,(R Z7402 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R Z756 u80 80),(R (R (R Z4656 u48 48) u112 112) u115 115),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1770,(R (R (R Z5566 u48 48) u112 112) u114 114),Z1770,Z1770⟩,⟨(R u117 Z2743 117),Z6542,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3696,(R Z7587 u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4068 u15 15),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1146,(R Z4967 u15 15),Z1146,Z1146⟩,⟨Z2033,(R (R (R Z5846 u48 48) u112 112) u115 115),Z2033,Z2033⟩,⟨(R u57 Z2955 57),(R Z6880 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z332 u103 103),Z4246,(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1379,(R (R (R Z5175 u48 48) u86 86) u112 112),Z1379,Z1379⟩,⟨Z2235,Z6118,Z2235,Z2235⟩,⟨Z3260,(R Z7136 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R Z595 u80 80),Z4478,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u96 Z1583 96),(R (R (R (R Z5397 u48 48) u90 90) u112 112) u114 114),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2446,Z6378,Z2446,Z2446⟩,⟨Z3530,(R Z7450 u80 80),Z3530,Z3530⟩⟩,⟨⟨Z887,(R (R Z4674 u114 114) u115 115),Z887,Z887⟩,⟨(R u4 Z1822 4),(R (R Z5680 u48 48) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2763 53),Z6577,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3778,(R Z7651 u64 64),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4112 u15 15),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1186,(R (R (R Z5029 u15 15) u48 48) u112 112),Z1186,Z1186⟩,⟨(R u57 Z2099 57),(R Z5868 u115 115),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3028 121),(R Z6970 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4291 u90 90) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1410,(R Z5200 u90 90),Z1410,Z1410⟩,⟨Z2278,Z6182,Z2278,Z2278⟩,⟨Z3335,(R (R Z7201 u64 64) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z641,(R (R (R Z4528 u48 48) u103 103) u112 112),Z641,Z641⟩,⟨(R u96 Z1633 96),(R Z5413 u90 90),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u52 Z2667 52),(R Z6446 u64 64),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3574,(R Z7500 u64 64),Z3574,Z3574⟩⟩,⟨⟨(R Z966 u115 115),(R Z4700 u115 115),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R Z1865 u116 116),(R Z5723 u103 103),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u117 Z2834 117),Z6654,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3823,Z7702,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,Z7760,(R u1 Z16 1)⟩,⟨(R u68 Z1013 68),(R (R Z4904 u15 15) u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1942,(R (R (R Z5796 u48 48) u112 112) u114 114),Z1942,Z1942⟩,⟨(R u57 Z2920 57),Z6793,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z187 1),(R Z4174 u86 86),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u121 Z1279 121),(R (R Z5080 u86 86) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2180 106),Z6006,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7040,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4350 u115 115),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1473,(R (R (R Z5293 u48 48) u112 112) u115 115),Z1473,Z1473⟩,⟨Z2344,Z6270,Z2344,Z2344⟩,⟨Z3412,Z7310,Z3412,Z3412⟩⟩,⟨⟨Z744,(R (R Z4622 u48 48) u112 112),Z744,Z744⟩,⟨(R u65 Z1700 65),Z5504,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2726 53),Z6506,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3645,Z7542,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3963,(R Z7814 u64 64),(R u65 Z34 65)⟩,⟨Z1093,(R Z4933 u15 15),Z1093,Z1093⟩,⟨Z1981,(R (R Z5821 u48 48) u112 112),Z1981,Z1981⟩,⟨(R u121 Z2939 121),(R Z6838 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4212 u103 103),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1363,(R Z5134 u86 86),Z1363,Z1363⟩,⟨Z2208,Z6070,Z2208,Z2208⟩,⟨Z3209,(R Z7106 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u4 Z557 4),(R Z4398 u114 114),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R Z5336 u90 90),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z6336 u80 80),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3472,(R Z7412 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R (R (R (R Z783 u8 8) u15 15) u32 32) u48 48),(R (R Z4660 u48 48) u112 112),(R (R (R (R Z783 u8 8) u15 15) u32 32) u48 48),(R (R (R (R Z783 u8 8) u15 15) u32 32) u48 48)⟩,⟨Z1787,(R (R Z5570 u48 48) u112 112),Z1787,Z1787⟩,⟨(R u117 Z2748 117),Z6550,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3726,(R Z7596 u64 64),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4092 u15 15),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1160,(R Z4975 u15 15),Z1160,Z1160⟩,⟨(R (R Z2056 u8 8) u48 48),(R (R Z5850 u48 48) u112 112),(R (R Z2056 u8 8) u48 48),(R (R Z2056 u8 8) u48 48)⟩,⟨Z2999,(R Z6916 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z367 68),(R Z4254 u90 90),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1387,(R (R Z5182 u86 86) u114 114),Z1387,Z1387⟩,⟨Z2239,Z6130,Z2239,Z2239⟩,⟨Z3295,Z7148,Z3295,Z3295⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4490 u114 114),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u96 Z1587 96),(R (R (R Z5401 u48 48) u90 90) u112 112),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R (R Z2451 u103 103) u112 112),Z6392,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3539,(R Z7458 u80 80),Z3539,Z3539⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z4683 u114 114),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u4 Z1831 4),(R (R Z5690 u48 48) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2805 u86 86) u114 114),Z6606,(R (R Z2805 u86 86) u114 114),(R (R Z2805 u86 86) u114 114)⟩,⟨Z3787,(R Z7672 u64 64),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4120 u15 15),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R Z1208 u8 8) u32 32),(R (R (R Z5038 u15 15) u48 48) u112 112),(R (R Z1208 u8 8) u32 32),(R (R Z1208 u8 8) u32 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5895 u80 80),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z3041 121),Z6989,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4300 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1425 96),(R (R Z5215 u48 48) u112 112),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2295,Z6194,Z2295,Z2295⟩,⟨Z3352,Z7220,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4536 u103 103) u115 115),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 Z1639 96),(R (R Z5424 u48 48) u112 112),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u52 Z2671 52),Z6454,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3585,Z7506,Z3585,Z3585⟩⟩,⟨⟨Z970,(R Z4706 u115 115),Z970,Z970⟩,⟨(R u53 Z1883 53),(R Z5728 u103 103),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u52 Z2878 52),Z6674,(R u52 Z2878 52),(R u52 Z2878 52)⟩,⟨Z3830,Z7720,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R Z7767 u64 64),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z4910 u15 15) u86 86) u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1957,(R (R Z5800 u48 48) u112 112),Z1957,Z1957⟩,⟨(R u57 Z2927 57),Z6803,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4179 u86 86),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1300,(R (R Z5086 u86 86) u90 90),Z1300,Z1300⟩,⟨(R u106 Z2184 106),Z6020,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7052 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z532,Z4358,Z532,Z532⟩,⟨Z1496,(R (R Z5297 u48 48) u112 112),Z1496,Z1496⟩,⟨Z2348,(R Z6294 u80 80),Z2348,Z2348⟩,⟨Z3418,(R Z7352 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z748,Z4636,Z748,Z748⟩,⟨(R Z1734 u42 42),Z5528,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2732 53),Z6518,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3682,Z7561,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4053 u15 15),Z7827,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1129,(R (R Z4938 u15 15) u90 90),Z1129,Z1129⟩,⟨Z1988,(R (R (R (R Z5838 u48 48) u112 112) u114 114) u115 115),Z1988,Z1988⟩,⟨(R u121 Z2944 121),Z6859,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z302 u8 8) u15 15),(R (R Z4228 u48 48) u112 112),(R (R Z302 u8 8) u15 15),(R (R Z302 u8 8) u15 15)⟩,⟨Z1369,(R Z5164 u86 86),Z1369,Z1369⟩,⟨Z2220,Z6082,Z2220,Z2220⟩,⟨(R Z3234 u64 64),Z7119,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4408,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1568,(R (R Z5357 u90 90) u114 114),Z1568,Z1568⟩,⟨Z2412,Z6354,Z2412,Z2412⟩,⟨Z3493,(R Z7434 u80 80),Z3493,Z3493⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4664 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,(R Z5576 u114 114),Z1791,Z1791⟩,⟨(R u53 Z2754 53),Z6558,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3735,(R Z7617 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R (R Z4096 u15 15) u48 48) u112 112),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1172,(R (R (R Z4995 u15 15) u48 48) u112 112),Z1172,Z1172⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R Z5856 u114 114) u115 115),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z3003 57),Z6946,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z384 u80 80),(R Z4266 u90 90),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1391,(R (R Z5186 u86 86) u115 115),Z1391,Z1391⟩,⟨Z2250,Z6145,Z2250,Z2250⟩,⟨(R u96 Z3303 96),(R Z7162 u64 64),(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨(R u78 Z629 78),Z4498,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1591,(R (R Z5405 u90 90) u114 114),Z1591,Z1591⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6406,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3547,(R Z7475 u80 80),Z3547,Z3547⟩⟩,⟨⟨Z922,(R Z4689 u114 114),Z922,Z922⟩,⟨(R u52 (R u4 Z1837 4) 52),(R Z5694 u114 114),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u53 Z2809 53),Z6620,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3797,(R Z7684 u64 64),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4128 u86 86) u90 90),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 Z1226 96),(R (R Z5043 u15 15) u114 114),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2163 106),Z5962,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z3075 u64 64),Z7005,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4310 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1430,(R (R Z5251 u48 48) u112 112),Z1430,Z1430⟩,⟨Z2308,Z6214,Z2308,Z2308⟩,⟨Z3359,Z7242,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z695 78),(R Z4546 u103 103),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u96 Z1647 96),(R (R Z5474 u48 48) u112 112),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u52 Z2678 52),Z6469,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3593,Z7514,Z3593,Z3593⟩⟩,⟨⟨(R u52 (R u4 Z980 4) 52),Z4714,(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R u117 Z1905 117),(R (R (R Z5734 u48 48) u103 103) u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2900,(R Z6698 u64 64),Z2900,Z2900⟩,⟨Z3839,Z7734,Z3839,Z3839⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3866,Z7744,(R u1 Z8 1)⟩,⟨(R u52 (R u4 Z989 4) 52),Z4724,(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨Z1929,(R (R Z5740 u103 103) u114 114),Z1929,Z1929⟩,⟨(R Z2908 u116 116),Z6742,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u68 Z172 68),(R (R (R Z4161 u48 48) u86 86) u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1242 57),(R (R Z5050 u15 15) u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2173 106),Z5982,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z3100 u116 116),Z7023,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4326 u103 103),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1450,(R Z5279 u114 114),Z1450,Z1450⟩,⟨Z2319,Z6246,Z2319,Z2319⟩,⟨Z3380,(R Z7256 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R Z4594 u48 48) u112 112),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u96 (R Z1657 u80 80) 96),(R (R (R Z5489 u48 48) u112 112) u115 115),(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨(R u52 Z2691 52),(R Z6490 u64 64),(R u52 Z2691 52),(R u52 Z2691 52)⟩,⟨Z3613,Z7527,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3898 u15 15),(R Z7790 u64 64),(R u65 Z27 65)⟩,⟨(R u117 Z1067 117),(R (R Z4919 u15 15) u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1969,(R Z5808 u115 115),Z1969,Z1969⟩,⟨(R u121 Z2932 121),Z6818,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4190 u90 90),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1311,(R (R Z5109 u86 86) u114 114),Z1311,Z1311⟩,⟨Z2189,(R Z6042 u80 80),Z2189,Z2189⟩,⟨(R Z3182 u64 64),(R Z7079 u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z544,Z4374,Z544,Z544⟩,⟨Z1505,Z5309,Z1505,Z1505⟩,⟨(R u106 Z2379 106),(R Z6310 u80 80),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3427,(R Z7394 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R Z753 u80 80),(R (R (R Z4653 u48 48) u112 112) u115 115),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u106 Z1749 106),(R (R Z5559 u48 48) u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2740 117),Z6537,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3690,(R Z7577 u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4062 u15 15),(R Z7839 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1137,(R (R Z4951 u15 15) u90 90),Z1137,Z1137⟩,⟨Z2003,(R (R (R Z5843 u48 48) u112 112) u115 115),Z2003,Z2003⟩,⟨(R u57 Z2950 57),(R Z6873 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z328,Z4240,Z328,Z328⟩,⟨Z1375,(R (R (R (R Z5172 u48 48) u86 86) u112 112) u114 114),Z1375,Z1375⟩,⟨Z2230,Z6106,Z2230,Z2230⟩,⟨Z3257,Z7128,Z3257,Z3257⟩⟩,⟨⟨(R u68 Z586 68),Z4418,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1580 96),(R (R (R Z5390 u48 48) u90 90) u112 112),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2439,Z6370,Z2439,Z2439⟩,⟨Z3503,(R Z7441 u80 80),Z3503,Z3503⟩⟩,⟨⟨Z869,(R (R Z4670 u48 48) u112 112),Z869,Z869⟩,⟨(R (R Z1816 u103 103) u115 115),Z5586,(R (R Z1816 u103 103) u115 115),(R (R Z1816 u103 103) u115 115)⟩,⟨(R u53 Z2760 53),(R Z6568 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3756,Z7635,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4106 u15 15),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1180,(R (R (R (R Z5005 u15 15) u48 48) u103 103) u112 112),Z1180,Z1180⟩,⟨Z2083,(R Z5864 u115 115),Z2083,Z2083⟩,⟨(R u57 Z3014 57),Z6964,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4286 u48 48) u90 90) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1397,(R Z5192 u86 86),Z1397,Z1397⟩,⟨(R u106 Z2271 106),Z6170,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3319,(R Z7191 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z635 78),(R Z4522 u103 103),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1597,(R (R Z5410 u90 90) u115 115),Z1597,Z1597⟩,⟨Z2585,Z6422,Z2585,Z2585⟩,⟨Z3568,Z7491,Z3568,Z3568⟩⟩,⟨⟨Z942,(R Z4696 u115 115),Z942,Z942⟩,⟨(R u68 Z1857 68),(R (R (R Z5718 u48 48) u103 103) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2820 53),Z6638,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3806,Z7693,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R Z7753 u64 64),(R u1 Z13 1)⟩,⟨(R u68 Z1004 68),Z4728,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1937,(R (R Z5789 u48 48) u112 112),Z1937,Z1937⟩,⟨(R u57 Z2914 57),(R Z6778 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4170 u86 86) u115 115),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1274 121),(R (R Z5068 u86 86) u115 115),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 Z2177 106),Z5994,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3104 u116 116),(R Z7033 u64 64),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z493,(R (R Z4343 u48 48) u112 112),Z493,Z493⟩,⟨Z1470,Z5288,Z1470,Z1470⟩,⟨Z2334,Z6258,Z2334,Z2334⟩,⟨Z3386,(R Z7282 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4608,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u65 Z1689 65),(R (R Z5493 u48 48) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2723 53),Z6494,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3641,Z7536,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3950 u114 114),Z7805,(R u65 Z31 65)⟩,⟨Z1087,(R (R Z4926 u15 15) u103 103),Z1087,Z1087⟩,⟨Z1974,(R (R (R Z5818 u48 48) u112 112) u115 115),Z1974,Z1974⟩,⟨(R u121 Z2936 121),Z6831,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z250 u8 8) u14 14),Z4200,(R (R Z250 u8 8) u14 14),(R (R Z250 u8 8) u14 14)⟩,⟨Z1347,(R Z5114 u86 86),Z1347,Z1347⟩,⟨Z2198,Z6058,Z2198,Z2198⟩,⟨Z3206,(R Z7094 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4394 u48 48) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z5332 u90 90),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u78 Z2383 78),(R Z6326 u80 80),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3469,(R Z7407 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R (R (R (R Z779 u8 8) u14 14) u15 15) u32 32),(R (R Z4657 u48 48) u112 112),(R (R (R (R Z779 u8 8) u14 14) u15 15) u32 32),(R (R (R (R Z779 u8 8) u14 14) u15 15) u32 32)⟩,⟨Z1771,(R (R (R Z5567 u48 48) u112 112) u115 115),Z1771,Z1771⟩,⟨(R u117 Z2744 117),Z6545,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3719,Z7588,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4078 u15 15) u103 103),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1151,(R (R Z4968 u15 15) u103 103),Z1151,Z1151⟩,⟨(R (R Z2052 u8 8) u48 48),(R (R Z5847 u48 48) u112 112),(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,⟨(R u121 Z2973 121),Z6890,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z333 u103 103),Z4248,(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1381,(R (R (R Z5176 u48 48) u86 86) u112 112),Z1381,Z1381⟩,⟨Z2236,Z6122,Z2236,Z2236⟩,⟨Z3261,Z7142,Z3261,Z3261⟩⟩,⟨⟨Z599,(R (R Z4486 u48 48) u112 112),Z599,Z599⟩,⟨(R u96 Z1584 96),(R (R (R (R Z5398 u48 48) u90 90) u112 112) u115 115),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2448 u103 103) u112 112),Z6382,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3531,(R (R Z7452 u64 64) u80 80),Z3531,Z3531⟩⟩,⟨⟨Z888,(R (R Z4676 u114 114) u115 115),Z888,Z888⟩,⟨(R u4 Z1825 4),(R (R (R Z5687 u48 48) u112 112) u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2781 117),Z6582,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3780,Z7656,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4114 u15 15),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1189,(R Z5032 u15 15),Z1189,Z1189⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5870,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z3029 121),Z6978,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4294 u90 90) u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1415 u32 32),(R (R (R Z5201 u48 48) u90 90) u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 Z2282 106),Z6186,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3337,Z7202,Z3337,Z3337⟩⟩,⟨⟨Z651,(R (R Z4530 u103 103) u114 114),Z651,Z651⟩,⟨(R u96 Z1634 96),(R Z5414 u90 90),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u52 Z2668 52),(R Z6448 u64 64),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3575,Z7501,Z3575,Z3575⟩⟩,⟨⟨(R Z967 u115 115),(R Z4702 u115 115),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨Z1871,(R (R (R Z5725 u48 48) u103 103) u112 112),Z1871,Z1871⟩,⟨(R u117 Z2836 117),Z6658,(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3826,(R Z7704 u64 64),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R Z7762 u64 64),(R u1 Z18 1)⟩,⟨Z1023,(R (R (R Z4905 u15 15) u86 86) u90 90),Z1023,Z1023⟩,⟨Z1944,(R (R (R Z5797 u48 48) u112 112) u115 115),Z1944,Z1944⟩,⟨(R u57 Z2921 57),Z6795,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4175 u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5081 u48 48) u86 86) u90 90) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2181 106),Z6010,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7042,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z525,(R Z4352 u115 115),Z525,Z525⟩,⟨Z1479,(R (R Z5294 u48 48) u112 112),Z1479,Z1479⟩,⟨Z2345,Z6274,Z2345,Z2345⟩,⟨Z3413,(R Z7319 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z745,(R (R Z4624 u48 48) u112 112),Z745,Z745⟩,⟨Z1706,Z5505,Z1706,Z1706⟩,⟨(R u53 Z2728 53),Z6509,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3647,(R Z7551 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z35,Z3967,Z7818,Z35⟩,⟨Z1098,(R Z4934 u15 15),Z1098,Z1098⟩,⟨Z1982,(R (R Z5822 u48 48) u112 112),Z1982,Z1982⟩,⟨(R u121 Z2941 121),(R Z6847 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z269 78),Z4222,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1364,(R (R (R (R Z5141 u48 48) u86 86) u103 103) u112 112),Z1364,Z1364⟩,⟨Z2210,Z6074,Z2210,Z2210⟩,⟨Z3211,Z7112,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z560 4),(R Z4402 u115 115),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1553,(R Z5338 u90 90),Z1553,Z1553⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6338 u80 80),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3475,(R Z7414 u80 80),Z3475,Z3475⟩⟩,⟨⟨(R (R (R (R Z784 u8 8) u14 14) u32 32) u48 48),(R (R Z4661 u48 48) u112 112),(R (R (R (R Z784 u8 8) u14 14) u32 32) u48 48),(R (R (R (R Z784 u8 8) u14 14) u32 32) u48 48)⟩,⟨Z1788,(R (R Z5571 u48 48) u112 112),Z1788,Z1788⟩,⟨(R u117 Z2751 117),Z6553,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3727,Z7597,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4093 u15 15) u48 48) u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1161,(R Z4976 u15 15),Z1161,Z1161⟩,⟨Z2068,(R (R Z5851 u48 48) u112 112),Z2068,Z2068⟩,⟨(R u57 Z3000 57),(R Z6931 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4256 u90 90),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1388,(R (R Z5183 u86 86) u115 115),Z1388,Z1388⟩,⟨Z2240,Z6134,Z2240,Z2240⟩,⟨(R u96 Z3297 96),(R Z7151 u64 64),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4491 u114 114),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u96 Z1588 96),(R (R (R Z5402 u48 48) u90 90) u112 112),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2452 u103 103) u112 112),(R Z6398 u64 64),(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3540,(R (R Z7460 u64 64) u80 80),Z3540,Z3540⟩⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R Z4684 u114 114),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R u4 Z1833 4),(R (R Z5691 u48 48) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2806,Z6610,Z2806,Z2806⟩,⟨Z3789,Z7674,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4122 u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1213 96),(R (R (R Z5039 u15 15) u48 48) u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2121 121),Z5914,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3052,(R Z6991 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z427 65),(R Z4302 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1426 96),(R Z5224 u103 103),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2299,Z6202,Z2299,Z2299⟩,⟨Z3353,(R Z7226 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z686 78),(R Z4538 u103 103),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u96 Z1641 96),(R (R Z5447 u48 48) u112 112),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u52 Z2674 52),Z6458,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3586,(R Z7511 u64 64),Z3586,Z3586⟩⟩,⟨⟨(R u4 Z973 4),(R Z4707 u115 115),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1885 53),(R Z5730 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2883 u64 64),(R Z6685 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3833,(R Z7722 u64 64),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,Z7770,(R u65 Z23 65)⟩,⟨(R u53 Z1043 53),(R (R Z4912 u15 15) u86 86),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1961,(R (R Z5801 u48 48) u112 112),Z1961,Z1961⟩,⟨(R u57 Z2928 57),(R Z6805 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4182 u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1302,(R (R Z5087 u86 86) u90 90),Z1302,Z1302⟩,⟨(R u106 Z2185 106),(R Z6026 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7057,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z538,Z4362,Z538,Z538⟩,⟨Z1497,(R (R Z5298 u114 114) u115 115),Z1497,Z1497⟩,⟨Z2356,(R Z6298 u80 80),Z2356,Z2356⟩,⟨Z3420,Z7359,Z3420,Z3420⟩⟩,⟨⟨Z749,(R (R (R Z4649 u48 48) u112 112) u114 114),Z749,Z749⟩,⟨(R Z1736 u42 42),(R (R (R Z5535 u48 48) u103 103) u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2736 53),Z6520,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3683,(R Z7565 u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4054 u15 15),(R Z7829 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1130,(R (R Z4940 u15 15) u90 90),Z1130,Z1130⟩,⟨Z1990,(R (R (R Z5839 u48 48) u112 112) u114 114),Z1990,Z1990⟩,⟨(R u121 Z2945 121),Z6860,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z303 u8 8) u15 15),(R Z4230 u114 114),(R (R Z303 u8 8) u15 15),(R (R Z303 u8 8) u15 15)⟩,⟨Z1370,(R (R (R Z5165 u48 48) u86 86) u112 112),Z1370,Z1370⟩,⟨Z2222,Z6086,Z2222,Z2222⟩,⟨(R Z3235 u64 64),Z7121,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4410,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1571,(R (R (R (R Z5366 u48 48) u90 90) u103 103) u112 112),Z1571,Z1571⟩,⟨Z2413,Z6358,Z2413,Z2413⟩,⟨Z3495,(R Z7435 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4665 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1793,Z5582,Z1793,Z1793⟩,⟨(R u53 Z2755 53),Z6560,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3737,Z7619,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4098 u15 15) u114 114),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1176,(R (R Z4996 u15 15) u114 114),Z1176,Z1176⟩,⟨(R Z2079 u103 103),(R Z5858 u114 114),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z3010 57),Z6950,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z387,(R (R Z4270 u90 90) u103 103),Z387,Z387⟩,⟨Z1392,(R Z5188 u86 86),Z1392,Z1392⟩,⟨(R (R Z2264 u42 42) u48 48),Z6146,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u96 Z3305 96),Z7167,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u78 Z631 78),Z4504,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1592,(R (R Z5406 u90 90) u114 114),Z1592,Z1592⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6409,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3548,(R (R Z7478 u64 64) u80 80),Z3548,Z3548⟩⟩,⟨⟨Z935,(R Z4690 u114 114),Z935,Z935⟩,⟨(R u52 (R u4 Z1838 4) 52),(R Z5696 u114 114),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u53 Z2810 53),(R Z6626 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3799,(R Z7686 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4130 u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1228 96),(R (R Z5046 u15 15) u114 114),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2164 106),Z5966,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3088,(R Z7008 u64 64),Z3088,Z3088⟩⟩,⟨⟨Z436,(R Z4312 u90 90),Z436,Z436⟩,⟨(R u96 Z1438 96),(R (R (R Z5261 u48 48) u103 103) u112 112),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2310,Z6218,Z2310,Z2310⟩,⟨Z3372,Z7243,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z696 78),(R Z4548 u103 103),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1650 96),(R Z5475 u114 114),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u52 Z2680 52),Z6470,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3594,Z7518,Z3594,Z3594⟩⟩,⟨⟨(R u4 Z982 4),Z4715,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1907 117),(R (R (R Z5735 u48 48) u103 103) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2901,(R Z6708 u64 64),Z2901,Z2901⟩,⟨Z3841,Z7735,Z3841,Z3841⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30656 ok30656)
