import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s37609 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162391) (lf 990906276626694156) (lf 90117)) (node (lf 10625473221738958618640) (lf 15301927012) (lf 120959433162820) (lf 10625473221738958618640)) (node (lf 1564735) (lf 98967723868206) (lf 1564735) (lf 1564735)) (node (lf 120960776274080) (lf 1117012562409209946) (lf 120960776274080) (lf 120960776274080))) (node (node (lf 1384581) (lf 3440973) (lf 120956211380244) (lf 1384581)) (node (lf 3959775267) (lf 1080989262411497479) (lf 3959775267) (lf 3959775267)) (node (lf 14027399367) (lf 1080962874132299828) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 124809334915092) (lf 1941613) (lf 1941613))) (node (node (lf 5435957261) (lf 3219847) (lf 990895282181341206) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 1080976068271767580) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071971074416656582) (lf 13691043916) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2023669) (lf 936838889090973732) (lf 2023669) (lf 2023669))) (node (node (lf 12416393367) (lf 1144001175831429150) (lf 7674728328156437577760) (lf 12416393367)) (node (lf 16577454265) (lf 113260301500446) (lf 16577454265) (lf 16577454265)) (node (lf 135804250415255) (lf 9298185946023162839116) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056411) (lf 124809335324742) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1335429) (lf 3178789) (lf 675618015739559950) (lf 1335429)) (node (lf 29140078338083) (lf 17046757502) (lf 29140078338083) (lf 29140078338083)) (node (lf 4765294659) (lf 8043699246124900122670) (lf 4765294659) (lf 4765294659)) (node (lf 1062975421309026468) (lf 1022407284762116108) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 13624254603) (lf 3408215) (lf 990888684977258516) (lf 13624254603)) (node (lf 33538393350157) (lf 10603446300) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698520779) (lf 112162668904506) (lf 14698520779) (lf 14698520779)) (node (lf 15906676941) (lf 1130517865746268182) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 94566925828124) (lf 846764694902669338) (lf 1812111379)) (node (lf 132503030833321) (lf 131948912214044) (lf 132503030833321) (lf 132503030833321)) (node (lf 12396716465226405969936) (lf 15301640276) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2007157) (lf 124805710594086) (lf 2007157) (lf 2007157))) (node (node (lf 18143888236565) (lf 1144008871808172039) (lf 990895283120865316) (lf 18143888236565)) (node (lf 1515577) (lf 8043708244528061857822) (lf 1515577) (lf 1515577)) (node (lf 12691900403601361141784) (lf 1026933971584057422) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 2089087) (lf 666609712409772044) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1155205) (lf 3211569) (lf 6936768483318561112078) (lf 1155205)) (node (lf 8412526037914533249156) (lf 1117005966212005966) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840344261) (lf 981880383124226094) (lf 125907840344261) (lf 125907840344261)) (node (lf 8120999977) (lf 1022399588314824718) (lf 8120999977) (lf 8120999977))) (node (node (lf 918813498284261508) (lf 3342687) (lf 891794096388620308) (lf 918813498284261508)) (node (lf 130304812884133) (lf 11677319196) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 8043708259921224646714) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114734831) (lf 138001460477978) (lf 17114734831) (lf 17114734831))) (node (node (lf 99516071190675) (lf 138547391594524) (lf 103360401735706) (lf 99516071190675)) (node (lf 1532083) (lf 1117018059967332380) (lf 1532083) (lf 1532083)) (node (lf 6107603027) (lf 136354072559706) (lf 6107603027) (lf 6107603027)) (node (lf 1135043461982748852) (lf 936849884207251512) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 18144022454287) (lf 1144013270325116980) (lf 990895283926171696) (lf 18144022454287)) (node (lf 34638576115739) (lf 8412697169198452523038) (lf 34638576115739) (lf 34638576115739)) (node (lf 1126020867820241098) (lf 1117012562409111636) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2040049) (lf 720652908340920332) (lf 2040049) (lf 2040049)))) (node (node (node (lf 598023) (lf 3522875) (lf 972855591146553358) (lf 598023)) (node (lf 3288670245) (lf 117656804704342) (lf 3288670245) (lf 3288670245)) (node (lf 927851487757353094) (lf 12080283700) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 109412288176133264657432618) (lf 137998239514638) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 96217938911371) (lf 3285391) (lf 7010483406417541988374) (lf 96217938911371)) (node (lf 91277957880799342247591950) (lf 13690830876) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1695823) (lf 9298122885732774887482) (lf 1695823) (lf 1695823)) (node (lf 16175177905) (lf 1022424878290599968) (lf 16175177905) (lf 16175177905))) (node (node (lf 14429642899) (lf 981871589245796382) (lf 990883188224344096) (lf 14429642899)) (node (lf 101716973740181) (lf 9371720695450234617886) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 139654620758136) (lf 1761367) (lf 1761367)) (node (lf 8120901689) (lf 103360737558588) (lf 8120901689) (lf 8120901689))) (node (node (lf 52228882882575) (lf 13825515598) (lf 990899682778054716) (lf 52228882882575)) (node (lf 33539064438813) (lf 9371756731943835041836) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364418639) (lf 8855464093750886432854) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326217) (lf 7231862344203410636812) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 90119) (lf 3293463) (lf 666610811921399822) (lf 90119)) (node (lf 1297054836503805968) (lf 16107217008) (lf 972886377472131142) (lf 1297054836503805968)) (node (lf 69823216607263) (lf 112161863598126) (lf 69823216607263) (lf 69823216607263)) (node (lf 811043) (lf 1080989262411513956) (lf 811043) (lf 811043))) (node (node (lf 1646737) (lf 3457359) (lf 6789122476433113088020) (lf 1646737)) (node (lf 12550774955) (lf 131948912361479) (lf 12550774955) (lf 12550774955)) (node (lf 14564335817) (lf 8412697181293080428596) (lf 14564335817) (lf 14564335817)) (node (lf 7584194605) (lf 137998775828502) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731956877) (lf 3441021) (lf 990896381692985366) (lf 9731956877)) (node (lf 8781505959233624260750) (lf 113255335444508) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071971074416623758) (lf 139651667968076) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2007219) (lf 124809335046180) (lf 2007219) (lf 2007219))) (node (node (lf 14563877013) (lf 11543830572) (lf 990900780410650656) (lf 14563877013)) (node (lf 12819259543) (lf 125354929586206) (lf 12819259543) (lf 12819259543)) (node (lf 972895731106496662) (lf 1117005965339295822) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14020088513050675347516) (lf 120960238510160) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1335431) (lf 3309861) (lf 855761998686928910) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 1026932871938015239) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161584323) (lf 7896134300734210031662) (lf 14161584323) (lf 14161584323)) (node (lf 6912794663) (lf 1022418279878557708) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 3211609) (lf 990893083023835156) (lf 1155085)) (node (lf 90673421238057828838834188) (lf 963857187447488540) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893197963) (lf 119859250413626) (lf 13893197963) (lf 13893197963)) (node (lf 15906480301) (lf 124804636852246) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161191059) (lf 102263507337244) (lf 120957016735770) (lf 14161191059)) (node (lf 8855234388183685070992) (lf 981902372551442460) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027448521) (lf 16912449620) (lf 14027448521) (lf 14027448521)) (node (lf 8121131061) (lf 1130506872374657072) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537051025429) (lf 12080021509) (lf 990893084231794726) (lf 33537051025429)) (node (lf 12416622761) (lf 9371873817837565493278) (lf 12416622761) (lf 12416622761)) (node (lf 136903762043081) (lf 1117005965339443278) (lf 136903762043081) (lf 136903762043081)) (node (lf 14093884496544902398014) (lf 6789068428839538032652) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1105927) (lf 3424565) (lf 990895281644470286) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 119855693643860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026932878448541828) (lf 9150611976940543574062) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282196226605658472488) (lf 1022407284896333838) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 1171471) (lf 3457381) (lf 972858889681436692) (lf 1171471)) (node (lf 8707709976289488486564) (lf 98961684070428) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 9298086856935755857978) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718383) (lf 124809065988122) (lf 17114718383) (lf 17114718383))) (node (node (lf 98966248267908) (lf 810734803271188510) (lf 120959030247450) (lf 98966248267908)) (node (lf 12550824083) (lf 136347495743516) (lf 12550824083) (lf 12550824083)) (node (lf 14698602707) (lf 131956697071716) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 855787289937690684) (lf 8121147479) (lf 8121147479))) (node (node (lf 34636831121431) (lf 918836587491065914) (lf 990910677089189936) (lf 34636831121431)) (node (lf 94905178124558541550600218) (lf 1026907583304990750) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 137453652033738) (lf 139646433280084) (lf 137453652033738) (lf 137453652033738)) (node (lf 3227907) (lf 936825693675929612) (lf 3227907) (lf 3227907)))) (node (node (node (lf 335889) (lf 3178821) (lf 6936651393026784149524) (lf 335889)) (node (lf 401449) (lf 1117010364258517078) (lf 401449) (lf 401449)) (node (lf 1646665) (lf 12080431156) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 1022407285298987028) (lf 1941707) (lf 1941707))) (node (node (lf 6420178585566483398790) (lf 3359091) (lf 990879889018322966) (lf 6420178585566483398790)) (node (lf 97318524510351) (lf 14630469660) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232238784527) (lf 9371927876426256826426) (lf 52232238784527) (lf 52232238784527)) (node (lf 974965) (lf 124809335013408) (lf 974965) (lf 974965))) (node (node (lf 1677910037) (lf 86870479126558) (lf 792721501656055840) (lf 1677910037)) (node (lf 101716973625493) (lf 7600869293167915466782) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775720983) (lf 963882476215369804) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905775325369) (lf 124809335259198) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 105014166282391) (lf 1089620) (lf 990906279847919676) (lf 105014166282391)) (node (lf 68723570810925) (lf 113261241024556) (lf 68723570810925) (lf 68723570810925)) (node (lf 12913288357382577569822) (lf 1080981565830119510) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326221) (lf 7674638245168773726220) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155659) (lf 3375389) (lf 666610816484802574) (lf 155659)) (node (lf 2617548835) (lf 16644087928) (lf 120960238469200) (lf 2617548835)) (node (lf 105015911243935) (lf 119858445107246) (lf 105015911243935) (lf 105015911243935)) (node (lf 1876069) (lf 1144050653250650214) (lf 1876069) (lf 1876069))) (node (node (lf 7379454317793767374980) (lf 3260753) (lf 7969714097152671875092) (lf 7379454317793767374980)) (node (lf 11745452171) (lf 1135039056553410672) (lf 11745452171) (lf 11745452171)) (node (lf 5167996995) (lf 9371972909123995729972) (lf 5167996995) (lf 5167996995)) (node (lf 8389501005) (lf 1022408384944848918) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805715085) (lf 3359103) (lf 7674737329858134196246) (lf 10805715085)) (node (lf 11215841098488869093392) (lf 113256543404060) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 44535523155985) (lf 125358150811726) (lf 44535523155985) (lf 44535523155985)) (node (lf 2023603) (lf 846767996055027750) (lf 2023603) (lf 2023603))) (node (node (lf 32437673631771) (lf 981879285692973100) (lf 990910676015448096) (lf 32437673631771)) (node (lf 16577454231) (lf 138549069316126) (lf 16577454231) (lf 16577454231)) (node (lf 1108003719927611542) (lf 8855401038958056620110) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1711436585663037500) (lf 138002668699728) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1335443) (lf 3260711) (lf 6936696425724523053070) (lf 1335443)) (node (lf 125905692565667) (lf 963883578881130574) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530505150531) (lf 963865983540953134) (lf 55530505150531) (lf 55530505150531)) (node (lf 6913040425) (lf 1022424876948422668) (lf 6913040425) (lf 6913040425))) (node (node (lf 80999653353768227677749252) (lf 3359067) (lf 7969840197942238478356) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 1080950779503951900) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 136351925076026) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211023) (lf 124805575901210) (lf 7584211023) (lf 7584211023))) (node (node (lf 1220629) (lf 113258623778844) (lf 846773490995822618) (lf 1220629)) (node (lf 1466419) (lf 1144031961552699420) (lf 1466419) (lf 1466419)) (node (lf 14027432137) (lf 14362132566) (lf 14027432137) (lf 14027432137)) (node (lf 7852564565) (lf 1130522265537675312) (lf 7852564565) (lf 7852564565))) (node (node (lf 33537319477261) (lf 98964972666932) (lf 120957419896870) (lf 33537319477261)) (node (lf 16711622809) (lf 1134993975838146590) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 9372062995410194464846) (lf 1794139) (lf 1794139)) (node (lf 17114783935) (lf 7969660049559096819724) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 581639) (lf 3277113) (lf 7305793436785970806798) (lf 581639)) (node (lf 11745435815) (lf 138547391594580) (lf 11745435815) (lf 11745435815)) (node (lf 98530627489893313900199942) (lf 1135002771931316270) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893003) (lf 1130507969604599822) (lf 893003) (lf 893003))) (node (node (lf 81604190059559036492267526) (lf 3260777) (lf 846759197344481302) (lf 81604190059559036492267526)) (node (lf 8707709976289488437388) (lf 1144013269854748700) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 1026922976333430842) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211025) (lf 16845094938) (lf 7584211025) (lf 7584211025))) (node (node (lf 10256777027746147745798) (lf 918821194328277022) (lf 120959567183898) (lf 10256777027746147745798)) (node (lf 33538930286629) (lf 1135039055815114780) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569875) (lf 16107044966) (lf 14698569875) (lf 14698569875)) (node (lf 16712130775) (lf 1022425979681292348) (lf 16712130775) (lf 16712130775))) (node (node (lf 52231030448159) (lf 963872583764852794) (lf 990906279579484216) (lf 52231030448159)) (node (lf 9224227824150620029098) (lf 9298239963929923944478) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353229) (lf 1144050653250650196) (lf 16980353229) (lf 16980353229)) (node (lf 3449251) (lf 6493974566855176880140) (lf 3449251) (lf 3449251)))) (node (node (node (lf 598057) (lf 3342661) (lf 720657306387431444) (lf 598057)) (node (lf 12416524455) (lf 1026940570868416602) (lf 12416524455) (lf 12416524455)) (node (lf 598087) (lf 139650057355316) (lf 598087) (lf 598087)) (node (lf 1958091) (lf 846758100450377748) (lf 1958091) (lf 1958091))) (node (node (lf 7600842271574514024582) (lf 3506547) (lf 7305658333195195957270) (lf 7600842271574514024582)) (node (lf 131404458762415) (lf 16643981340) (lf 131404458762415) (lf 131404458762415)) (node (lf 100949364644900102929465358) (lf 9298239979323086733370) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974947) (lf 1022408385884373028) (lf 974947) (lf 974947))) (node (node (lf 2214797333) (lf 1080950781048127518) (lf 7674692299359418548256) (lf 2214797333)) (node (lf 9002857885867424759972) (lf 9371756724247253647390) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151174) (lf 1080976068271833164) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16711884985) (lf 1022425980218163268) (lf 16711884985) (lf 16711884985))) (node (node (lf 87971601760398) (lf 14362001415) (lf 882809986878046270) (lf 87971601760398)) (node (lf 139100906021045) (lf 125355869110316) (lf 139100906021045) (lf 139100906021045)) (node (lf 14832836769) (lf 9298239994716249522262) (lf 14832836769) (lf 14832836769)) (node (lf 3260687) (lf 7010609501709550452748) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548899) (lf 3211553) (lf 6936651389728249266190) (lf 548899)) (node (lf 12013838499) (lf 16912539772) (lf 12013838499) (lf 12013838499)) (node (lf 17114325151) (lf 136351119769646) (lf 17114325151) (lf 17114325151)) (node (lf 130307497435301) (lf 1022398488668962828) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 2885787659) (lf 3424597) (lf 7231862348601457147924) (lf 2885787659)) (node (lf 1417261) (lf 1144052852743716988) (lf 1417261) (lf 1417261)) (node (lf 6107553867) (lf 9150666023434607001652) (lf 6107553867) (lf 6107553867)) (node (lf 16980517101) (lf 1130507970141470742) (lf 16980517101) (lf 16980517101))) (node (node (lf 14027071633) (lf 3473791) (lf 990910675344359446) (lf 14027071633)) (node (lf 97318524526737) (lf 1144027563506122780) (lf 97318524526737) (lf 97318524526737)) (node (lf 12396576851988690042896) (lf 138552290541646) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859795) (lf 1022431475763118118) (lf 1859795) (lf 1859795))) (node (node (lf 50031738740763) (lf 1080958476085460999) (lf 6789194542823244169252) (lf 50031738740763)) (node (lf 1107989974287270038) (lf 7896125284738862252062) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 66526426865689) (lf 8412697195586731589710) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980484285) (lf 14764761182) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 106501) (lf 3440941) (lf 720654012013346830) (lf 106501)) (node (lf 125906229469349) (lf 1026933973664432206) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681079912863791333380) (lf 9150548926545760272430) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121098341) (lf 120955675107340) (lf 8121098341) (lf 8121098341))) (node (node (lf 95117487743115) (lf 3490139) (lf 855765299369590804) (lf 95117487743115)) (node (lf 103915728511117) (lf 11543085084) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124497688531386380) (lf 8412634134196832010298) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449927727) (lf 103360737280026) (lf 7449927727) (lf 7449927727))) (node (node (lf 46732801187861) (lf 125353251864604) (lf 120958627545114) (lf 46732801187861)) (node (lf 1482931) (lf 1135026961187029020) (lf 1482931) (lf 1482931)) (node (lf 16174948497) (lf 139652339056726) (lf 16174948497) (lf 16174948497)) (node (lf 16712114357) (lf 846777891659677752) (lf 16712114357) (lf 16712114357))) (node (node (lf 10478020865789331144716) (lf 98964972814388) (lf 7231970450385677025328) (lf 10478020865789331144716)) (node (lf 34638710399027) (lf 8855401012569777553438) (lf 34638710399027) (lf 34638710399027)) (node (lf 12765696389844702937114) (lf 1144031961552699476) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2089209) (lf 6936651388628737638412) (lf 2089209) (lf 2089209)))) (node (node (node (lf 1630343) (lf 3391803) (lf 7969885230639977381902) (lf 1630343)) (node (lf 2751782949) (lf 981902375571374166) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821735768159698950) (lf 8855274923874838855732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 909355) (lf 1022435872199081998) (lf 909355) (lf 909355))) (node (node (lf 96216999387275) (lf 3391851) (lf 120956345597974) (lf 96216999387275)) (node (lf 34637904994343) (lf 1026922976333217820) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707800064226900869260) (lf 8043744288718243676218) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510795824) (lf 1022418281220735008) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10671562903) (lf 86870344761374) (lf 120960775290906) (lf 10671562903)) (node (lf 93091568025198314593337380) (lf 1144052852273938460) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308436063486623764) (lf 136355548954736) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023639) (lf 1022435875286089788) (lf 2023639) (lf 2023639))) (node (node (lf 34636696870927) (lf 13690830853) (lf 7231979464182001549372) (lf 34636696870927)) (node (lf 1548349) (lf 95669054717996) (lf 1548349) (lf 1548349)) (node (lf 52232909938719) (lf 9150566962934502342742) (lf 52232909938719) (lf 52232909938719)) (node (lf 3211529) (lf 7674566187574735667212) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384583) (lf 3260743) (lf 855765297221812244) (lf 1384583)) (node (lf 1400875) (lf 1117012563281772634) (lf 1400875) (lf 1400875)) (node (lf 5973352521) (lf 8855364995867386429492) (lf 5973352521) (lf 5973352521)) (node (lf 2056395) (lf 1022425976996937748) (lf 2056395) (lf 2056395))) (node (node (lf 3288473615) (lf 3408249) (lf 990888685111476246) (lf 3288473615)) (node (lf 105015105872015) (lf 963882476215304220) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858267791) (lf 13690896460) (lf 114912858267791) (lf 114912858267791)) (node (lf 811091) (lf 1022420480512458788) (lf 811091) (lf 811091))) (node (node (lf 5972959257) (lf 1134993976442454046) (lf 7674701306558673305632) (lf 5972959257)) (node (lf 12819308723) (lf 8412553054010376405022) (lf 12819308723) (lf 12819308723)) (node (lf 119311441748167) (lf 963882477289128012) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007707) (lf 124809335308356) (lf 1007707) (lf 1007707))) (node (node (lf 1318945) (lf 14630469639) (lf 891820484667686980) (lf 1318945)) (node (lf 138551150198964) (lf 138550008840236) (lf 138551150198964) (lf 138551150198964)) (node (lf 1777873) (lf 9372081014206750490710) (lf 1777873) (lf 1777873)) (node (lf 3195157) (lf 7305793435686459179020) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155653) (lf 3211543) (lf 990910674673270796) (lf 155653)) (node (lf 1297054836638056472) (lf 835589) (lf 7969930297422576746566) (lf 1297054836638056472)) (node (lf 34638576082975) (lf 7896017207143898185774) (lf 34638576082975) (lf 34638576082975)) (node (lf 827491) (lf 9372026973210245202010) (lf 827491) (lf 827491))) (node (node (lf 1646725) (lf 3457357) (lf 81370168901652) (lf 1646725)) (node (lf 3959775243) (lf 1117018060839911524) (lf 3959775243) (lf 3959775243)) (node (lf 14564270279) (lf 1144013269855010868) (lf 14564270279) (lf 14564270279)) (node (lf 7584194661) (lf 138003474448404) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288604689) (lf 3375485) (lf 846759199626461206) (lf 3288604689)) (node (lf 8781442908838841073806) (lf 1117004865827602460) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 936862535504150670) (lf 131955086458956) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2056437) (lf 1022431475628900388) (lf 2056437) (lf 2056437))) (node (node (lf 14563877015) (lf 810742499852582956) (lf 7969876233336327274528) (lf 14563877015)) (node (lf 12416508055) (lf 10603888670) (lf 12416508055) (lf 12416508055)) (node (lf 118211661586583) (lf 1080976068271980620) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056379) (lf 124807858077766) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1597573) (lf 3195173) (lf 720654007852548110) (lf 1597573)) (node (lf 55528894275619) (lf 927853682350473292) (lf 55528894275619) (lf 55528894275619)) (node (lf 97322144410151951708749891) (lf 918829988340924462) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1099004218327990436) (lf 1022408384273760268) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 11476787339) (lf 3424599) (lf 792714904586289172) (lf 11476787339)) (node (lf 33538124849165) (lf 918821190502694940) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980235) (lf 113262180548666) (lf 13758980235) (lf 13758980235)) (node (lf 15906676909) (lf 1022435872735952918) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 98964972404764) (lf 855771894291628058) (lf 1812127763)) (node (lf 132503030833297) (lf 136347495596060) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912858317001) (lf 835668) (lf 114912858317001) (lf 114912858317001)) (node (lf 8389599349) (lf 1022418282294476848) (lf 8389599349) (lf 8389599349))) (node (node (lf 18143888236557) (lf 11678031918) (lf 990899681167441956) (lf 18143888236557)) (node (lf 1405154423310975000) (lf 8855364983772758523934) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14564384969) (lf 8855464089352839921742) (lf 14564384969) (lf 14564384969)) (node (lf 69826975096895) (lf 5903624713299868942348) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 1220741) (lf 3244337) (lf 7674638246268285353998) (lf 1220741)) (node (lf 8412526040113556504708) (lf 1135020364721520718) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 918844288368394372) (lf 8855419035764380090414) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8121098281) (lf 124804099424270) (lf 8121098281) (lf 8121098281))) (node (node (lf 7527046280383705464964) (lf 3514795) (lf 990906277163565076) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 963865983540641820) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849485) (lf 8412643141396086767674) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194319) (lf 124807723647002) (lf 16175194319) (lf 16175194319))) (node (node (lf 83572884127876) (lf 139646903238684) (lf 882809985133166618) (lf 83572884127876)) (node (lf 1466531) (lf 1135032458745249820) (lf 1466531) (lf 1466531)) (node (lf 5704933443) (lf 138553095848026) (lf 5704933443) (lf 5704933443)) (node (lf 2023543) (lf 1022435875017654328) (lf 2023543) (lf 2023543))) (node (node (lf 34636831121435) (lf 1144013269854748679) (lf 846773493277622320) (lf 34636831121435)) (node (lf 32439015923739) (lf 8855419026968287068190) (lf 32439015923739) (lf 32439015923739)) (node (lf 137453719216338) (lf 1144034160575987796) (lf 137453719216338) (lf 137453719216338)) (node (lf 139654890193136) (lf 792710503452590092) (lf 139654890193136) (lf 139654890193136)))) (node (node (node (lf 204805) (lf 3350935) (lf 120955809284110) (lf 204805)) (node (lf 3825541157) (lf 1080981567239487574) (lf 3825541157) (lf 3825541157)) (node (lf 963880284776317062) (lf 117659824472116) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1958125) (lf 1022399588717477908) (lf 1958125) (lf 1958125))) (node (node (lf 113810124955787) (lf 3408241) (lf 7231844335302459260950) (lf 113810124955787)) (node (lf 91277957943850287122169870) (lf 13825064988) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232238784583) (lf 9371909862027747311674) (lf 52232238784583) (lf 52232238784583)) (node (lf 132507057660081) (lf 1022425977802244128) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14429708439) (lf 1026907585385365534) (lf 6936768493214165762080) (lf 14429708439)) (node (lf 103915996995749) (lf 95668115193886) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232775721043) (lf 139654889193596) (lf 52232775721043) (lf 52232775721043)) (node (lf 13872496543863466033208) (lf 138001326522428) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 52231030431767) (lf 13825064967) (lf 882808887366418492) (lf 52231030431767)) (node (lf 68723570860077) (lf 102266124582956) (lf 68723570860077) (lf 68723570860077)) (node (lf 52232641437727) (lf 9150611998930776129622) (lf 52232641437727) (lf 52232641437727)) (node (lf 3195149) (lf 990882087370522636) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155655) (lf 3326231) (lf 5903624714399380570126) (lf 155655)) (node (lf 10805829785) (lf 16107044871) (lf 120959567380550) (lf 10805829785)) (node (lf 12819325103) (lf 113261375242286) (lf 12819325103) (lf 12819325103)) (node (lf 1876195) (lf 1117018059967348836) (lf 1876195) (lf 1876195))) (node (node (lf 1384601) (lf 3178833) (lf 6936696429023057936404) (lf 1384601)) (node (lf 11611234443) (lf 136348368306278) (lf 11611234443) (lf 11611234443)) (node (lf 972891882211819716) (lf 9298140896832749518900) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8389501029) (lf 1022405086409916438) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805715087) (lf 3473789) (lf 855766398881218582) (lf 10805715087)) (node (lf 1450033) (lf 963883575726948380) (lf 1450033) (lf 1450033)) (node (lf 1071970524325265550) (lf 13825114190) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056439) (lf 124805576376356) (lf 2056439) (lf 2056439))) (node (node (lf 12416458905) (lf 918828890909671468) (lf 7969930276531855818784) (lf 12416458905)) (node (lf 12013854871) (lf 10604036126) (lf 12013854871) (lf 12013854871)) (node (lf 1108004270019068054) (lf 8043744299713359953998) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1711436586065756220) (lf 124809335406672) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1204363) (lf 3326245) (lf 120955808727054) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 1080976068271767559) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624729795) (lf 8043708253324154880046) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 846753702403866636) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 42333143932939) (lf 3227993) (lf 828743701605318676) (lf 42333143932939)) (node (lf 103915728511147) (lf 981871586225405980) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504387) (lf 125356808634426) (lf 14698504387) (lf 14698504387)) (node (lf 1957999) (lf 137998776385558) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 229381) (lf 87967238717466) (lf 12013723795)) (node (lf 1080961229026328720) (lf 1080981565829988380) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16174948559) (lf 17046683732) (lf 16174948559) (lf 16174948559)) (node (lf 8389566565) (lf 1022424879364341808) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537051025421) (lf 12080685108) (lf 990895283255083046) (lf 33537051025421)) (node (lf 12416622745) (lf 86868264386590) (lf 12416622745) (lf 12416622745)) (node (lf 16711885001) (lf 1135020364117360718) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544365527102) (lf 6936642381429482881036) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 122887) (lf 3178809) (lf 846754801579950094) (lf 122887)) (node (lf 10847144904496058220550) (lf 125353251864660) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1026932878649892996) (lf 9371972905825460846638) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13282196226605524254760) (lf 1022408384407977998) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 43432789811215) (lf 3506533) (lf 120956211937300) (lf 43432789811215)) (node (lf 8707655931444491223180) (lf 1026919677798285340) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301325) (lf 9371873833230728282170) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040714415) (lf 15235514394) (lf 16040714415) (lf 16040714415))) (node (node (lf 1237015) (lf 837756401035460638) (lf 104459913379866) (lf 1237015)) (node (lf 1482805) (lf 138546787434524) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 136354743648356) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 882808887701962812) (lf 8523800679) (lf 8523800679))) (node (node (lf 52229017165847) (lf 927843786745823290) (lf 120958090985520) (lf 52229017165847)) (node (lf 94905178115550791936065562) (lf 8855464062964560855070) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14832853197) (lf 1117024657037197396) (lf 14832853197) (lf 14832853197)) (node (lf 3260675) (lf 972854491231764492) (lf 3260675) (lf 3260675)))) (node (node (node (lf 598033) (lf 3195205) (lf 7969669061156398088212) (lf 598033)) (node (lf 466985) (lf 1117010364392734806) (lf 466985) (lf 466985)) (node (lf 4899528773) (lf 131953475846196) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 1022408384810631188) (lf 1941675) (lf 1941675))) (node (node (lf 7600770206283894702214) (lf 3391859) (lf 720658410059857942) (lf 7600770206283894702214)) (node (lf 105015240155303) (lf 15301640220) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232104534087) (lf 1026922976467779642) (lf 52232104534087) (lf 52232104534087)) (node (lf 958563) (lf 138003474546720) (lf 958563) (lf 958563))) (node (node (lf 2214797335) (lf 1080950779503951877) (lf 6936804522011184791584) (lf 2214797335)) (node (lf 134702591025317) (lf 8412526032412612132894) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106488855) (lf 981896874993287244) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114393) (lf 138003474792510) (lf 16712114393) (lf 16712114393))) (node (node (lf 105014166282383) (lf 1106004) (lf 990910677894496316) (lf 105014166282383)) (node (lf 68723570810909) (lf 11543412780) (lf 68723570810909) (lf 68723570810909)) (node (lf 12913288357382309134366) (lf 1117010363385954390) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3162383) (lf 990888684440387596) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548875) (lf 3391773) (lf 675618011176157198) (lf 548875)) (node (lf 2885984291) (lf 16912449541) (lf 120960775340120) (lf 2885984291)) (node (lf 140200551866527) (lf 125356003328046) (lf 140200551866527) (lf 140200551866527)) (node (lf 7315693605) (lf 9372081028500401651824) (lf 7315693605) (lf 7315693605))) (node (node (lf 1138699) (lf 3293521) (lf 990879888884105236) (lf 1138699)) (node (lf 12550758563) (lf 1144046255673950320) (lf 12550758563) (lf 12550758563)) (node (lf 6107537483) (lf 1080962874132447284) (lf 6107537483) (lf 6107537483)) (node (lf 8389500973) (lf 846759199962005526) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879456909) (lf 3383707) (lf 891795195900248086) (lf 11879456909)) (node (lf 11216124826914795094032) (lf 1080977167783411740) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843434569) (lf 13825261646) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056419) (lf 1022424878693253158) (lf 2056419) (lf 2056419))) (node (node (lf 50029859676187) (lf 1026915281966759980) (lf 972865486751203360) (lf 50029859676187)) (node (lf 16577257623) (lf 139648580960286) (lf 16577257623) (lf 16577257623)) (node (lf 1777753) (lf 9150548944137946316878) (lf 1777753) (lf 1777753)) (node (lf 16980549853) (lf 120960775381080) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1597587) (lf 3309863) (lf 7010483402019495477262) (lf 1597587)) (node (lf 125906229436579) (lf 963883579015348302) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530505183301) (lf 981880382318870574) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121098343) (lf 1022425976460066828) (lf 8121098343) (lf 8121098343))) (node (node (lf 81000833945388945089052676) (lf 3391835) (lf 990895282047123476) (lf 81000833945388945089052676)) (node (lf 103915460059277) (lf 1116979577059786780) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388872717) (lf 138550948364346) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584210991) (lf 124805710135322) (lf 7584210991) (lf 7584210991))) (node (node (lf 29139004465171) (lf 113254932381703) (lf 120958090608666) (lf 29139004465171)) (node (lf 3959857203) (lf 1026940568519524380) (lf 3959857203) (lf 3959857203)) (node (lf 16174948557) (lf 131955757547606) (lf 16174948557) (lf 16174948557)) (node (lf 7852564533) (lf 120958091026480) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537050976269) (lf 963869285229969460) (lf 6936804530807277813808) (lf 33537050976269)) (node (lf 136901614280873) (lf 1144001175227105310) (lf 136901614280873) (lf 136901614280873)) (node (lf 52232909840411) (lf 1026938369496236116) (lf 52232909840411) (lf 52232909840411)) (node (lf 17114718399) (lf 990873291277369356) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1171591) (lf 3309881) (lf 7674728318260832927758) (lf 1171591)) (node (lf 11745419427) (lf 139646903238740) (lf 11745419427) (lf 11745419427)) (node (lf 98531217785703672605851654) (lf 9372062977818008420398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 892971) (lf 1022424877082640398) (lf 892971) (lf 892971))) (node (node (lf 81605370651179753903570950) (lf 3309929) (lf 855766396733440022) (lf 81605370651179753903570950)) (node (lf 1433647) (lf 12482723868) (lf 1433647) (lf 1433647)) (node (lf 130306960629901) (lf 1080966172667183162) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856716849) (lf 1022407286104293408) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10256777031044749778950) (lf 918821194462494750) (lf 108857959956506) (lf 10256777031044749778950)) (node (lf 33538930286613) (lf 1144046255204073500) (lf 33538930286613) (lf 33538930286613)) (node (lf 981902380672499858) (lf 16643981414) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2040055) (lf 936852083230507068) (lf 2040055) (lf 2040055))) (node (node (lf 17044242358287) (lf 1026922978548154426) (lf 936849883871707192) (lf 17044242358287)) (node (lf 1126004373065261234) (lf 9372026940224896368670) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 138553297944780) (lf 1144052852273938516) (lf 138553297944780) (lf 138553297944780)) (node (lf 3514795) (lf 6789122472035066576908) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605869320014184452) (lf 3162439) (lf 792714901499101204) (lf 79791760605869320014184452)) (node (lf 11879653541) (lf 119855693742170) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 8855355988668131672116) (lf 5436416069) (lf 5436416069)) (node (lf 1958059) (lf 1022420479438716948) (lf 1958059) (lf 1958059))) (node (node (lf 1187857) (lf 3539315) (lf 990883187553255446) (lf 1187857)) (node (lf 131403519221903) (lf 16912449564) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644899552838074382) (lf 9372062984415078187066) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974931) (lf 1022413883442593828) (lf 974931) (lf 974931))) (node (node (lf 3825410069) (lf 1116979577932939294) (lf 7969840204539308245024) (lf 3825410069)) (node (lf 9002857885867424759956) (lf 102265185058846) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 1117004865827668044) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1121531563521802424) (lf 1022431477776384068) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 104464343359638) (lf 14362402902) (lf 972881979425620030) (lf 104464343359638)) (node (lf 139100906021037) (lf 11543560236) (lf 139100906021037) (lf 139100906021037)) (node (lf 1810641) (lf 9372026971011221946454) (lf 1810641) (lf 1810641)) (node (lf 3293455) (lf 990895281510252556) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244321) (lf 7010438366023221690382) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 17046683653) (lf 11476983971) (lf 11476983971)) (node (lf 140200551768223) (lf 138550143057966) (lf 140200551768223) (lf 140200551768223)) (node (lf 134705543946405) (lf 1022399588180606988) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1812062219) (lf 3473749) (lf 990882087907393556) (lf 1812062219)) (node (lf 24741897609229) (lf 783713199668314140) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214667) (lf 9298239976024551850036) (lf 5302214667) (lf 5302214667)) (node (lf 16175177933) (lf 1022424877619511318) (lf 16175177933) (lf 16175177933))) (node (node (lf 14027202705) (lf 3506559) (lf 120956346155030) (lf 14027202705)) (node (lf 132503030849709) (lf 119852807913500) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901283135817486237712) (lf 139651802185806) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859763) (lf 1022435873809694758) (lf 1859763) (lf 1859763))) (node (node (lf 50031738707987) (lf 1116987274514333740) (lf 6936768495413189017636) (lf 50031738707987)) (node (lf 1107986675349635222) (lf 8855355976573503766558) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 12691760790363645214744) (lf 9150566958536455831630) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16980353213) (lf 15235514462) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 172037) (lf 3457325) (lf 6936714440123032567822) (lf 172037)) (node (lf 125906229502117) (lf 113258623975502) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 9298122879135705120814) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584129097) (lf 124809334849548) (lf 7584129097) (lf 7584129097))) (node (node (lf 112711552835723) (lf 3539291) (lf 990899680093700116) (lf 112711552835723)) (node (lf 130304812916909) (lf 1026915279751708700) (lf 130304812916909) (lf 130304812916909)) (node (lf 12249124496039062568972) (lf 9150503897146556252218) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735119) (lf 124807186710554) (lf 8523735119) (lf 8523735119))) (node (node (lf 83417800140907063963435012) (lf 131948911755271) (lf 936852081955274778) (lf 83417800140907063963435012)) (node (lf 12550840499) (lf 1144034160575987740) (lf 12550840499) (lf 12550840499)) (node (lf 8855378520966094717072) (lf 125358956118106) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16980549861) (lf 1022420481854636088) (lf 16980549861) (lf 16980549861))) (node (node (lf 10478020867438799912972) (lf 1080962875541815348) (lf 7305757426680649449520) (lf 10478020867438799912972)) (node (lf 34638710399003) (lf 9150548917749667250206) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696388194831515674) (lf 1026940568519524436) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2089201) (lf 7010438364923710062604) (lf 2089201) (lf 2089201)))) (node (node (node (lf 139271) (lf 3440955) (lf 990900779202691086) (lf 139271)) (node (lf 3288670247) (lf 1026938371710943318) (lf 3288670247) (lf 3288670247)) (node (lf 118211393167559) (lf 9371783757939645825076) (lf 118211393167559) (lf 118211393167559)) (node (lf 811083) (lf 124809334865934) (lf 811083) (lf 811083))) (node (node (lf 96217938927759) (lf 3457387) (lf 82469680529430) (lf 96217938927759)) (node (lf 26941189316623) (lf 1080966172666970140) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132620) (lf 8412679170193105797178) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194321) (lf 846764697520144416) (lf 16175194321) (lf 16175194321))) (node (node (lf 14429659287) (lf 86870478979102) (lf 118753564753946) (lf 14429659287)) (node (lf 93091568025198314593337364) (lf 94568603549726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974708232082422267924) (lf 138554572243056) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2039929) (lf 120958896332860) (lf 2039929) (lf 2039929))) (node (node (lf 52228882915343) (lf 13691297868) (lf 7674701321951836094524) (lf 52228882915343)) (node (lf 33539064504365) (lf 9371729710346070769708) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364451407) (lf 9298140915524447191126) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227913) (lf 7969714092754625363980) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646727) (lf 3293511) (lf 882786895388688404) (lf 1646727)) (node (lf 3154485291) (lf 1117012563415990362) (lf 3154485291) (lf 3154485291)) (node (lf 663625) (lf 9298086853637220974644) (lf 663625) (lf 663625)) (node (lf 2056363) (lf 936830092997951508) (lf 2056363) (lf 2056363))) (node (node (lf 5435957263) (lf 3424633) (lf 792716004097916950) (lf 5435957263)) (node (lf 131403384938639) (lf 981896874993221660) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967695) (lf 117661435084876) (lf 131405666967695) (lf 131405666967695)) (node (lf 811059) (lf 1022421580024102948) (lf 811059) (lf 811059))) (node (node (lf 5973155865) (lf 1134993975837704199) (lf 7969849211738563002400) (lf 5973155865)) (node (lf 12416606359) (lf 9297996769550045495326) (lf 12416606359) (lf 12416606359)) (node (lf 119311441748119) (lf 9150548943038434689100) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007675) (lf 124807723860036) (lf 1007675) (lf 1007675))) (node (node (lf 18144022470681) (lf 14630838362) (lf 7969930296323065118788) (lf 18144022470681)) (node (lf 138551150198956) (lf 139649520484396) (lf 138551150198956) (lf 138551150198956)) (node (lf 14564335777) (lf 1026940568653824090) (lf 14564335777) (lf 14564335777)) (node (lf 3277077) (lf 990899679556829196) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 286725) (lf 3227927) (lf 972854491634925580) (lf 286725)) (node (lf 1297054836638056464) (lf 1089638) (lf 990906280519008326) (lf 1297054836638056464)) (node (lf 69823216705583) (lf 9371756733043346669614) (lf 69823216705583) (lf 69823216705583)) (node (lf 843875) (lf 9372063002007264231514) (lf 843875) (lf 843875))) (node (node (lf 1253521) (lf 3490125) (lf 6051252713483388846100) (lf 1253521)) (node (lf 11745468587) (lf 1144039658604183652) (lf 11745468587) (lf 11745468587)) (node (lf 14027399365) (lf 8855401024664405458996) (lf 14027399365) (lf 14027399365)) (node (lf 8389533805) (lf 124804502634516) (lf 8389533805) (lf 8389533805))) (node (node (lf 5436088337) (lf 3391869) (lf 7674701301061115166742) (lf 5436088337)) (node (lf 8781505959783715651726) (lf 1135019264605519900) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781587041621250719886) (lf 136353133035596) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007267) (lf 1022435873675477028) (lf 2007267) (lf 2007267))) (node (node (lf 10805780629) (lf 11543085061) (lf 882793494203629600) (lf 10805780629)) (node (lf 16577405095) (lf 117658348077086) (lf 16577405095) (lf 16577405095)) (node (lf 135804116066455) (lf 1117004865827815500) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 1022435876628267088) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1138823) (lf 3227941) (lf 792711602964217870) (lf 1138823)) (node (lf 55528894308389) (lf 963882479369502796) (lf 55528894308389) (lf 55528894308389)) (node (lf 13356277955) (lf 9371864819434403758126) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 792710506875322380) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13624270987) (lf 3473751) (lf 6936804515414115024916) (lf 13624270987)) (node (lf 90673421238059478307651620) (lf 927828389891653660) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893198019) (lf 12482936890) (lf 13893198019) (lf 13893198019)) (node (lf 16980484301) (lf 124809334931478) (lf 16980484301) (lf 16980484301))) (node (node (lf 10134659219) (lf 98959536390151) (lf 936836688792256538) (lf 10134659219)) (node (lf 797232803100295312) (lf 138546787287068) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027448525) (lf 16107044948) (lf 14027448525) (lf 14027448525)) (node (lf 8121131109) (lf 846773493613166640) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537319477275) (lf 95666437783598) (lf 6789194543922755797030) (lf 33537319477275)) (node (lf 11511308765289616048152) (lf 9150512888952648220702) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16711885015) (lf 9150611994532729618510) (lf 16711885015) (lf 16711885015)) (node (lf 14093884496544902529118) (lf 6051198665889813790732) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1351813) (lf 3309873) (lf 990888684574605326) (lf 1351813)) (node (lf 1368103) (lf 1144027563976278094) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 9150566940944269787182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160192310947151912) (lf 137998238957582) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 918828891447050372) (lf 3375461) (lf 936830092662407188) (lf 918828891447050372)) (node (lf 130304812884109) (lf 1116988373152940060) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510062301381) (lf 8855364999165921312826) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194287) (lf 124807857881114) (lf 16175194287) (lf 16175194287))) (node (node (lf 810731505810817156) (lf 139646432673799) (lf 936853181466918938) (lf 810731505810817156)) (node (lf 1466515) (lf 1144039658134208540) (lf 1466515) (lf 1466515)) (node (lf 5704933395) (lf 139652607492186) (lf 5704933395) (lf 5704933395)) (node (lf 8523817079) (lf 124809335210040) (lf 8523817079) (lf 8523817079))) (node (node (lf 52229017165851) (lf 12482723845) (lf 990899681972748336) (lf 52229017165851)) (node (lf 94905178124558541550665770) (lf 9298140884738121613342) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 137453719216330) (lf 1080989262411497556) (lf 137453719216330) (lf 137453719216330)) (node (lf 3162371) (lf 828739301008424972) (lf 3162371) (lf 3162371)))) (node (node (node (lf 335877) (lf 3547567) (lf 5903633724897170210836) (lf 335877)) (node (lf 335909) (lf 1080981567373705302) (lf 335909) (lf 335909)) (node (lf 963883583378350214) (lf 119858847760436) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1941731) (lf 124804502077460) (lf 1941731) (lf 1941731))) (node (node (lf 113811198697611) (lf 3457393) (lf 7674566193072293806102) (lf 113811198697611)) (node (lf 91277957943849737030778894) (lf 688156) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523106831) (lf 8412697184591615311930) (lf 44535523106831) (lf 44535523106831)) (node (lf 16174948529) (lf 1022431475360464928) (lf 16174948529) (lf 16174948529))) (node (node (lf 7895918115861830975622) (lf 1026907585519583262) (lf 7674638256163890004000) (lf 7895918115861830975622)) (node (lf 103916265447589) (lf 783713203426541598) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775721031) (lf 927853679062138956) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130777) (lf 1022424880303865918) (lf 16712130777) (lf 16712130777))) (node (node (lf 52231030431759) (lf 13825531982) (lf 7969885255928744820796) (lf 52231030431759)) (node (lf 68723570860061) (lf 8412553061706957799468) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364418591) (lf 9298185951520720978006) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244301) (lf 990883186882166796) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286727) (lf 3195163) (lf 6936642382528994508814) (lf 286727)) (node (lf 10805829777) (lf 16107233392) (lf 990910679236673616) (lf 10805829777)) (node (lf 12819325087) (lf 11677630510) (lf 12819325087) (lf 12819325087)) (node (lf 1859779) (lf 9298276031209849946212) (lf 1859779) (lf 1859779))) (node (node (lf 1646745) (lf 3211601) (lf 7231844334202947633172) (lf 1646745)) (node (lf 11745452195) (lf 139646903238758) (lf 11745452195) (lf 11745452195)) (node (lf 1663051) (lf 8855464075059188760628) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 1130491477466808342) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456911) (lf 3506557) (lf 990899680227917846) (lf 11879456911)) (node (lf 62125695688749) (lf 981897974504865820) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 117661569302606) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 1022413883576811558) (lf 2023651) (lf 2023651))) (node (node (lf 14563942553) (lf 94566926155820) (lf 990906277968871456) (lf 14563942553)) (node (lf 12819161239) (lf 131951999451166) (lf 12819161239) (lf 12819161239)) (node (lf 9076770979996205891734) (lf 8412679181188222074958) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436586065690684) (lf 138003474939984) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1335435) (lf 3162407) (lf 78071634018318) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 1144026464464650316) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161600707) (lf 8855364992568851546158) (lf 14161600707) (lf 14161600707)) (node (lf 7584145509) (lf 1022420478901846028) (lf 7584145509) (lf 7584145509))) (node (node (lf 42333143965709) (lf 3277145) (lf 7010609506107596963860) (lf 42333143965709)) (node (lf 97318390292621) (lf 1026907583170199580) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698504331) (lf 12483084346) (lf 14698504331) (lf 14698504331)) (node (lf 7584211047) (lf 124805307432986) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161207443) (lf 1089564) (lf 120957285203994) (lf 14161207443)) (node (lf 1080961229026295952) (lf 1117010363385823260) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14027448465) (lf 119861129461846) (lf 14027448465) (lf 14027448465)) (node (lf 8389566549) (lf 1022431476434206768) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143888187405) (lf 918833288956182580) (lf 990906278371524646) (lf 18143888187405)) (node (lf 16711622837) (lf 1080950779504394270) (lf 16711622837) (lf 16711622837)) (node (lf 16711884953) (lf 1144027563506319438) (lf 16711884953) (lf 16711884953)) (node (lf 115457101795695841518534718) (lf 7231790286609372577804) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 188423) (lf 3211577) (lf 990896381156114446) (lf 188423)) (node (lf 10847144907794660253702) (lf 131950455947348) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1630279) (lf 1080959575597563950) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 1022413881966198798) (lf 909421) (lf 909421))) (node (node (lf 43433863553039) (lf 3424615) (lf 720658405899059222) (lf 43433863553039)) (node (lf 8707709976289488486540) (lf 1080962874132037660) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323533) (lf 963872580610719802) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144046262788145326) (lf 16846127130) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 10256524826167014998022) (lf 10604290078) (lf 120959432949786) (lf 10256524826167014998022)) (node (lf 31339638579221) (lf 139646433280028) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134419) (lf 138553766936676) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 1022424880169648188) (lf 8523800663) (lf 8523800663))) (node (node (lf 34636831121423) (lf 927843786880041018) (lf 990895284463042616) (lf 34636831121423)) (node (lf 94905178124557991190806554) (lf 9298185920734395400222) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980353243) (lf 1135039055815114836) (lf 16980353243) (lf 16980353243)) (node (lf 3326211) (lf 120955674509324) (lf 3326211) (lf 3326211)))) (node (node (node (lf 335897) (lf 3260741) (lf 990874391325884436) (lf 335897)) (node (lf 11342766245) (lf 1144031962022789206) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 136351522422836) (lf 5436416071) (lf 5436416071)) (node (lf 1958115) (lf 1022413882368851988) (lf 1958115) (lf 1958115))) (node (node (lf 7600842263877932630150) (lf 3424627) (lf 990882088041611286) (lf 7600842263877932630150)) (node (lf 97318524477583) (lf 835612) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104501263) (lf 8855464078357723643962) (lf 52232104501263) (lf 52232104501263)) (node (lf 958547) (lf 124805307940896) (lf 958547) (lf 958547))) (node (node (lf 3825410071) (lf 1080950780913909790) (lf 7969822190140798730272) (lf 3825410071)) (node (lf 134702591025301) (lf 8855247890182446678046) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254295) (lf 1026932871938080844) (lf 65426915254295) (lf 65426915254295)) (node (lf 16712114361) (lf 124807321206846) (lf 16712114361) (lf 16712114361))) (node (node (lf 105014031999119) (lf 14362001413) (lf 972880879913992252) (lf 105014031999119)) (node (lf 68723570745373) (lf 117659287601196) (lf 68723570745373) (lf 68723570745373)) (node (lf 14832836817) (lf 1135024762163871830) (lf 14832836817) (lf 14832836817)) (node (lf 3211535) (lf 792710506539778060) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286739) (lf 3490077) (lf 5903633721598635327502) (lf 286739)) (node (lf 11208532131) (lf 16912523388) (lf 11208532131) (lf 11208532131)) (node (lf 12819226783) (lf 11677777966) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 138001326563388) (lf 6778560549) (lf 6778560549))) (node (node (lf 1006739467) (lf 3342673) (lf 720657310548230164) (lf 1006739467)) (node (lf 12550758539) (lf 1144046255204073479) (lf 12550758539) (lf 12550758539)) (node (lf 5167996939) (lf 1116991671688282164) (lf 5167996939) (lf 5167996939)) (node (lf 7315497005) (lf 1022420479572934678) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026940557) (lf 3408255) (lf 990906277297782806) (lf 14026940557)) (node (lf 11216124826914660876304) (lf 1117005965339246620) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843434513) (lf 131955220676686) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056403) (lf 1022425978204897318) (lf 2056403) (lf 2056403))) (node (node (lf 50029725442067) (lf 1026915279751708679) (lf 120957017243680) (lf 50029725442067)) (node (lf 855785096216887446) (lf 7600977379558972555294) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 66526426882133) (lf 9298122896727891165262) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980549821) (lf 124809335472216) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1597603) (lf 3326247) (lf 7674566188674247294990) (lf 1597603)) (node (lf 99517413531813) (lf 981897977390645326) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042086981) (lf 1144009971320127534) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584145481) (lf 1022431474018287628) (lf 7584145481) (lf 7584145481))) (node (node (lf 81000834017446539126980612) (lf 3440987) (lf 846758100114833428) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 1134993975837704220) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124497688531386436) (lf 139650460008506) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735143) (lf 124806381305882) (lf 8523735143) (lf 8523735143))) (node (node (lf 29139004497941) (lf 8926167068) (lf 96763331870746) (lf 29139004497941)) (node (lf 3959840803) (lf 1080983764853276700) (lf 3959840803) (lf 3959840803)) (node (lf 14027432081) (lf 136353804124246) (lf 14027432081) (lf 14027432081)) (node (lf 7852433461) (lf 124809335144496) (lf 7852433461) (lf 7852433461))) (node (node (lf 10478020867438799962132) (lf 981883683739484212) (lf 828759094768107568) (lf 10478020867438799962132)) (node (lf 1116994424494424216) (lf 8043744273325080887326) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 12765696389844703002698) (lf 117654589980756) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1148555360443678910) (lf 666609716973174796) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1237127) (lf 3326265) (lf 990899679691046926) (lf 1237127)) (node (lf 783718705347707014) (lf 139646433132551) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 98531217821732469624815622) (lf 102266661453876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909411) (lf 936826794463068174) (lf 909411) (lf 909411))) (node (node (lf 81605370723245044590043142) (lf 3342697) (lf 936831191234068502) (lf 81605370723245044590043142)) (node (lf 26941189349415) (lf 927843783054671900) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132676) (lf 1116994970223018042) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194641) (lf 1022408385615937568) (lf 7584194641) (lf 7584194641))) (node (node (lf 10256777031044682629126) (lf 927828393583034398) (lf 120960238354458) (lf 10256777031044682629126)) (node (lf 31339638464533) (lf 1135043453861691420) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 16912449638) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783959) (lf 1022431477239513148) (lf 17114783959) (lf 17114783959))) (node (node (lf 34636696870935) (lf 1080966174076698682) (lf 990910677626060856) (lf 34636696870935)) (node (lf 1126003273486450858) (lf 9298275992726942973982) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 52232909938767) (lf 981902373356781654) (lf 52232909938767) (lf 52232909938767)) (node (lf 3383707) (lf 6936696424625011425292) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1187975) (lf 3211591) (lf 828743699054936084) (lf 1187975)) (node (lf 12416524453) (lf 1080983766262743130) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 9371864822732938641460) (lf 5973286981) (lf 5973286981)) (node (lf 1859787) (lf 1022421578950361108) (lf 1859787) (lf 1859787))) (node (node (lf 1140973581) (lf 3252619) (lf 747680007824130070) (lf 1140973581)) (node (lf 96218744414351) (lf 17046683676) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858300615) (lf 9372080998813587701818) (lf 114912858300615) (lf 114912858300615)) (node (lf 974899) (lf 1022418281489170468) (lf 974899) (lf 974899))) (node (node (lf 5972893717) (lf 1116979578067157022) (lf 990895282852429856) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 7600896314765679738910) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511405016791359471638) (lf 1135019264605585484) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1024123) (lf 1022435875822960708) (lf 1024123) (lf 1024123))) (node (node (lf 104464343359630) (lf 14630469637) (lf 120959030509630) (lf 104464343359630)) (node (lf 139100905971885) (lf 131952938975276) (lf 139100905971885) (lf 139100905971885)) (node (lf 14832771233) (lf 9298276023513268551766) (lf 14832771233) (lf 14832771233)) (node (lf 3326223) (lf 846753702068322316) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138821) (lf 3277089) (lf 7305586271203111387150) (lf 1138821)) (node (lf 8338730055520019054755) (lf 17046741118) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1144019321196232862) (lf 139649654702126) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1099008066820260036) (lf 124803965206540) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 9597722763) (lf 3490133) (lf 990883187419037716) (lf 9597722763)) (node (lf 33538393350181) (lf 810734797835190300) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893214411) (lf 9372062981116543303732) (lf 13893214411) (lf 13893214411)) (node (lf 16175177901) (lf 1022425977131155478) (lf 16175177901) (lf 16175177901))) (node (node (lf 1204243) (lf 86870344319004) (lf 792721498568917018) (lf 1204243)) (node (lf 132503030849705) (lf 125351037141020) (lf 132503030849705) (lf 132503030849705)) (node (lf 12396716465226540220432) (lf 14362001492) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1728691) (lf 1130522264866586662) (lf 1728691) (lf 1728691))) (node (node (lf 50031738707979) (lf 1135001673023848492) (lf 6936804524210208047140) (lf 50031738707979)) (node (lf 1107989974287171734) (lf 9298077834343338311710) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 103972048106303450790821912) (lf 9298140911126400680014) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 139104664395965) (lf 16846127198) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 303109) (lf 3522861) (lf 7305658328797149446158) (lf 303109)) (node (lf 6641602578041397330052) (lf 1080977169192976462) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943860034904068) (lf 9371909855430677545006) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7584129065) (lf 138003474382860) (lf 7584129065) (lf 7584129065))) (node (node (lf 112711552868493) (lf 3162463) (lf 7674737328758622568468) (lf 112711552868493)) (node (lf 130304007577741) (lf 1080958476085461020) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 927843783457488954) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735087) (lf 138001326243866) (lf 8523735087) (lf 8523735087))) (node (node (lf 83418980732527781374738436) (lf 136348368306204) (lf 972880879511109658) (lf 83418980732527781374738436)) (node (lf 12148170915) (lf 125351171489820) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 14630568026) (lf 1728595) (lf 1728595)) (node (lf 16980549813) (lf 1022424879901212728) (lf 16980549813) (lf 16980549813))) (node (node (lf 1302559) (lf 1116991672560844852) (lf 7674692308155511570480) (lf 1302559)) (node (lf 33539064487963) (lf 9298122870339612098590) (lf 33539064487963) (lf 33539064487963)) (node (lf 104576584825607806998102042) (lf 119853613269076) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072825) (lf 990874390789013516) (lf 2072825) (lf 2072825)))) (node (node (node (lf 204807) (lf 3473723) (lf 990906276760911886) (lf 204807)) (node (lf 3825541159) (lf 1026938371845161046) (lf 3825541159) (lf 3825541159)) (node (lf 118211393151171) (lf 112162266251316) (lf 118211393151171) (lf 118211393151171)) (node (lf 811051) (lf 138003474399246) (lf 811051) (lf 811051))) (node (node (lf 113810124972175) (lf 3506539) (lf 6493974572352735019030) (lf 113810124972175)) (node (lf 34637904994319) (lf 1116994970222805020) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854107422429315212) (lf 8855401027962940342330) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194289) (lf 1022420480244023328) (lf 16175194289) (lf 16175194289))) (node (node (lf 10671546515) (lf 963857190602063902) (lf 14764720154) (lf 10671546515)) (node (lf 93091568025196665124454420) (lf 7895981169550786134046) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308434414017740820) (lf 139654083887216) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121147481) (lf 124809335242812) (lf 8121147481) (lf 8121147481))) (node (node (lf 52231030431771) (lf 13691314252) (lf 7969849227131725791292) (lf 52231030431771)) (node (lf 33539064504349) (lf 98967589650476) (lf 33539064504349) (lf 33539064504349)) (node (lf 52232909873183) (lf 9371927891819419615318) (lf 52232909873183) (lf 52232909873183)) (node (lf 3260681) (lf 990879888347234316) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1187973) (lf 3342663) (lf 936830091722440724) (lf 1187973)) (node (lf 3959791659) (lf 1144034161046044762) (lf 3959791659) (lf 3959791659)) (node (lf 729161) (lf 963869282075836468) (lf 729161) (lf 729161)) (node (lf 1663147) (lf 1022431474555158548) (lf 1663147) (lf 1663147))) (node (node (lf 2214731789) (lf 3449251) (lf 990893083158052886) (lf 2214731789)) (node (lf 131404458745999) (lf 1026932871938015260) (lf 131404458745999) (lf 131404458745999)) (node (lf 113813078204559) (lf 119860458373196) (lf 113813078204559) (lf 113813078204559)) (node (lf 679987) (lf 1022424878559035428) (lf 679987) (lf 679987))) (node (node (lf 10268893333) (lf 1134993976576671774) (lf 990896382364074016) (lf 10268893333)) (node (lf 12819308711) (lf 9371783745845017919518) (lf 12819308711) (lf 12819308711)) (node (lf 135804250415303) (lf 1026932872072429644) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072827) (lf 1022431477910601798) (lf 2072827) (lf 2072827))) (node (node (lf 18144022470673) (lf 15301640197) (lf 990906280384790596) (lf 18144022470673)) (node (lf 1135011022429913260) (lf 8855355984270085161004) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1777825) (lf 9150612001129799385178) (lf 1777825) (lf 1777825)) (node (lf 3293461) (lf 882782499087351820) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 548869) (lf 3277079) (lf 120955675066380) (lf 548869)) (node (lf 1297054836638023696) (lf 16107044869) (lf 936857580453101638) (lf 1297054836638023696)) (node (lf 69823216705567) (lf 102266258800686) (lf 69823216705567) (lf 69823216705567)) (node (lf 811075) (lf 9372081016405773746266) (lf 811075) (lf 811075))) (node (node (lf 1384593) (lf 3440975) (lf 6493974571253223391252) (lf 1384593)) (node (lf 11611234467) (lf 1144039658738401380) (lf 11611234467) (lf 11611234467)) (node (lf 14564270277) (lf 9298122882434240004148) (lf 14564270277) (lf 14564270277)) (node (lf 7584194637) (lf 124804636295190) (lf 7584194637) (lf 7584194637))) (node (node (lf 5436219409) (lf 3416479) (lf 7969849206241004863510) (lf 5436219409)) (node (lf 8781505959783715618958) (lf 1144026463994478620) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071971074416656526) (lf 138552156323916) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2007251) (lf 1130522264732368932) (lf 2007251) (lf 2007251))) (node (node (lf 12416393365) (lf 11543814188) (lf 7674737335355692335136) (lf 12416393365)) (node (lf 16577405079) (lf 119857371365406) (lf 16577405079) (lf 16577405079)) (node (lf 1108004270019068102) (lf 963883575726997582) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1711436586065756268) (lf 1130522267685158992) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1204359) (lf 3260709) (lf 846754799297970190) (lf 1204359)) (node (lf 55528894341157) (lf 981896877879017548) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 927837186387722286) (lf 13624713411) (lf 13624713411)) (node (lf 7986864231) (lf 1022413881831981068) (lf 7986864231) (lf 7986864231))) (node (node (lf 909820592747806859) (lf 3178841) (lf 7969822183543728963604) (lf 909820592747806859)) (node (lf 90673421238059478307651596) (lf 86867055984668) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698537163) (lf 117660227125306) (lf 14698537163) (lf 14698537163)) (node (lf 16980484269) (lf 138003474464790) (lf 16980484269) (lf 16980484269))) (node (node (lf 12013707411) (lf 98965106622492) (lf 972865486348091418) (lf 12013707411)) (node (lf 1080961229026328744) (lf 139646433132572) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 132505178595533) (lf 16643981396) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121131093) (lf 1022420481317765168) (lf 8121131093) (lf 8121131093))) (node (node (lf 15944730714125) (lf 837768495663366196) (lf 6936768496512700645414) (lf 15944730714125)) (node (lf 1405189058262794264) (lf 9298086841542593069086) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 14564384921) (lf 1080977167783608398) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544902529086) (lf 6493920523659648335884) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1613957) (lf 3375413) (lf 6936804512115580141582) (lf 1613957)) (node (lf 10846892702916925472774) (lf 117656670355540) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1026930679425286276) (lf 9371927869829187059758) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196221107966115880) (lf 1022405085873045518) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 918828891648401540) (lf 3424613) (lf 990910675210141716) (lf 918828891648401540)) (node (lf 6936768500368374268044) (lf 12080021532) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 9150512904345811009594) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718415) (lf 124808529051674) (lf 17114718415) (lf 17114718415))) (node (node (lf 98966046916740) (lf 774706006252159006) (lf 972881979022753818) (lf 98966046916740)) (node (lf 12550824099) (lf 131948912361500) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 15301656676) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 138003474743352) (lf 8121147495) (lf 8121147495))) (node (node (lf 18144022421519) (lf 12483338298) (lf 990906279042613296) (lf 18144022421519)) (node (lf 94905178124558541550665754) (lf 9371927861033094037534) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126020867820241098) (lf 131948912361556) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3195139) (lf 846753699786342412) (lf 3195139) (lf 3195139)))) (node (node (node (lf 204817) (lf 3359043) (lf 6789077440436839301140) (lf 204817)) (node (lf 3825606697) (lf 1117010363385823237) (lf 3825606697) (lf 3825606697)) (node (lf 963883583311200390) (lf 125356405981236) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2056429) (lf 1022405086275698708) (lf 2056429) (lf 2056429))) (node (node (lf 113811198828687) (lf 3482023) (lf 7969714098252183502870) (lf 113811198828687)) (node (lf 105015240155307) (lf 14362001436) (lf 105015240155307) (lf 105015240155307)) (node (lf 61029271347279) (lf 8855419042361449857082) (lf 61029271347279) (lf 61029271347279)) (node (lf 1085498367919390896) (lf 1022435873407041568) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1253401) (lf 86870344908830) (lf 990888685782564896) (lf 1253401)) (node (lf 103916265447573) (lf 98966650126366) (lf 103916265447573) (lf 103916265447573)) (node (lf 65427317923927) (lf 7896134317226884448332) (lf 65427317923927) (lf 65427317923927)) (node (lf 16712130745) (lf 936853182742134846) (lf 16712130745) (lf 16712130745))) (node (node (lf 88521357582479) (lf 688133) (lf 990900782289698876) (lf 88521357582479)) (node (lf 33538661785629) (lf 112161729380396) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825364353055) (lf 9371972927815693402198) (lf 69825364353055) (lf 69825364353055)) (node (lf 3260685) (lf 6936768482219049484300) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 548871) (lf 3277083) (lf 990873291411587086) (lf 548871)) (node (lf 88521290481808) (lf 16643981317) (lf 972891875030270032) (lf 88521290481808)) (node (lf 17114325179) (lf 117659421818926) (lf 17114325179) (lf 17114325179)) (node (lf 1859747) (lf 1135043453861691494) (lf 1859747) (lf 1859747))) (node (node (lf 1646761) (lf 3244369) (lf 7674566191972782178324) (lf 1646761)) (node (lf 12550791339) (lf 1135039056419192944) (lf 12550791339) (lf 12550791339)) (node (lf 5302231115) (lf 9150611980239078457396) (lf 5302231115) (lf 5302231115)) (node (lf 7315693613) (lf 1022407285433204758) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940559) (lf 3539325) (lf 882787996645490710) (lf 14026940559)) (node (lf 62125695672337) (lf 1026933971449659420) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843434573) (lf 119860592590926) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023635) (lf 1022418281623388198) (lf 2023635) (lf 2023635))) (node (node (lf 14564139161) (lf 963864887183458348) (lf 936836689732173856) (lf 14564139161)) (node (lf 16577454247) (lf 136350046027806) (lf 16577454247) (lf 16577454247)) (node (lf 1108004270018969750) (lf 963883576800755790) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 14020088513050675347516) (lf 124808529166416) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1597579) (lf 3211559) (lf 6493974567954688507918) (lf 1597579)) (node (lf 99517413499043) (lf 113258623828046) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 9371873826633658515502) (lf 1613893) (lf 1613893)) (node (lf 8121016421) (lf 1022421578413490188) (lf 8121016421) (lf 8121016421))) (node (node (lf 42334217805837) (lf 3342681) (lf 7674692292762348781588) (lf 42334217805837)) (node (lf 103915460059301) (lf 86868263944220) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679437) (lf 131953878499386) (lf 1679437) (lf 1679437)) (node (lf 8523751535) (lf 137999446966298) (lf 8523751535) (lf 8523751535))) (node (node (lf 945853788350218387) (lf 1105948) (lf 120957419438106) (lf 945853788350218387)) (node (lf 1080961228892078224) (lf 1135024762163740700) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178595473) (lf 125358687682646) (lf 132505178595473) (lf 132505178595473)) (node (lf 8389566517) (lf 1022435874480783408) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537319477269) (lf 927840488210939956) (lf 990910676418101286) (lf 33537319477269)) (node (lf 16711622825) (lf 1116979577060229150) (lf 16711622825) (lf 16711622825)) (node (lf 1117012018962432152) (lf 9298239990318203011150) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 17114783983) (lf 7674512144379207122956) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 319495) (lf 3227961) (lf 855762000834707470) (lf 319495)) (node (lf 11342766243) (lf 136348368306260) (lf 11342766243) (lf 11342766243)) (node (lf 56630687948871) (lf 1116988373153398830) (lf 56630687948871) (lf 56630687948871)) (node (lf 893027) (lf 846754801915494414) (lf 893027) (lf 893027))) (node (node (lf 43433863667727) (lf 3457383) (lf 792716001010728982) (lf 43433863667727)) (node (lf 8707709974640019669132) (lf 1116991671687872540) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 981886979388637242) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 15234482202) (lf 1974385) (lf 1974385))) (node (node (lf 84023517438318590189256710) (lf 10604306462) (lf 107758448312346) (lf 84023517438318590189256710)) (node (lf 29140480991253) (lf 1117024657037197340) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569923) (lf 139653278580836) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 891816086956720188) (lf 7986798679) (lf 7986798679))) (node (node (lf 52229017165839) (lf 102263507550266) (lf 990899682509619256) (lf 52229017165839)) (node (lf 105016045559979) (lf 1080950779504541726) (lf 105016045559979) (lf 105016045559979)) (node (lf 139103053766861) (lf 1135043453861691476) (lf 139103053766861) (lf 139103053766861)) (node (lf 3416479) (lf 76972122390540) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598041) (lf 3293509) (lf 675621314274443284) (lf 598041)) (node (lf 11879653543) (lf 1026940570734198874) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 138550545711156) (lf 5973286983) (lf 5973286983)) (node (lf 2056431) (lf 1022418280415428628) (lf 2056431) (lf 2056431))) (node (node (lf 7600842271574581174406) (lf 3473779) (lf 738672808569372694) (lf 7600842271574581174406)) (node (lf 105015240155279) (lf 16107044892) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644900102929465414) (lf 9150611983537613340730) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 958515) (lf 137999447474208) (lf 958515) (lf 958515))) (node (node (lf 5972893719) (lf 1080950779503951879) (lf 990893083829141536) (lf 5972893719)) (node (lf 103915996881045) (lf 9297969747952281223198) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232641372183) (lf 112157031825484) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905641107641) (lf 138001460740158) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 855771900802154638) (lf 14362386518) (lf 120958896291900) (lf 855771900802154638)) (node (lf 103916399665325) (lf 119858310889516) (lf 103916399665325) (lf 103916399665325)) (node (lf 1810649) (lf 9150666042126304673878) (lf 1810649) (lf 1810649)) (node (lf 3244303) (lf 990893082486964236) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548883) (lf 3178785) (lf 6124994650483552600078) (lf 548883)) (node (lf 11476967587) (lf 16912449543) (lf 11476967587) (lf 11476967587)) (node (lf 17114325167) (lf 131953073193006) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076771388835266596) (lf 1022395190134030348) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1812045835) (lf 3375445) (lf 6936714443421567451156) (lf 1812045835)) (node (lf 6862972516324592599178) (lf 1144050653720461432) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302214723) (lf 1135006070466199604) (lf 5302214723) (lf 5302214723)) (node (lf 16175177957) (lf 1130506870629826582) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879587985) (lf 3441023) (lf 936831192174034966) (lf 11879587985)) (node (lf 97318524526761) (lf 1135020364117164060) (lf 97318524526761) (lf 97318524526761)) (node (lf 12396716465226540220488) (lf 136353267253326) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2056371) (lf 936839988602601510) (lf 2056371) (lf 2056371))) (node (node (lf 50031738724379) (lf 94564845453319) (lf 990883188492779556) (lf 50031738724379)) (node (lf 1107989974287270054) (lf 918821191039942686) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 66526426865737) (lf 9371909873022863589454) (lf 66526426865737) (lf 66526426865737)) (node (lf 16980484317) (lf 124809066037336) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 7158066364012550996100) (lf 3375405) (lf 990879888481452046) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 981897977524863054) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926090784102505085681668) (lf 8043744282121173909550) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584145449) (lf 1022435872064864268) (lf 7584145449) (lf 7584145449))) (node (node (lf 81000834017453136398098436) (lf 3473755) (lf 990896381558767636) (lf 81000834017453136398098436)) (node (lf 97318390243469) (lf 1144001175226662940) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827885064449117683724) (lf 8043699252721969889338) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449927759) (lf 124806918242330) (lf 7449927759) (lf 7449927759))) (node (node (lf 46731190542357) (lf 119855693643804) (lf 846777889042399258) (lf 46731190542357)) (node (lf 3959840787) (lf 1117012562409111580) (lf 3959840787) (lf 3959840787)) (node (lf 16174948553) (lf 138552827412566) (lf 16174948553) (lf 16174948553)) (node (lf 16712114405) (lf 138003474677808) (lf 16712114405) (lf 16712114405))) (node (node (lf 10478020867438799962124) (lf 1026919680013271092) (lf 7010609521500759752752) (lf 10478020867438799962124)) (node (lf 1531963) (lf 8412679154799943008286) (lf 1531963) (lf 1531963)) (node (lf 12765696389844703002650) (lf 1117010363385823316) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2089213) (lf 5903633720499123699724) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1368199) (lf 3359035) (lf 882783598598979598) (lf 1368199)) (node (lf 1384489) (lf 981902375437156438) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768226848774) (lf 7600896326860307644468) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909387) (lf 1022431474152505358) (lf 909387) (lf 909387))) (node (node (lf 81605370723245044522893318) (lf 3359083) (lf 972859988789903382) (lf 81605370723245044522893318)) (node (lf 26941189349391) (lf 963872580610506780) (lf 26941189349391) (lf 26941189349391)) (node (lf 8117504253868195217548) (lf 1144016568389894202) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7583965233) (lf 1022413883174158368) (lf 7583965233) (lf 7583965233))) (node (node (lf 118207768879251) (lf 927828393717252126) (lf 114355518177306) (lf 118207768879251)) (node (lf 33538661720085) (lf 1144050653250650140) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308436063486623812) (lf 17046683750) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2089207) (lf 972880880249536572) (lf 2089207) (lf 2089207))) (node (node (lf 52228882915351) (lf 1144016568860000314) (lf 120958627856440) (lf 52228882915351)) (node (lf 1126004372998078634) (lf 9372080983420424912926) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 69825364451415) (lf 8855419057754612645974) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178761) (lf 7231844329804901122060) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1253511) (lf 3227975) (lf 846758097832853524) (lf 1253511)) (node (lf 12416589993) (lf 1080983766396960858) (lf 12416589993) (lf 12416589993)) (node (lf 598085) (lf 7896134304032744914996) (lf 598085) (lf 598085)) (node (lf 1859755) (lf 1022424877485293588) (lf 1859755) (lf 1859755))) (node (node (lf 2214731791) (lf 3375481) (lf 6936768487716607623190) (lf 2214731791)) (node (lf 105015105904783) (lf 112155823800348) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858300559) (lf 113263388508236) (lf 114912858300559) (lf 114912858300559)) (node (lf 1007667) (lf 846766896543399972) (lf 1007667) (lf 1007667))) (node (node (lf 3825475609) (lf 1134993975837704197) (lf 846764697184600096) (lf 3825475609)) (node (lf 9002857884217955877012) (lf 7896044219945569435678) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038389123694614) (lf 1144026463994544204) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1040507) (lf 1130522266879852612) (lf 1040507) (lf 1040507))) (node (node (lf 104464276177038) (lf 14630821978) (lf 7674737355146901635140) (lf 104464276177038)) (node (lf 103916332548268) (lf 136350985551916) (lf 103916332548268) (lf 103916332548268)) (node (lf 1810593) (lf 9372062999808240975958) (lf 1810593) (lf 1810593)) (node (lf 3178773) (lf 990896381021896716) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3326241) (lf 990874390923231246) (lf 1204357)) (node (lf 1351717) (lf 17046683655) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 7896125293534955274286) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260004) (lf 1022405085738827788) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 11476770955) (lf 3359063) (lf 6936768486617095995412) (lf 11476770955)) (node (lf 26941055082509) (lf 837756396002066460) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980291) (lf 9372080995515052818484) (lf 13758980291) (lf 13758980291)) (node (lf 16980484325) (lf 1022431474689376278) (lf 16980484325) (lf 16980484325))) (node (node (lf 1543675923) (lf 86863432089607) (lf 828750296124751898) (lf 1543675923)) (node (lf 132503030849681) (lf 6845792284) (lf 132503030849681) (lf 132503030849681)) (node (lf 12396716465226540187664) (lf 14630469716) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 9224480056518695862450) (lf 124809335062566) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85232590831888008332066826) (lf 1144008872278605868) (lf 990893084097576996) (lf 85232590831888008332066826)) (node (lf 1107989973884518550) (lf 7896134291938117009438) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 12691900403601495359512) (lf 9371927887421373104206) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9335178535360133824700) (lf 990869992742436876) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 565253) (lf 3457327) (lf 7674593210272011567118) (lf 565253)) (node (lf 8412490009117514285188) (lf 1080977167783411719) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840311491) (lf 8412697177994545545262) (lf 125907840311491) (lf 125907840311491)) (node (lf 8121000009) (lf 124803965763596) (lf 8121000009) (lf 8121000009))) (node (node (lf 774698310208405636) (lf 3318163) (lf 990900779605344276) (lf 774698310208405636)) (node (lf 103915460010125) (lf 1144008871808172060) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 7896134307331279798330) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449731119) (lf 124807320944666) (lf 7449731119) (lf 7449731119))) (node (node (lf 83418980840614172431630340) (lf 136347495137287) (lf 120958896013338) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 1080989262411497500) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 131956025983066) (lf 5839167571) (lf 5839167571)) (node (lf 16443547829) (lf 1022425979412856888) (lf 16443547829) (lf 16443547829))) (node (node (lf 18144022454295) (lf 1144013269854748677) (lf 7969840213335401267248) (lf 18144022454295)) (node (lf 34638576115755) (lf 9371909846634584522782) (lf 34638576115755) (lf 34638576115755)) (node (lf 121510733439179) (lf 1080983764853276756) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072817) (lf 675616916227932172) (lf 2072817) (lf 2072817)))) (node (node (node (lf 335879) (lf 3506491) (lf 990910674807488526) (lf 335879)) (node (lf 335911) (lf 117656670486614) (lf 335911) (lf 335911)) (node (lf 7896134315035445444742) (lf 113261777895476) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 614443) (lf 124804099981326) (lf 614443) (lf 614443))) (node (node (lf 113811198713999) (lf 3539307) (lf 6936696430122569564182) (lf 113811198713999)) (node (lf 34637770711055) (lf 1144016568389681180) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898083468) (lf 9150548933142830039098) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177937) (lf 1130507970812559392) (lf 16175177937) (lf 16175177937))) (node (node (lf 118208171532435) (lf 963857190736281630) (lf 990882088712699936) (lf 118208171532435)) (node (lf 101716973740197) (lf 8412490003615593103390) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308436063486509076) (lf 138555109113976) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 66528440164409) (lf 138003474776124) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 34636696838159) (lf 13825064965) (lf 990896384243122236) (lf 34636696838159)) (node (lf 68723570860085) (lf 7896017206044386557996) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364451359) (lf 1026938369630568534) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293449) (lf 720652912501719052) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1253509) (lf 3375437) (lf 972858889278275604) (lf 1253509)) (node (lf 3959808043) (lf 125353251881060) (lf 3959808043) (lf 3959808043)) (node (lf 13490512069) (lf 1026919677798547508) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023323630321834) (lf 1022435872601735188) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288473613) (lf 3187075) (lf 828744801116946454) (lf 3288473613)) (node (lf 7010555477762724118670) (lf 112157031759900) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405532684431) (lf 125358016593996) (lf 131405532684431) (lf 131405532684431)) (node (lf 111830139851395718072385586) (lf 1022425978070679588) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780631) (lf 1144001175697211422) (lf 855771896439357472) (lf 10805780631)) (node (lf 12819308695) (lf 112160789856286) (lf 12819308695) (lf 12819308695)) (node (lf 119311441649815) (lf 9150611993433217990732) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089211) (lf 1022435875957178438) (lf 2089211) (lf 2089211))) (node (node (lf 10625473221738958618640) (lf 15301910628) (lf 936856480941473860) (lf 10625473221738958618640)) (node (lf 138551150149804) (lf 9372080991117006307372) (lf 138551150149804) (lf 138551150149804)) (node (lf 1712289) (lf 1080983764853375066) (lf 1712289) (lf 1712289)) (node (lf 3326229) (lf 990900779068473356) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p37609 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20029c3c5ad01214d960c5936491d7241c47586fea70b08049a9d35310094e0e9bf813d270322a43fcc9010ff14dfe23a85a0a6fb01cc058937ba6d61f629bcc81b041121460bb8850a6ef211445f87f2a53f047c0a747e3a53e1f8a29cc53901214dd602a8057073d4dce39988ed91fa23b437f53718b421fbc455c8f511554dbe40b936d91fe1faa9a9c8f5103536766ce93531bb536762eb85e11b394dae48087e2a6d30434283536782c60e6a9b2c11701214d8e08c8090a6c301cc11588230fb14d7e2d087dd80e61f74456535ba6b61f6a9aec8ab26b723d4447482591ea2092543ca85150e02429acc10f01214d5e0c78090a6ab1c5438585a50b154d4e2ed8d94a6a335343498bf0a69f0c6c3628304a69b05b40bd8572a697488c39686510f0d4d261e488610b794d1e2a4842d08bd218643088651175228e47e88a2a68b046c04852698ef6065c934534390ca2182467c8e7119d4d0633486630a0217e42c449119222215c3d3c7770f4e1bd41e2533fa4c6240a333c6670cc6106490b52c18c0a4b0299ec74b0d6a1e9299dc10d01d54ce633a87190b8d4b7e98892dea66f09dc1da5335815e10d425d53338a4e1412998c49d09a94cbe40e932d8fba01ca90ec7830cfa0a4c14a921c909f206c47a884e90a722fc429532b8a8e15ca994c159012122c635788b0a64f1f543d253258d5e1e9246dc8db0cc14b9e3c1871d068e0d2497385c8920b1e0c2e1871d07ad1f3e3e78904a647143c36c52b986824b1a3eac779122224543ea87cf120622cc95c86510f194c86147867ea63f4b9433f531d81ce141a458c779262222c496f531b85124aea458c8b10f4a1f5437489030f0d4c6648988b0a5bf1de42dc85b70cae4b7a3d5c7770f554c5e3c1829507a94c5635d87aaa6271b0c94053118eea244448a87d50f9e240c4599310a46b1e0c91a53118b7216dc32886ed0f0d4c3e14a930d881a4b6a95dc78306824aea985c783068210341e9432b82c607ca193c32b010e0c9a984c783081e485a983c78324514c163ac8163073d4c0e3ac839e8b1f058c2c4c58f0e1e1622980c6c30cfd4bfe25484a5006d4bf63bb878725f74b1497cc7770e961ad43d3462b8c0a18aa97bc49d25a54bd634887918e5a1e42979c26d0c3d4bc6307825491af1f5446b86608f1f1e3c33089031226235a45cc69d250a0b2418d82548fa71f4c45c52ef8bb61ddc976878712061f54458891124994bb62ed84990d761ddc37486ed0f4a49842da52eb920e22ca974c4ad25cf12ac01b52e58946127c01b52e38f4a498693088b2a5c30bac19652c3a586245a96fc6f30f494b76306860f006d4b6e3c1834107ad4b663a685e10f494b5e485888391ce220a96ac6890a1e123c05784b8a5a71aa494052d189261ddc48a87cf116624443ea89030f0e1bb42da52cf8d5e4b363bb87a6a597182c39d869f0c3d4b26073828f08220c12963c75902c60e62962d2ad12214b0e47e88cc91b3236433052c1889e18aa95fc11306594af633088b711ce236a95dc40d07a1496692c87aca5731de42da86ed0f154ade29f8570a56b15243ac81630b211e963bb87a4a56716d425c88b1122621fa958c18f07694abe45892ad9226240a41fc8e7107d4aae07880ef005602140b24851874e01cc42887dd91c21f72954c3450e3e04b41cc52a7884a1182952c04504da085412040bf80820ae405f52a382e2048409d820325431fe494fc90110314a762a485c2a53704a4093871e80cb01a4032809701614a6619d83d0a52f1d640b2529586720e62949c0430e720522948c7110e3a161a947c47d08f6462a8c3c46f08f2461a946c043030e0242945c215047d4a2602b8285050e0952943c60b0c1a1112942c26f04da0b22941c47f09021352940c783051219fa93fc49d0cfd49f602b8271012149ee13383a2a4f30a1435484a10cfd49de0c5820ea4eb0ae41975273a4e2030435482c8a4e3010405f48239202208a439c8ff10e549be2988090a4db1f54481878ea4d71dd442b885f0faa1f4c48188b90b6e16e437686510f1d49a61e586fd0b751f4611383e70fa1216e47688fd10b5499e09281468b831e042e048818eee101c925923b0f591f4621a8731015e180c30b88c70fa220e444082a90cbe12ea46ec8850cc21f4c46e52658d96142a915c5490f0248ac2e484ab08c1498e4898856a4c31f3c48a525f82c607da90dd21b0b91497622e803685531a54154525b8eee101435e827f0f56496691d83c8a467180c399868f2465495e0b1858aa4ab182c30e5253900a23d43f752518eb21c7a927c21f06160a92926c7770d7612643d286f30b69492e3bb840703220f8413e83c8a49306641e6524786821c7a922c43f006d490e3c085490b83129c2e052418f0248aa91fc72f0d260fa43c4523d8f060d041e852398eee48e43ea89030f161ba437787a9078e48ee48a8859920e216291cc77710ae24441e386f50f510aa605782a8a46f0ccc1e2523586820a3c1e85233844e185a918c777116222cc3ea87cf120624543c3864d0f4948be0cc827f0b6e1bf41e6522d8fd623fc445522b894e48a62a485c8a44f198448a88d9920e2362912c7230d221e22911c7790a8216d2910c77903320f2290fc913122148762e3921b8a9e154401b52198856119a90bc7570f694856042808b065d) (ReplayFast.packedGroup 6 0x4e7e1f28789272f4cfc1e45395821e03ba9b2c5472697124c2da53498b96171a3c7c77504fe0f943c752d1893216d2959c5572557226445a43158fb2211418a52a38a92171a94fc27f0799221e44388a30ae149d608680ee8a0719c42815273884a118a934c7c50f99488e2499222a4af01449ee524d80724e52924c77b269148de3bc92b2a45f100c917522b80a64f6a90dc60b27693f1e249926892271dd49a548b980ae22e2483c1a1254524063c0921a91ff010493948fd8d0a4b4247dc059245523d62ed924c91e71dec92448f18eb2495a477c783272d23a60d78fc691cf1dec91b48e5809a4a7a175c05705d5238613b936491bf1ddc9cf48d180aa4aaa461c11324e90f263bd83c8827700ec09d422b807a08aa116c03d045908a601e8228887300fc21c4437807e10da21dc03f087502d601c80b4816300e405840b3807202ca05bc039016d05460268150829f01340a74155809a05520a9c04d02a50536026814c827f00ec09f40d180960342069c04b01a5035e02580d681ab012c06a4249809e0922125c04f0495091e0278246887b00fc21e424d809e093209ec03b0279114e028845288ab014422a445180a2114222cc05108b1115e02884568f531ddc3d44813920e204a3efc9130fbd108e4898422913f244c44f47cb91c21f2a436c8e110d920c64708830904f238441347e791c21f9a448c8e111a11fc647087f090f32384448487791c221e23e4c8f50f91201647a880490cb23d443b483d90ca20f244ec8c3113922164618884902b230c40a48db91ce236a46ac8e711c9230647e88fa909323f4424489991fa2262431c863118121c6431887091a7218c46a48af90c622ba44ac863112921f6431887c917f22fc4694845917e2112419c8bf106520a645f88288f8f24043e3486b920221aa406c90110191f1647f87c4917b23fc45e482d91fe20b237fc8f30dfd219e47886fe8fc323bc37f47df91d21bfa330c8df0cc1108e433842280e71f8403947d98fbe01ca3ebc7d900e51f363eb807280371f3400d47cb8f96006a3e4c7c900351f1e3e3801aa7c310d43468731097602a4167821f0c2d496620286bd0eee065c13f92589167177c2038199078e1bf43bb83c90cbe1bd432c87ad122a241c45985bca62b1ddc98a43c58ef60f121e6c77b07990f1e3bd83c687971dec1e547878eea1e1a3c6c7750f1948963ba92248f5b1ddc3d645b98ef216e22dec7790b7916d63bc85b48b6f1de42db45bb8ef216ea30bc6030c2d1f4634a87d0a79301649e444f580b213d29e3c053278d4cee029933aa773149c9dc53a98d364ea29a3c059268d4d3e142934ea52f015494b40bf822602fa979c60b25e54a9e02c92a6a5931b2c96452d98d764b62914c78124514a763c0929ca5331e0c94c528b84da4a2a12ac05704a9118e02c846288cf0164233446180b2118222fc05908bd119602c8464a433016490c47b58efe1ed290bc77f242d08fe022823e8b8b1e042e245c38f02170a1ebc78307ad17263c085c88b8f1e042e340c580820312060c04101810876307821c828f010c0a341438086050a076c05301d903c602980f0a4cf010c933416580aa0592077c05301dd03a602980e881d7014c07540c38082030a063c041018d051602181448293010c0a4461f8c16187a311c60b0c4508f6022823c848301141204243808a090a222c0470889110e02384428893011c2244447808e111a225c04708950f463c183d087a71e0c1e943d58f060f5291fc775247d188630586208c4b182c312479f8efa1e7a9e5c05327954efe3ba93be8053011401453df8d2e18729cec69d27394ce63c09338a5e3015c9785287808e4a1a3e2c7c500354f76083846d271d4f6e07480a327b3029433f53d780e604ec3fc87d8a7ab356c60d830d17f14f4e231860d085a1c7a053c71f025e029a9e8c677052a0a4c38f93cf8a96153401b40a78cee029a9c1c175007e4e0a053c675014e4b729e6d1e70c5246aa9e5c10f09ee4f1a27ac4f5279310ac23053c7814a03aa9e2d3c50bc2179c5de53c5974e36562f28d94a7871a3c11382a4a7830d042069304a77f1de43bb8e06a77b01642c453b58c1e19dc12082ca87630ec49da53878d7a1ad462845ab8b564e1a9ddc1a1035a3f329dcc6c3276f127428353b5875e02429d9cd55089e34da014c07900520902860d0c52022139486053b1886a4eb29d7d12921d2074c81b53ada17645340d38ffa82b31d4c1d881590731215e3ba8856a55b1dd495653ab8e561a2c3c4c7750f1120ee473883aa7530104023853309bd4e9e24c9222a74b069c75653a3a23a421c0d38fd0a7431b0c29585088f171dd43c5523784fe48da155c2ab0cfd4e7e2a385d70b6d4ab63c48911a55a2442444c8e7111149b62eb87a49fab3f1c7ea81a722413f1e0d081ad1f8d215e9368856a70715549c145798af21c7a9cec041008a0c6c14282caa7331ce49cc539b87f20b3a42dc85b0dfd4e66021804506720eb41ba537ba6f601ca9cbc2e905de0f5a9cac07326f602da30ec60b0c39233646688fd110d187639b861c9193239c46447eb809623fc3f580d2a7271dfc3c182ef08391f6e47a87db00e54e4644a820110c6207a9c7c51f26b74d6c039538d96c610145b948c7918e23f4484538b83020242175c2eb04a94e26453880191fe)) (q (ReplayFast.packedGroup 6 0x97c082816b29ed207e24e87190b92149c25784e10d9e34c42ca881f1b9236f42eb8f8e917f12749f38f770a0d224e45f88929f0f08441254f778e1a1c4c24e810d05de085c0748de5013a1362171c527093a1b0c17185009e633dfc3148f1a9e3b0434177939324550b8e3e082e29e0f1f6445f864a85c71a6c293849d05c615846f284d90d86141c04e950129e2135402c94e7095e1384367927110561b9c05f82ef06fe03a42fb81bd07023a3433f92dd29ca0474234881f1d433a7c2b48f8e903f145c4478895100a207c75085691d0e3a547838e8a9d433bb4754817902993a3675084790a2e223c44a8805103e3a342b4816f029a048c7684e8d9d123a5c7468f07834a04140bc82009d433e442b48ea090571a6c29386c310560c2c373482b85321a6c293849d1bca136425786c309c21b3c415867f1f0e3ddc798847306fa0adc78e8f070a2e097c30a8211045620a4449482b8d36149c24e8de509b212bc27086cf0c1a183c3058f851eea3cbc231847304ee0df4a7d808d076a3c6c782834b04be0844114882b112a145aa80c49d0a4e1b0c0848506a9e3149c24e86c30a0e1a6c293849d05c615846f284d90d8653bc3734dc38a8e14fc6e154ef84ee53ba171c5270d861a6c17186e6993b53c464e87351ba153c63938729190550a62f5886390c6202a9b4d3cf0b1537d639794289bcf1c4461dc71d0b150b8e293849d0d864da43e0849d0d36149c3618df51876141c1718de727260e0410b4de7870223c438a821685c709dca7582ef01920c2c24e84011bca135426c85cb013a0adc0748621081a379c35a92f9123220fc60782e324e6194c66f872325f949ce13f82e29bcf30f46fb8b311bba379c6718723032e1a2c9cf4df5893a1dfc3d8850705de085c6f284d9013a10640744de588fe49ca10bc27700b21274a73845d08b602440c0858b0e0e1c7438c821729e2111c26c4c3b84ee0c2c3e080590a4e1a6c24e94e70d8610043df850701920bbca758de525a610740718c3b11e21c549e782870cfd30ee6fc8c3b19c21ad497c827f123220fc1714de58c161c64386837f0b1637d43178de4a9ff230448b54fd842208a2a7dc2b7047d53e638c858aa9ef00fc28d54f587c22b1aa79d4f307b60f7455c54f397c60f9c56954f18cfe141ca77c2ad29d5085e02c860b0c3e19fc38f82170a0e028c9e754ed888e1352a75c2ef021a0c92a74c3eb1571539e023804109b15396306871908c6141c0f6858aa9c70fb4a70c6930f1949463c1834124a1537e0c48148a9bb1c241ea54c186825302a6dc34907a9536608880c6a9af042c07754d58ff2200aa69c109018d534635e87aca99f074c81954cd84ca4cb2a65c7230f1553261f694c78e5a4fd2a49c68d292553163f387faa987021419654c1881652fe14783d6a97b124c25d54bb82721572a5cc7450f5152de348878c8b6b195c2da546f84f651ba9f8c3ad27e1488613f9220a96b1d14a4554ad91761f4c9a1891b295952ce0428142a96309e41ea54af88121ea2a56c4070f561ea432c86f50799529e20494a6a9571bd43d654a987be239aa53c6bd0f554fc619c93f0a94b1cb43c554a38e8e23b2a50c34304a9527e201827f11e552763298788a9370a141664305850a0c12a4cc2850cfd525e0cc83ca97fb1a445fe54958a8216daa49c4350c2d524611d8376a91f0cec9e89298a91b4bfc33f548b8f0e4b143d45489a7a20f52a43c73f24a9521632d85b4a907027401b54818e5e1cb4640547f8d7a3132a07c72f281d49ae1f2926b116551f62ca8572a8f716542ab54798d260fb415254778e5e48c496f54758476187a5fec69317f951ce19d83d2a8e30fac397878aa8df033c35f82e2a20f06fc0e19106a8db193c3c3546b8e461cb46e554698fbe240aa33c6f911b54cbe99781fea8cb1f6c3f74cf18cfa0b3262ccc5919360f746784c5987d60f9462c546383220f1aa30c33b06e50b06160867ea81314fca04545f847651763518624a8b71a8422354598ca21e1aa2bc3330795515613e83c8a8a71b2c33f54518b260e843b1544f8a7e155a1a6c899118223b42ac834d0ec54d6e23d826b0a374d6c28d544d8fa6246c3d4544b8e8a1c8ca1c5449922a1f3c3c354478d1651163958786a887028c078544185124a62a1fc09f24e150f62a0942ea69312849a4543b8852110aa1cd2310b6a194432b8787258a1e92a17c72d122648c42da8915285d50de91d87a8a86b219444754338f0e19343d25431a43e16d4a17c6570f4950b69628788a857086411e542982720fac2ae94278f12509644e890ca847109422f54218f124cfc1e3541f886a155c25a8883113550760c8939ea8371c942a385952801506634592eea82f21ac21c5415921a1e1aa09c3610289504697585b4a81f0fac3c4540d8e5a4f72a05c43710e201caa04c5950ae1501e350844124a950164758914a8070a3c18453eb8d3e4faaa00c43525654ffe3e788f88f1f123c3c753fd8fb220cc1234845908a1f629fdc28f07a14fe694d814486271f644228312a5674acc91153f7a55e1e229fac6930f11244e97587cf12254fce3e387eca7e31ce41b953ef82a24fb640087cca7d71cec92a53e98a4a4f9e24e8500a7cb155c9f1c89d11954f763488786a73f09fc9cf53658d224d949edd2af0f0d4ed625385cd0b8d) (q (ReplayFast.packedGroup 6 0x2c2caf38d8c9417282c2fe8c98ac2705fc0f4820ea43701f490d4e759cea15547b24d73964637040cb8cd4993332643cd87bd0f7e35cc7ca55e3830a05226b9c7612bc535be6b98d6f0c5e35b2b08c16f0ad2583e0a7960da712166aae4c5652b91282e5058c98ac0f18b46a955d58c16349c690862f1a4532663cd8f44968f18cc31c8b3c94170fd414c826b2c1a581c0bb8c990ec21efc5a3879b2baa0afc15c960f1cd239b473f803d0bf239f423d86d7141657c2b07d5ef1e123cd42fc83551f161b5c6354c998f7e1ef4af14c95992a323c3168c98ac1b0fd43cd87bd0f7e578ca6f95ee969f2d1c5a747e383461f8ab05cae115ca10d457547e381fa025c0df80b10fc60802b04c81710020532b03c79b1dd158162428926aba3182c30795d0ac07498c423560180560302affc4f908c157f630a8ee0968f2d1cafdc63315d957e6952950eabef05ac0a755f590da201aaf9c051009a3a72af8c103062936d63058db50c5e36caa7cc70d29f157be7ca87611e892d1e3058b470c5e2cfaaf6c0dd0a0d57ae32f85baabd33b842aa8ee6abcf04e421a8e76924f182c30684469247248c4938090abcb13142428444969f182c5a4cb41169e18b45a455e38c16354c6a5862d1ab157860c38148963b182c5908b1f0c5a2c72aefc91510b20f1aaeece3b035a3a02aedc60b0c1a57662438446abaf3ba4aeace3b03463b2aadec7db2b7921164228310aba7063c048827704ea0b2aae8c2750481573e7c18f970ad63aa290dc087022e044490d55cd8e761e7aae5c6af0e8a4b32a3ac73f28e91f763ee859aab9311e42718451286a1462ae3d2a52b7657163519254ab87060c2bf84830b5d57062128446ab7f129c28345858b06161438f55bd9036081a1c5d297071556ee10a823cab73044c93855b79d7238ac0d381a31ce23b6c0c28144ab6b1aa416755b38ece1db438f55b180aa014c0fb55aba5ce56aaad7d5a907a956b625085cb0b8956aead483d6a5cf1c7497355a98cfa0a4c14a8900a85f15042ed942eab4f1d4c1cc55a58fa6246c96c55a3a85a1e92ad0c17f02c9567e95785baab3b1e1c95792d0a82b1f4c34294148c77099431d559b8d8e485a973c5c9095a4b9aaccc5490b0d49b63a6926ca6f31f6c9bc52478ea6491aacbc6a30599491e3c19246ab2b129c280559386721d641cc558d85125632ac8c0ff062202c49b58840ab1f4b3432c83c4ab1b100491e558b8ec2155aac4c8d7106d1f8646d87e0a9ff53fc9665587919222daac2c4bb2b0722144655581889e4b642f08919111213baabfc77f0eae54aa998c5252661511634294450d0a1e343c3947107da1c846008bd92afe08ec609557faaae304aabed21f259955ee3878772aaf31d4c1d69294aaef1cbc1ef8788a8eb1a8ca3a548f8f06523aabac72d0f0d55ce20c8164aae300c4015815726d155be94d955a825704b4095871eaadb0274084927101825444074956b893a1b2caa0556990fa1fd2ab3c1830afe0592ab2c5552ac7047c09f55618cc619c426c44df89be19a426b44c389a6130c33f5391820a4e4428c555f868e0a4c1ea555d82760e8c42987fcaab706140a155598c520922aabc6a30c3d5556082881b111e080428c81bd09c25442aa9c6290492115c43e8834a4ff111c22186a124fd5546400882d029a091c0de82d301d1553e01c81010f995536335867d09b5552e09081a1027955261b48144aa8f1cfc312554590fa202a9b0c555084210da284c0850181140e281850890e3014402691128c77013c01e821126c2092441688210f9a18ec11547e9886e21c43f454c38116530a9dbc6c7276d550e331867109b555063549498aa7f18b46f55361807a18d43169360aa7b04940a1553b88e21f6aa9cc33929e154de334867d059112fe353873d0f3d0e7625f84cd0cfd0e561ce8711072954d60ba811f0ad60542a99c06700d21d841d25531874a18bc116552f945e176c524552d89f203b2a95c3390e3d54a609d801101610e1e1c3837b0e3d0e2e1c5871eaa4f1d642c55525898a110aa91c121034e04f2a90c22d2a3f092c4168820aa3b20040a8551b8d4619fc158861eaa3310942215517868a00daa8acdbd0fdd544e419824caa23027408480ea8f4f487c93187a6aa1f1c6c386839aaa1b1deca8588db10ba24643d3550b8de21beca84d2cd2a0f48ec1e25505813e04540605503894e172292ed3cf26d2161c0af925caa0309cc12054f784ea08faa78c753072d53be9968073100e21f40a8801708a1539e23c8105271d539604e9270842f149c361869b042e1b9a746c5490b1520ae2eb9258903f175ca2542e38c9a4b3210bc6c30a4e1274283881f0d360b8c33f94ef09b21b0c293849d0a0e0434280869b0702085c6f242e38f821b0c293849d0a0e1a6c40f8f1d03da07ac07181bd04ee53ac28082e3095e1384367867b0e161c542c58de51056136405f8e8d1a614f9e091814ca05f03e407b91649f23061c1b383b49eef026c0694f1b820a03ec8174dbd900a053245fc2610629147601d803f007a426228bc51700d6147240fc2e3103e1f046a9481f8d9e138425785270d861a6c373837d05c622fc9dc81eb03da127428094e700a6183c38680e326d23794a7284691b7a09dca7584d90572106496e811d037a207a6decf851e363b9c7518f75009e) (ReplayFast.packedGroup 6 0x14443cf8677059a54fc3df8b4eaa7f0d446d9cebb034638b2647c04500820b3a18ac469011a022464a80b90d4e1c14288879f0cee0a64731928f2c6205dc64782cd2a7e58cc0d28eb51d8609ac081803f1b66132ca9e8ec7062a3a1ab19c17708d20224041807b1e4e3d341358103007e58cc06092dd099604947aa8e95062b1b5c0268314ac6702346da4c8f8a223254731928f011a02e435387050f3e1c6c1a88ebb034638b415b837102910d46b18928f0e36182c30687050362069470e82b71b4e0dc47588ec329be0d4430a8ec90ec2323ab18cf3b034a3adab17c0fd2c2f025c05855f1abe2099c79381a51d6957c60bb9617034a3c9caf88f4cac2f05dc75a8ec32be300fcaf855018c16183ca804c95992a1a9c38285110bde1e7aaeac10701f2395a64ac6a70e0a14443cf860b0c1a32542e884489bdf37bc1b9553f8cee182c3068da7059937bea9e83989bc7182c6f7953f1bc554f60be953c992b02e435387050a221e7caea87bf0bee3b9c38d860b0c1e1c1464a8371046a53ec2fb9616ac5b06ac7564c958c16183c64a85f71db23b741a983511cce3b4cb128240ac57106c3da4c958bee3b643058761192958a60bf950eac4f589c73983511cd1589e1a983551df1575605c86a70e0a14443cf866d0cee0b342fb8ed91dce3b84b1386e70c165752b13ced91dce182cb1395d58ec2132caea8d05086a352ab13ced91dce3b5c77286d70ec23562b12c08b046a0522b11c4cb01815876305860d1b4d586e132825f1de1586601f803d1df9585623d84771ee554a609c90c0a51f4a3c0d781a51cc94a3e73981a11d7502e635385110e0a1e7c2fb87bf0171495e305860d08913d4607e81051c693c363fc95289cc7182c63ecaeb15e22bfe3178aec81cb2bfc3178afc81731a9c38285110f3e174435387050a221e7c33b80b9059e0394164827718fa061c0898db29b6b00ac0a14da7899e112263ec71b0c16183438283771e620ed40c7818118fa133c2224c7d8e1a1c642c6860b18fa369c73c8e631cee39fc734856b0c2a37a46f186331bc1369e38c870d0b1a369c7a88e951e9a3d642b585551b6a36da63ec7190e0a1c342c6871b06ee3b747338ee31da63a2caf48ee70ad60d5c63e40b98d4e1c14288879f0be657441b485112c2a02e2776c10d05de0cb272fc1af251d02e635386770a220b34ae8836901ca1c143cf860b0c1a17442f784490a3a3bb4ae8836909163c3413a80450756024408496191cbe495c0bc80b8ac3319b430782552bcf0df41824eed804a01d40604e5f8cda19d42808eec817319b433a85012ba20da41a58275008a1c6438d83ab012203cc08480b925ba047409783832c4237ac72f8eedabce3a1272fc03b265a1fec09d813f0aaa56f228ec70d0e32161c33686750a02399c7728ee31dce57a428e8eec81cb1a9c38285110f3e19dc2f980e51cbe0b2473ac3692ba1397e35385110e0a1e7c2f980e5030e19dc13b83b506d20b3c08985d11b6758040a14a0b882e1ed2072c70d0e321834072846108ce120c50586a70cee1444b0d82cd0c1a0394230847f090611a404484670e1a19b438c961d2c3e5884b0c8deb0ac236cc73395e92ba936ce6d98e5f020a39d47398e65034a2d3ab10c04f0096392a73ac03b02e21f743ed85551cea206c76195bd03860802b0fc09d01d958761818301082a5442b0dc60d01ca118438285110e363cc41bb9615856e5852b0cc37f0b15282e1c1858a81cb1a9c38285110f3e19b433a8a0b04ee1744283810d065a03940609615ac2a585e76e8e1f1d5a06ac5a75615969e574e4748e73251f06c470c4a0b8d4e1c14288879f0cee282c16652579b4e3d62786d28f08f636ca6f5c26904be3c326d9cf551cfa369e0d78b4e941719b433a8507021202742e880c08a2319b433a86770c16183435383f5141614446d9818f0f361dc43df85f91e62486c1da80790102095c13b82712ba657846d384610a0e111c04e84d50181369e7cd86750cda1404af38f81169e3cd42388deb1dca1b5c6d34deb80a200ec0b88deb02064cb408f81cb0ade201c0a74da789c600ec6d38ed51e1a05c492b55e79cfa39b473586d71cf2369e27186291b4d56f677081a11d8553b60d0812127054a1e44184b8a437021c04283b49cbf39fc76481a1169d36ce2888a0b07ea1c3438c860d0f361ef43df8db31e62118c72f858a9e63023404783b49cbf052c72f8ee89e5f1b5c79a4e5f969e37ae7658ea50342499c7404db38a221e6c3de87bf1f2a1c3438c85871b663ba47c08f9b0aca3b2c6f481c5177618cc5dc4db38f7a1efc288879b1f2a2d3c6d98ee89bd3182c6ef8deb0c7237a26d9c1bd14160fd43cd85112ba205e4aeb8f091f0211f415c803d04ca014479a81032b7932663198d468a23282c1fa866d0cea1c6430686a70316486c2ff820f0bfa1e6c3de87bf076a23c4047827704e2118c28085111f0a3e5c7978f311efe1b5c2718da68a23062c1da860d011e486c33a860b29da19b433a860d03160ed404784630a02083cae892872bc23e2c64c85111f02147627185651b0d1446305860d089214747428f831e1605d402885110ad63aa40f38e5f09ca342a288c4791ad231f46d98d87044a14443ee4c99abce32647bd85551d09326627185651931579e73c85551ee132663058c771ace)))) (q (q (ReplayFast.packedGroup 6 0x57fcb6580b723765ac48b1904101ee5a8c02580330056427cb53848300ca4704b7284772a4a46e2b72c03b265d5b2627691c2816f02dc2fc91bcad4f06b47f391c12ceb0454b1151b78396470a3b5c76b0eca04aa05bc05100ca11c4b58909f00765b2c8b18105265a1feca9d87e5006646dc04680850306063c87b91b32d4e46e4b3a96e5016d59d60d69674816f5b2c8b181052d62427c08e8031006604ec1a58355233608f414c80b72ceb3f9cb3a91c0ad4f427c01d805108e20194b5881050fae21ac01584212d4e5b2421c51b7a13e00ec028847100ca5ac4b659163020a1f5c435932d0ff604740158031236e59ec24391b908425a9c21c86110c2a466c120834b2262068409d56c980a2019423896b1213e00ec082932d0ff61f34400811d0062184430a919b04820d2cb64813aa36f0194b58909f00765b2c8b181052a76206c04496e9236e43dab74d6cb22c65ac484f96d904115b9e7f388e5208206f4ab656e5895e110ab58d09f02e205d4b6991628ed33c9c79484830afe1604b5885ae8b031da42c056e38706469a2c0c5810b5d5b8626791c0aa0b0454265950511fd5b7e2aa96a1099e46e2b6ec1a122615b6e032811d05a34cb4403814c858f0b1c33582d0adb3009c89881a1034e458c7f3817f2cc55b5e01d806500563c9c7949131034e3f9c56c80c1208212bc07d940aadab1554b69d6cb237d5b4608281a102e204742aa92a1a5425b3e0e291c2ad9b118c2b08150ad9306b47f3968502995b0e08091bc819715ac0b4804d0076019408e802b006210842aa96c32aca0d2c1208611087621a443588731002032c3eb56c38ad60134032811d00561fdc3fd887310024cb4065c4512cb603cc27080cb037a5aa2b5cc56f23850196032826b2365549e9e79526abeb155421095352bea10eab56c2b1098603029a9d22d0a3d46de1048207035a5a147f3461ba6a6081a032c06504ca466a038c1a72d35019603283852d7101967948f27068a019438f803104ae0d7c12087372d5a43dc036811d256246fcb5e803104ae090430d91b9101622bcb5690f700e201b47d0909f0aaa470c2b4859a80cb097c8d3837d236e5ab487b806d04ae047401887070252153484f913103aa053440187f900ca46fcb6196c9069604ec0d091632d9717c48e056c9847a571412056c3831e121c3b885ae80cb01b4b5690f7023a053440187f9005601941a59565027646e40d091632d8e4702032c06d2d5a43dc08e814d1002205c401936b00d2095c0158031047a090414c86a324aa4704032916303420802032d6c700ca5b0ab63c1a72d875b0c7f356c59fce4704b61c1112d83133c06056bfad6a3f9ab5ec1512d7715a48e156b984be469ab5bc027003e12149b156b5895e5ace08880c0ad631dbc09556af822249c2b56c25f04d65aae8d3838323655aa60759040ad4f12bc25996a581823f9ab51c1c122615a862aa844323715a7e212847f08855a7608084b301655a6e04b80b2ad331d54b2f569788da11429c2c16b037e4e140a7569582da09ac0a683a72d27214c4045691812a03d4069568f82560592b46c37f236d5a2e0ff884f074d5a261c483910e3d5a1e40c8208ad0b3c9c79481bd038e55b48205683813a042406056818ade1142b3fc12503da0592b3ec38106f21c7a4c0c1c5226125fe4c0897f012154ee028953aacf7007c0138090804b0074012809086d74a6c0a1435f86d60d7c38f567988da138c28c4f0da6d63c32b3bc14525264a6ab3ac4cf088559ce3a88462a8170144210940aace30d7c120566f8a5a16aaaa5c1712a95027e04f80a10cfd59b616f80d0ab7709b4add566b89ca034ab34c1d31eed0c5601d831495b3079cab64acb95b22b2c1ef8b42accf1084314845295572a9455585db156d59960849270acc701040888090acc313dc27d867eacbf1b1c3da44bf87ea12fab2ec42908910bce27e84ff0cfd0ba617482f30cfd4d86234808910d24d8425780c0acb715ac0a7565982420d5409d5657853e02d2b2ac04f2ca71f64b28c8530745533601e816f009a11f4a664cef82d633bab27c13d2702166ab26c2630745592e01780ecac93095401680e8ac8f0964108822cac8b09d430f564390ee4cb40038450ac83028c17480eca5430804950813cac7f0db43b683b4ac7b0bb412a802d01d958ee01f8475265958e62429524ac6f026c0684fa186da5782474c8e91f4206947d54a9b956e2a7c2028a9a9b6736cc0d881a51c3958d616482cf02260302942d28505d60e62b19c14702860da40c48772ac6318b4576562780a601d4184832c9e77101c5b34e6fac4e3bd479d83571cdd582607b8e5681731ef405c55f18dae3b92a9fc3ad2ba12c762aa8b1c9df354f47454e6382d2047c0a64d858e1a1c6c0f581e7073d32563168d84802b0054114451186ae53f21a8c17902e239fa18ad32d0ff604f205cc0b9192a0c541a885111cc53a56084809d01d133be09181bf2c1207fa288c6a70a22183430587050f3e111c14c928f2c6254f474a81a50be633ba74acec31d0e3ad423b804d2be21b5c2f98ec699df3c9c74a8f552c2a1b5c02695f086a354fc38d86770a220f54306860b0d4e1c143cf8315088e325405c82b706e2398c947963106a2537c75d8ef91e9a3d6430a876119de065c2e68dfcaa7f325405c86a70e0a) (ReplayFast.packedGroup 6 0x7c0c484890121167626291b9007e004c09290f70196458c0b5804d00ca206c40e87db2c7611a48df81892cf5131621b91bd006610f6b1c91c0886f032c8b18013024a43dc8988065023a00ac23d813f1fce10dc01f91b9087a0424b65443d8026032c8b18105024a43dc0b59131037e0474820843d23765454110443d886e00fc8dc803308fe110c21b803f2372047403280132262049487b80cb22c611ec09f96e11fcd10de009847b0196458c082812521ee05ac89881bf009a5b6a18ac4830121088604d966a827f00e4082816b037e0134168413d9eee053c270856108bd032e2fb91c0816f075c8e1401380ca04740158027003e427c01d96b1016e46fc23e80132262032c21e817f027a46f408c96b7012246e4240855523760144a058315095e069cb52413d802610f40bf80b7237e427c09e8555237204fc028804b2376410423f810b2cf504fe015909f226210f405b91bf027a15548dc91c12d8e032c23e96b10076019401987d726d604fc04481112d423f9c257969a827f427c08e802b002644c421e80b7237e04f42aa91b923825b1cb58847d00ca032c01d932d0ff604ec1a587d726d61f34416936d02fe009c00f803101225b0423f8fe72376025c0588299047a466c1aa822123665a3409f904103ce03a416995592dc504fe0ec966a827b10f40658013226202dc8df847d2d62427c01d8065023a00ac0188f271e5204f4b6c81a701123f9c8e096b315b25b0425790412372012c99687d70ff621acb53813e827b004c21e817f019602dc8df847d2d62427c032811d0056009c00f8315027a01440258009001e1fec8dd90410fce21b4085809108fe46e4b4e96bf086d10f60658013226202dc8df847d2d62427c032811d22c6068421e91b90aaa4e0c18a8761009e5aaa21ed131034204749509131034200ec03284c508fe46eca9d881b087913168e09131034200ccb5096df095e3f9c04b80b326d6206421ed6cf0401032e00980b7237e427c01980cb0aaa46e48e0843d22c6041407e91bd1fce1214b6f443d81e600ac0bf96b72d8210f2065c0cb237603cc00980b7237e11f4b58909f023a009c00f84c501225b640c091b30ec21ffc2ce44c58026131404680cb237603cc0099131016e46fc23e96b1213e00ac24291b90842247c7f3936110e646dc22884e102ba03ac82080f7041e458a8dbc0b7237e032c4c0c7ff2375247e07980fd01ea548c8b190410fee079c075887309c211443ffc565238513167938f29237a041408080fb22c63f9c56c9040819703cc00980b7237e427c0158033098a032c0ab815f2cf6120422d91bd01d6247a262c5552372470423f969f2dbe131421ed6c31fcd032e00991312d62427c08e8f271e52032c09e954b2a465b648b18fe715b212044c040cb81e6004c05b91bf08fa5ac4013801f0ffe22bc06591b908fe02440c091b30ec21682065d131016e46fc84f80330196458cb6880f7237a410424084f908bd032e3ff88af0ff621b443c801301e602dc8df847d2d6200ac0bf967b090246f408080fb1fce41049bf96b503ce544421e84e10c72145a009c0b7237e5ac484f811d21ee032c00991b90aaa5aec09e951d0fed004e06590f7016e46fcb58909f023a5aec9c09163002604f43fb8801236e2392009c47d2a6a5aec02680132a4954d6b5d804d0076019408e8485237a04149f74013a38211f401d806500665a84b6f84af098a3f9c8de80fd2a9e54ec99688730fca223c45680b30a42167c009863308a954968e0847d2d760134032811d006646ec23f969f2dbe13147f396a323794e0601596c52a6a46ec23f80cb21ee013405b91bf08fa5ac484f803b00ca047401993812366062cb3d80f302161f5c18a904126d654929c0d1bb08fe11f4032811d00661d842ce96a1270246f426291c0a7030134b51459d827a4e042ce5535819643dc02680b7237e11f4b58909f00ca047401580332bea54d440188010ff204f48e096c11fce553c8de8485098a5a82afac47d0076019408e8033011203cc088810b2a760c547f390410fca5496b508095095e02ca065d0f7009a02dc8df847d2d62427c01d8065023a54948dd856b2dba458c06591b92d7a03cc9f740cb816e46fc23e909f0196466c30a95f4ad7b5af4b73d1bd0bea4702b72c4c901815af601596bd1fce5b2eb6091c0ad7b02dc8df804d08fa5ac4032811d2d475474aa75525a1ee02dc8df847d2d62427c0329525090211fc8de91b90aaa5aecb5156a7887a0d2c30886150482466ab51c04d00763c9c794859b0fba229c08080fb10025b9aa92c0b70056009c00f80312a4e43dca9280b7237e5ac408e96bcaa4b00cc22f804d016e46fc23e96b1213e00ec032802b004e007c403880b265a22bc0798091238615a4a9291bd09f2410407a8fe701825a1626591c0aa4b11f408291630b3e062c3b091b2930346f448fc0fb208102deb58909f0076019408e96cb22c602dc8dd84832a4a46f4082847b123e5b640d690f71fce0134b4282d0923f54948de847b2d96458c08280b72376120cb58909f00760194019898108be1384b5390f7030644c4b3d891f2082012cb5194651eed5a9e01d806523860414b534981820a15fc87b96a72385247e8b18105213e00ec03280dd2386260448f932ead4f01340e5932eaa4b02dc8dd84830066)) (q (ReplayFast.packedGroup 6 0x1e7a7d0cfa106d558962b5812302a1588e04e95110d9603a2a77c0510ad61676a77964300061672afac08f01120cb2ae6c04d02de1f6aab4c23d290e08faaa9c211045554d639b861eaa63023c04486cb2a4b1b0c19653d9821a03b4b2093d8aa470a4417d93d8aa3b1b0c37395158cd2141aa89c5a50b1154162748518a8b709ac0bd87daa8171a7437353818aca167a9bfd22d0a314d8e339867d0a154d8617b867ea5430704b1b52098cc619cc16451c3884e110a8dec10f01d946ee08a96e4a3730cf401b51b78d86127434d867ea36705fc9b151a78d3612749dc919b85d23776086922a9b3f123c25a4d978c1a1c643868587177f12042304ba99b2e2efc5d485d5178d365e6cf8d970bba37726cfc5e30bb2367a898c185041d43deb3481232a290c1e9b6880101a600440a642ff860e19cc17f50418e0e1e7a794c69f2b99260694c873d123f19ac3cf44cd8f02133499c809e8ed31da426a48ad84620872436d45b09b5135e26b84db0d425702435c54f0b8d0f1e1ee83c68ffb1a14abb47e78e46568a3b7d061241e139490447698d5249c426f4581a43e4b621b6c4730842138cb4040cba65a007e456859e8033379428140139e4e3ca4009808f0116007c87b80190ac2032c8df876b0b5d032e00c89810066004c04780190ac2118a05bc6970c3d006600f90f702c200cc009808f0032118c8dd40658afe118a00cc4710196007c87b8125213e44c4009808700560db48d3826d003206840d3916323823f9cb639505237246f4b6a96d68033007c87b8125213e004c1b691a704e246cc136919b06aa032c89880652cb21fdc3fd87fd10e6209c42991c3003201440098087005613842769041016e03aa00cc45708a20064a98436d86da410400980870056014405b80eb01d20b4c27080650c52115c21bd51310f502de065801f21ee049484f803b226201940de81e722c606848e0932f22c6004c043802b020a03f405b91bc86db5b2400f90f700a2032c092909f007601941b6801908a221cc3e680f701f65b9c8b1436d86da18a422b436d803e43dc898809b00a2032c092909f0076004c0438065023a00ac43a88730f8e1f3421080fb01ea46e48de96e51fcd032e00f90f7024a427c89880130116021c047806500563c9c794806f00ce05d40b991bf236609c43b4858104ea469c8dd812b233618a4108876f0b5e15840af91c3019641040ed809b09da034cab48456819703ac07484e105a6554a00fc0130066023c00f856108c6007cb5c91ba803f007c06585ff22c502deb118fe6803f46f400f8169213e05b48d980cb22c60db4898811d016e05521b6c01304ea466c13891a7011e00cc404882906da46e430a96470696578a1b6d5e30886111c1b6813d8d42187a00fc04d0026021c032811d0056007c84f913108f610dc09e87e7029e201c400932d2a9e00f47f392712c4a466a3f3c013010e00ac0de81d32d5104f621b847b22620134009808700ca04740158f271e52138409e91b90fce053c40388010fe24cb4b21954f2cd200f48dd8fe724e20304820919b09fe13f426882b10cfd1f9e05b9130827b10dc0268065023a04f42ce443788f6004c0438065023a00ac7938f29020203ec7f390412ada49c4b4181bd053212bc0a78809100620a44358437234e09b48cd91c12d8246e430a8439003208aa21bc11d1e5203ec82081011fce3c9c00f909f2ada06f40a7880710ee202441488330026021c01592710532022c032843709c24704b6091b90fce46ec27f96ad233653f41a581488fcf1084b4b44378026021c04780650066587c169824d08c210da00fc0cb22c6004c043808f00ca0474019801f0fce040407d8fe720825444b0f81bd05a6053c8e18809100e20cc429887710da469c123801908c246ec3ffc4e32d2d1f9e00f804d0fce201c01d8065265a004c047803308da11848dd401f8076013403287ff003e44c407d904102023f9c03587ff104e21dc06591630026021c08e802b016e053c404885323825b048dc891f10da469a48fc013010e00ac938829909c23c9c794891f23365ab427f96672375247e03282110c2a08aa436c01304e209b48d9919b06aa54ccb6947ff900e1f9e08e81508197032c898459d900e0542065c16b009a04740df95f7100e200440b80cb02d6080a262c211048d10f61ce80c0886f18a48dd413d807e11cc99640cb8026021c032802b03463f9c8e096cb018246e4265803f237a041400fc47b2659004e032811d0066004c092913121ee01340659163037e05ac21b91bd0b3a410407b813d237e1f9c08a8fe70072007c8dd96b92bee201c996846b087a46e200fc0cb22c6004c8988437237a04f48df87e7022a3f9c0d181890ffe1674820812521ee0474013801f006613142b085af2cde117a262c0f7270904f63ff80cb22c6167482080f7086e46f4009812521ee05ac89881bf009a019408e8033098a46ec8e09639237200fc23a963b0f9a201c9b6813c898b032c8b1859d208203dc009812521ee05ac89881bf009a019408e965b100e58ec26291b88fff032c8b1859d208203dc21b91bd0026049487b816b226206fc0268065023a12042448485237646fc8dc965b2c76201a2cec437237a043c2ce8fe72d0a5a0a2cec013024a43dc065916302d644c40df80fd0346167410047e7804e) (q (ReplayFast.packedGroup 6 0x5eae24788daaf53074c831478f8d221afc3c757a78d7e236abd2c1972e9d5dde93193190a82065cbbb57a3848e20c64188806af43023c12a579f889a18aabcecb012d5a2caabcdc21504a95e663aa9598af2f5e5c2fb85f3231d5e5e90885ff23294dbe9b78200af2b048409d5793807600fc2ae48bd8d4218822f5c5eb117a222ab8bc3412e2d5b6e20796daad1b0a24b46572583325c92bafc6052ebd5e4694d8146ad7b0d0cb5e4291894e1712146c291051a00dabc7c50f1b3d5e36253931ca7c74f8c30b578b84a654e2bc4c4350c06124c343888311b61b4425a5787882a4b1abc2c147213d4ca60b181f081b707d40f980db2651560eac194bcaf07181435b88daaf0321841e4577f8a921c7abbec6b711ad5dee98c9714aef34bac42c97778b76197c1e456f58e4e5bd2bbac53f28f55dce32f83caaee31b2c253867eaedf065cb8a576d8966430abb5c42f026215721c0c3811f415da684f97051f5559beb379714aecf068489c57658b76196c4764bc7832e2f1abb1d53d03e55d860d3855caebf1d3c476575dab86140ab5cc33d2d715d6e2a086b304fe1dec34397152e6e1bc437d9752aeb316542ac575784f2236abaac6c72e415d4e3bd88b5117623b49a1865d07995d462438442ae9f150424c85baae6f124cb9b56b9850e5ae2b90c49d2e414d8624e93612e415d3626f847f09ad5d2e0228041058d105e3648417242d12c625886d8a8fb1d24a3e57498a62111a6c0c6870d063602ba3c5252e8b127426d54918e7e5242ba1c6fb11b55d0636186e6ae7f486c93b573d815e1a54153573b811602141925739891e12eab9bd2bd2e295cd68598ff3035a45d286ed169223a075c86e57338d2a236ab98c27706495cbe81890df03c245dab96c1b322e95cae13883b4a097412c88181cf2031412e0e581c720955ca60d4911eae4f0a2419d83ef07a951061f79440ae4b15042ee9723893216f2991c6b126455c862928506ae3f56a497383d4ae3b170c2e2871d0cfa0f52922c73f24895c6e3639308ae330f5c339867d0f6a1c3c2e45717881e0f5c3399308a143428489981a71fd5134626084d10cfd5c2639884352e125c562a0970eae2744e48b781a31fdd5c46464888327c15c3e24985baae1b027c060570b87e64c6ab84d5870c2d5c1e24e931cae0b044c06357038cc619c426a4427884e1122b80c6a52661247e48f83d4a48b1a8492a92450c3d5bfe1198036a46b102c91a56dfa4aa5b7c22156fd88225b12b7dc073112a1462b7cc0892def023410756f58e9216543b156f3a2ce42840d09132ade342a489c81a71fdd5bbe1388254addb19c42e456eb83060592b74c117041d473e8ea90a90aaa473ab73c5410b755b96166968306093816b4f9254920b241433e85c49bef38146d885d51bed5b8e1a383d6adc316bc0c1818f07295b7e047823d0c3d5b6e91e8673242d5b660199646adaf022c138814306e95b56086832eada7039c0fa524584664912b68c8cf0c5547168e490a10aaa4712b67c7450e9a36dab65c69b0d8612749dc85012cca570426c531d8d964c72b64c33b1f8f0a3c20883d68cc3124c33088db268622dc7e35411a4da151c2eb9411122958e62e89638ad8f06040b256c5851e4a62b61c0dd0a055afe0928164ad7b0a34129821ca5d312842e2433f8e3a0cfc97485c8ad77170c2e28551095a00dab5cc22f043949be29a926ea5bf177c0c992dead6f1b0c2834dcf8e4a1cac6e74cd399a62c840cb8dbea78709ec9e1568192061964b4056b58a9223c2b59c2850d3a19fab58c5df03321eac3d486590cae1bcc92453138d3a129c98956ad8a924d22b55c34107a95aa634686831ae15626186827b2b120a9ab53c02d050e58d2a16c3e904f60c3491f93c3107b20f44874539a85a4b3229bc5370a715a96abb933f2951518e19983dd28c51676026859ca9131e0ca4452278eee489aa77c46f29dd59661319650ac4f01e4b13564380a2590aaaec1732ab9546e305951aa9cf05e4a7353d18f064f429e9c05927a548de2499236a45f1dec91755b58e7e56d2a82c4792a09516e23e945aa70311bc9c0544f8e5a513a87bc1d321ed4e160919384ac9b05acb2647e78e8a1f9a09fc123027d55c603f9570ab031aecac0550b8caa542a959c541256550063989400920f00ec483562582de58928d9c055236513360b996588997132c266422181f60882b2bc0ff2cad599e23b966690d712ac435451184b21442b1fc1872c7d1f8e0b587e2ac7b0434b1e556582de5592aacc25f2ab153d61ed94f4a9d30fa4a7444238c0e108ab51c4870b5d596e089965a93030fc44c0567184ea59c2b3fc17d2cfd53f612c94fcac5f068cb175549830e5522a9cc3ad2a7153ee13994faa05f03ec8174f1b820e3c6a5fec68517f923960b488e485d709bc17548c384ee230ab11c1092c45599604e9664ab8311fcae0561f8212587ab50c4192b35517e39f945ea84711fca1144f5890213d2953c47f254d4a2e022928aad2f1b2c0738308a44f181491392f8ad1b103c91e51b9867e46e2adac23b28be133cada564f82ea593aa4dc31b29355a169a1890f0f155a0693183c4acdf21841e5566ba4c21eb2b34c64d0ca654229abc27726ad596e13982b7065d3e860c38fa0ac8f110c09e8446ac8311e408387ccac77045406356398d4a) (ReplayFast.packedGroup 6 0x22ce20388b2a6431e0c99058438e5a610a93cc78124f15cb60d6972cadc70a4cb7157718f025dc2b5bc52b2d6d541607d9504aae301dcab8588f8e9a623aa49c731292561363a5984cb0071a6cc0154998efa5262b38c677261936063428d809b9f1cc46e74219843259c21a6c7290699595601e9654b17b0f741f08be0b17722d445d88ed268619741e545278a4e1402c5cc7bb15dd62de3db87bb1ab562d63dd8d32b1671cecbf358b191325f9ac57c73b315b1a7cbf358ab8d3e5fcac54c0e724c9237624788dcb14f10bc9f558a59a9e18e46ae53238d0e4c8ac51c28506360c0ac50c3e515715ece2128444ae671aecb99548d8d865232b07c16f2c1d145628a84ee896f5ecc25b43c7832e0f1abd5c6912f55627e301868d31231dec35e827f11b519563be8654b02362442ed9810b13b12a428356e5850a5b92b58caf3032e350a459c8b324765ac26edc5e51bb5626e1db83f8b1330a141fb570f832e5c3abb2c1972ec9625e1db83f6b12b178469658938d7631e2c48c6bb0bb61eb2c47c6bb0bc21eb2c46c2850605210e4218310a8df0c34a3758898d424b94c448036ab2f0a24acb4ad58bc22b52c40c8993101622e39f97e6b11310fc26a57e78e4e5f9ac43c3e7310b09ec186973ca72f0f94c218191272d620e3e79459077a1e2ac40c1af2eb161fe0c99714b0fb1a5cb7fc73f2dfd55f6b34853885c7150417146558d965262327d2c5288d0b8e171864f0caa55f43c3580f8bbe064cc0787a4b0f702bc7d5583da992064cc1e57598e4e5d62c34c6850f0d609613b928cada304e486542058942173cc3498248407080c0338204914b5b4445255eb8d0a4e7a1e6d5eb079961e63bd827d2e67123cb9942e38eea23ac476891512120b8ac3bc745264961d646f9873a4c249b2a47c73d07e2523ac38c6af24d952163bc87a5122e521448a586f8b2a17648ad56cb8a4e5b2aba1c3e104fa1a24ba1586da476572abf3c53f2fcd20e641c82a8b0d7102496658258d4a6092aefc6bb0322101c2f395df0f59580e199827d044e0f2cb01835cb0d31c1c2e358678b2a14fc39388992f66156ac32c3330e8a542620286bd04fe5422a1bc40724961794a1b58638a924942c30c191080e577c966585f8d7a177c971585d880a5d6abd3c6bf091e235a42dc4992f4d0d6e2a081390e4e0ccc0cb83dd06b616ec32f865b10b60f2ac2dc673059913ae35e87e689371a5c92a44978d3a0b2a1dfc6b50c0a101446783bf066e0cd446d849b092e13ac3e3984d105e097c12358598e3a545c25585c8b0af242444c855885c70b8c3c3585583a206d2c29d2352ad60ffac28c6bb0bce1e92c27c69d05995df6302977cb09b1ad4315584b83a24cf2a2cd2eb0f9e5164b735849880a6072c23c0cf202161169cb878a8ebf1cfcc17837486b70ccc39388b511761f4c44c8849268615641ad83cb0ebe1974433584387ca1e2ac20c3e3298d5a161ef9684b07f0ccca349576b07b4abca4a583b8d06236aa4bd263292d58f6137963cb073100cb52432984de0ca2910c4032441545e1a19516884f109cb2e85c8adff5fccb7f5837913224249ee5835834242c2c19c04500860ddac18c6bb091e5432babc7550f695afe0be96bea44f1ad491353e191062324301868d2eae4f82971d2e32445551e3519546b05f08e41198254a4bf105492f582d866e0cd43e28821045160ae0cc85df295a16dac14c2850d3a0c6cb7258278bb64e9ac12c5cf0f3d521647692eb2909608e36185270dcd1bfe3bb86feb043175ca1e581f81ce4ee2c0ec6bd2599606e1368254b0331abc3428538aafb55f44815817882a4a52c0ac7810d8a49e2c09c79b2135604693092d0ab1f4b0c31546ffaa161bfc4769343122e563aa85c65d2a15603e9309494ae4b0664a569724ad0b5a1447353218d8a4c82c06c5df28795ace36296b2b017162c2c4854b08c16026b0f81f0afa709bc192428d8b16162438a87190a9a152c02c828ca493065c92457cb90b25f2ab8cd7d307ad104e2099718b00f033c2f19060851b0a3433f58058d36149cba2547b885e51eac01c527093a1362bfec14b2ff9600620c9216afff0664b8a57fd87424a52bfdc3711f420dda7e0c1b31f815fe6217945eab6b0a24ada54998d4e02e4a4c444b890e112a46ec8dd1b3d5fde3aa962aafeb1cec34f8624afe7011c0228624adff5bfc30f57f1821648aab15c6c92c5550062a09400afdf087c1ae57598a7e5d62a3ec53f28f95fb610a82caafd7181435b849911b55fa60b0854d025d562e21a958aa9471814a51524f8d2e1b9c927861eafcf1654bd98556aed71d649b355478476551cbb59490afcb1c5438c91b6afc71d649e857e180b24f3c2c2812eafbf060499b57dd813e0312bb0c90326325c542a089091132242c44197612979521e34b9486ae93136cba484dcafb719d438f57d9881a56aabebc47d01955f56986930b2fa70a241ff5743ae860f2a19fc33d067d5f460cb85baaf9f46e438f57cd8e5a1dd429f975eaf97197437d83c4af9306640c88b3aaf8f16943a88e8caf8b45dcbe1c5f723dd5f062b388ecaf7f54f4abc57bd8ea61ce41d68772af770f5c91e833b07fd55ee383957aaf73069c7ee57b7886a367abdac13913815ece2179254af6311d406557078a4a5c1abd7c7090e221dcabd6c6a12a69))))) (q (q (q (ReplayFast.packedGroup 6 0xee439e8cdb092218e46ad44958536165429f857289231cf466d8b91142e284c1ec829b16be1d141dc834b0e422bcc24a8d071a9a306c248985f2b0634dc6a192411a31353621a868d0d3a1c1438196b306360a142469537059a087c0549585292512565c887070e0a1c0c24a98152ad6350c9178d18892b2e442038c1b04fe12549a48d4299b70a6c3a283b90e421a2c1f2948b080e2a825f2c6a909a92d7e39e8d290772511c481921f267a348a59fd33d1aa52cb63a68b2c91274b143d5473988060f2214dc7392d920a6c6b046498bba567214dc29b0c92224c5af873f0e725b2c68b48939a9a4c841dc941919b5192614d97530772336c3458b5f0e721c143248d17167e1004a208cb1080a3064c0a8892967f1ce43248d170772336c345988f1a6a5ab4449d2ef1a81192639c83b919b61a2c5af87210e0e1c1438186c32ad64bdc5788c19196210149cf8197167d0c2e24986bb304e4f8445b429b8e72349c1dc8cdb17ca1ce46828cdb16be0ee439c829b06162324a49821f086a220c34587750c06345c5fb86bb091e1a74bd584bb112609e4054962f18310c2e1dc8cdb107e1a2c3ba8b5f0e721c14361852b17ee1a74a05830b06363064449848d0c91224e35e86032e664f82324c6bd2502141c65880c9080a49ca14dccdb11920ee4a498265086a220c345877516be1b3c30187390e0e0a6cc10982d1106236c25a84bb0d6a11ec08086491126147ac16c48d092617246a0573387de6244658429b9106123c14d9732b043197c14d52ab886a1a2ca5e97610f1206ac0d99715255652fabfec40707915d4e48a87cf0772511c66d4ba58bb62e92b92c0af1ff513f633e84fd0611237621a88dc90b709fc42d56c98f762d7aaced3f7274d52beba985bc91e754f484a488185120fbc95d44958322177ca4a88bb0fa64d0c48d88f30dea52ba248c6bd0eee180c3a6853f0bca52bc4408919122e2324c4f88ed2926125424882653059560e24785e7313e2464a5354bf8a8210d42ae54ab8e0e1c042c8549d8a565e32a28c7770d76123c46d885d123252ac1e253fb886a560ca4948a5829609144528576a6a30f940c885390dea5082990c7391a8132e634184351972503293cd4a7171d16ce3a69820879b1014c4892cd0f561bd42d983cca45f176cb924e098d5e1eaa6a6c707269133b62a0959c99b71ce439e8d5e99734b5cbc74b5f8e72356439c8b5f1aa52f96485944696bf18b41dc4b3fa692350259ec8590f9e52741e443b98e721cfc1dc8d4a95fb4c64931922e87731cfc1dc8d2094035e342f985c090cf5c54957940c8773219c1dc8afd1a9a1cfc39e87211a8e24446558a010f0e5c9c9a84a018c0a27fc50086bd0e8a1dd44858903243e4b34200840928822e245f893512fb209ec46d8d3b092612643198cff1a225b2c6a449118d7a09fc20283e51222610a57ecafd24f12cce028804f30992bf639f8d470f7618cc6a443b98e7e304c20b83b924f12aee34d9320877363cc1dc84011a9a1cfc2058aeb157632b4c2183e51206487cbbb8cda95774be448a87cf308632aa1dcd8f31a9a1cfc390870907722d7c55d8afd27f60f643c58903243e4be46a34afd8e421c1467592fd0d0a1a443498ced19721b145f24abb9a9a1cfc5af8cdb122a1f3cc209843281a1c1459e8afd16662aecc0a8633167d2cf639f8b3c99b71d1439095cb25f24b347048dfb0cb21aec6d084a70a564c745e4939716792d7e3a28d4d0e7e1c84a1e85db05c6177c2eb8b5f3106245497c98f096bf1d146a6943d0bbe1cfc3908cdb17922de497e94410d262d7a66dc7451a9a50f42eb85db0e7e1c843848cdb25fa1a447e38cb92e0e330a66dc73f31de36821dcc3b92ff9219e39f8aea877363cc6a6873f0e120ee443393fb07b25b243a287210f16240c90f98511711219e35a8d4d0e7e219c5c484071955219e6558745285e1c8438487071a764d245758cff30860f9434889090fce23042f08d2f07834b1ca2888f087731cfc68898f30e7e1c1c1dc95031a750ee638494bf0e8a3534a1e85d70bbe1cfc1dc8b79319a336a1dcc7451a9a50f42ef85410c0a1dd439f87210772242448198f529464c641e0971519fe5c1c3198bca877315043ba87870f1619441dc83bb10ce1f4cb7358f58a5615043ba89091206528c98c83c12dce123498e8b88b1e71cfc60952798e7e353a5f2cce524f22f92c78cda1179263bec668ddeaffb1cfc6a345738e421c0445188c10ae65ff43b158ed8d76176c3d2566b8bae59ac46f58df8932637a6a6c73d0e7e3532c75c6b10d6630ba6e5cd410c7234ea6e3cdc51b9618bc6e358e99a4218e46934e0d8c6618b4706429b853612eaac3d2232b0e524ac73c6c70a01639628098e38906118ac70c7510ee54f6e13483128de71a4437986e927b64d2a98ac5e72629637e35d9410b1bb1abca0858a9894e62a291bc695015e48dac6dc74d264963663a98772b1af039c98e92650a52118a9b2c5d726c963563a287a4b1a71eac4898914b1a3086c1cd58cfa58a5032c66c0e724bd632e10f92cab193143c2ee9156b18f116c28157ef82725fbac62c5492769549604a80d09bbb04346ee952501dd630e243804700a604349ab58c183ae43f298bd3170189514e1479452a5a3151c2ea92d0ac5f0c6c165537ba6f658bac5fc49311b5) (ReplayFast.packedGroup 6 0x9f420296818d7a1ba2a6ec6a707e60a24a6e879eacd31a4c1f68788ac5f0704827558b8a8e5c8aac1c48108c51eb63a685e50f5955f63778788a5831d3c9605537801a1e0433a84ad2f9d541e3c097db0b91536e29f874d0dfd31362a785510cd23132a2bc3dd032e515aa4fc5dd0b71526e301983aa917043419652ad90ae0f2a39cc27f0e711ba695686e90dde541a374d2cd0dd24ab2a27c6850f11513639a97eea8730f8c349827d10be24340cb87890dde0f2aa0ec68d0e561e22a04c6852d494ffe04f80bea5831adc96053e18f32187a9cfc5470bae1d34a1c532b8e6a04e41ae5321a9b6051a940c691281d49cea2685b89bdb1e04bbf48cdb09a23342794dabacd255f4b40878899db0034022804306e9314600697fa989b12b4b7f4c2384da5b5a427c3e52eed16f62b8932b08a655140a64527893a149a1dcc6390c5e354214dc77b0b790036006829b0f760ee442786391aa12cd6656827f18292176b7687b48b7b17740cc849910b6217445b949f0dfa16f2499c69d29351906217863f8d3614cc25085cb09a916661f28af4801b0ee414d862f001a355a2b9c403283912462ea8cec87831d24a044335821a0bb4be9400d801a0cd438393490ae5003638383352a061c8414d87452b064a041dc8435281a242444c88c10b32242c46494930c8218fc44186390d16124419a87070782179c1a5800d091a1722006c03d097612d4080851f111e20949c7800d045202bc49945998b321d8c0b9855e8e7b07f405681b687830f043839503066913f64e389a3122224b21e0c4fd0e7a0ee414d84912b060cd43839349166a0f043178d128ae7213c68043c18e7a15cc14d83b90d761d141e09446966b2cd461185e10c5e34c2611cd0d079a33da59acd190bc234da1e0c9091206230490f92cd08020f0227ec84f17150cd6248829b07720cd49f085df0c5e2e2a1e6c595066d0cd61dc829b066a18bc69e4335866a0a6c94083b918a21d14a23890911820f3420a83c0879b0ee4301868b0536560c2a094471216240c98c921f24c60f3459a84fd0c7218bc6264b358772180c34595830a82511c48589032632487c93183cd0922176c60544fd85360ee4a2389091132560c3908707283223c42ab842f086a18bc611869b2a6d0cd6248833509fa2cd42ed8d0c879b1af41e64b35866a34b427ec4910bae17846874337886a5034a12944e866b0cd407383370a564c7428180590952129407386cb082a13f41298463010600dc327c15d03ed0cde14d83b927fe0a6c24883b90bae18e469f433585364a04628958309220ee432785d7066a0cdc31c8c42866f244431c8b34866b0a6cac1853f0b2a4a041dc868b18a21d143bb860306961c84361852b1b561af413f8405259a246448b883f3122228c46088ed091a5bd419b83350a02141c320844d0192038c06e857505ca49cc0b69551109649ea6d5c4910bae3042327c29b25023144ac183b90c9e1014607464f8c9e30dc4888b288c9f193ca2386570d7a240c98c96e7032e2b0a628c73d273e350c427939f0922176c39e8dab1bda213c990939f0e7a63346284ded909e4e7c24885d70e7a37b29cfd39f109e32b29cfc29b2642560c248874507721c849cf948b2dfa10441ec93ab12122264460962f0bc214fcb7a8d0f2b165c1c67e548ba64230449cfc3b92b061c84a23890b1106522c9cf92ab15814e7e39f84910bb60a6c1dc948b0c72305c604939f1815522e3848fc6a73f5c9cb655321a6420a6c940958309220ee439f8721273e16542eb85e10a7e343c2069441288e242444c85570c7210d469f96cb19f94e7e940939f05360ee4ac194471212230448588830d7a193c20094410922176c3a2873f0e425adc5738d0d255633ecb6593ff8c7234ca9cfc29b25020ee4a2386bd0e8a242448188c1243e4b34200962ea6431cf4659932109220a6c3a283b91952175c653944727fe0f02990c6bd05360ee4200948b0c9f1d1432792cc96bf1af4c3544958d861402248c3b9053612445af9281092a1d1499086bb0d7a342cb838c0c9577127455d449589222d7c14d874525025b243d484010f4a1af435d943d07724e7c38393490536230424a83c11b165c1c61b5733829a5946b288808ad930ee43279280ad6f10341e0562f9a5a0f0639087090e0e0f02a18d3192861561693098ecaa6f17bc9984b5f8e7a2d7c2b9c3b90ae60a6aa0cc59311e12d7ea0c829b07721a2c2488b5f2a6e1f9c1ec930aaa6f1aec35e953696bf0ee414d958316be12443a29585082a3404a0689091206125490f87a51a621aecc668d12ab0b560cac28c0919422444570558587720a6c5af8745281a240c90f87a50d7a3052ac1c84f1a4554de38487071f8e540c6054d4da67a3552248c3b9053612446a6548b8e7a32ca5afc64f2679124614d83b90d1612445af87450e4250644278cad15da511ca45890b1212240c2008883092a487ca208d310f4a2fccb568657266a3402a0ccb5f05361d14a1e93e1909e34f29cfc909288d4c8632787a489230a6c3a283b909224a0434593ab0fce240c35a921f0f52101c5c5528185360ee46a6c62f1a9948be38387010b0d353639e8d54909f0a6c31783b88747213c1d14cdb894e5ada50bc48f313d12462488a1707c6628250bc73d09222fe41f08af28ae718bc6aa44918536)) (q (ReplayFast.packedGroup 6 0xb6c72980530a220104084809d006e640c0744511864a093478980951e56096c0279615007638c4288937a86273dcc36b961506254ff612d804f05b21b5c1894819821649da288c60b0c1e0a6414f94f71df9025604a8ee1064b17dc7bc40959032394c1928e31012a0544411824d1e260b7c027961526d600ec0b8990b035a3bf412c87db103608040e68f65322e0dfc74d43259032394c13b81511046093478982df009e585401d866d0cee182c30794fb02263bf412c85110572230c1928ec305a60c2404d93fd1dc205c40e087db0fde03429fec18b041e10443df83fa8a23183c30594fb1dfa20641268f1302a2208c3fc866d0cee3d341ab851105323b0c09081a9027605c40b48ee11d365ddc1bf830890330544411824d1e260b7c3fc80532a023bf440c8ee102e24ff4020809d25ba0474c868f4d06ae06bc09d53fd80760934789815110460b7ca808efd04b2585402788191dc205c49fe829926f54ff677e8259021a09dc19282d327f9540613b815126d6182c30795d1047e53ec1b282991c623d340d996171d852066126818b1b0a5ba216fcf730c16183c08380fb02023cac7298e31321a53ecc878f4d1dfa0a64288424dac2a3dcc13892f1049a041c07d8f2b05da394a126c24d07063a6c08f81692c5200ecc8d93ee849b09c497882d306fa3d941c18e9b0c16183c12688070fe209a479582ed1ca6077ca928e3129f6099477e415190060544126c38306fa3a6c7b28e6303c63dea0a8cf13009e20bc40c803b0e1a19b430586650c1e054402a837f03021ed4c1698f904be09343148f7105be091c1088efd008a54fcae88275047e0d9405c87c3313e14dc2418f730dce3dd4a7d81751c6204043eb42df9eca1c3433687b5305a19dc38d82d305be0b6420484051ca63cac13b810d065a1b941eb8f7316e6079c77095bd02e20414100424d9eca093412582d9080a08447958cad1dfa5404a2097fa82a3200c74d8169023e0544c8dcf7b3233158430685690ade3dd4c718f70b22f06f4c8b8e53021a3b0c0df92771dc1645e0f08f7aafdf013c12f87d6ac53013c0268f1307063a6ab0cc2452c32045c1d0870d0e365fbab0cc3a12c514ff60278efd2c3208449fe58f988d263e4238991580ca3dc2c89c71b0e0a60541b99500a7af047c9eb5911857e5992c87c09d2b71643604e80beb2176054bfd8f4d053206c4058590981ee040c72657c9af9206fc0e08e40b20f23bc1fd59058116083a898c10b22615f2674581d31c8d2f1ebe48bc7156d640e0f6812eb20306b47104cf5b2020fac1ee8cf4b2032d641ef8adeb1ff3a443148e9cb07760ec6ae58fbb1f63b8ac7ec47d08f63e12af2c60b0c1a5792c7dc6291da963e623b847d1ee963de7b886151dfd627e3328677191e19b404883232816627c164585f86ce57822ccccb50b32358a9d2d3a51ccb06b40d18e64aff7182c30797fa9e4f0a7c151985f1e4d267e9ce899eb1eb387c76b829f1da563ce11f8365059963c67438e43038e3ab29d2d3a51ccd63be13792f086070c0c20e58d584c6099c779549f8932527ac50c66d0cca17fc373589f808a19dc33282cd046a045404844c989921112032c60d00c93bc677886151e25620e0bf820eb0d72a343178a96b05b60b43058d4f1aae18bc6b04dc99b9218bc6e8582d8f8260b2a87c70d0e36183c1cc82eb2a1d57f6afe8ed29b5b0d5478246ad8d5a1ac46d6585f8f363cd2c1dcc1d061a2fea708c6390c5a3842c16cd5d0c16353c3168d56b02b182c30782b52ff709cc11f55f1abe23b5abf7c20f072e07a41cd57db9e1218547bc57cf8cea182c332860d090a5ed626d8448a6f73b847188ec301fa05c49bd579d86a60d548d0577faf6a250a5a2cb57168a18bc5a6572581fa05c40d681fea783003492852b9a782103495c827106825c92bbbc1172e614d662449358a5df1a1497752c3a67a4b0cc26575785124c32ba9cc11061a2fbab92cfc72dc60952b8cd71907a55c7601a8460aa2b198ca8a56ef881a00849e096ef25715aee01093c1081a4ae413883411f8e095240fc547103d4cce5f180af15a549a6380870725f5482e908906309ca482a709c5250a0537c6361805900a612749994d83891e5602548c6bb31a92a3e3a58cac920b01dc03d85ae882721acb5d43cf882632bc6c18e131aba0f3c6f88a8f15221794bec8bd0879f0f3c2e6971c879f17344828291079e4c349f94e13a4d252047095269a4d2179c6ad8549276a3452934d2692903173494e526997a22a3c54897d89b0732bc2098d5d24d2360c2008a090eb2152497d95aa9b0715243ac83411b060034a8352fb80aa01642c84d83ad5a1584a40979d18e6360c97d9470a903520434892fd1aa15c8e39b9246a4d349a42098d5d1a6617945c653f3a7e617942f08ba2a7e72ee42f38d90a4d332bc93495b1141256aa934c40d195d157e9f980d2815704e4940890d102a06e405580ad036a242444c890b11921cb43488435292637d42af826508fa088c2a1854502f249a2914c6a92661217621a9724882732bc2078413245221745c685e331692176acd8d14882732bc20987110e3a21724f5c9e913d60242b7ec0c1018e1a7404f431580b20c52b76c6a70f3d48a691486712ead0f1e19983c6a8ab0f84a2a56d7a3c242cc2aa91eaad93124c2dc56b787c6) (q (ReplayFast.packedGroup 6 0x40c07e8e269dc305e40b58ea29db315ac3ee4ec380a2013c78a4de982f205dc7a14221809601c401481c11bd208041698817103a4db47bb84e1254e3b0c996803d1e06088477f4ec384ae4bc4b0d4de983824dbc9504de1820a5822587c4e52721133633686750a02587a1e8c70d0e36183c12a82f90731054638687050ee657bc7978d5880e300a40388151099a17f46da810b041e2c3c386866d0cea1c6433b871b03d6079c1e8858b1bca146c2ff85011d963e2c7c08f691f363d7427183bb197d2c466f08ec8961f36d4085870d0cda083c0f585ff0f6a2c4458798a11bc714446c24de18ec23ada588c6770e36042c6da820f03d60f5c2fe8053008e1c3438287730f7a0fe41d9836701220c94be74b0f8cea182c332860d0f8602e4b3297b4957b378c6f486330c5e3782266c5f700e105460a880710bee396a189c1232c1d01c60a880291c8e58141898ed304ca00f402980471dca11ec03895db1dce2af476b8b0f020e2c4441295cd1d16049496e809d31ea0e0c76a84cd29f92c4675687e51dd2182c3068da70892387c25780972cad2af60388ee500a6011c307860d157a040470f809d006e0494a87807100a6183430780471dca2af40808e1f013a00dc0928e8b2bb63b9c288810d0e1a1c6413b928d08fe3b8cc7d858d0ad634c255ec3130a2201c476a804f1dca11ec7698265007a2af43ec88331daa099430595c131f63e1a55ed5db1dce05bc77c40719dca11ec7338b111c3e040455e807102e605d476c98c31dcd01c61898ed30a223b540278265007a182c30687d726d63ab474d8070957b2c44189866d0cee1994af886e731ea0b2c55e4e9b895e112255ece1f274a2af2588d683099e3ba2587ced90e1a1c142c987610ee62c3a189c3131db209acb028ee508f61c34305860f0c1a1c14aed8ee70ee605ec3b08b0f29f66054bfd8e1f1dba0a6422495c11d5a04042578ee3035601449264b0f8cda1994af886e71ab10c4eb028ee50c16183c13a95d11cea08fc1a583651cce576c77381751dd20c4c2679682862700ec76e829908f619dc3328e1f059a04040d98f0d2fde0c4c76a43258c1e1834029809d0649141627c92a6864b00dc38c871b03ce04ba0a8c029064a13849538927090a0542192c3250052581401480c90cda19d473b85050c162c44587862d0c5e2c4c3e08b148fe720cc3f94e539f2a15ac752463187c61e22222c53f0ab90c960148445064a587477443259d5a012c064870d0cda19d4305860d0e0a387c01c93a501ea06acaed8ee91dba3b9caf28e7730be461c77285051dc6112476c877309ca12bc0bd87610649111606480290cda19d422286312bb6579473b85051d86394ca9e851b02a23432729c029019218c473b8e531d8619d4af2866d0a0a3a6c01495e52bb63bf40d38e371c6a3b8471f4efd80525794aed8e7d1d0a39fc770c4e51c613b0e73b95db0e1a1c642c34e9b9c66069c73c4e778c165702729c0290c62579476380c91d8a139476286750052579433685052bb63b2438687190b0e3b3c718c5651a19111606480290cda19d426484450a0e4a9a6dac08d124d11160148db50992182c30685f71c62121c22284af1d96076c7c08f8b01f608843fa88952cf138c6305860d089212bc7ca8ecb03b63e047c59505245a08826dac60b0c1a369c7cd44c98c16183424284c89b533e6c7c0856f1d4918c6be7892682a305447c784e51f05146eae7851b0aca15a474e451b9efe15bc75143258c1636a46d2862d0c62146a16fc927011a050a0a8c4e909da3df2032c48300c900a67bc81511d8600a473b953d1ef6071416f8e9b064a200440b85f31ee6041410342df80520b7c73b492580a6520a3fbc12525b9039630580e4899b0d2c93343a39b6a49c21a9c60d2b050c960919919029d0b7e0b5953d1d3509369b59616812b0e8c1034029812a00a419295bc82a317dc7704095812a3cf4098826704c63cacc898efc805300a47b980951e7a05cc0a88e9b023e0b7c718835302760934083950f1e550d4e04a8f3d0c16183c1a5835506a63bf47a682bf04850b7e0a88e9b023e00a47b980951e7a05cc3058101049a04ec1a583552bf23bf2126c11f009a3dcc04a8f3d02e600ec30687f70ff62004996846908da5b347b8415180523dcc16f81510ff6093404a8f3d02e600ec305860f124a3cac2668efd1d86048409d834b06a64a941218f4d1e260a6415f97ef1c624dac05344cd82a21fec04a84cd1e79249604a8f3d0262644c77e84cd899a3b0a16fc0951e7a03cc08380fb020204147958e531c623b84b0c809d03ce3c4c17680e882a300a47b9882702a2041c07d82df1e56394c789851184de0c4e17692f082a300ec0148f73049a025479e8173265a013c789800b012a3cf43058151254a3bf41aa8924849b11a423c846d322a3dd20a8c34b2ab900a67618121012a3cf4014834b02a100a604a8ec302423cf4014815184d65572053c09701fe02c2014cec3012a3cf41358173026200ec38687190e361c4c305860f0c1a1c141aa83531dfa3d340229913048200a412192a5057e3cac04782991e2638c407f804f2c2e1f943ed953b31f23dc4aff80a6812b02542f98f78812b0544411813100761c6438d860f0c1a3dccb0a824d1e26013c16f80951e56096c1928ee102e24ff47b2831305a6) (ReplayFast.packedGroup 6 0x4ea228c06700d203ccaa8422b842201a411582992b710546033806b02a1055e07b81570be6396a224c70d0e32162c9ab950e841313e421b415780a6010404e92dd027e1444307860b29f6016c079871b0412055c99d80ed05a623bc21b815d023a00a433a87191d0e3a3c7488e9d31fe59d410884212ab232b42e38451105d10de3068bbe82af183c09f860b29f60274029804125ba047410484e109f211240798437038a055a21bc51100521c3433686770e363acc7588e871d8a599c10884cd0c5221ec3da83d71d7e32b4419982d080a55620abc60f027e182ca7d809d00a6010496e811d0412138427c84490e361c1438687192a0e144403480f3005210bc33684c9099a1ed4248982d01d20b4c0ab8ef131ee599c314843682af13e40298041013a4b7438687190c162f042eb8bb70b0e055c2929359062e534a266c1ed05de03a2264d6751d49124604e805300824b740fc815d03e51146014803f0c16084430a87c7033a37ea224c71b0e0a1c3438c9507027e144402d80f3005200fc33b860b1e423c2c7678ea91f06084422484210c2a18a4b338bc91bf621d40f687c707ae06746754449837a070c07482ef1ed9082609f809d00a6010496e860f0c1653ec08e9675041105460a8814e847f10842284209827e1444033806901e63c2478f8ecb042206fc10480ed05a65e8c0a642098296019c035802909c213e46d48f81029e10840a8c80710ee114209fc103020a642477c8f2d013a59d479a40b3882a03b2038c0fd2a9653143fb40298052576c01481510c1618346d3813f04be08240598071089201c4104813f04ca02cc12b8269092213240348383047d1326ae99815320239a2248c6770c1619943078ef331e6574211fc60f04aa0b4c1be80710a2208fc7348e211df63a3c72481c92a4a494c731423f8c16183c11f98152a7e24cc5a744498892095c305860f1c46586c748823f05321f8c759444980da01a412b860b0c1e0e0c7358e232c36574411f834b053206b47869686841304fc059802902a201c4305860d1b4e39d4ae082091cea586c1c1806904ca38842668e8f1d62068c9c2420984ca3c1209fc02902a25794c7e80710c1618342488f850412369c71b8ec9027e54f4751420989222c3c7bf807100520544af28f85020a182c30683511cfe00eca9d881b0892133c1048e36892300a4305860d1d3600a40a895e500e212440a880292bca63f40598b0f127e16340388179074233bc6d684c914ce1f5c039936b112a1fdc76295e51b6a39d44938ec70112023c29084e51d62390c36786d71d6a0cbc288832d05323acc169863a9b6b39f42718e8494cf1634038817907421324039889514cd36b6b0e802899df054401495e531fa02cc587858d00e205e4305860d007601cc3ed8895103608246d38a678052579471a8e332cf238fa104c071035a082249fc58d00e205e41d080292bca182c3068449099e3d4426487d700e64dac44a85191c6a3b1c3fbc1a32d35132601d803d0072132470c458d9d860e0caf9449181e637847a8809d2d8102ce01481510fee02cc38687050ee601c46f495e531fa182c30684492b8212bc2678e331c6e38d471480510ec204142e885cb0b1a54f470c803b127e397c248458d9c66014471b870d0e32163470d856b14ce032a3fbc70d0cee1c6c30586650c1e095c134826b04ca097c7918ef51e1e08fcc0a99132a7a4a12059c07101661fdc0d18eb68fef00a40a895e5016601c407e80391bd263f473b8f3f00a24de2059c07101fa00e438687050ee637a401481512bca63f4305860d016633bc22495c1095e3dfca9d8ec90fca068c3fb4cef80e203f401c80290c161d8449f81a303625704af2860b0c1a112425785d10b963b1c24880512be654f473c44918c1601cc065935f112a234c29085190daa33bc3238e011c1e373c2484cef9c1a18b43968dfd0baa567249fc761127e01c2059c07101fa00e438687050ee637a401481512bca63f40d68e7701661d8449fc93f26f102ce7bf826b00e206b407e803900520144a9d87e500721f5c3fc860b0c1e18344938449011e12bc059924d00220a6409d823f1b592c3e73b802882a300a4b0281508fef02cc04b8ec8899b39d4b0d8eff0ad60e0c74744c99c4239d471441518052182c306866502a219d4bda415180e200a42648151020a3e2a0a8cecb0c1600a40a895c11f020144740803b1f2a13247c584cd24ae12bc038835131fa1fdc5878e5b2aaa54eca2d825f1e8a0e0c78f4b0f83822c3a3fbcea51ca64e12266c15100e2088676581a11d0105466da814902a201c41b382211d9606947ae42218cca054473a8029099263f4038866d0fee1b9c78982212a7a3b82110c66d0cca00a426486e7022609dc73a8071044233bcb0d8e4b00a65994946831b08fe1332725ce491dfa392a677c511070633bc7204f139d923ac40bc803d04ca3bf475985111c86012c9bc4efd807a013c9bc47f7af7a2d3a16fc0550fed054638687050ee63bf40a88b4f00521324336871b0c161994307870505bd054677e8029099219b438d860b0cca183c382815105bf1b9ca7d82df06e1054677e80711bd200a426498fd1d9606947c58f451eba0544135836f017e0ae4784809d064e00f472d82d30096519495042df817e00ac16f4efd829236d66da80289df3)))) (q (q (ReplayFast.packedGroup 6 0x37c025902100123efc084809d058a114406140098096408402790f505da43ec169800900b6017c188959110824dac05a804920de069c86d404990e2124402790f504a2094c02590210092010c2649117021e13e4048846108ca169c01795268993124425784b32a32443a248c48108fe445c259910e853b013c87a804b20420bb487d82d30012017c881829d09223efcac881ab21b5124602790f50096408417690fb053a5a0c228c04f082e037c02886a913424b0c4cb429d81be012c810804f21ea0a6414e82a121de3efc94586a129a50eee30a82f5a21e11fcbd940df8096408402790f510e23aac75483bb0112114417a82fb01be4f2433f4451809640841dd80870112013c87a88711d563aa422882f32e3a0952228c3bb010e013c87a821b04a90db61b686d721f50eee438804f21ea0eec755804b204210dc75482f3043613fc91584f9222e014412a826f2d4243ec37386d715124b0c54a443781da00bc01697a108c10eee0259021009e43d44388eab1d520bd417682fb2a460bcc87d867f01d60eec21b84f50dcd10de438848d147e10dc90c444986923f1a21bc04b009e0144bfb8a89152a1adc46643bb8dae445c2f9911a86db1b3c02790f500964084176826f29150d4e240832589f214ea16fc10f090213e4b25846084573074104c407180d07bea6f817d801a0daa0abc08b011e05240a1800d2db104fe3be878307f10336156943e80d301a48ff84e523f101a627684e923ed006e09d801b1d1604fc014842f0cea19942ff8e9f01f6390406696828037006c2ff806880d73cd407c8e5a80d3006c09f80f302ae08240f7806b02fa01a4b989277082a07da035c041064a49da034c01b027e055c10481ef0316019c03580f30cda19d438c871b0c16183c306870502fa53ec15c927706ee17c40de88f1266e141c3ad84670a36054c403880b10ee22bc2cf8068841300a421786750cca1354b418f8b01f6396a0f7d50f02ae006c09f804101e605f404e83252a2203a4386866d0cea199430685f1051a1404b7b846282af006c0ab955a82fb575472680fb1e59055e00d813f01e600a421786750cca00ac06080cd8bee1352034c0291efe3e141b68f96803704fc09d87190e36182c3078ead0246055c09d8ead024605f409f820902763ab409f804101e6182c30781511c8e03e404d8ed729f63b4c034801b00b20d4c240844880d3183c30594fb005210bcafe8ead02a25f24020866d0c1a015cc7782eb006e53040f78b79155a0f940cb8edd17820ae4265963a803700a409d8ee30842016c034803f1daa63ec108801b0f8e21f44179667019a09220bec13f0276019c03480f3005210bc305860f1d5a048c0be822b02a2391cbe480f91dae53ec76995fd05be02e43728327065e0b4c1378ed5029a20c426242df9d5a5f2430581f1179908ae0be813b027e082601596751dd105f609d8ead024604fc38c871b0c16183c0abcee501f6041c7238ed7013a0544b3294fb025e0a640ab813b1da6144476a821100ce01a4079834b29fa55444104157abc2543a0a8c0410c1e1834492413f827e04ec0a881570bf617b47744157820204ec2fe8ee482a31c3438c858b027e04ec0ab8151041208ac0be8e8b0bea3a92115cee70bea3e52104c029085e19d433285f309b905f607f80f50276019c03580290c1617fc7238ed71dc61444210856b31f611546bc8ddf10e610d4453859a82a304fc07f80f5020204ec014842f0cea199426c8ee51d3e395c7968f850a2236147c7806b02a1055e09f80ff01ea040409d806b005210bc33a866506a613647728e9f1cae3cb47c28f8f1bc605460ab8ec6827f04ec70f813f1c66054471a80fb020e385c7138de302f905462fd815082fb04fc719813b1c3e01ac2fe8029085e19d4332820909b238fc70d870d0e3238dc2c58e1d02af15a4014860b0246075cb078bb7086a2e620a8d4f906a504fe70d817d0052108470d813f1c6a38740918e3f09c6075c0a8413f8276387c2fa8e3a827701ac01480fd01ee04fc09d8f511c2e144471182091c66108431481571c36387409181bf04561154aa295f684570824719817d8ade38fa0abc13b01fa04fc07b8e170a22388c7a882091c6618a402980290e1a1c6433b871b0c1638740ab804302fa08ac71683d5195a0eec71781ed2cfe161c71f9359038a09cc5e486151c4108ae09d80fd027e03dc70b85111c463d441048e330c5200a430598151c4218546a3415781fa04ec70e813f01ee385c2888e231ea20824719862900a603cc014860b02ae60547108615045629fc26692dd1c5e070c0ae8bc8845704ec07e813f01ee385c2888e231c4208440148f511c3204840d082091c6618a4210805b00d600fc049822b1c5e070c00d87cb10fa203cb338455033e175471f422b8052388430a8e190e36182c38281ed06fe38fc7148375038a0d545b541579c3a38640d085111c4619dc38d87051c5a0f540ab822b1c5e07b41bf8e3f32260dc473781c5153908ae1dd81c3195a2a7c31480e3086e38ca0abc5111c46014c2668e2f0776070c4948cad153e4b74314815f06a638ca09dc10502ae04fc014860f0c1653ec7818615020a183c09f860b29f6055c7818de10a223c6410880530082027496e811d321a3d54033822b1042209c3fd84511d3e0b7c9478e7d06ae) (q (ReplayFast.packedGroup 6 0x18e453746198c064dca27fd0911fb6069c89344cd8d0a1e32265c1db03a643aa264d03903ae4052248d123299e4382228d0932f7244a21ddc3e7032e580a1b6c73728b90d4e7d5908b034641da194c177214d0b0e3aa8e8c80c3113c95b405b818627fa012c07f00fa020404189ea80470fcc030400b882e002c048802514a60b0c012805b0016024419480231492175c5234309a46a271a011c02306110ca602d98cd058700940058091058654bc00580910046016c194846125690ca616180250016024451785e1148d0b0e012800b0122105c529402580b6002c048802505860ca414e85a50046058c0228047082e1184a55862306da0114023816300461184a55829d082a188c95a8043008207cc2f883530bb6289c53793b1126d0d4e0218041008e288c49893b114710ca602d98cd00490b0e02d9707001602440228047117a002c048805b004a0b0c14e84172d5a1694194835306db61ac54243538bb628e41a98a3a865329bc53a862d14e50b0e14e8163082a4ea42f881f2853b1d640b1980a804b016c00580910082011c20b802505860a74194980307760db431f8a7c86db010402398030bc218fc51a4329945a175c2f08a27293a288a14ec00b0122016c01282c30046105c14e8a2d0bae17845138a230613118cc54429d8016024402d8025053a0b0c20b8309065211442f0836d14751146549862d15190ca654385e114710c2602d800b0122008c18442c3882e289401182c306131274c6b42c3877656b452b429d804a002c0488045008e0a7445e8a24853b002c048802500b60a742f08045008e0ca431086a114450a760228047082e22f4516402580b6002c0488023004a59ec14e84510586129cc6b42c3808a011c1618a5f0612298c232c6970c410c2602280470c660c2453442c38046117c2578043082e11945228a8d089e124429d8a930586143c85e85552efe480c9cc85ae8923030c54c8023008e4e744cf869727be61f4bf985af152e2704384859507d23f1c1fe91e488cb17844f04451882e0ca41dd8a7d14ae178451a43bb8776175c2ea8a448777114453643298046011402398d70cd2188214ec05b00160244011841708c60a741dd832901ce11942eb8a6f14e64e843168a7488cb296c52f862d2742298a194c3bb082e002c048805b053a0ca452b84518bb628c21ddc4170016024402d829d0eee008c23198a9065228c452d8a5f091e10d434683bb273a263c228977d118a18bc9198a69273226ca228c27904fa4c344e843bb94be296c3168a628653105c005809100b60a742f08a3b14720ca41b6c62d14790ca62f08a39065228ea1a9c62f14810ca631787c114810a7601184630082011c5368a8d150a10d414e8a7d315229142278ff90586267c05789428587291425780470a762a4c28791f6853b175452280e70a0614ac3168a9280b7002c048841700b60a744bf82c30d96129c920832912c6008c23189670a0214ac316896c86531b2c4b38023008a011c23185010a5625b4319897306131cdc31142c392aa25642f0895d058652044bc42c3a98217844ae894b0f0a5ab44a885490086010402285c90cd219f433a891d064a0f944a4939b0272251c1fe987a853b016c0058091082e27ac16183092d5a0a7451185e714590c2618485e70bc629b2184ca450bca28c214ec5490612179c4989481148653044e585c9080e064433a829d064a26ba14ec3330e6a1a4414e4309882e60b41928043008e105cbbf83091532173406190bb086a2a12192c759001a0ce46f64309882e250c4e0977f25020fac481890d24c62054a6089d703226154a3142c380b6490400580910586017a17ac1cb036d0b0e2f289ee853b0f7ca1040df8d0a4bf2061c73b315502d600683393065018614286a7191d017e20b8a1c80b7002c048841713ee28742ef894c8017105c0058a20801f015c02a871d0e1e0e7a005c00b001e27942f089f2809301244af85e112ad01262f285e71465003e02c805700aa1d642c8871d0a920e7c20a800f0bbe179c51b400f92ae176c4b0400b80b2015c02980550a061b2c93284a7093a4d8c3348309082a002c3ac859124d250ec007852b2a2649544b889750c722592007d26900b2014c28180550bbe14aca89925514ee29ec31c8a708017002c2f285df14b1002e4af85d712c10026027804b21ea408406f800900163efc00780490d361a8494590ef00b643ec14f8999132a0db430a9117098e443a02dc10d0651012606f887100921a5c17a805b222e013c87a800f01be012434b928b21de002c7df84b30c2a28a202dc04f21ea003c06f80490d2e4a2c877800b1f7e21c424086e32f6643ec887829f0c2a2652024c04b204221c40249117021e0d4a024c36d001e002c7df8999145602bc49d400f80163efc06f88710d521a7400784810922445c1b68a2a801f037c351869d0d52012c81088712f66443c0079117021e0c92007c0df0d3a1aa40058fbf06da12cc515400b8012037c025902110e2587c27c911700161aa4161869d0d4643bc1b683bb1501002e025966520410026025902100123efc08480488013002414c829d0096408402790f505da43ec06f800f00160174030805f053e43bcadd928b06960d941b786110c3243fc837910f24f6557442680af282d01260048299009653948104009853a) (ReplayFast.packedGroup 6 0x204485890311aa1b640218e552f4e0b5412a903e8087143c3438043008a0b7416b82db2f4e3c5c7b38e7b1e020df41aa8f40904f19f426c4821861a4f0a392c72f30d10fbe39283ee8ff71a14c1c47e380462822392c02314121434acd89ab0016268c34284012d4a103c4e3466187f25d2a011c0230f762872286c0b5142911960d681a11f850fbe0118a1c844f09ec11383e7055101a6034905320ae138c8284309801a55fa061c7790cc102d601187b7143901fe361852b2b290096202827f2491008e01187bd1422009401180c306122822023c045008e188a020c3332a1100963df8023942a18ec1f7834100461b3c01283db008202d49cc8ced07b20e8403f89e880830fbc01280230fc61c94a1687fb0082016c2328a6f12c616cc438405b808a011c45e40418ff60094023804100461a1435787e3061a016cc34890b11aa1b64286956100be002c03e801d037a529c2f380e90bbe5c8451a47fb8fc6008c357830d004a172c3fd472580461abc3f1830d004a1fec39285cb13691c964d88023004a016c02f83ef001616cc4d996ef0e4a25223fdc6850082011c26f850d0db2238c3e7923f13551f8e01186cf004a0fbc1ed89868e4b177ca53405b8e421cb4395805b149511964d8942d14950f6e005807d0082011404086a905120cb41654025804a1f8c4ed402588ca0d043928025080202d49cc8ced28820f6a3f1c92d1356008c31d872508120094a06890b1076621c4a684652eae261a392c0230e4a1f8c3fd8a4f00be572a3fdc9db0e4a1f8c0118685281a240c97e921f2b962a2a3f1c7230e5a293a392c9db27321c9448a87cf281a26c494089348e4b4be4502463b8016268a232c00b1346008c34287e308ca1014392446588ca18ea3fbc1392eb111964e7940d1206498c23287e380461a1405a83d9138e1ba620286e88c77008c34289c9080a1ba4b5283d90c750fbe1f780230d0a002c4d289cf080a1ba4b5283d9016a26c2392d6a513551ba613f96808d030f8c37440238046009227ec72d0bb65672011ca0900460fba232c9c706da26aa1f7c00b09f9008e3e08341004602d467683ef07b70f641d0807f8e5a002c50889a3130e1d1435e8693298e14e4484840911822534b7a96ef13dd008e50889ab0046503491f898700fe0a2464783d92949008e3a2800b134601140238903243e2d7c4a696ef08ca010402387e313fe27bcc0185b313b627dc21a802300524c4c4c3436d880a52a203fc69b0d3a262a02fd2c530d1008e21a83da8017008c9cc800a80b7011402386a10c49002e012802300be01fc03e8045008e020404189ab0e6a0db44c3805b13fe030c9ef87370c4a28545048681140a0fa4357874b0016568a02dc05b0e4a285202dc98700be01fc03e808101060fa49d58903243e002c02d47258f7a008a1b6c02306da1c944ff436d808a011c1b64725a73a28243168a0487b748fc4639232869f1a5499a402380be01fc03e80810106002c0118903243e016e99e8a048047008c02d869314221c8c3c483d9246a02d43fb405b930e4e74504828500be008c508807f00fa020404186af0d0a0d3c64783d900b50d3e50886a3061318e44ff405b80161f9a011ca1100be1d1450a805b069e1ddc03f807d0102020c18489ab13d6276c4c387fb004627dc496835b138d0c2650a80c300b60d3c05a83f5131a262c392899280b728541a789db069e016c410822706960a6418483b707b60fdc040807f06960ed40218045233a425c2e8979c86130d3c02d8821044e0c2403f807d00860114040808313d624b409c98129043208450847fb8d4a010402387fa9043208405a89aa9043276c41089ab07e218e43df89d490430a6403f807d0102020cc4b89eb0e4b0ce467683a10e4a017c3a2807f00fa010402380810106002c41086390ec6282447b9803243e2a444f048218ba220823fdc4a10b9e137231dc0b513590d3e3fd8083069e01fc040807d13d50d3e040807f00fa020c00580c300be1ddc413883110821d14393834f010201fc03e80830016209c4188841018621744da8a6f0fa226449ce863a90bb017c3a280c30eee21744db835b2982274a438d6bb14b52176040807f00fa020c0059223116a2264393862f297e04e44dc434f80fe01f40408083127224dc4918603086a15049119587116a2264476834f0ab921060618a83137a29e439884350a82488c45a88990aba04e449e4831816a030c49689ff00860104023879b2761209e2e680c3008601040238827150624f421a90bb1ff606cc09c80af23c226f41fa899a904f1efc41384bf010201fc03e80830016030c0208045065e20c40148e3b1e123c9c21a8992906301fc04183250b5e20849094827818612bc03e808310620a149ce80b90d4e5dc429d8827108204e44964841936e18e44dd483180fe01f402080470102020c4188983136e21744914831808601140238831086a468c85d822702722482418c0430082264c49c80af02723eca413c0430082011c7d9976d21751fee3fd805f0f422504057899d273a1f0a410c043008e432c407c55524011fee040807f00fa020c0058a510086010402387fb1f6a15547fe47fb810201fc03e808300161fec02090068ff701042f790048fef48fc3c483e3134d1f8e4f092d913dd1f2e24994108dc701349f7463b94ea))) (q (ReplayFast.packedGroup 6 0x237a536d17d216e06848a44a6982964ebc0df81c72055299e5e38b7c94c71abcc494a5fa00e45740d390ca94b7015402b83948da702bc344827d09265dbc0cb88b71176220c41d934309725cf436989408a5b14b4294809094b31cc439a8c9094af2aac2ef85e71619294e2eb85db161529468f190b50aaa47b2527c569145129161f08a44949700fc01e80391fc129260cb9874948f436c0e3902c948b09f434a80c294870bdc9e5867e877704e41dd491f801a0cec1f8891e94830f740204a3f84fe10141e4400b8956002a51ecc51001a022c13a836b06e528ee19c83ad06e928e621a93e5292528de39a833329b528d6c6b84150cfa267c1299696946750c4481461986661862518c6b50d5e51fa517c365047922b614388ac945b1d646f242b1822a0ac421ec09f087928ae026962508de4fb2258c68711aa12c446d4a2982de167c9c4804491c70f7c4714a2783ce1622512c49331b922f60828763117a4d6a3f4d69d09661fa20cfc12303a6067a511c5df0b6d287630587370e3d28563a58a1525722e2a50ac74d0e9634c2509d3431281283e351953486e30ce41b84a07880a53424fec19728a927de6569235189d27b64a495c110e123bebc0974e8d831b043db8d548d8327b439186c11716177420b87571a261b1cb2f9309080232b459a88ef15d91b06c0086c113da1c8c4fb85d51aa234c495c8d23195a61a448193192f4a2bb24fbd6a11a2527b63dc8d5293d705ecb2949e7a7723a54c0248ef832e23ba4efc4932b3e4f724ecc26d2f3514be29795ec938b1de4c5f49a9a31206948f3492b818a031c01594b2899f00e401e803f0076426c7d284cf2131008e5098a0f004624ac4d489e70e5a509c4fb49a98d0a1f045034985a67e513a011ca13004624ae49583eb07ca0fb44d489c52e4e2612011ca0f1426279c4fa872d0046276434889eb0f12277c48488992f2614f4a81402393ce1cb4501803f0076172cb5689ed088a226448493ab0f1227f4342829126921cdc50389df0e1e15444c88023089e58cc85f49eb8d2227ac96b8788918f1a2c46393aa9427284c3de8a0e9423082c106809094131d44acc4a0587ca1ce22c0c581112d27fe01e803f0e66185a4fbc5412f2527be3a6981093d31e3495792d0918f231c4f449eb807200fcb9c49e9807a00fc395861693c307540b684472d2649ea443c74f089e1adc2ea84990a8e221c27749db82de05d4836400b801654da18ac00b0629104e005841293af002ca4649d5801662224e9c00b2e3d27460059516939f002cc2c49cb8016523a4e4c00b2fc5271e00597e0851b002c14649c180165f624dec00b248926ee00595aa81b7002c06d49b9801649ba19fc00b067d26de00595ae8a6f002c29b49b5801646ca4d9c00b237126c600595a8935f002c97349ad801649724d5c00b2911269e0059368934b002c9e749a380164f421d8c00b076116ae00585aa91c3002c47049a1801648724cfc00b25fd267600592e49337002c96e4901801624024ccc00b24f900de00580368123002c048499782de3b624cac6bd12d9264e2598fbc9323153c2a48466931f224ca27498d8d9209524c5c00b09124d12223c16d0299055e0ab808b011e050c0a480330472111a4c3c7312555260e3969396927b003449e493b8d6624ea1ddc733077525e634697b68c931cb432449738ca660824b6c74d2cd5216e3bc885a92cf1cb4ace45738e5a15ca4b2c00d1845258e58e802892bb1c540f740838a1e020a4acc78328a5082620482088c631a4c31849558e4e5dd24a8c731297d253634693fa92971cb4a2c46518d1a5c22235c10f0ca108fe235823e898b096426249498ba25c024a3c6af31d503d607a952492870d14bf44741801a51821b8c00d06e10dde006837686e700341b946f7801a1d02004c04d00110efe37b83be92831decba1493f8d964d8249ec3391bdd24ee344958892730984b2a42e38e5a0b8a49bc7792e6d24d636191a6924f249c93f45158d621452498c7752f5524b6397968486b71de41ad49298e9a50da492c7792f111cfe39f861e924705bca77492180ae589a48ec6872f1d243e5c88b7307c62d6a1f4c3ed07d22b42418c83107da0fac5ee48ef87ca6112471c7cf10b20cccabb8653078904b61cf8397025a5b1a39cc1910e7123361f88f28917b05e40bb876290eb444c272911690e314949f485032c46550a42fc15b0b150dd6006837490bb002c954931e814f0a840d580a6908306fc0a74831a9d22b1a3f1c18728251b6601c81010fb1198601c80f50f99194627c80ea8c770e54a5083988823039c3658411280514363a2874b1c010fbe391872d1b810f6e2f085e7176907be0c481ee85bb2e145c68b7f091e143c16b8b932b022e2a16bc7b9171e0b565c680b58c662e2a041c48f0d6213ba040c68904f60c34152407d821e54b202dc16f02da4752023c7531f2101160b7814e8087217c9a187d3121e16ec328878c80471a5ca9a4021801601549c5401d8e5a4fdcb73400b803a284400580230c722822005c00b001a011c4ff401da732002e05a8a15003a276c01089870016268c4d5805b0fc650b44ff4021801601f40408023065a02d41ed8660803b0fbc4f0863b0fc6143434389ab0eea1cbc3c3850f0d0e1afc03e808300460fbc257853b003a002c07689ab0042) (q (ReplayFast.packedGroup 6 0x3956aed84d49ca739dc8c64c8f991e07c2436c4df005e128c4364c8b86764c5a16ec1f105ba07d24eace5313aa3fcc0d1913e93ab069472a4913a78e1722232ce6b08ca068c7d34887834206b47e444d58cca19d426a46c993c24702284cab9061a2b02260c33906e5071e75181c70f7217bc2fc84c10312537c2d78143090e04a43b486750611130675181c71cd21ee47438ea30d9e3aa474e86c90f661ee42fc85ef120a3a8c0e380bb0efe130438387090a12244c3b48287090e27542d78183025d14263bf8ea3038e1b243d984c10e1251d43dc95ad0f6e17f42fc85ef0a12164c33e83d51d1a322c44391e88d931ee42fc85ef1d0e3a8c0e385090d9e485c33886c90ed24afc2439209131a5b82260d5c50982546a4cdc71b0e32266a72bc28712011ebe0d4912885bb060cab941c7838e1ee42fc8e8f1d465a0c3638e56838f071c3d987b91d1e3a8c3bf80c1051602844898c98838f1ee475181c71c361ebc16e8c98838f1ee436785fd1d1e071c75142dd8efe1ed43808e9b2b89071e0fa80c105ba00acb7581c69d53105c95f4e9b88963a6ca8d4ea38f723a8ca6f947519313a8e28487b90bfa17bc71b8e8c920f1ee43db85fd0bf217bc2c98af115c22b8c5728af315ce503428787750a7e1d24484918d24223e248aa90c3069a178c483492d95a62b04563892d15e51426284860b1d3902d63dc80b49d37121c8e14e7d9cfa6002743c08f1d0d39f63d981f28a131edc73e85091d363a763dc8c989d370b1415982bf0efe51d4aab862107f21c2426887b32e31142673e82c5057e1ee4284862119313a3e04480850b5d142624384430b5e00bc2844e87811616ba73ec7571cf902d605a8b8e9cfb1dfc2f785fd03de1ee42fc86cf1d0e1b2473e8aad11d23a36afd8af09d0f4c243db83f90efe07bc20b94750f7217f42fc85ef0d9e39f455688e9169129a62658a6921b138367068dfc9cfb57d4a6185ae9cf7121c21496469cef430c0d0915494e329c4264498d842a26326fecdfd039606fc89a42ab85760aaa70bc26b04d209948cc4aad9c2e4632474d3bb2102068c7d9435391d20d4c5568fc120e139ae23290729ccb3f140d690749c3b2dcc1f28b909c334e9470f8e651c32068470e4e699c425d5272fcc6d0c72319a72bd89d018139560d88fcc9ca745d47ee81ab22513936874917d03aa44a2725cb8b0c5a2e22443c8871c930f741f58cb2910f221c1f28c548ed302ec05e8768859f199433b82ce855b0ab415e867e9c8f1da40604e43a15e068489d4e41b0020592678c66919e138fe331985a9c6f38fc71b90929c7f5cd40d881af1f6538deb968fdc9afb18e43198d7c96931b3c5a38b4885830abc1604cef834e3f6264bc33906e9322e36b96f2990f33bc5fb46ad8d5e1ab263dccad0c5a32aa31dc417083218ea443cc7b192e322c4438c869c6b1cbca274e3382ee5a2a717c051009e012c81e4e2d856a0c9a711c03b007e00e47d64dcf9b9e38b264cce231932352a6e7c1031b9d38b66e7810701fe3f62714cb63061a2d6a713c1d721c929c65388e0d8dae37a2248c503090638320e3c1c7092118ee3ab863a933704bc4cd4e238c72581a710c4170eae386cb508e949c37042404e8c8f2a2137a66f481bf038a445a70bc6d722cd378e0268de29c1f073c8094e0d8d8e382e2838e018a0612942314de9a2ae072c86a4da7809a37a254fc1031b4d12462488a9f2046077c86642e985d20c9a676cced1b4d37f686781c521f537ee0df81c90396452a676c10719d937be12b95c716f137a6028804f21e1378e027804b202d378616984c4865329fc1944ddfa1ae07248a3463d8c8618f431b8e0a838f2a7c0e381cd0392404a6e7cdcf01fa04147f44dcf9fa204048b24dc1933e49926dac7c30f6207ca6d6c05302120242538c4cb14e1369e8178f1b20853616139827706e90b7616e8b809af32e3c31c8b8899df0c3460c4c4f82e2313a676c0f9206933ae02c847f0121324609181d72c2107fe0b881fe991f58ac0764997809a265a627c17502d2439a611c16b02f241aa3b5c76b02c9278609189e0979b1a8c30e4bc98e2e1c2c1cc4bc18e2a1c2c5dbc17f031a162a5bec6650cea13625bcc26904d6097c8d2484d83d2568200ac2632c9a212c4268801104600540a64b6b82d2594473149c98682272259ad1b50dae474a474c353036223a258ec50f15252c3ea798ac6955b06a40d58fa286a73f541a941c7a1a6448c0e39028953f2a7c0ec81c303aa405254fc491038206fc80d44cb8992132c0df81c520412a665698aa103322ba2264ca990996132254cd023219a078489547e983d6535a00bd3830aaa004400b87e8952f05bc87b43c587c609f4349957d07892a569da85cd20812a4e48c8a8d8d0e220cc5384b495171cd4a5d4a89933a4b4a543c5470bb216da542c2851227182c351867e8b6b177c54285411226529448a89030f564c642da4a85880e1024c0694a50e96240c98c92df15825304656468184fa1a02541c6932d6d2a0613982b5065d29fe0ba817902f6422253ecb851726175c5c34a7b805605740744001809a0c1c06980010f9929e617693d8825704acad04a778eea60fa53ac6d72b01132e0e084ca94e720fca374a71a04a44740e390ce94df518c91d87ac91d7113c47588a1256d0f2e0cb83cb10c2) (ReplayFast.packedGroup 6 0x439a7d1cfa303a607548104fa98efa33c471f80b9293248aa7d3c2672b213e96382870d0ee53e8e0ec81d29ef7395c7bd41d3a09e452c0e9910a9dff457488d81d51dfd3e3e3a98f749f1305bc0ba817b20cd3e1e83081c122b53e0e7c181c32c5d3e0e8a581cd2059395e72b8dfb21b607448694f7f8cd619cc373476d83ae077487047678ece1db40c0968e9efb3df40e181bf22093df68a281c921a9395e0e181bf2215377e3c084a71cae3d12312d1071bbd0c1e5b38b9107be2dca001c6a30c49000618380010f9a1fbc0018dbc855b0ab4b324f7ba25607548754f7996b20fa455f4c5999ea316c1f28c9e95b71b2c5424acd98b22b345a883df15b53dd6006952a98ff1cb4395872f18fd3dce51887aa95372a6c2048ac09ee31c8ca5a4f6d99f2289469246198ef618627b4c6af30e93d9e13a83b49ecb53cca7a8bdc9ebf1cb4ad143c3878623b2418c83115e62fe41f38c6e87c70f8c7208be307da32ca1f1cad315720f8c5794f55850e00da1c3c38731b13d461178c509e9b1cacad146df8db61b7a7a2c69d26010286b3280c52c7602842834e3d9dd6068c71e463b82c618ea7a1ccaf032e34fa7a0cf41212a3f7c0d3912a9e833d0484181a31f693d060d681a11f9d3cfe26d86db0cfd3cf688d97a922b91b7e36f867e9c9b393479e81c9037e452279ed0d903864422797c6c30a153cb6796916701fe3f72796c10301fa3faa244c48709113cae3ac98169e4f014c02c8502863f065c477431d863a0c7c048432186420c8c0484f218d16192278dc4071965310697c8c409e2f1ddc3a5940526793c5634886e89e271a6cc114f0f88ba149a47ad2ed0f16240c98c921f11e93c3699e8d3c9ddf48ec5034e0f843e54d2458c68511610b9e17382f10cfd291e0ed90328997172425689ce8993132c2648a470396383a76fc49d278d3afeb3281f69083048c4204eb7893a639a757ceb71dde3abc0ee8ede9c4f3afc76186d71c4d263e357898e825b1c740964f0ba0965cba782c26f25c10ca60b883289e071de4bf5452f8d8614ba3f1c1270fc521060b588408cc3012c33043db8bb60f6a73bc1692ac5308e0888e7694b705c46114a2f84b2554a293c6c30a4d28262d28a08931b09d4517495d8e1e257242ec26d131916f637e85bc8deb296c42e44b78d0e12da1dfc6f5077d231e39d93e08157231c055430b8eee0c2a4e3c031138d3c06203935081b7105406d4effa21245240eb91f49d6f3adc0e281d11d813ade7b781c31da13a0e7ce8eeb038a3b326bece831d6e3baa11fc873047d08ae1158209080632d204fc09f1af93bf60fa837f03e13beeb3282b32cc13be61fa96649de71e3439698569de342fc8a881a71ffd3b8ea1d969f0b213b6624884e91d350a5e143829686234ddc1884ed581a600440a74e178cea19b42834def9bde385a769c0032bed067e04d819e9b6b0a449e385c49afb36d49384b0da422401c259920094a735f45298b0d0bc22ca26becb311676175458c4c959afa325232ad5111d2a5a0cb32849d0ca937de6fb8ed30bb6175c6c94ed39b3617846ec4ecf8c1a19d433698e49d8f3e6c7518f9d2ad93b16b4192292cc93b0e8b486d7231d3afe88e86d722493ade0d08ecc9d672bd457485d715cd0c6618c831701213ac68f7915d034a46523d7ceb10f5e424c0d290808f5f3ac40d787ae9d6342cc8ba81a1227d3aa68ae90cb03424652751d00722ba068c8ca4e9d9ebe06947664297b1a20a5a74dd00f1f3e069c81548ff805a086c47f42dd9d360b740e281cb21b13a6e89490e903ae465273ec21f0101325664a8d7e9cef5804aad4e699cd24812737c3fb07f20afc1ba462584621892735c493003939a6276905c9ccb143c5714cef9cca068c0d08fa8910f33bc83e8887224933be677888703463eba677ccef211d37f66fe90dc8913122426f4e4187c20f945fc4e379cde2b1a4cdc0bb133636d635482b30cfd119623293a299db5f24c784c8f8d520b3254fca9f19d92ace1779274955b031c1a94a7184ea50aa493c1a3200123a6388812e8d8f0ae4b82445191d21142254d7bb07f512468619001034e45521b1c23b14750b768ae81bf2235071e1b1942a816b17e405a86c7038e06243bf81430066638c280867503de1ec4acd41c78bf2249c05a86c7038e060c720841714f612420e3c1c70bde02d4363877f05ba2acc0e389270d9e1ee4743832f0bde17f43db8a710952534c1fd8353155a383455044a9892202d216ec4a905b92aceb8d80b4955f45e487281d5224929c6b5080b4924f1ee47474907920e39a47d381b1213d241e8b18fd10366421a254d6650d8e141c9db84a901890b7626f954d093a121c49384250a0102d60e385ef0bf217f43dc89051d0e3a3c05a81890122121c16e83a30d9e0cbcb5f87b90292050c006802b01d629c45578c9913aa0dbc31142dd816a06243dc8e8f0f6e17f436781432a7a36d40158c8e816b071c05a82dd2cca241a05ac7b91d1e02d40c181c702ca00ac938890685bb1ee474785fd038e241c938802b05b9241e2fc87b91d0e241474780b50306024424385ef09be1edc2fe81c7120e5c5c1fd8e36816b39ac3dc8e8f016a105c07740b59cd6071c3dc8e8f0d9e3a1c19785fd0bf229c405a4aaf955e18cc5594e6b8bfa39f2734c1ad035e3f9a413c66b104d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3432421c3e5103e23d43e08d168ddf144c69685131a1e0f943e086ee90571be437886fb1ff616ea3c8c3e50a8e346c96888b50fa622644869439275635843a487231ffa31c45fd8d4f28be51ec695472b8a263512377c5e10d6e3502012cd2d181e347424c85db0a820092376ccfd24b2302236ac74d1a1e20ac60545138a26358c2898d370a261f0468c85e125b2245c4518d291abe4ecc1e046bfa8761bb231ac5e10d6d144e2898ca7196a56b46508ca3194a633c96c45138c6a144c69c95ad0f820f9420a8cfb0d223474396878912161b146868d350d7634c4302862f30f234bc5f6869728ea0c6c1fc96e48c6b56b431a87c107ca34ac3968d090d221e2448488991ac22554bac83cd085e04e46a7948718e118d6ad687c10e9a0f9431a86bb0bc21afc34887e71ebe349a35fc5e107ca1adc682463599ee0f94a5b89091132342c68b83cd2eb204e4688863518bd1ade548863fa58a532a289c513181e34e4ad6863e8d5b1d14c0e463f87ca3c544888d688c6b1a5cc4545138a26302c60e92d9122a1f3cc218c0c8a271f0428986351aae358430287230f1e342431f842f1a56610ca1289548c6b1afc13f83e50e9a1014a8487a70dde240c3c545139a360f9448886e90d2242d21b1c3630a2615de6ad87b90ae335543198d5e8a270d8c28987b9316a34c43198d348a270d8c2898caf0f72145665686331961144e1b185130f7214546ac8d151a7e0f947e090568a2b14542a183e50d0a27a42a2c6331a79150e3198d128a2b1a141f28d1713d23502289c3630f72144c20b8d590e46354468a8c170c0a1e3cad68d028a271ee420b86670d0a0f94277853f0f22242c484883b1132144c302874f0c6618b47e48c6d1a960034a3a861f183239f45fb45139aa65d6409c83b9311631a2277cd230c66349a1dfc6331a2d0d8e1b18d3906c634dc1b184ef077e15c41f285130a2a375c47a8d908a2b0f9428a88f50c6637621dfc3bf19ba32b43198cde877f34cc3568d310a2a1d2c30283e50d0a1ba4266890b1206220c46788d5243e2ccc99e92f90c6618dc31a80231b6e0efc821853d0a8615149a48d7b25aa4c8c498884505060a0403387c9108514563198d9289df13bc28a857199ba32fc9778cd88a2b13bc84c45139baa23d46c744ef994e34c469983e50e961a1435a86050eb6008c6868d1d0e5a610cad18539121627c444183bf208614f49a48cfb197261e448e8d2f212e2fb2068c44f0d6e1d3c30285470baa126482b88b7116a222445184f309de14542b885770daa144c31b95cd10b63c0c3f7828301a10d8e1b1872b1ac5419e9688fc18fa62434a65472b86c6357465a87c30e563f02821c7750e5a51a43c84fc187ca1a1483b8d1a8e57346c6ab874f0c0a0f943428d2b0a7e610c7e4890b119e18b496082450f0260b46388d4f1f1e51d4bde899107f617bc9e6436386c61cac6ad4a63b0e6415a452d26130ed1cae1b18cb30d5a1cac6ce874d0f4a2454975906a8e5734642f092d9123222246aa844f010641ba376d1c30b910d8e3e190670dda0d8c68a86bb0bc21cac20a8d3f0a8e4b4445a8d251aa25f342278333114a31aa395c6bb149236fc4888c4286c71d4c1f2874d0d5a1a1452486e91f82105453183ad2af224f4a9e83fb06c6343c2f095a30e5a1cac6dd4fc18e9a30cc8218c2a8ddb3f0435686eca16b56b46b246ed87ca1a14374874d216a178496c95a3122a1f3ca2284150e5a1bb48308d23089e229285ac7530f021ddc85a84151a161cb429f87911212344cbaf83310666056462f800d075a3f141b5893d06ea0fec316823b1a2142d61f286850dd2302a853c3e511e942661f28d0d11ea34b284bc42f179941de4f48d44a0df56b4683506b9a32415c6a15067995e328c65292d90e5a017a821c5e11ebd3f066928fc11a290f2e9cf86ef0795298e1f2874d14c634fc68790610d0a1abc82150618e5a1cbc63050578baa3fe2829c687306141461f28685259e1ba448a87cf2889413e481931912121dd42a397649ffb151c0cb85d51ffa3fe2422c685091e143c99192d5097202b44224eef87ba3bba825d4252eb131e62f98886985b31e45208c2c94c71d340cb8a490bae51dc53150438bc2568a452c74f2a722294abc5041b0063794293503f894e639a37ec78912064c640cb85b90b6e197c37e92ac9e8b129c7a2828b1bbd3f1e2028fc6a07b0d04b8c50358fa62434a5b503389324af4968502fa00e1e6c7fa502581f64dfc7bb5017881a4056ad889ba8797065c1e5865930e93ff619987291ff71decc5d4ff9832e562a7f4c5472e1d28fe202986d147d3f263978a769e9b1d347a64cef99de3f227f0c3f906a53f7e19c839e924f46344939154844308847744fdba51e3b72777c4051dde239a7ecc4510f360d4a7eac0a9250d0c1607383048f230f9434287909fa70fccb7643058d960c64182422f87f20fec19e822f06e93f462e792e89f8b1c643868fc49f9342247e981a7223d3f1ec0e923b147d0d1e149834704393f1638d95069f8719e42834fc1a5b24b14c214fbf84d62daa7dac7810cd219c4250970c9ef744840eb90de9caf3dec72b917e9f5f1db489181e321993eb652d8c4f21213eae26694a517592df6014842f16f90ee664c8d49077235627bec27507292abe7be8aae8c4b1894893917b03aa) (ReplayFast.packedGroup 6 0x18e42f0848f0a1e2a445498c3e8bd3309c6198c31091e5042012c9470ef609fc0128d090d0e346c6a28d2b0bd2123c28797a5151a22da012c27f128e101401287910d0e20ac42184051a82343c3f095cb091e2c72415c687080a5b3c68592cf091e143c4154843832e5d6c37589368fc31a1c20287e1091e143c41595cb311e3762415c40512322454441989110b212e437d81ab253d1f866cd86391b311e462028cf919fa33dc67d854113dd1bb651f840504fe26544778d928dab30845248c1e804b101413f86d5004a1d342f0988f0dda245434397cb28a11b5636a8d0c848309043afc7bd0ddf35843198d568bd3342468d8d2b1a9e143c1e5c60311b909064a395ad0b9a1ef41e58241183230246058c0f0c72123c28792d91526304a1e5c5cd07b20f741e58f29001a397a120c5e9097e171424682410d121a1c5f345e9880a09fc2f4864f0e8a29048298c5c8c9f1dec6938d0518da34d429f8687091e0ccc39a874d0bc23e643f045e998be343451b8d0a8b570f641f096ed17e9129668d8d391a8a12940cb849920ae12fc45b88bb14262fea289cc111816298c60744a59a72351463887491ff90f2e1ec83e11e525bb45fb863917e10d8e6fb925b032e3502120c27f080a5432021c6eb1055003e0078cb306c65a84021422faa7a0d4a021c363008608bc2ff80c2845f0d8c021841501ce3c9c98e84a50c9e28d2021c363008608bc29587c280870904007804287631b0cb7e96831f8509061b1824106c608bc1d887811e4e18042e583cb19b601fc07196832a06273c383870f0e324f4c6ef808d07f60dac1a943cb845e1f0a1d8cf270f86129c66d807f01c6638c01a8900845f003c0218363045e17cc148422f801e010c1b1822f048317dc148422f86c6003c11783af052217bc1e5422f845e18042e5822f2f7a0fe43e08f2704820ec4046814907963bf4b41835287630ec41e5d57b2a050906044808501ba5b0c0a495bf2a2a006423186730c3a00bc01a82412c6a4f5419380c5120d08be79385ab0bde5b0c43598e281871054b694043ad62358c69b8c1b1a8610144ca400f86c65a840218cb506c6003c0218d390f82030c3e083cb1ac2149c2268dc3037a35146958595045e065c3a483e52996252c48488a111f222642ba96f51f7e5d621e5c3e51ac21c8c68486910f12240c98c8fe91a89030e1f284e1037a16c403f95ad089a35843a487231a1234ac348853f0b2a1e24484889911465d641e085750bd2218c731404386c6003c02187c101860d161a28ca681870b6418281bd00fe56b42268ca127ba242444c88a311823294653853f19625bd42ca80c32eb1010e00783e506c614ac36186cf09c206f402180e7303e1054bc6931d269e174c70083fb014241242348ff323d25a4407d93528087010c60789111a39010e1e587c12b5a1bbc13f84051222010c68f43cb8f82144c1e586ef983218ae40f8c108a270f943e0874d037a01fc22683cb0a2652dc48488991146230460c8c0d0b2a5d64b7a853f0187030c2ba451398120f2e1f286e912221a4467c43c982722daa061c1391f7d003e0618363001e1f0a182c7450e9a337a16cc72d0e4633520acc70906625134a2e400f996a32bc6538cad02b21abc00784cd1206487c18241598ea60f641f58ca518aa1cb41d680df080224f2007c00f0792513a007c00f195a1d2c481921f259e100448487810ea63294be6833102b20b6400683ad2a723f141b592a906ea2594bcd42d9994a14fc6038cad0e96240c90f9325259e242c467868507f231540a481391bea3bcc859842f0aca17cc2e5984d215e328463d82d909662f34bb443c98e5a32921a2cca9103e32c2182d26d1951030e06187c2845f1c8c3a48333209e51c2061c36301860f9469c8d3313e61a1435786e9181e5c1c20a800f045e33ec6968d3102b252dc302874b12162914467830517d9030e0618362860b039c18282850a525a5c28182452f3d030e1f280c32e0e003c3af83451a8a34242a390352e1d0d161f283cb001e1054b8380e707ca34fc4fd8d3d19fa1abca5b890b1212233c1a295792a72057412282530c5611346e0434598ca0cccbe68d1e845f10541a28343133e4c742ff96d2801f105450085510a9e003c51a40c38ea61d7c0618c17183a305434286af20a21814524840118221e04606872d0a7e410c53b8331180200341d695792a723f14954893d2a7a259411740c38ebe0f9413f83c90a2610146ae8d451aae1a1435985470c0a1e347e480c3121631c468488cf0802149451095792a720574122862b0c5a11346a7850301c626f2289c0430ddd0f263af851308020f246ae86852d4a31c414885ef2f791d7e3a6874f1aad144e3c087530a261014c168d5d1a56355c342853f0c0a3f248218c71066200341d6953902b20dac3af872b8c5a353a289c7810ea60f9428981592a061c1c38c836b0792357434296a518e20eb4a9c93f1147609b4117c22f04a90f2648890511a49010e1f28547032e010c1e446ef9a7e41446a2451386620ce4a848c71281235721b1c3630f760d8c28986ef1ac6350c3958cc909321aeca088ce08e57350c69b8d9d1a3256947fc46ef8a261bbc3958ce919c6332c2cc90670f8233ca395cca9194e207c3e08cb08ddf1cac3778d390f821e42395c72b0ddf1bbc1f2884311ea)) (q (ReplayFast.packedGroup 6 0x5a84007401991325d62007c0c3194e030c65a800f0006030c11980190f7e00946578ca9144a3282153c1012df508ce11982a72e0e1b2c0508be318aa32841f39333004a40bc2eb8ca8854f1ef43df8ca5064e0fdc6588be3180e3154657859507ce04e418691bf29be427a119cca70f7a08cc3df8cb50d4e175c6578cb1194a61dc48b8639113262cc6554233804a32a2061c0032d42030c69c800f000608cc2a380c30f7a0a9c1b18d610e4e1d241ad8c7100320ce4684976f062218e445a8bfb1a9e22641fa9546854f34ac061c00f0f7e0c14007800304660a9c18580c304661d141ad84132e0e174400c832718060fdc7b28c8517be0c348e040c3861608cc0cb87bd1a6a1c9c3a2835b1a66318c25f80190bee33ec061985d181d0c2e119819711be1f4c48d85d730ea4cf43578d50860b003c3df800f00060c1411983cb0616104c25bc6a50ba22524ba396651bca384a209c1971a6633ec5f686af0087124c52283e100850c2e119830b1a490f2e1198d1d0e8a175c7b697070ba212fc6068eef18c10c16007800304660c146ac8db706171abc52443058f7a003a153c7bd1ab21abc5248d3484671efc01282331a7d006600686a50ba214944a497472c723be400c42418fa234ea119c0250f7a144a012c5cd0521000e00787b7001e000c0128362832b176cc1387d312362a42012c00f004a000c3de81950f7e33720cac195194a1efc2f08d5925b2245c45183c1089e32b20cac7bf1989000e0128cb5001e00943de81bd0006065465f8ccd19be176c4529826832b0c14357926d122a4bac0ca982719490656357926d122a4bac48b88c1114622642a385d7197a331c39385952dea0f0446f8955290a4d3423884210c6606542de4003804a000cad68ca8846308c430f4003801e00943de8003194e178496c8919110608cc120850f091e1a1c25c9211015217fc7514241997600b63198cac800732f465f89cd198e33042ca85cd10d618e42098cc3005a00c434f873b1e525bfc0a383f718ae000c09c9751218d08ce44185cd199e32dc247850f0baa25e467240f58d120c3413d82a681a302bc7f64025801e1edc007802501ea0d8c0de8d1b1a8a34e450d80d11aad03d607a82330f7e34ca119c02501ea1ef42d584a50bc21d343df92d91ab2245c48a859511464bac95b8ff9089e37fa07ac02501ea1ef411982410a8a1e42120c6af096e3432119c00d0d4e0fd4b1c947509de08cc1208cfb1a5a0c2c69742338d5e343c5248d930c723632012c7bd004a1bbc1b1402581ea17343df87bd004a0f2c50684132d7a08cc1dc43cb8f7a03d427780250b9a12fc37686af0fc227cc36a8bed082608cc34495ad07951f8601285cd097e1f84ad686ed25b2246444192d5108b34143198d008fc32fdc3198bf28ddb1bb43f08d16908718cc69143cb8ef633ec5f68d2f0a1e09f41e5482b882a5e2a327c3dd06661cd47fd40f581ea0d8c3df8d33094a1ef42d5864f0bc21efc96c8d59122e228c1e0844f1925193e2d584a50f7a1cd4199853f0ef61efc96c8d59122e528c6a844a58f7e349207ac75f004a03d43de84a50c9e347469697a50bb61f4c48d86d3b0ee34d2327c7bd0a8b1abc52485138a8a3502278d8771a4d129601280f50f7a1abc25284b79492343a252cd8718ee364c2528d8a86230f8436942418bc24b6448c891511064bac7fc8d1f19fa123c28785d512f234ea07ac5cd0f7a144c07a83f71eca0814794864f062217848f740f58b9a20acad681bd01ea0904188c6391a5d03d635382990d5e0b4c2f092d91232220c44488d50c66210c39d8d01091e143c99184b709e209a407c831101e9210e31c8d469057173432793490a7a31b46938d351aa60ccc39a85e10cbb181478b464f8d5e1dec6368d271a6a193c19987350e9a4b6429f865d2809144e2e687bd0a260fdc1028f291a16317c5f48cf70fa23442289c5cd1a2e144c3f0c6391a211e4669681970932176c3578d3517da61dc48c891510b2250236ac9f30da91bb64f286ed0466104a376c9e50dab5af420945e98c6631a22eac50f151909064f982408a272794120c41304625af2012c241004a307460586bb0a2500960128363048200943de85ab080a1efc6ac8745303a24549758d252f4a34fa2d5c7bf1a2912963a2835a848356b412080250f7e305a120c02504820d8e3df8d5c8483173412083dd0f7e16ac0068c6a84831ef435e840504fe17343bd877d0f7e1e9ca858d59112e1d14c0e8a41122a170c2e293390e0e1c3c334848d0ce223641208363097e5f7468a84a50bc234ca252cea32ade297a1b1c4050e8a607448c8a41185a31cc6428a172fce3232120ca4d19025aa46268dc4804b251c120802506c630744a3851286c70d8c25283d907ba58e40068c70894b17443de84a51ac10d8e3de84050baa0d8c0cb896d0dda0f641ee9639001a318a1b1c7bd0d4a0d8c1ec83dd2c7200346324363880a09fc3d3889706c61d145208d2d18ca0034bf38dca8bab1ef4b678d1f0baa0f641ee9639001a31822eac197147e37dc92c402584821ef401285e9185e30f46128c53188e30d428787491b8617543938595246e0d6ca0d92b317b63014bfc8c4a8bd3251c36a85e90f22124cbb788b70fa6220c48d87e10a1e176c4bc9877151a31223f0d87118511e466228c371856) (q (ReplayFast.packedGroup 6 0xafc48382f3139d27be01284d30c02169431d87c293d359e44ebd0bf034245424e7ce532de6041c2088267095e273c849918902e6014423684e32df5273e01d803d2109273627184e920b526f66278fad02de41924dbc7612fad265623d847d08ee47ea4c4c6d70a4106b60d68fb1034641fa0d6c1ad03423f2a452c8a52239218e43188f8926f24dc8c58475230124de23c847323050ca61948a7f126d23a64d289ad11d200da477c8ef22e525b63ac89309293058c01242f182260bc4b8644d3804a058c26989490bee5a0c0f849498c76252401287c30bee1d643f08fd89293134c4a3c7bd0ba524de8b6817302ee424247fc8ff00a2012c82c48ff8fb65bec447876f2cf2163e274905889a718ec269858e8a3311e428c935d0b3d1d5613497d68b1f17443e144d391fe134c3cd893689a700943a885f70be63c9c4a384d30b4a1d440b188f10b1e4d540f8871901c60bcc3aa9664928f00944a0c7e1127a0d4a47fc02511fe1e6c49ed2b907f124ee0b1890703e524de3c996389263058c61d92c691ff00943a885f70fc20d4c48388fe924313a4812417982f2422c0ba917282f305e40b890b0920f058c20a980891ff17dc47ec32b004923e6721917091df60d489e48dfa0d243440d38fb891bb36cc76e48d9a0ea069484448a58352421a450c21511fd2206af094df0ee5130e05c84c290c7218c0d281af20f9218e89281a9211d1f7623c87dc908b44dc85281a122d520ae80681a1204d1f860a4814729be55c22cfc4790b3d1d5614389ac8c77009420c81630eaa18ec0f987b90bfa082c2c587918e3a0b8231dd6a102c61d540448087301618ec3b892b089870a243538e3f19e219fa066c113019a130a3a3c1a721651bce0c296768da70fe41ff97192dc61c6c1a48a888ac7158cbe046b98d8a60a234ac1a7218d112625395030d86112438c89b10cfd01863a780608c571d1c1ad40258f1a00922eac6bd181516aea798f6518a9151eba98d3e8a5b392462a83e518dd0fa647e86f3264908ce11983e907d62f82224c05300b23cba1e5c7911ac509463a292e2848333f45f78c650482347a012c0c3004a4c2a09ed8770a5a3502012c13d018600941e58251202e1e6cb858449261e5aba224c20b041a0c3452f9267028a00ac22480ed081a07da296d8710da50c3618685db0bae3432128c0c3027a5c2c20682512cca07d225bd1672266068c7f54411a2de5d9c85443cb818604f401290170f361efcb858d1b1a7235145fd8d5d0d121de435894c1261a0c9cc1d82791e6640ca186d8951a1d009609e80c3004a0c2e1f8930a804b030c012813c85c30e7c1cc8f31133109460f992671fb1009601287bf0f7a5c2c25b840d261e03141288327061610442968a3105c20f2c18688448a5b1de46388d0917f63574c1d83e70b5510466328d3f17de33f41f39753015e3f9c3cd8fea879734cc3e58d02861b0c343bc80af1c4a3fb429685d707ce318a185cc1d182e303c6088a2518110b865fd8bed0f962f9a09ec0c92d420f2a064c3cb01860c2c09e840d202a51049df80c90a5617541708d63270e34dc5fc8d431aaa341c60d85d70a8e181434a849304f64af49a542e19e4e59c43c184108193358c3e18d37081a40546a185d71ab61abca208bf9143259c400687830ea6491ca9c83ad048a4aa4c3887cb1056355448c8d0727aa306c961883f04f6113417080c91c25175605090408b5702bc712852d815e124c49d413d86160f2c06187832ce21754296813d0a563c9c20880c3079659c43f081bd142a1034a2090150b5630643158c0e8b571ae434983ed0d7a09ec2d5886329c233ec698890b0c0a27122d5c6b904f61a4c1f686c30a5600346a08d3d0b5618bc4858d3b1076493a050c6c32cca4ee4050413d8baa1034a208251081a510480a800d0d720fb444094e11206487c09e8c1730e2303a09ec3ed29c2240c90f890b10761af49368d351a6618e404098851a5e087c09e8cfa9103103480a85131a7d1ae65fb8bef103e2fb2296c0c307960c2c2ea96710f0622042958f270a5a1046147844901ce1044129951513ad14b606183cb0616175444085d5081a510480a967117f635846a28c1d0d2609ec391966912161f846ab8d090c0a1ae44e24251851e112496484110d9609441298921242a14b44cf931c91031bbc6ae45d5801a10343c183ad2ce21d4c954833b26ea491c2ea882b81ce28d4415842d1b81175620694412a721754c17928a90c7175c40f932710b70fb45fb47e18d864ee482092f72cc91e461f58c708f1b5c5c06143cb81865c5c1e546eda8e231aa36ac3ed17dd175620685bdaf7e28ea2a2c5330d36136a25cc69117cd104ea5b94a519f10f2e20983cb1ac634dcc6f8d188797104c061830b0796346c69c92d10fa62434b9394e317f50f2e20980c306165c9c25c8be91a1a0fb41e544b9893223d435d83ed28222fb2209c0c30826350c50c89c08827030c2098d4514422702209c0c306160cec20984b90b7a15141ec83ed17de26244db45bd9a5a27cc4e04545a5b2178448a87cf0a8a538435b8bf68a8b4b6448a87cf0f8215142d5cbef2992347a2a2d5ad17fa1e3225ccd0f13ca2702209c30b1102030a185c0c306160ffc98543cba9c2151c3a685d714650c2ebab80c2860b31e42284233993e0f9c5ff40c38006) (ReplayFast.packedGroup 6 0x16433686750e26266c1bf85bd0da51476014842f0e1a19b433a87190a3a161c2c6850102760d44064951100e523fe09d88ff1d92068473f48ff805200fcbd88519009e3c62039c029007e01cc47f8f8480e700a401f8073115e4d7c2aa8e85270239e2500c66d0cea1c4c1ff837f133527ee7ed928f1d5a06a473348dd9b662374b168e1e859f3d7416783e293e300941074027804e01dc0a149ef9d3a3baa4f4c37130360e524e7c3e107da2dea4dec089018d250619c89410729269e0c9819119512526a6a8e7692835e6c1ba493183463f9234ad0030d2a4562490d0e11f76068c869479d8682618c3ce971891d3577477448d988da114ca1a851e9187065c5c348a58dba0aaa415c82b2061037606e91909143228445281a5035e41ca450d1632dba427a422c75907351d8e94184608db739b476b81a11d691a664d183d689ff1d14a7f8762887b228412a43b18ba21a94ba342eb91b221120d6d26729be052404688e8822f06b427f40dd8346400a012c0010762009421e818b0f824cda012c00107621b8437280251186037408b85fd02c61d6495c950f12da16242c581eb082a1c749b3826f2fa61a643df820b07f233ac17584df042a5a9a34cc3b1022e09bc2fe802502c61d642c587150902162402c92b903f2000437086e50dba06f49ff970d0f3e12bc508852d08d25f1482491e9124244fa06ec8c3004a1d6436d80250eb2000406e8698918717dc00083b10dc21b7401289312572230c0b1950f0eb2033438a85ef0b15033608980cc926300943ac87e0819b0334b8643b1804a1d640b18001087a0ec449885fd0316162c38e930504e21f041da4931804a10f41d8845d8eb217f449843b1887a00943ac8163000207ac1d885fd0f8217fc79889408763009400092b9076211722d5c21b2fd911760128001087a07ac95c875902c611742b087bf0fc217f42ff820b041a14b42c485ab011e2506a8e980a8b5733ac2d5418f831e5caa36dc7e108a110f601292b900021b6c1d8c7bf07f1037695c83f907ee02e409f82b3087a058c49d81f1236e03741d846db804a1d6422e86998fc21eba21ec6990efa1b6c08a843c927b162c240871d1355241e3a887e091fb473489c81ab1fdd23ee3b0969488bb0004012845d0f7e0b7e16f85d291d323ec2c448e189d243da46cc8d9035e5ca222ec001004a1efc2fb845d0eb2250222ec5ef0bee0004012869b02c61d64478893b03e216243f087150e3237c422e80a091873f647f0480f94b626f23a3d26703e1000600080250e8e4a723b4c6d7079d1d1e000802505bf17bcb5a42c585660b1433f400185be578c000463b990e35622d5d1cd2382099cb6b90b3238241248f591e9007605d4083804b0fb9134e2c48059134d117622e80e305e60a1c47444818e021c1c2c5400180020b7c26980250ac212043ad87bd0b564ae429645ab8bfa17fc0fc91e9216647acbe281750b56229c2cf45ab837a4db440088e52202079c89f90490a0b03ec2748f768903000416f820d0bfa134c31d80250f864ae447887072c725bb406385ab06273fcc3a3913e85cf432c407921280030094173800085c3137c4ce876880030b7c2fe80251292162402c831308b6284412b820d0eb2082c478871d05c207ac2a592b90c761f0c3cc87950bfe134c0de848111c2266413a96451bc6591c000448185be17f4012858900b2116c508875911e21c741cd92f307710c4e18982df041a25240128759041617f4478871d05c207ac2a592b90b12016431d87c30f321e542ff84d30ac206f42408f3111c226641da82752c8a591c6f182570003265428288c3000244ca461cd7319a618e46dd819719a114164ca84f5238a000436b8f4289eb4834861855523f900068aa90d9205645648ae810702de0002189c2df041a25240128759041617f4478871d05c210540f584012572162431d87c30f2a0e841cd82451e0a602c95384691bde0e8416f85fd004a1624226863b0bfe134c2b081bd0a0a13d489990f90626472227ac3a109ea3292282c8c3238a13d627a81971a7a14146a248c3995a32d4282ca3125f21d2cac744f5a2aa4364815915d020e013402d800189d20002240d0fd23a244e48ea812308f2583c95391ce85cf1ef449e42df85ce134c01285f9090227543d792670fc253e40f981f10b121c2cb32968309ea0b7c17e954089030b9c2fc802509a618ec46192670fc253e40f981f10b121c2c3a8810f090213e43e1850509ea0b7c29d879909ba0bf404f48c385ce0094269845111865a0c292893a91874ca4012481b80523a047748ecb29da3e522bcc8c30ee510468be81a31fed0b9e269860129be0b9c22843798afa15e2173c02509a618042d294df0c760de43d786c7057202fc3e18327027e3954352966509460b9c0fa4379804a134c30085a529be27bc3be87af0f2a206c20892b102c61d641958907128609d40f8837902a23b1473d871e903723f401284d30c02537c729810513de1ebc3cc8ea90efa06f40bb8207103a21e40b192b90656241c4a181f107ee0544b4182b3095e0bcc4f447db809a205c40d88011da61f6a4e6c9cd1cd123f64f7877d004a134c30085a529be23f43d787950f32273c9588163120e250c13a81f11d8a054473d967c939f009430094df1d521ebc3be816303e25994b4180b90566)))) (q (q (ReplayFast.packedGroup 6 0x19400d806b1c760394039801b00ca3b2caf18017005210bc30580b903563d74c2f836f2bde5f6c6bf40e580363e5403280291d0215541218073896617fc7c5406b80ca308c035807281ab17f4032406b8052006c7ca84750f7e019400b8c231d024ce47658555024201ac0d4964f16362c8c592881f0f7660b2035c01b2d06396c0258f9500ca308c74081750052536414c84750d9e00fc7ae86c7057e3cd403588bf1e1102e607280171605019605c85f9003600a421784d5017218347748f8b02763e6c06a98e30906019423085611d4a138470b816b03960b2410096832bad0b260b5802908e604ec00b860b103a1f6c43c863d0a3d035600d8f9b0cea00a47c584730cda19947c085010842138c16486cf0f761b9c28f88d9305a223c445862910ca4db478f87ff31de14442f282d301aa396a164c01b1f16138c014842f09aa005c30582c9192a63a421a8da50c663682164c0290842005c3058d5911b218bc6d14243802e182c6b740b981721eecc16801b0cea1c64121852b0b8e3e6c6cb830c8487006c300415180363e6c00b860b1f2a1c3438c85871f02159455e40b9802e182c1dc4073803600a47ca8e810aaa01ca00dc01b00b21c6438692fb002e015430585ef0a3629ac52e862f14c1006e2f985ef003501ce00b860b31d2090a00dc5f7003601cc3df879b002e23745a740738b9a174405c8029085e19b438d86650c1e2204b8280c7010e55a4373879b262e27ec1648350803717dc03981512a7a006a089ce1d1541006e0a8801b07660f44a8781130c16183ca7d87190e1a162c014842f0cee1c6c3068277304a122c1d184671172385c1cf82172d050f4600b866d0c16199437383b887671c64386858b0e361c14a83867707aa1834b328ced1c2e07c4233851b16ba2aa45da8b77139e065c75d41518036005c38d860b0c1e05444fd83b329f60ddcbef8e36876727ec00b866d0cca1b9c5a743a3802e1c3433687c314164afa121c0170c16371a0a8c01b0e1a1c6438d860d13f604bc0a88ced0b16385c0f8846709b1006e00d807396fa19d438c85c90ba5006e285801b321a54f41d9401baa7a090cc2f85790e1a005c33686650766006c70d86e70f85006e25787190e1a162c00d8073074663f4014803f0cda1c6c389870509c24fa49e9808f07a214742de87cd2df62c444008ee51d3e3e14750884087671c64386858b0c1a0eca2bcc7190e1a1c6c38295071101142e33b871b0af2605415c83ff0952142c1bf83748af315e438d866d0cca39bc37386770e360f5c00b840f0f8515e633686650a161b9c00b870d0cda1f0c1bf87b48a171c6c38c870d0c1a04bc2c58151076707c42648e1708ce146c5c242cf84ee3e4200bc0170bfe00a421783b30bee005a088d33d15d9005e00b85f90a16169408887b91d9e19d438c85c7059d090e305860f057e090a1d9c4d50765090e1b782428a1717bc00b44dd9656178458943b3822200a4305960a859319dc38d866506ee0b2458743a382763b940838ed6859f294c7cd40179f4a137400b8e750cee1c6c1d187bd0be6617c1ea82ce874739d40c386770cca04540a4985f0286009c1d183b3005626e4b1a44dd8eb6005c2f9881a802f005c7d244d98a362aa200bc0172f7a57821a8cf5912c639ca00bc7c10f7a005ca9f875b06a219dc38d83d50222182c1bb8acd15da18b4565435180523b747ac8e7329da3aea00bc0171f4901ce1a898d504c23bd200bd85f002d006e77086d2802f00a421787c10e1a1c1400d85792c2a01cc088875b00523e547c58e81002e38ea039c01b005210bc33a86650f821c3438285790a15006e3008719005210bc38686750e361994382801b09b2137200dcfa52f7a1ef41fc96710f7a0fe433b871b07ae1ef41fc87190cea17244a384af005210bcb0a875b06fa53041bf8a011bd6147474a801b101e0164039451988e6005a110c4091541044611085fd044204442f795d6844308842ff85190222575a28cc5f30443088408880290e1a19d438c85190b8e1804a9e87bd0f7206142c580c9305a083c7ca8e3b1f363e2c7528ecb021611d41ed84b303ae409472d4519805210bc08886750cca142e26c870d0e321c6c38284ddaa0e251a1a8d8d51e450886088822111d217f4088822111d217fc014842f0cea199426e87190b8e1d6c3dc982d1f2a38ec7408f9b1f1604042aa8175096635ac2ed85d70a3108862fb8e19022300a4217867506a216b4110814300561b6c28581110bf6391a285c6db06a216b41108143005618342d298e30a1617e472a450b9f3654f433686752d06030428581f1099204544e68da9173d220649580b90ba5088636d82210bfa0d4236dc5ef06a116f6b0d851d0b790d463ad8029085e0d442fb85ff09aa308cb418e5b1f163e547658e811f36076c27480fb1eee11cc2aa817526e10d467d283510e0a1c341d688808da73b9c0b78e8a8b7b006c014842f2c2a00fcb7d8f851d425f5a28ec04f009a3a421a8c2210f821c3438289fb0af21b6c38c8029085e1ee43de871b2a0e1d6c305860f0be6251c25787732c2a09a428e85bd06a257f4af88e672bd237122dec2bf13190d463de860f06a209c412a8a3b0b1b53041fc435186a204ec25780290f7a1d6c01f860d0b1a599470b962108ce158447f97b11f2e3e142748e588b1b) (ReplayFast.packedGroup 6 0xac2a889012a0619a49e3845f0c3a13245e58bad173601a45d140d580160354bde953d0292051c012808b010a00ac06087b917260e1c38940d580165ef42e9953d2f8e1e840648149028e021401585512a0603ac26485c90cd218740648e4a80170354577800b01aa3a32096c5952191035600585d3057a002c09682c50f862e3416480170ba61e04192833906121d5c20b92172e2e154406a965f0cc61c1417889652c7a0fecab685ab04a90b265c682c90f850cfe1db83cf1e810b2620782c906a60feca3a83b885930ce4b4184c906fe39bc26042c5804a1f0c5c682c50db65c5c7f042c5804a2e343e18d59081e2b341fc83532d063c2c477837f0ec20baa096c00b0ba604b415ec6752d6a030a155cd27027231b2096c00b002e174c3e1812d05860c9419f412d8f86105cb8b812d07f60c9c15e8862825b174c3e19717025a1f0c3ab87b50ce2597c20b87810b921c1c38e80d52b8a217415583f906ea0e0c3ed8d7885571c146bc412d8ba61f0cb8b87b3002e1e0409683f9061216fc15582c50a7104b6431835305921b5c23388a0815732b45d5891116c9002e0058aef0016174c3c0812d0a925f1c05587372c622baa096c00b0f722bd409685d282bb2b5456b412daf7a04b4241815d2faa0ecc246957b075e1124bc680db1322122a246c0170f02172426584ab095a56cc01b94f104a611221d9d7bd0765120e00b97bd0eb61e043b3957b2f5e540c2e4876d0cd219c424189bb29e20bc433283f914f255b467883e30c19120e24686af0802147448c891511aa1f3c2858b05162e2cbc5a58a75264504b6bde812d03e60ecebea8415076504b6bde82432af60ebc24189bb0cca18f472b812d0c4a2b948a1855520f1120e550838789923bb46fe8e0d1c4d090e00b87530f02540c2e484cb0eda12b4ad984c92b4e0e6c17c80f0819b0f9465740ab802e0e1a005c7b90a36174c12197c70ea215242e48669091a002c30e80ab002e00942a485c9095a12ac33886690f020584265803709060d4c4e987052d065f74066838d311a1072241c0170a92172433e83f907fe1e741db838d079e087415f8f40815700944b78bd1175a2e6c2418fab16da2f2c3488139121610d40558883211a068c25d451baf7a174c12197c7067f15243c085c90cd219f433884ab095a0b241fc833f07fe26ec0b0840b071a00dc10e82bf1c5a14e2164c01706a6218c06682bd8dae2282121d7bd0f720af46ae85d30a36032412180170f02540cabd8767099255b47a0835331360f3a121c2bd0a36005c3dc80c927e6174c3c08f412d06132417887530ece0e341c484012af663642e48a1d0e4219a433897dd019a4864c46841d1ee628c44e9891507b21f3c12193dd0592373228dc7b901922e3215ed7bd05790c362aa81b8857b0c3415e87b90192174c00b84a70f02540c2a7957b0a361d9c1fc84c9137655b444386d71bfa09dc776430d857a1ee40648b932f7a2e442e984831f56240c90f86af094e540c2a7851b061a0fe228dc35310c65a0c36b85070a062284a988462861b26ec2008a1525990af6bde82bc860b61a43968b82857b1ee406485d30f020c34182852d07f223e41a987050dae1074450801705790c163dc89950ba6274c4dd83ff07b22f346c0851b1a12358c68d84cd091e143c4858fd50609146e00b840107b21ee4064875b0ba61e04a60851b0fb61d9c1c688d12af6172490c80231c5e206c7a086c716f22a7c407481b8bce3652407cec310a22cd23edc017099255b493a8539910e1b5c232451b98fe0e8c4c7430d8f7203245c9851b0a72120c1fc830d11f114e63dc8b9313a626ec1ff83d908022f346c085388a372e9c5d88b6f177a146c09c85e1218914e63578c7f0a721d345c2476d954a2a745548ab5156e4b64962872483973dec0e281cb21a10b661f282d88e374504be281a31fe91c6672b812d1f5e37ec86947139cae3ebc6fd81d11241057e256815f2dfd1c3656e840515891c161a986dbad060bc2369d8690e5a1c8c59146b18e8a2cb2345c74d18711a063a2874d177519de0e88fae85e30bc433b81dd03a20794811467785e23e0c89581d920710bc61788677148e448a33bc1c5039e40a2178cf8322fd0af6b8282bd05e119d6b8b87c28cdb2e3c2ca8b848ccb2a842038ad28c7b044c314caa9154e2ad4558874d0e5a6062307c0172d1118367f890ad23b2477428c91da8c170c9429645bd802e618a2d6caa10bca2b9a186c30d0a1e2e022bcc017248d0cfe4d7833f07f115962f385e5161514ce17e841c8a3b1eac966874d1552179c585451b974e143c5ce45118f4a1d34573450bb0d21c943968ac889b31abc35d8b1289ab2e44241c3eb16cd119e15e9704889324b4210cac107a3101456943b3880224b21d1c5e5073f179c6864351880e3292186cd0917322e5c5ca85e114a101a621a806885934fcc64d8daf2a522d42121cd0904860b2448a87cf294a341a164d3150f5a359a121cd651ad217846ba8d651ad235c46b68d770d161ac47a6420188f6262200ac16b002905463c1844882771edc1b1412d838a1db2072c1631e550356387812c802b072400a40b98ba227b2039c16f145501ae237899680cb1a4c3404029880e29ba00dc7311471005e00d8029085e19d4332860d01aa005c26a93310a661d8c0a840178052)) (q (ReplayFast.packedGroup 6 0x6ec192923518c23174600940d08124b1435641bb802e0fac1928c6c826f005c1e593c10b3102b60568b910ba602b400c85ab000204dc5c741b9802e1524192875930c60d04acc858b0dee11340ad8697309a18841228f67072d04dea658903243e242c5c98745170604dc5c086bb259a005c2008b7f17021aec5c5860503722dcc4889879064a2d8c5ad83f90d7106e620089ba826f005c3c084a70d86336c5c5862f026e2e220dbcf7f060102b600c85ab0372174c0568d5f1a0e34a43a292411a3206dc2f386bb091e614448c89151112204c1559193230a463c259855503750aae0d081c109e611342c4953d1e825a0c80841b79abe1d146948d190bce614448a881322ae453c8ad84b3061904de34b919b0dcd02b600c85d3037216ac2098903243e02b40c89241026e1d14c288ca31376100497c8d12826f32c468b89bb08024c52056c017000216ac00c85d30826243440a8903243e06e4155874516be61441cf8937036a06dc0568cf902720c9462e40ad80761b3c05780ad2482342c4f18c0b17d204dc9ed831b22390e7e3a29851073e490468942ab802e104c48688151206487c26581b5064a0aaa265cd53073f612c97c40b38bbe02ca0dcc5ab0032174c6b18d09002e152419287590fc2162c0b081b9032217242658cb5095612b46f689d30f3a0ffc01b86f7071a22b20dccd2b18e204e4a5b890d102a06e40548887096641ea059c7450e4648c496f40198b56174c059801917260bde28d82f587b2274c0894019803202cc00085ab0c6a0bd41cf87450aea343468e8cfb05ee34da2bac5e50e8a174c2ba8d191a5261442ca89173102464a2bac5e507b20f944e98ca50e8e1c4a1cfcd350e9a345c6828d271abe0bdec67985085eb00042d580b3003218d417a8575073e0bdca6085d51a6d15d62f285752d060bdc178840b0e3515d62f285748e3717942ea8d191a52306c2ca98068bab1adc2ea87208c6b1a7468d8d631a12358439193dd091e242c69c85e30c6a0f641e5859928be0a2469597111a9d18d66b182f72e4e1c6a2bac5d31e820bdcb9382c4803302cc2d5801917260ebc28dcb8117222e1431a8b8e803302cc2d585d30aea1db400c851a8edb0f644e983e28033006417a4575ad06031406384c9005602140b240198aea179c5488f410d6e245c0988d37003234a228dcd1b1ac234ac69c851b0bc61d1e2ca96831f0e464a336c85b1abd146e28d8d608aeb2fa467b8d0d1a1602bc1a7c5e5069d146e68d8d091a562fec69c8595015e178c80242f59a2e34d46828d271abe179c35d874d0d223d7a059c0170002174c3c08f45002e16ac17a80010ba6336cb4187812a061c3c2a8851b07f60d4ca9e81471f4202cc94a451b802e1b0c2538781136219fc34b8b8317222dfc5c28b8f079a2e221d9c66d17050ebe5ad83ed17210d3e2ca900485eb005c00085ab0ba61e047a2950319b65a0c03f82f5069e0fec1f1822f845e0eca1a7c0172a06154436184a709c21e0436789b113a619fc1ec83ff0dc21a5c4ca83af0bca34d43a285e5069e347467d8bed1a5e02bc0e2851a875f373c7a0953d06de050c0048dfd1496059c134938f1bd2463a17ac44d1ac634246b0872305ea4f7448488a30aa2153c2268575038a075c1d78165011a118a2bac7471ac10d3e00b85e51a3a33ec5f68d37294a02bc4858903121a220c90f881516be06dc60781d112b24b3434b8657069e34ba17acd610e464f7448688151212228c6958bfb1a721d1c05787490a7e16542ba83ed05e91d1e69583c11a711ce660e873919691c863f386b70d2233da38dcd2b1a1234e4638813920964bd236dcdf90bb2381a17bc2f72d060bc4264841d071a1b14c5142f78d3a3d0417b96bf0d8a1b6a389cf4112665afc36dc41d1cad0bde00b8f410e365afc1fc84c91cae0dbc78e841d05ee0b2a345c7a9294e52e4345461d977a175c5e2460d8d021ea22dfcd8b0bca2e821a2c3e5068916ae3e080008a735a0ca219275309d146e21a8fd68a17124c342877530d2277ca33890a89771abc44984cc891b4abc543448b8bbe22c2241d415293d119e0c98a6688bf2e342ef81932622112699e8d508767072c38d43af9f6e439425990e285872ba457087cb15cd0af63dc80c88487090c59885d91675090e2ef85e5165102ce387871d083a0be41cd4069802e1324ab688870e261b5c1c3827708c9002e2ef8dda800300045778069001602cc3e184192ec502ce03480010016005c2e9953d0f021f0c55082c5001a1d5c19c8fa106d60e64045838680d30004577800100d21ee457a40698016174c00080692f7a05240a397630e8e021401585512a0602ca034c7a10ba654f4be3953d2f7a051c2a882428003002c0348001057a3564a9e81310ba635741618d5b04aa242444c8d252eb234ca162d53d0292051c042802b0aa2540c07584c88003005c03485d3058a19d4000832501850b1600b800b0ba60b140058069075e2e442e9878105b21f0a1d7c06900161f0c09885d30f020b645c78305121222645c1975917090b6600b953d099255b438987b1070e022c0be814885935ad406442c5864a06b215ec7a10f85035626682d930d101a606a80690f723572034c0d50016174ca9e97c70f420324bde806884ab3494a068d0280d354f4be38149028e023404280330062) (q (ReplayFast.packedGroup 6 0x5963678165170e34b41f78d410e8a12bc2f289f513f2347c2ca920f232605f448489031182487c54888bc82fb511ca6594711a760f641a286d52b6a31920b2c16502fa207c5c2417d977616cc5d741658166059469a85b331be3622047c0c9172634e46b18d61026e05e448193191a8a17640474179acd2532c5fd85992e4e0f2a0b2c0b31ab21b0c00b80b31a4e16d41a292f70cd9057e3a2980e826f1c8c3968dd0822300042e587c1026e358c6a18d5b0192044209bc7c1019204dc0af8d3f170e0ba43428d2d1a3e636c396944882bf117c0ae83051206487cc388b8482bb064c245413781922e4c6ae86851a7235140c9848d00fd04465c881931ed234da060c0170f06614a047c193292a2a1c6dc407faaea34aa00cc19316e10006000842f003201fc2e9969f2f322bcc3dd87b915e2057c0bc890b1212220c44c808f207e0442047c95515cd01fe00085d32d3e095400080190ba6030457a969f085e023c09b807f02ba2cbc5aa8b25162e16044aa415d95ca057448b891511321f3ca068af912aa2c0a0aec1bb15cd04de09b8b5516a218cc5a541378d62057c0bc890b1212240c4418899243e04dc0ae8165022213740be895525b22c520aec6b1094e5e3428086ab259a1c340ae895515ae1014561415d964218cc58f41379206487c48588830d6207240b2826902ba04dc2038aa88393129c28086ab0d962a6c966416589b207243d2408f800200642e980c115ea10bc3e0808f15e62b940b2890b1206220c90f822f09b2144426e8ae1123a2b8a134c4d90f564b3426e874d02f908bebc68aed08424be2047c0170f821d6c2e98af50f025a7c2178665045e18f427084a72a06140c280943b2af61b2c2998089011e57d43b380232c9237f472b8faf155e369c31282691c1a539a117c4d90a3a072648c891511061f3c0888165160a2c5c48e8b5082cb057caba411195ee2c8448e8b088183005c000969f0ba60c342e989c10182059400c86b1000210bc0888b2f16aa2c9455a859512aa17948c98897243e227c3d481c928f9044600c811102c905f657c891d161505e63c386d328d5059600b80c100025a7c2e98019085e2c9c5838165061a2cc20b2cb570e4e2d64c1b895481831f04000801915ea5a7c2e98a091382005c2e98781018250ecabd808f13a626ec3b383d9080218a41c38aee82bf1a143488b00822f1cb4572408d8bd6147a00cc0010032174cb4f97990f1a005c00c85d30f7200043bf842705ea110c0449717011a045c0b286a307f214b4798835305d623bcb8687610f661c145c7411787f62ab2046c5d305ea110c046877f0eae005c0be80d08033174c1648018803f0f3c99e4019822e0004b4f85d30032007c3e18e1d172601fc12a851a822f0004b4f85d30032045c01280c90cea4c1c2c4842705ea1a5c0af411780025a7c2e98019003e045c5c987c300fe0bda08bc0170619010e0cb804280d34c5c1a94019803e00043ad87c10ba65a7c50482bd00d2387408b816507f203440bc842706a6006447788630c22012c07d8479141e596c45086d704d225ac7834165a8ea109a08bc3fb022e034417a8353137a110a08bc3fb27e2005c006878105bd031e1d7972709a901a61db85d30f82000403482892e4e0344060871d287659741ea8089141e2a0415f84651e821da444340c1802e174cb91842680d3174c3c087c1000201a4383943b0556022404780c7065e221c23286d7067d01a62e9806907fe274a034c0170f023e3a00fc017000206f403486cf0f82174c21386110d2e0bd42218089011a023c234811728ea0b141da801f2d0603047da84c9005617242a48164822f1db4063822f0c220ffc39f836f06ca007e7a08117065233bc13587611ac2192c2f28891003d0bd6017803509562402174c5e51a5903460a3814900660e5a034c0690002174cb4f80d11ab6358c3e18cb30d5e282469b80292f7a31ba068c017000201a42e987812d3e10bc6ad8d291a0e358c3e186af141234dc3a685e50a7e1e9448c89171106226448e8a8b1a3231bc25385030a025a0c33186cb2e4e2fe49ea82e901a1002e00586da85e3380c2ec8df280d301a43e142558eb25662034c2550002174cb4f8a0900d2357465780cd1a66101c0c885e5247101a600b85d32d3e28243c082f5037a109c39b8069002e1e040de95030b92470c04493c709925a2417842f5802e06f42e9878105e90e5e046844284ab09543e1430da45e618a12ac0010ba60edc1868397079e357412a8903243e11221cbc5d32d3e28241cb80170f0606f42bc80698e1e1dcc3b38068872f1cdc213430d802e1e0c0de82f5858a003416fcf8f0557005c3878fa10ee500661a996831055000600c87bb000106e64d3815191862dca00cc0010032174c0a887c115ea0b7c5798ae515c21cb4348940d1216233c57692fd080206e433241518ba600640008af515e61f040888ae502a22b84573940d1206487c0ddd2d915c50546bc68ae10d622bc4573940d1206487c1e68ac115d6607434b815107a104460888ae4826f179496c8aa4822316b4570940d1206487c08840ad95f6177c551401980320b7c0644019800216ac00c80ad0ba60bd409b8d63002e182c00b8d2907b20c9491a81ad106231bc60d93130272346429c85e7308d04de00b8549026e182c00b83eb07b2) (ReplayFast.packedGroup 6 0x86c42241658f8205f439681650bbe2bbc5768aa101be5c1c2104179801603540bc8ae483772bc457185db289505f657792ef15c505e62d98ae702ca177c95c8aa082cb50f43a58aec828316cc57340d580162bd2060c5df3056512c56e408f8bb656149d3407f957e48fc568400b8002172c005807f011e350c3dc817d07de1e2c4819263018203545c340c19952281420b8c1080ff002c03f80c12e2e03545c840c180fe002cb8b80c101ab030c20c832a818338743dd87b916e62e345c786850e4602cc37e40ab832e2dd203fc00b00fe1ee404784170f76356c6af8cb3183602ac059c6330d8102ae6948d5b032606f43bf912b292a22ec9a19221035e0b64841408fae2e002a03fc00b00fe023c0c980c10f76105c05585410166240c98c9263293e16dc06a86c12d3210044278cb10c6632ba060c08f0f76030206acc0b140a328a060c193082e02ac05989032632498c5438c0f140a329a059c0d5019a5292055cca51a4e349460684030e4657aa047c1930f7602ac2ee949f0fa62434b6d83d9011e532c69340ab8eae103c3dd965f1a2e150c68a408f8e5a064cc1e94950fa62434a389869039101fe3dc800b8002172c0478d43002e02ac047807f001600040598d5f1a522e443a28541004a1f0c95c875911e20cac20a833919661c542008c1b032e60447e38d1907b239048db8217147a4a24bb540ab8002172c055808f1a8502ae047807f015609545c840b3811e01fc055c5df032602ac48a92eb292a34a2055c5df1a99023e03f800b0002172c060808f01560fbc059817d0f16240c90f8d410e8a09a4c288d0e816700042e5807f018202ac005808f016605020abc16109a505062e581ba8167350468785e70d6e0fac36a972718c902ae005807f0182023c05980ab02ae05043a2816511ea50bc1f28ca482cb328c68589110656105460541579c3a23d45c041419a2e429c65840ab816602ac95c8141122a1f3ca3894cb16ce5c9c1d741418e8a63b45c040ab81664ae45c7408f818201fc00580010b961f0c0558d41011e05f4a658903243e09a4286852708b61b0c34d849d16be05043ac817882830824620408f837606f404740ab8182002c3e1807f000202ac48b891511321f3ca23947102821c8ca6583e502ae31541f194751955055e00b87cf2cd21b0c34d849d0f064bdc33f80a117d6209c2a0894b085e06a42ae41418156246446780b30f86149c2268f0f27722e3c01280e31366354cc26824502ca0caa055c7c31e1e4ee40a081570166149c22d86c30d3612743ac80ab02f30a340ad831d1e2502ae055938d25f1050600b852708b63c3c361869b093a1e0c97b867f01420a4c14a8827006e0d2404780250a5e05020abc0252e0e038c4d98759065623c40b189ad042e0a5cbf24141801a271c0a08157012102ce0c985df01664c4459f40c180fe002c00085cb0f8203040bc81fb03fa09a66548b871a3e24441178c1083fb1f0406081fb0bb61f040fe8caf171a349468a89112e0e305a0fec1fd04ab5ef401241fd8d0a0c145b98b831206065c4278541263216ec3d1865b1f925ef479d41fb837607ec95c8b8c83f707ec95c97bd09a907ee9df84cd2572240c90f890917061cb42a08b8b0c0a1d2c97c88ed08020cc4bde971882f300042e5800b00fe1f04060817903f605f40fe8bc319ce36fc4888c43045f105419541fd897610041958b8683f707ec06687d5089107ee4588197194a2a3ca1e41798002172c005807f0f8203040bc81bba5722e1a0bcc0010b96002c03f87c1018205e40dd83ed07d607265fa972718d506ee3ea933d25722f3a0bcc751116205e41ec81a5035223cc49e41798ea212ec200903d0223003419d86988183030408885df02f2339c6df840713061cb432986591e0105e635786851952347c3968f008223044469f817d02f212ec396835082fb0f9465441118222057465740c182fa177c2f38d0f2f7a34fc06090611a7a304420480de82fb06ec0be83eb18ca057463541bb8ea20cec006817d07b226aa0bec17d1a7e1334481921f1e1905f63ea815d089105e634286af1e0232a209bc193144504460c9926a80ff358c00580010b9601fc6a28d61026e05e4481931902222e4c0be8d1b09324ae4478853d0b76065c65a417d804a1f0c9dc8f0f01c626cc3ac88f1135a0cacbf2821b02cb085cbb54111802e358409b81791206498c98c87c30d3606f40c9949f1a36127429386c30eb2023c2cc8d2b2dce32d439c865f109e0a34a2b84010b0631c47578f74811f005c361869b0f0624d4373407f801600042e58d450f823574342807f1206023c5c98d2b004a4ae40b183ad196a564c200884e811f1f046ae868500fe243440a89032632242444c875b0ac2064ca4f8d1b004634ac2a0872d143e355c04783cb18e204e454581b50ab211d40fd81fd0c6e032a047c68500fe240c4858d2b011e16641f6972717f5023e6ab872b002e00340c993192dce197c396849d24c61a143a886a1011e32d439c884f255a1b2c2008331051a4fa47578584811f005c41d89592e4e60ec5fd8e0f28f1002e00085cb019204443e1808f02ca350c36784af00162f545d8868112f625dc5de861d0a82165439398df2862483c8c988f71179002e00581931abe34dc00b874531be61d432b86bd24e6306c78d8abb1a31))))) (q (q (q (ReplayFast.packedGroup 6 0x14c02a84c9129d16de3a28daa8aa716242a9405780ae01543ab84191fbd15d634685748b5b29cc48c458f8b1e480a2d5ca650c6629aa2d4c05900a6015488884e92039161628189e48b0727349054581801a26cc00545778f7615da278c52d09e22bca2bcc6bd0f5913c629684f10a5a2b1a2bac5410926507a153c4b3054d15662be81ee8a87128c015840f01760e0229ccaf515d222cc5694533a20606fc8bb44139d8e104a1fac4c92a7a0fd2297c6911cd5149e10d93028a3b58340a9451b88f2553a288ca5715562cec2ee8b188a1b15a40a944f382d64f9a255c291095510ae017842b1c8d13c61ef8ad289bb21d481044d9804a2b1a268c69118fe1e22266c37b0b15132e4ad896712c1131e57983df158d12f61e88adf0977101457a44b98b4a6382255d3470b8512365e38ce889172524472446580aa4ef222fd69f1dc616a42c44269943a1cdc31195c52f5e09a4538441b883603220d8c0010c0103c6a2181b101e10d3e1b8821513d1003e012800f06725daa178c34f05e22f4a226c6b116621d245ab4449843e231a210c40d1301106e012891f001d104e0de84131d51103e1458f54839f3ca4ae041c5839e40ac83181c5206d073e20781c1039e4572207d19503b644a21fac3f5212a402c0ed907087eb0fd480881c121050fd60e781c520110f6e26384bd018103b60f881f3083603b21d1c5dd0bbe36c21b1cbc715be119c67442e985d229f21a2c68b0c190c2e34984b882832bd4574814115c905f657a817d15d10ba618582e91a890bc61a282f086a717bc000434f868a2ee42f285d717850d162ef85e51bad0c2e2ef85d91a710bce72b86770e310b361d1840e85872ea42108ba907b6175c2ef8b9e84a347cc8f88555217109062048c10845f177c1179222803b0664396833307be1e2400e89030cbe525a117c7d3123638220d7c6af31a5000600087b700d300043df8069000217340d78ae880d300043db80010f7e01a20d8c0a5018101a612081b104a22bbc00085d103622b8435780690362124c343941115ce0cac117840115822b4c13f922715d909460d88af4848306c403480010ba217343cd8af5257248d456086bd058506c600087b700021efc0d7c069035e003c01280010ba21df40d886a707ea058c195875906720e741a284d3051607c4b418eed059906c603481af001e009400085d10efa1e6c0b1832b0eb20ce42c483092d3e07c4b418fd905e60e6c9f5928a835f0004034830b004904f6967981d182d01a600087b700d104b63a28af080d301a43df800080d300042e885cd00d204f4096813d0b9a17443c987970f7a1e6c0d78b73170e2e345c18b7f171e065cbb783110a821d143938639116a2d6c3278b8911322d9c19c9546835f269c0d785df0bca32a469f8d411a5a101cae58639122a34ec42c8e052496518c948858917de3194a9e9490835f44ac8a081b1035e3f3c8419683037754f4264413d95ea17342e887930f2e17cc5c983631a121ef43be8d2b1a8a35844d38639319261bc6a78d1b1a7238142c485032a7a08247ec4069800217442e6806915ea04b63de80c595c22a845778ae915ca2bc435785df04a101a600085d10b9a01a43de8d0919fa2dfc6818cf91a0a1abc0af4069800217442e684490f261e5c3de879b00d22e1c69f8d1f1a820314144972718ca4c8409c812d1a5a06ec6e5412d8bca04b2062d55f17de02bc09e80c5048104f66a08d1f1a7e2e1c645834f1a5a04f42c48e051b9504f6a9e874106fe272491e40698f361e5c3c9813d00d106ee7028352827b124c09e8b8d0d5e50445c281bb06a70a2494883d4827b0edc2ef81930b721f4c48d933d294e1234c3b89f6818b4954b6f80d1005e03141a94069aabe04f45c68b8308ca29f40dd8589252201a20ddcb8d1c0a3262034d53d00d104f624985df032616e43e9891b089a529c2469877027a122c22f81bb0a965b7a246d235182d122e704813d08021d644e544658d5e2854971445f9a962fdc3e88c6c889b34942ef84f0889300042e687930f2e1e6c6a28b930f7a04ec0c98d2b2e2a358445a83410c7222646a797e71a721d644d5442789922a82210c3db0b7d104eb5f84c885fb4e5417e8348881f34e42f18d1a800317cc0004017802e5fc21f7c01711490de600b837887db005c379439f802e4fe21cec0171ea10e5e00b86de8717005c7ba4387802e56ca156c01705590e0600b8f3e86d7005c77d409f802e027a1afc0172e190b0600b82c086a3005c3b54349802e290a095c01702550d1600b8a3c8563005c158433f802e134219dc01712b10ca600b86f4864b005c4ae431d802e0c920f7c01703dd0c3600b919a8613005c6284305802e377217bc0172f210bce00b838085d7005c49f42df802e55aa16cc0172d650b2600b93d8858b005c7d042ab802e46da14bc0172cc10a5600b8ad88527005c1b5428d802e0bca134c01706bd095600b967c8437005c2c24217802e0e2a104c0172ad907f600b956e83f7005caa041c9802e0c220ddc01724a105e600b839c82cb005c91540d5802e4a6a060c0170cfd002e00b871e8003000400580c10b962ba2060c0c100161ee457895fb317103060058af30016000406a8ae50a8205e40b287c3037615040b280c10b662b9c78793b91542038c478832b02c627444d297e5042e) (ReplayFast.packedGroup 6 0x5e415f833f2fea2d1c5678b3716822b742a0861882f312bc0af835b0376175401a8fd10122294c35787bd089a1e9405f807103621a9c3be85d1017a030424f84a303e23a1c958879507e60f6426f84892bb216bc118818300aa04bc387860d065102f6159954c80e30fcc1ec877d017a01c4142823680e31744257877d07b64654865915d2402401c2fc80710aaa484a05fc5d129be18043ca877d017a1ef42e886a7028e00cc05f867d055e187cba440bf87b649545a440bd856605e2048c5d10baa1df40128091062e0b0c75182b302f2537c0d840918eb21f842288943017a0afc1598179067e06c417085a30b4e0d0c10e824f009100d61f9835b0ba21754257815f0d9e02443ac81f5004a1f842288943017a02ecb11848d0a96114405f89430eb21df43ca800b006a0e240ad821714da0bfc11540358a9600d426985910bf24a9c21541f581223f441f983d906b6175425781bb0be61ef41f983d90656105456084d915a6619457840918ce23f441ad85d10baa1ef4257815f0d4e07d40d884db17ca121c74385af29be060c18b83a3012260221d1d623084d0c5e01282c31d5107d67e883f306b61744257815f03ea0b0c18b841302a2457218bcfd103ea0fcc1ec85f283eb14c43398fd107e60f641ad85d50f7a12bc0dd86af02be0094529844d0f4a07d411bcac107a2182a0fac6a7082a02440fa83171692038439d95c5046e46ec165435b9fa217442ea87bd095e06ec0af835b2c723ca42ff85fd07462b941e385cf94a6173a1e3c70711e20f1a2e7c7090d5e1ddc22687a51232245c5a38acf166e2c545a0854109321864a4d94b115a50e8e1ad85fd0bfe1754af185d11e5258e43de84af0376057c01283a30e8a0f1c1619877122a4bac2e786232da218e469046238d5e31840129827301e2da22e7cd1f2da218e464443c78e0e1c04240858702b6570410780bd09bd0e8e0128c6d1a4e35041d196d086b70fcc2ea85cf07b21ef425781bb02be0f1c31183d9004a18943a286af06b62dccc078ca486b71d141ad88b3170518960128c5511662d9a311c02518ca1d143578ca9170e18861999860878f00946368d410c3a0e8c1e3461d971e101c65843c79c12245442c83c719610e8e1d18ba48b9f0fcc1ec85d50f7a12bc0dd815f0b9e10043068e092b962cdc2ed8b148c1b10043058ac1082a17ca2e7c5d50f7a12bc0af85fd0b9e294c288875911e2058c105820d0f21173e3ca83f30ba21ef425781bb23ea19945a49407259608dc26e448d81760afc01b96bd0d9906ee57a81bb0baa00920ddc15f0c3a06ec2e784bf0f7a5ab464e8cb51726346c6ab8c711a56358469c82cd0ef60ccc2ca860c8377187457a87bd0baa17440dd848d2bc6188462d8cd702724202310cd6118e234ac6a2862b1aad06ee0af8b9315ea17440dd8d450bba346a0ddcec703763aa230ec3f305125aaa306c53f0c0a1d3c47543b18d4e19547d4415f8762057a305c91510b22b4c4738ac68be714e455043b18be61e5435383b1057e187c305448d88ce1232305c7bd193117ce2e88f290baa1ef45a48025017117ae0c592772dd2042caf3988c82bf057c62e85d58a8612fa0afcd090d5e1a9c2ea83f305121ef454a92bb19f22b8467e8d0502be2dfa2eac5d515c20f7465045d59a1217543de8d048bab0d2c357874515c23284012833330c22dfa2e6c73127c6155a2dfc4f50dae4712126c24d115116ee69f85df171916e603b85aa845708ac9c68b9284db09b47be4235875208d41b845ab8eb20e2a2d4c5a50361163eb5c807682fb05f457945858ce619ac087816486a3060c1a84581919a150e2f985f70bde06c2001c0030b0114de00185428363000c0d8440f8006103a034c00300d10006001800086a7000c1a942f580060bd2088c00302210b8600182e089bb000c508432180060c8218cc0030631132e0018a348993000c4c54465800626ea1dfc00313a507c600189d081b7000c4e440918006036a041c0030a6d01ee00189b280f3000cb3140778006269203ac0031345016600189a080af000c4cf405580062672029c003251900de00180368093000c0484027ad42344c3dc83be8007009c3db800303e227ca001c00300a601642dc85848007012451085bf25b22464444805300b201542dc85e109ba24bc012800d004e140c0f887bd0006015c1f8876f2c7215ac04189dc8093014c02c85b90a0607c4264807700ea01e403d897f0092009c2dc84c900b2014c3de897500ae1dbc2ca895a80af07c4482402780a601642dc850303e21324497807700ea01e403d8057004e03244af895712fa25fc96c89150f9e61a4396895a804f24bc0f884c90b761194013895f14c20af42d54465925e132402980590b72140c2328956804f015c0f880b5125e13242dc805900a617344be89690d0a113c2c1858f240e143c4a985cb004e132c86081a922a5163e2dc805900a616a42b4858e8b9b119449740578b7624bc2648971004a07c402b80c883e3016402a8589099207c42e689570b72016402985ef0b0517362dc8f2688cb015c01241f188ca17f4029805503e116e62ff85b88b7f16ec50644c9837a01dc03a805300aa083c26441df83be436a2ddc5b90f7616ec3c2892f00ee01d402c8055041e17f42c480c88b73014c02a81f10b7116ee3df8a188b73)) (q (ReplayFast.packedGroup 6 0x115443d88330336067678883831e72499c0b98e70806701bc03686090c0e1814019802b02c229ec09280eb05a639c427081731e720e0c7888249106a21f422998e31e9d066e3048605049505e66c2832e82bf074c09dc13b03b6075c80d413ba052078486941358a122bba099d5fb15e204d457a813501961b3c0be813b15ca2b8c7328687026632e4a0692d912162b9c4418d9f085e1e043a885490b4a09a4575413b95ca032c5718e651232245444192eb0f9e50340af813b0a921d443c0868712f2367c5a1842f0b4a09a20afd827167104ee48a87cf15ca032c5718e65281a04ec597415b8bce178c598413b9b062d2a09ad5fb0f722bc2099caf301971ef474640bfa5b22b9a058c4790ad21472046c123149d01fe2a8803680d3100c24c85dd03320a6c37c86eb0de21beca57401d95c6113c576401986360a1424b40138b62006457a802508ce004c2cc80be80271efc009401995ea004c3df86110032004c03496cb004a0074695406980261e0c00c82890556009469587bf003b0f2c6b18b931e42346a00dc0690c01004e00c8d2b18e2004c00d8d5d0d06150457a8d63004a04e41f5940f1bea2e4c486842f0326192440a81b51a3607e41a9922880371ef400e4013803a1ef45fd801b18e234ac03f813904660c9cc1d83ff00265e1203fcac116a62d647bc808d00fd02662a190b2811b20f4410401d9c22357200dd4c1196a34ac00c801d15ea00940cb8b7117a60ccc1ee83bb00362d8448193ab006a2f5a00ecd2b011a02645688abf16a61a3c00e87bd0c722d5a04cc08d076e066400c98bd013217441fb913e81330234c5e83b703320ff4058408d876e066400c808d0132316405fc3f90163150c89f4099806a3572046cd2b00322b445a98683006a007600e8b5880374c649319773026900666958d09086a150400d80190b62023456f802515160d8cbbd8896811b342421a84930a8204ec00c87330512023445b88b50fa6232444c890d292602c42ae8357283a02645ac408d82760a2468484930a820064b8a808d261a0a2421a868d15422a2c6fa889b17ae02661f986a72e2102363088193169a2d1431687c116a5006e00c801b0c2a023444b80991aee2c1c058c54115150266046889710fe006c30a8019044a184c01e833302760a6439984931a561504a5e8a8b12a2056c2ab84b502020d5c23e89450fae4dacb0b80b1013259ba046cd2b00320edc199801b007a184c112861502664c64911976f0e66180c3bc85410fbe02342a084930e66180c3bc894519ea2d6497a890b1212220c44c84b5297a056c2ab847b02021d742b180ca811b006419987330c061de42a087df003604cc98c976f0926184c04688d70c4e2d32046c019003604cc98c97150b622f1c0ce819b06661ccc30187790a821f7cbb7827904fe2b04046874f1699023609d89450d4e4c64b8a85410926185400c82230c2600f410f82990e662cc404685750aae11ec44d8883297a02a408082cb2c2e0c6c3f28b5310ca1f24316891d017d02363a18593011904ce93193191aee2c1ca2b865f02690236b5e816324be0384269401b8036197c0469319026635dc58381358a825f42099c08d0036197c3298019066604ec14c87331a564c6430187790a8210d43289493129a561cbb787df0b9a232c2b3875d110a227425a815b020209342cf408d80360a04141865300320ccc39988c51022211c046861713fe524c2198431164e2954012819707ba2ecc1ae8359026a04cc13587c50e7a1f3200dc0190c22006c2a08cf902be240c0bc8dd30f7a37220afc01b0a8200649319457164d006e00c83330e66180c3bc815f00361f7a0afc019118a0234a49815f164d05e61ef84d082bf5c3c4309456811b211c1998d77160e0f74995401b8032498ca2b8b070032498ca2b93190c061de4249868d11ae2c9c21a9493129a561cbff801b119611f42b38885096a040436884e7011904ee57a80191a1234ac3e88bfa8183091c41986d8817f115c211401998ea320c05f88b72e2a2b440128018817f18446418a590d1a10d424989bf138623244419493096a52f4132810108f6030404c8973017e208c41287d70fca056c0588897004a4c64c3f8b708183320c21a868d110652f424984b502022324a4980c10c2229644df89c30c06271449284e70a3e4e3c09d888d193e4dac4c3815b112e226498c89092dce1e24151961682b7150421a895102ea155a060c68d190610d424989bf1386488ca009587116e22d43e9826508fa220c44c890d096a52f44a8810102ea1f5c41180bf124a04eca238c9e817f084c4b98228817b12943de84ee8123150c48f4071893a0cea02ac1932d9100d62e885d50f7a12bc0dd815f06b600d4b1c82051e5201c402a802505863ac2038c03500e217e429885352c721c1c38085d1040a0d6c2ea84af0376057c2c588f10fc2161c0ad81cf29ba1ebc3328ae515421444128841d038a0c641d840718f7a17441ad803503621754a6f8f290f5e2d2202ac5cf15c900d6257815f06b63f4401a809107e60f642e8807100aa0a1414580bd237a4ca42f94055806a1a9c3be80c100e217543ac87e112860154257815f06b63f4404887bd0f2a08c45a44071895e06ec3de815f06b63f4401a809107e617442ea86af0efa294c22687a5122e02fc0388ae5017a) (q (ReplayFast.packedGroup 6 0x21e091816d2e6501be0d5910080a3114408a806f021601447d9906d007206ac09183130bfa1a544ed808b041e49dc03696f10bfe297c2488569020211e4371826304ce426c04390a08117114408a85fd01ee114408a810b00de01447d985fd0d2a276c8368123037a053440588af100e21e452f85691002013410585ff0922040423c954f0b3e095c67590bb0966190c290405188a2045403781a70bfa1a547de808b00a206f40128a5f069615a42458555275a11fcb4f84252b821a8400685ff09ba21b4b22823900f60dd2028c06f034e114408a8fbd0116042c2fe869502ea5be42ff8a5f0922075c0588555275a0144b4f41158216079cc41408b80de069c7ff84510bfa1a540a59625100e202c43b88af011603de2c480a98f1a106a045c695034e3ffc2b5814b08de05d422896f90bfe166c52f8589092215540eb84e30ffe4eb45cf841f10e2110a037c45102163f34840808b041e079c86c806f0bfa1a52045c45121023f3408a818b2de206cc18980a9011603da08ac451031a1a540bf90d90ad24572045c08b04ce098c8998087225902a608080a881ef059c228817f21b242047e6811f031a1a5401c86e308f202a62ff9154810f0ad40e396d52e761efcc83406f826202a4228810b037a009452f8569041604c4054834b1cc6200c3fc9565275a20244298807009a05d40d98313034e00ec03796f106ca44b41d494cd00920404242915480df09aca9989b680db021cc824067ae7e1d4c1f6405d9f7a3fac7e68ff713c23fba028cedf09ad00fe07d96368067048c02681bf020a0b42010c05d00ce181450180511db63d4c0108e931d72048c0df803f1c9e026c019403f9d7201bc04980971c56042401f806d1e9501be0288edb00423a4c0df8123009a182430387c7100613ca036d6c11eb500ce07d803f1e960084749804d0066182430387c700da200c27084e5029e3d3c2b0942280db1824303855e807f181c301803f00ba3d5c23a806d087239c42578f5b00de3d4c2598e2b18460002037c05d00cf3d6c031c5f5000101762f78f5a807f00fc75c886910020084749804d00663854304860702461f1404d80971c9e38ac10481bd029901462fb8f5a8043019c788825f00de39c401d805d1e96018c0c080671e22013c0288f57006618243038605049620d4416883310fa03dc13a81151e4a00847a984792a9e1f6471580f3020a03ec6758edb1c9e3d3c0f3951109c2114a010c4850236008208ac06301ee09d4304860500ce3c44125882d102e01bc738803b00ba3d2c1bf8f49009e01447ab80332c823d4c24289b500423b6c08a810f1c56393c0e6972481ef01447ab847d0c1218140338f11049620bc41186031dee28bc031837b00de0ddc41a88d3106639c401d804f00661f6432386450eb60c3cbef8f2480df018c0338f110c121814301812524ce55241a58ef704b2548202ec05d2a7a39c202ec0511eae11d40338f110c12181402e886f1066097c125406d88ea0172033c38300c73ce40288f5700661814301876104d611f432388d310aa0e9a02ec6070c06155421d405180a20174788838304d63ce202ec25f00a354f4738803b0066182430280511e22013c125882d00ba3b6c03180671c9e03dc3e6806d1ea611cc2368f4b1bca3d3a036c5ed1eb5019e02e8edb0c1218140288f11049620b440b882f009e54f4738803b0c0e3ae40d081210f8e025c7158067037a080a033ce150411018e304860500a23c44125883510fa385430385610eb205840b1857b0afe0e2c7b08f4f0ffe11647a984e109da393ca8893cb272a56dc2e484170a210176304860500a23c44125882f009e54f4738803b1c2a181c75c812100c61f1a028c05100ce3b6a028c38d1e9254f41c18f391ce2060c037817100a23d2c243806d1ec207440ff881710e60172036c183033a01b42d74051830605c403783831e720e347a4953d1ce200ec0ce8e3303361d6c02895c31e9d06760e18eb8833705c40198477265d05c608281031ea63c9413784c880df54f473881a11d7101b63ad8e3280cf17c47ad405d8c0e18142b0857f1e9e11c422a40338c12181403680331db605c40bb816b1ce23ce4749838324ce3c44a8f805c80c7026c04b8e4f052a38aa02ec6090c060172019c06d0c12181430180331eae05d40b7817b1ce23a4c79c83831e22092c417882324ce01761a5836900dd00ce031805d00da385430486070c0a00cc749806703363c44125882f1d72048c3e3809b012e393c1048e2a833700cc749816d1e7205a47388e150335019e0198e9302da3ce40b48e711c2a019c788819b870a07ba033c1bd02da3ce4031805d00da059c30486070c0a180c125882f1066208c40480671c9e042c7b08eb902461f1c0aa8093012e15bc7158f4f2d5e0c5414c8275145e3bda033c06701363ae2037c22d1ded019e031805d0c12181c3e381231d7100ce033806d0c12181401981bd03d2079c75c8f491c9e026c0378f1104961fccb36406f9c2a0e0c1c98f3902e607bc738403380c6017403686090c0e18140198e4f00de04740928eb91ce2026c0b987c71e7220bc1c1824b1e2101be037806d02ce385430486070c0a5684ab392970ac215ec7a7838b08aa21ec419824b033900ce037806d02ce38543038605021600ccad09567252e15842bd8f4f0716) (ReplayFast.packedGroup 6 0x4624083856f00e611b48c886e3090e059c0b68dad075245ba007c005009e01740129683021202740f59665097e07b40289727010e0ce4b0f849d00d64ba400686a90342011c159809f06d60a34b81803300fa003c1c7800b01aa07bc214855280fb39bc1be909c80670014043961f2cca5a0c354806b008e0dac08482b3051a0ae4c88804f0342027402e81eb004a07b40289727048a003c26796f313ae394c836825b08da05ac019400f804a0d9c0074047809e0694002805d03d6599401281ed010e01ac1a581bd05321ebc03e84f3101220a400a91ab29fa46841b482b7239a011c8e04015acca08d408480150879021e002804f082a017203ed101034a43a2035c005009e01740f59665004a07b41a581bd13de35f47758ea705720d9c79b80471e8d0176104805b8f061e040dc4051ad4203b2027c0051d9a08240f690d903d644a4012800d037a599404e804f227209541be96b900ee02a2027c34b0742011c89982b705720dc2023c16b0206099c04a4015ad06082420a961f093a042415686c31e09001600a800500a2011c894802513aa0d9c89c817706de44b41318fcd01fa0d2c0de8094808f01440028ecd002a02a40c28025008b003407b85aa802b0144898800500a254f486c8fcd22522754022834b06de0d9c8969139008e013c02e84b7053e00548a482f9272a016a02ec2ed24e9013e002805113aa01141b3913906de44b41a591292a7a43647e6804f00b7455413180fd02d6013401c847b2ca5013e002805113aa01141b3913906de44b4131953d21b2457427c91510ade13847e6912901fa05ac238859c808f001402889d5008a0d9c89c836f225a0d2c7e691291d9a54f486c816b009a44bc023915903de013c02d915509f2457416e91510ade01f40a9405b80ba11a4236847322a245342be84252ce6016a02ec26301fa00e4b29404f84224364131912901fa05ac02685f922aa0174236847322a245342be9422808f436489782631f9a44a407e816b009a00e4027806b22aa043c9ca82d3098a20b442587cd074a11a42cb80eb005e011a035c21104c611e402ec0c112720b4c93a9132809f3f3489480fd21b205ac026803909c2248c8a884f922aa457416e80870a19011e035846122a10116028814700a204740028fcd225203f4a9e804529be0142022c2dd22ba4364894816b22b215a430d8044800b014402789d530be013cb898e3d008e014402e86690cd6038ca9e811b024605b40928ab3096e3cb41338005124e022c300832503de171c04985610afa3a8c16e812709c6053c2369643100d024e1618ea2800b013c0238ab3096e099c79680512a7a046c087939501d60b4c17c802f0242024c06e8005177e049a002c0732c4a0014bd14093809e014471e953d0236011c08780eb012600ac5598f2d096e05b4091804d13aa06240a282dd06de0534082811e824b013c0288e3d00ba54f433486630252049430085590a0104a6028804f2e26038ca9e811b02da04a414882e91d4504a6270804f0236048c71e804700a21e840458ea305ba13e4093856f2852053a093d18903463ffa092c4f92681038e027805113aa00941b7811f008e07b408d8123069606f4071405d809e5c4c4ea804700a201740de802503da0d2c1b7811b023e048c071410584c600f4401880710024dac40b932d08d20e5c29d84af2cae081c7ee40e382da053403ed6591011017602e804f1c7a011c02882fd00fa022e30087b103dd01f6023804f1c7a017417e80511d46180419281ef0b861d64161405d809e5c4c0278e3d008e017404596a101ce038c20d81ed0c0201f42c4408b8116180202ec04f1c7a011c02881ef071e1d4c3ab875907220484027841b00a2046c0b6812313aa0b740a6880910660172045c4fb0692161414b405d83120524747814306de00ac08f8de101d1016e0c496a2809f011c028810b030a07ac107404780a254f402d804f00a2017471e8e4d0236048c04580dd008e23ecb894047830e0d9c13880472c7e0e7a045c04f00b6017471e805103de1d940458367031d022e027805b00ba014471e811b0822022c25b971313c20d2ca6f408b84de0bb419a82bb02960c12043c479100e2004996851b020a3f7202ec05102160614107802506ce0174054406f8e161c542c5405d830a042c22e820e80b701444ea810b030a54f44f8834b00ba013c02d82ed069d017602889d502161f8c93b85fd07a6030c045955b02525062027c051024a049c085804f28e601741b09277260a030a02ec127022a0e5202dc8fd00de01740d586c923bd013e0288127030a042c092834b0bfa0dbc1b38115041e17fc0de80a90ac2013c8d490f3235e465c7f291ad009a048c0b6815504c60582027c04f010e467c7f790fd23aa474412c812300b605540b0c8010a35021e027825d010e43b47de9119222a00f423c810113d5021e12e80868297052c0f9412780a204944ea83672e260dbc08f8263069654f47268087023504960289267024a061c1ca412580a2499c0928e3d028a04a40938161072a0e1c90d416180a2049c094802b024a38f44ea9267004a03ac07486cb072a0e1c16794c131320c02092c051030a042c4f841219262458208fd15f03463f8a08dcfbd034643a207bc70f052502c63c085c30e1e07f2045d003035647aa037c06f1f79)))) (q (q (ReplayFast.packedGroup 6 0x28602f8b7f01d62e445c1940d0142017c5bf8b8312064c6491187bb0f722e340598b8e8143017c0508b7301be2d8c5bf822b04fe124c5c9805f16fe03ac5c88691244e2e2a050cb9301be2d8c35e805f16fe124c2d880eb17221a445c1872d1542174c06392f509fa242448197611702212490f842f01425c9c5b381592e3210043568b8f0f822e3450a92ce8143017c5bf80eb17222e0c97a890b10762a84348877516b602bc13d988511b62e340508e3881bf53040758113170603ac5c88b9300be2dfc34892f51212242c396852f092615043ba8b731716181435a874b0786236a03ac899315d017e02f8b930f760b5a038c5251d6e5d5424e8e210a865d3202fcb8301d62e44396877500be2e1c2a0939f170a03cc35080f701de2e040388b8b0c0a1d2c0818b8d30d2037c484840111da0cc43ac8633171e1cdc03a83d68207150c4f340efa5de065407740f797221cb49cf8b850a8203dc5c088f5121e51d418340f796e62e445c586050e9603dc5c686851f922d9c3198b8f01fb1694bde40f78a4a127435086c3092a4ee43ac86e7061a043438187150c3e49541398ceb0b4e217a079cb891716392c31780ef971a1f045c740eb8f7a2e3c3df82d480bf5ab402f80eb170202e607780b880bf5ab45c287a117062e44396805f0f820392077d6ad01dd017e5c887a117061cb4b568b8501da2e042f0805e81db172c14840eb970a17845c186a50f7a2e3c3df8b8d0c7261dc5c489170e76228c460986728fa5bd413583c9154103965c7859517262e4440f8b870ac203b407585e1170203bc5bf93dd1212226407287c281df172c350933110e221ac220846281db2e3c5c483cd288e2dfc4848d7911322e34320895481d7017c5c9874d0ac22e443e08b8f01d62e0c1d980e58a7e155cbac842f093600340728b6681d7225c44c921f121250ca02fcb9317222e3402f98da81cb04e455040e388f2022a058c5f7041602c455085ff2002061403d817f1f7a059c80380fb11c102c605881d70bee401a058c5f702fe3ef2055d39329d63bb4177869d060901462ee85df1a35008e09d81e303ca07748094007804a17dc2fe820f02165be4036807900465ba40fc800724265e5c8eb90072396418c0bd847904ce1984400804b24ce051479e911b023a111a025c5f714bd00ce3ac8c3b0731001e01285f70bfa01441078119021603ccb7c806d00f2008cb74803302925bc434a807b21421244058804b04ce11e407180e50eb2001c05584af2df600ec01c8fb2800f158434a847900f6012c2c38ef10a9603ac22184af2df6001cae440eb80f6012c71193ad047e5902072c2c3095638c477840e3804a17dc24885fd0522140ca8a974505d202ae34a847900f6012c2b0969f1c464eb43ee82a7015500ce0a4803280a300943db85f72df201b403c814900a1037681581e121b10146b8b8050816305ec0b990c6815715547d940238bee008a033c71d0999008e012820f0232042c07996f900da01e41da96e90046019c949890701621df43c1866f0cf21dfc09f852d0a0e0b0c7b14023804a1f04b7c8a5f0f7a01441db83412e2e5c64200837d00460efc94e82912b5a0bd42e285c309560f3c1ff84ad0aa200dc4568d8101c9008e0128a5f0f7a01441a0971906fe0df46f197170f065be43b88387015615843ad80230d2a42844ed875481570b0c281842d08c501461fc852d0625004e6a780131a8900c61df931b2b2e0a2464780dd0156112c2d280e30b265a3402885430bf22c340188cfb19f233f42d98d0681c75a3405580dd0b4a0ba206ec0dd01c503964e68d1b278a31fc97e8d1281c702ac14497af07a903761449597058e08641ea40d59aba0f3c2dd40c1879e0bc2055d68d0512613c02887c28063353c6a28d2b28023422015c02b00621d640ab409f82c6564c012409d883a1b2c1cd8e0b012b0be4b244093b19a2b8a046c0ef0d860592045c1d70119021e3db857680fb1d4422f407b800a3a6a039c1b9153101aec66829c80c71e84115405d804a1352029c107040101463c184c2809f19ec2c240478bda018a01ec17503525e52019c0051db10056c6684ca801f1d14202863f3039002e0028ecd1cba002c77581c10029002e2ff8e5d1f3a076c3c086790cde1e0c2838f8d09d202ac5d04005801600141048f9d000a002c104800f1ed63b340ee80158f021e0c0a8400b8152058c01e800f03e60014b328015004a0ae4159809d0212082c0548033008e1d6400589990b46094c269400b801a5ae418080770cde002a023c025007a039405440338e221c7403d85910b1617ec019403d801e0014b3296830d520424b0f81f3004a082c99880a90672564c98283a9133233ac2438588806710942154015802a0454a9e87ae802b003c0029665002a082474a962313de17ac5e44015800a5994007809d03e6009411a833909ba02a43ac85a30b16134c38a839c801f0014b3296830d520424027805d037a00940f581ed00d6021cb0f800f232a43a401982350f5e005401e852309f60ac40298370807b458411a90e9067212743548be5007a28b49418053073500f68c68123232a13844d484950a0215bc236832d02aa48248b3880706d2096c083964302da45ba019c1232d061274b3286a90212644415982b9013e0dac8af828d22ce5c0c8c6803d04c2) (q (ReplayFast.packedGroup 6 0x1742f287a5122e1efc3de8059196201a4652405980ba175402c874d002a1abc2f287a5122e17543df87bd00d22fdc4948af080d3226400698ad077101665f5892915c900563df8aef0f7e016465780271aba1ef46ac87450a86005402e840700d231ac19983dd0e52577c45986ff1a2a34fc29e85c080d3005402e87bf00b232bc0138d5d0baa2fd41f08929116634cc18e8d3e802b1efc02c8caf004e35743de8d590e8a1df401280c30baa16ac18e8bf51a4a15342a58d3f1e860f847e3808f182e005468a40598f7e0244034805d0682009c3df8d5d0f7a35643a2854315de0354a6083d7182e016435e8d3f301e349206ac7bf15de0edc01380d50f7a35640488c6b1aba150c200840b2972305c48c883b29ba2fd41f3827b01e6340c11382a931963522079c7bf004e1ef46ac8d5d0816305c35e805d1a4a2bbc0138d5d0e8a603cad68d3e81df0094c07805c81d7030c75940138f7e1ef400980ef004a03aa009c027002503be3de87bf01d603bc6e58d3e81df01742a085df026e1f4c48d933d1aa661dc6a840eb96922bba072c0270f85037e20485ad0af102ee25085cb0d5202ecba4405598ca2b1c0ae8543004e015463787bd01bd01562ef8193004e315445994ad0a5a015401a8c5c81bf53743e140b58216244a038c0271a1101a60128aee804f1edc3dc80270ae262da033c5432425009e20b80690d0a019c013805d2e2e01c46538c0f1a3a15cc573407181be01a4033802700ba5c5c2a187b901d602d465280711a4d02d6075868500ba02d4658857315e102d605a80e481d702d46068c1901cb165490940df80d2009c02e97170f72037c6528d27181a01c6391807115c9037e013805d0bb201a43dc8513004e01742f1854301be0a4460540df804e01742f180690d0a5c5c0438ca30ae62b8a043c543052101a63dd9717195e009c02e841700d101c61f289851409019e3dc85430f765c5c01380df082e017403398b700d3305c692827f0806260c5774067810e019c39687231a4d019e06f805d253a01cc20b80e50ff61a140388c611a3e0724034853d1a16277c0334071882e0394359827f0d0a03ac6a080690a16345c0388d0481d71a142b98ae930d2240c31986c115f9039660c8c11181a1c8c0cc8867090630240388c0a81bf1454657406780e233e2013d71700ce030c3db8af32e2e019c06187b915e22bb4319802680cf1d5cb1584192d421dfc0b1832b0bfa08342c4896d0902019c293843703ed009e3dd96a1004e600433887572c56199c20c87b92e2e150c6ac98b91aa2305c6578723004a030c30281c902c61e3c2a58d0303e61d8c2fe8588804f009c68a40db9f46057c0ef902c818f075c0ed901e817f44e4c6091d6816f0d7c58640b385725cc2057c277065902862bd85aa807705a401d4099908a01961d483ab009101363ad8af300ca0134bea973e809b1e84579806506821c8c3a283a1009a5304560981d122a1f3c48c883f0d7a13fc0c58099081a2a84b74927702320284571972715724fd4a3783d915de3dfc1ea40a195da18bc3198aeb15de1a5cba04099801a2bcc391944115724fd41ec929901b62b9c2ca8ae480cb1e840268ad300c6245442c87cf11c60f145638ab928ea0192031d2f915d9013602683ad00c651d463e406595fe2baa031caf500c60f44560804d075a003455c8ad315e209f403283e315e61a4c39185ff0f861e24362890b10762bb4317924f15d5019602683ad15e22bb4032862f15d50196006869f0c3e0d942a1879e80c70134200944100c65b1414783f10951018e026840115ea2b0411083ad202e4ae45748ae700c6150c4c087c280c72bc43df881f15e5013602694c1009a0e845608af504421af480b92b91d662b9c3a687a5122e23040318af12dea2b92031c7bd02822bca026c04d097a2b02026caf515a6199456384010316150c2fe85ff009a2bb457786050e961ad403187bd15e6131c39786851c6a568c7e489030a7a487c47880bf1d66170457140638c662bc2026c7c10d8a0ed499b8271036d00ee026803b27ad017e012805d81e603ac5c880a1170e1e0402e806316e6026405787c1171a017c5c087b9094e2e4c56d86af16b60194200831d06720eb4ad383512f79017ea3a805f16fe123c5b980eb17221a445c1872d0eea2d6c13e863112165e0c5c540af80ba0264a3a87c1171a2d8c0318b73170603ac5c8872d00be2dfc5ad890f0c62242c41d9885154102660508b87170603ac5c8872d063a2e141d980e5082e1eeca3a8b8d064e38a405a85432391018e02e800d170603ac5c8872d00be2dfcb938aa116b60ebcb34890b107653045b1827b310a0aa45c6821f016d0176031805d29821cdc5b380a1170e1e045c180eb09e22a841fc813901321d4c17b405d95422d8c39b80af17262d9c0508b87170603ac5c8872d00be2dfc940813900ba242c484890310762264424921f24c60db45b985bd170a1d34222842f27be2e3409e988508022d6c144815907ad018e0578b9301422e1c5c180eb17221cb402f8b7f171e4f74481921f01662d8c356840108ca018a059cb8301d62e4439680af01422e1c0728b8516ce2a840d6813900ba163404c40af81422e1c5b385430f761ee45c6929d00be2e0c0758b9116fe1cb49ee8909171e1dd45c280b5076614fc3a48f930699) (ReplayFast.packedGroup 6 0x4a9c2c1404d81ae5a4406982d3200203e405991c6807f004c0f581e9041a06f42fb85fd08f602a401f804d203e418c091816f01c615a43ad8045029e039482488070d9e21e428b851f095e041c08090450d8e3e7a01fc5fd0bee08340f580a908f607a4061803f00a602f4447403f8bee062c10685ff03d6160c05785fd015207a4061816f024611ec0de8dbd007d02be2fb81e903d6030c10685ff0b0613842fe80a908f6418c0718c91008a4124c2f900f0aaa4a9c82a403f911e1fbc07d84e9007e14847ce82d3015e472c16d837d236102be25780af04ee1b8436e8ceb016d014e00981bd0d9e143c072875b0116418c02980bd23961fbc05782d3007d030e80f84e9223502f640281bd024605bc0a6404d81f606f47bb90250fde1fb43fa88ab101a225428f804d00261b3c072875b037a009c091816f011628a42d085610ada1b4415e8af525c6067a026c6cf0dae013487c40a988f606f4909905f0a0a13a407d87f5112a147c36786d72392013620a80ae802340ac8ac915522ba03ec274847902de15a4514859f00221fac4534045802607ac0de80270bee17f42ff875b01ca1b3c02680a9008a1584815915922aa457407d84e908f202e60b7851f111e222c402936d1da90136009804d15e901160f5818b0bee17f42ff83d9000e02a40d48de700de02e4022837681730da480790c72186432c07d84e9152d01d600983e280e3004c1ff4069976e001a030c5a308b6289cc63405f83e6017202cc28b050e16e202ac33d073901260308aec8087088457a404184f620ec25880f4806b4ae402e402980520122016c20d09ba00a64b28098802b04cc57040138a8600b401480bd002a3ca4009401580e200a401685430f7a1e5402c801517ee3f4c0218cb0802b01643ca801500e21abc05e8029005a150c3a280351fa62fbc0778ab8806b01c43a2805907b2005435780bd005200b43df80270f7a017c01a804100ba031402a980f0c4232a2020c6af004a13645698ae915c20104971813315826334075405f8e4e1d145ee8bef17c60ccc2a088b3008201745ec805f0cba2fca02fc5d70bb62fb4c668be880b31ef40168059004a01a202cc05f00e202f43de805d00ea177c02c8cb115e2064ca4a94c10fa6306448d927880b3017403880750bbe005435780bd0e8a603c02c805f29822b4a02cc071002a61dc48c8299002a02f4014802d0f7e004c560813504f6016203ac05d00be0a6400a8071017a00a401687bf0f7a32a46a080132982090460885472b9609ec02c891880bf0a64016989680b31a241ec883b08920a92021cc6d1a822bc41ee88b300bd00a62a1802700b2017404f802905220b32014c0430186027c016801500b201740148071017201d46318139095e150c06580d12195032e00a802d00b2017402180710172030c03a809f0c724fac69740758bca61dc31c891711321fdc03a8c668187030c05cc09f002a01c435780290086016402e802d0f7a31b469a874d0bca1e9448b88991a4e1cd409c8445085e10d49f58d4a813f150c94e4029802a009c3de86ef00b2017401380290bce179404f96ad01720b3204fccfb318a33da014c543253a00a4ad68cfa805300543578059005a1ef43a687a5005202e462e8d05013e33e2014c0150d5e010c02c805d005a009c3de80cb18da341468b8029006a32c45fb80df29823062065c015005a17a400a86af0e9a1e9404f80c39086005204fc729122e22640218015027218e429f85950ab610bc9f595ad19fd0246ad68ae080d32bc4afd801480b300b400a8025019500b6016804381960052016c7bf0a86016421085d5002a1ef43be80c30b560c742a6802d1962349c6a0819701221054193863b226500b602c85430842030c00a831d00e21abc2ea8745005a32945f58d1f07c2065c0218fc719f2303420a8068805b01643df85430842030c3be85ab0a9a005418e80710d5e17543de802d19522fbc13e83e10122100420a87a7182220dc04098cb1b95024606181630672150c048402d80b21efc2a1842101861df42d5854d002a058c19c85d5005a02460f9809f0bfa17fc105820d2ab60ea42c4817919d616fa016c77d00b2150c21080c30b5614f403885d5001a005420095cb122a4bac42c802d17c6065cbbc970f07b258e45f3402d93fa00b2038c0270ebe0052034c16303e6027c2fe85ff041608341d485891d7e33ac26f4059804e1efc3de80591ac201a42c098a480d3009c02c80911a8a56b4013805900d234e43de8d611a5617545fd8cb504fa003400a854300e218e46a7869f1e520f6457a873f3162087c41c409180ba01640138cb5033201a469c85d9011f150c8ae406980b2009c3de8d61002a150c0348f290c72353a034c05d00b2009c65a8015063a1df46a281991a5617545fd827d0a860f643cc853906223424002902b00d20c7c8a48d1b05d61072034c1e522b9016602e80270baa00542a186af00b20244034874501aa245442c808f07b203cc18e853901ee3294c078ca881ef22cc9258bee81e7329c5f6924b15cd023e2a1801501221ef43be8f29011d03563a292cf30ee614420385df1946329c9218ca8811f18e46558d2f0b560c7429e982b1b9501a602c809100ba003400a87bd196234d430e831d1a4e3504459822f07b258e468240598a86247c3a680150d5e))) (q (ReplayFast.packedGroup 6 0x36d414893cb0112021400d85af002a03d2035c0a900ea01fa034c1c9001a183c1c680dc809f0d041eb80378ce619f4062828f009e1402011c02301b5005e05284f72379001e01b801700d6102cbab805d2e4e1e0c2a18069000e08243f4808c800f0714003817f003901a606a812d01aa2b8c574809b285e2b9201bc01700d6102c20080272eae01741a08289015e030c56083d507b2150c06a929d0d7a00fc1a28919122a20fc3e78ae3019e2bc404d84eb244a194c57082e5048a0a243c1808b094201a49a482bf0a9e154401b40c38186150c05780ef002e01ac205975700ba1e0c94e85c30b8a154433880f107ea213405e40c38a86005c035840b2eae5c9c06187e9000e05fc05e40c38262150c00b806b08165d5c02e84512c3e0712046c0c300b9005e035840b2eae1e0c05780ef01ce150c00b80f901e6022404680e281e7009c05780e7002e006c07980f90306040c07b40f98a865d5c076c2dd00b9005ebab806b081602bc3c180e701e603bc00b80f92eae01ac20580af0f0603cc077801701da584c063c543017b007402e40938bce343a035c28925b5017e179805e809b0134049806b00ba031c05e926700fd024e06380930a861eba063c0bd009a5f0c05e809300d6017408680c7021f05fc003410d817a024c035810d1d7a409c104810f030a17dc189410f817a0434813810b00d6083a086c0bd012601ac02e81d7000e05fc0c290191d2e082446f40c783b607848684093812603ec5698ac700d6024c04d83df0e5e03d4199805d15ea2bc420385b68127000c04985492d5a540c00a409380d62b4c563809b004e0f7c2f9406b804a000c035854902c6150c2e080c7254501ae05e802500061364574806b004e169457a809b15a6000c5789865158223d4049406b804e009404d80bd15a6000c57a806b01ea1a143748ac1319a004a035c02515ea02f4569800309b22bc40b198651bce2b04bc38f3100d503460389234803f034400f4045808a007a046c08d003d042624b801e80271b3c00940198032007a045c08b003d041e2a2801e820b0e5c00f41038642007a034c069003d04069d0801e81f71eec00f40838106007a07cd51d003d03dea05801e81eb1f0400f40f38d86007a077c69d003d03b6191801e81d71b9400f40e78a56007a072c6e7003d03361a080b280c314a4030409986720262045c6a9011501de20a80768183050404d408b805e14da034c69b0701007e69280e5004e007c6ae808b0b6634fa00fc0691a66009c06680e71aba022c396874d15de030400f8d508183009c03480cd037a0edc0608d5d0116193434987a517ea2454b9387cf0dd9039e65780271aba01a4066808b0e5a101c072800307ca064459e89150f5a196432688572ff90396699806995de022c03480e5019a039c1f585b481cf039c63540698eb2039c5778d3f0a9201a41a9929c81cf009c6ae80cd01160c7469f980d0e963542066c0cd01cb009c6ae40cd95de0174012808b0e5a1e8405d8d3f01ca3454c1387d3121a59a45fa9727019a23d2072caef00ba1e8405c808b012263346578911182d038ebae8600803f022c3c392fd1206101c90f801e81c30d5481d40df922a0ef44a54077804e009405c83390656497c98285fd01c2094c03b88f0814f25041368c96807b029ca62803c806f0d1c01b40dd8cde19ec18140c78eb216442c585a3279102ee012831d0171024695c80b880ab003412a837d0b1d010635980408007000c5734049809240ac0ee904c809307940ed9148803b3cf406380dc8007009c569809b15ea0124560800315062ae2001cad3004e012456084bb15ea1d3404d856100063acc572981d122a1f3ca0680908007026c08b809b004e2bd43a6804915822b4c50389150f9e007442c836d158e511c575945f01be2ba49ee878b15c20f6421f80ed00050076375946c800701245608ad30136009c57a874d140e245442c836d158e245c451877b15ca14fc476833100061d4c578801d0781000e3c080550612000c11d80ba81bf01245608ad30136009c57a86bd0976034ec698ae48093026c0138af500922ba42d98ae480931e040138af50e9a026c569804915de1a1406f86cb094e2b9429f80d303f62a145708aeb0c060cdc7e48593158e5ef464c40d381362b943968af500ea60642a180d30cc9037e577802715ea026c5698ae325b224543e787fd158e037c55c984115c9037e576862d01bd01263e08781004e2bd404d8af10092336c25380ed01ce0b645508665061617947b84049804e2bc457a8ae30bc24b6448b88a315ca165402440dfa8ea2baa06bc5df22b903560138af481a7129c921886b31ad02be36780ae81a314ac00d40c3800a030c22840cba22a264c88640c98542025c7d340c5851e510a061d53d14d101fe0e585332281000e3c0807f0005004e009817c817b004c27840b98026032205bc013106102ce0099718815f004c07240a980260fea04dc01315e5022e0098d5a80a703fc9be404d80260fe2022c3ef092d00fe2b2815b1631004600981eb03d206f42fb85fd0bfe011423d803f2056456486c915d002203ec27485690eb6039436780b8808b17dc2fe85ff241a11f42fe85ff0bee48340f4911502de06f48aa8123242215a40a788070fe207ac82e809b041a022c648804523d2617c27a804d09c2) (q (ReplayFast.packedGroup 6 0x260028027012202a405c80090b4602bc2d381030bfa150c012800f02120dbc228400f8cf60162005c027017200242d185f90bfa058c3ac8025001e002c64b80652d8624ea007c005004e024405480b90012168c05785a7020617e40778025067200341bc866f01c900260028027012202a405780b902c60094037802b0012003c03b8011003e24ea008c1630eb20ce400681fd005a325c03080112c3e07da007c02b0eb2058c2c5854b081e01bc0778027067200340228109003219c4075801b03fa00b464b8061059200440fb4009800a009c05c802506720d94bc389d92ed5001600280090bfa17bc3d74009804a00149f880af004e02e40128339000a0ddc1b982750756020c006807702c61624013801b00de27640088526800b009419c802701721d640b18009001e00ac037955b058a06c400f9787000a4ca2007c02701721d640f785fd0bde27ba004c009015d002e2c483250b21002601380b901fa0092003c3ad0971000e04d80070006002406a8af115ce207c5744007800e03d2004c00900062ba2004c0092572035400380f5025a002c06a400981aa001c07a8af10e8a0024005c05d301a2b92004c0d5000e03d457887450f422b4c572942f15c6633456084bd3092003c06f82e2800f009c00380030181001e57a8009000e026c34280af0b4a0eb44b6840115ca1cb497e8aec801302bc3a8800701aa002420081110cc9002600380d5063a017404d8ae515d2177c0d740078136001c560804d00161e0c563872f00260b7c06a808715c22ba49b283e900122b9a009c0270006004a003c04d000e2b1c06a809b004e38d4481921f002a010c0314015881a405495c8ae930e22b9a005c0af01362b1c0058ac1000e38d4485883b0eea2ae40388509285a02040108aeb043e0104bd68ae08017034402640098bbe00d2003c09b009a035405b83d9158e1c94481921f15da563497c4003813e000401380bb202e000a002c017237a028c0824001800e017400a800903ae002c00085fd0a86009c2ff80af0eb60074104810b022a44c401f820f0b1202c4019807d000a41b488a91190a32443200ec54300ba007401385430012000402e8023021e00bc06a929d0bbe2ba2011c0012df201b40bf80790012002ca9e85ff004e150c00a805d03b600340148339063a086c281807b0a21001e004800b000e003407a80230a860ce40188029063a00da018c0c70047009c000810b041e063408a800b0412001c00a805d0012075c011831d0b12150c2ff80752d3e001406580ad15e9008e00080090bee00fa003c0f500ba005400481d703b6000400381150045001e026806d2e7e001c03880b72032557c823953d021e08f480680e1158d0026000800902fe54f4b7c806d00f2012c01d8ae90072009c57a809b00621004a608ac10d7a034a01dc00100125be4a9e80490b26011c57285f705cd00c600a804d00620004004953d2df205fc0368079009500e60048015000201742a191f503b20454831400980ba00242a18efe8063000c18e80728013012400a800b000201b400483d9018e08240859131103202ac10780b10356009c01c803b054200f455c834b0062013201dc543239500e60d583d92156428c15080c915720b4c018841c8013031c000800b041244c402580010016082400a810b041e02c403680ab103244c4024805d009e150c7c4800903f202fc8e5911b04ce432c07f8097007200ec14c805308f25e5a01dc071069611f401d404faf860002024c0010bfa019a00ac015011d011ead686be807f0174002802e806f086c01b4015800200540bf81152dd2150c01f804d021e53041a08ac101660e34815913305b644ba01fc543000217f400a81150016003419c8029063a086cbde8037804e0174057810100a2024c6a24029801a000408a800b00ba04ac1c88048802b00042fb8029002a000403696f900ba02f40858027000a00bc04a809880673b7cba6402f84860a4401f402980ba008c00085f70039008e026834129820054000806d0216206407480a307aa01c40038753012a0e6a00ac015019a013200ac00100ba008c40c810b041e063401983952262009c00583390982325c0539295042a530417d870f0152005409782c100ae0b0a00ad5030169002e0178ed1005200543c0877f0e2e1c2c3c180012df201b401b8085178205fc0c582c3013a011c00540378f06013438a805d2dd2083c08580691c8a0784744402f80b60052014c00100ba00a47b78ed103b2075473081151d5500a6000805d005207740ed81d71d32045472840298002017476081e303ca3a2408a8e44802b1e0c3c0877f00ba2ba457a80730bbe3b42000c05d0002150c741400180ba00540148001038900a600a805d0bde071200ac05d002a54f403f805d002a54f400082dc802b082402e8015005e013418e80290002114406a807301ae2ba2014c015005e013402e80a10b46169c2d2805f015e03ec20e83390eb2250c17c80290736036402a806a805f022402380ed002a00bc2d28007011500be00a8089279600bc0278037020a02bc3a885870e0e0dfc25c402f88d613e40178bbe811300542d48007011206c4045c0a1068215fc038803707a9022600a85a900ba02bc07d801b00ff17bc16e40158412150c2288015004e030203acedf020d005601395ad0b8a) (ReplayFast.packedGroup 0 0x30002009400680270172001c0028027012202a400482bf0015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37609 : (runProg 6 (evenMask 217) (s37609,get4 s37609 0) p37609).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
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
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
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
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h32 h46 h52 h64 h77 h78 h91 h96 h106 h111 h112 h115 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37609 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3422,(R Z6870 u46 46),(R u1 Z4 1)⟩,⟨(R Z780 u48 48),(R (R Z4448 u32 32) u96 96),(R (R Z7812 u46 46) u111 111),(R Z780 u48 48)⟩,⟨Z1553,(R (R Z5195 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u112 (R Z2502 u111 111) 112),(R Z5829 u115 115),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩⟩,⟨⟨(R u68 Z166 68),Z3674,(R (R Z7064 u46 46) u77 77),(R u68 Z166 68)⟩,⟨(R u53 Z1041 53),Z4679,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1851 68),(R Z5378 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2753,(R Z6154 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z347 4),Z3868,(R Z7253 u46 46),(R u4 Z347 4)⟩,⟨Z1177,(R Z4845 u78 78),Z1177,Z1177⟩,⟨(R Z2024 u111 111),(R (R (R Z5593 u32 32) u96 96) u115 115),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2930 121),Z6377,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4120,Z7462,(R u68 Z580 68)⟩,⟨(R u91 Z1374 91),(R (R Z4980 u32 32) u96 96),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2225,Z5696,Z2225,Z2225⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6638 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3488,(R Z6914 u111 111),(R u65 Z22 65)⟩,⟨Z869,(R (R Z4468 u32 32) u96 96),Z869,Z869⟩,⟨(R u1 Z1663 1),Z5250,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2609 u116 116),Z5974,(R Z2609 u116 116),(R Z2609 u116 116)⟩⟩,⟨⟨(R u65 Z208 65),Z3718,(R Z7114 u46 46),(R u65 Z208 65)⟩,⟨Z1090,(R (R (R Z4738 u32 32) u78 78) u96 96),Z1090,Z1090⟩,⟨(R u117 Z1905 117),(R (R Z5509 u32 32) u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2785 117),Z6212,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3978 u78 78),(R Z7297 u77 77),(R u1 Z392 1)⟩,⟨Z1221,(R (R Z4864 u78 78) u106 106),Z1221,Z1221⟩,⟨(R Z2056 u48 48),(R (R (R Z5611 u32 32) u96 96) u106 106),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2946,(R Z6438 u111 111),Z2946,Z2946⟩⟩,⟨⟨Z653,Z4187,(R Z7527 u46 46),Z653⟩,⟨Z1394,Z5004,Z1394,Z1394⟩,⟨(R Z2268 u48 48),(R Z5738 u115 115),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3211,(R Z6732 u77 77),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3546,Z6972,(R u68 (R u65 Z62 65) 68)⟩,⟨Z914,Z4542,Z914,Z914⟩,⟨Z1750,(R Z5287 u115 115),Z1750,Z1750⟩,⟨(R u52 Z2681 52),Z6034,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R Z276 u78 78),Z3757,(R Z7155 u111 111),(R Z276 u78 78)⟩,⟨Z1120,(R (R (R Z4771 u32 32) u78 78) u96 96),Z1120,Z1120⟩,⟨Z1957,Z5534,Z1957,Z1957⟩,⟨(R u117 Z2834 117),(R Z6260 u77 77),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z469,(R Z4042 u78 78),(R (R Z7359 u77 77) u111 111),Z469⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4891 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2089 57),(R (R Z5629 u32 32) u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2998 u106 106),Z6509,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z707,Z4310,(R Z7648 u46 46),Z707⟩,⟨Z1459,Z5030,Z1459,Z1459⟩,⟨(R Z2342 u111 111),(R Z5765 u106 106),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u128 (R u112 Z3307 112) 128),(R Z6764 u77 77),(R u128 (R u112 Z3307 112) 128),(R u128 (R u112 Z3307 112) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3596,(R Z7028 u111 111),(R u4 Z147 4)⟩,⟨(R u4 Z982 4),(R Z4604 u115 115),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1814 u115 115),(R (R (R Z5342 u32 32) u96 96) u106 106),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u53 Z2736 53),(R Z6092 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z321,Z3823,Z7193,Z321⟩,⟨Z1152,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1152,Z1152⟩,⟨Z1977,Z5557,Z1977,Z1977⟩,⟨(R u128 Z2900 128),Z6318,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u91 Z535 91),Z4092,(R Z7419 u46 46),(R u91 Z535 91)⟩,⟨Z1317,Z4920,Z1317,Z1317⟩,⟨Z2189,(R (R Z5651 u32 32) u96 96),Z2189,Z2189⟩,⟨(R u52 Z3072 52),(R Z6557 u111 111),(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨Z723,(R (R Z4426 u32 32) u96 96),(R Z7744 u46 46),Z723⟩,⟨Z1508,Z5087,Z1508,Z1508⟩,⟨Z2418,Z5803,Z2418,Z2418⟩,⟨Z3359,Z6798,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3428,(R Z6885 u77 77),(R u1 Z8 1)⟩,⟨(R (R Z784 u32 32) u48 48),(R (R Z4454 u32 32) u96 96),(R Z7824 u111 111),(R (R Z784 u32 32) u48 48)⟩,⟨Z1573,(R (R Z5235 u32 32) u96 96),Z1573,Z1573⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5853 u115 115),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z170 68),Z3684,Z7071,(R u68 Z170 68)⟩,⟨(R u117 Z1058 117),(R Z4695 u115 115),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1862 68),Z5391,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2757 53),(R Z6172 u77 77),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3876,(R Z7261 u46 46),(R u68 Z361 68)⟩,⟨Z1181,(R (R Z4849 u78 78) u106 106),Z1181,Z1181⟩,⟨(R Z2028 u111 111),(R (R Z5597 u32 32) u96 96),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2934 121),(R Z6386 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4140 u32 32) u96 96),(R Z7470 u46 46),(R u68 Z587 68)⟩,⟨(R u91 Z1379 91),(R (R Z4985 u32 32) u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2237 u111 111),(R Z5714 u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3180 u64 64),(R Z6657 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3495,(R Z6923 u77 77),(R u65 Z26 65)⟩,⟨Z885,Z4491,Z885,Z885⟩,⟨(R u65 Z1694 65),Z5259,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2623 52),Z5986,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z228,Z3726,(R Z7124 u46 46),Z228⟩,⟨Z1101,(R Z4742 u78 78),Z1101,Z1101⟩,⟨(R u117 Z1913 117),(R (R Z5513 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2789 117),(R Z6222 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3994 u78 78),(R (R Z7303 u46 46) u77 77),(R u65 Z422 65)⟩,⟨Z1231,(R Z4868 u78 78),Z1231,Z1231⟩,⟨(R u112 Z2061 112),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2950 57),Z6456,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z658,(R (R Z4261 u32 32) u96 96),(R Z7584 u46 46),Z658⟩,⟨(R u91 Z1422 91),Z5011,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2276,(R Z5744 u115 115),Z2276,Z2276⟩,⟨(R Z3234 u64 64),Z6737,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3566,(R Z6997 u46 46),Z88⟩,⟨Z940,(R Z4558 u106 106),Z940,Z940⟩,⟨(R Z1763 u106 106),Z5300,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u52 Z2691 52),Z6046,(R u52 Z2691 52),(R u52 Z2691 52)⟩⟩,⟨⟨Z281,Z3780,(R Z7164 u111 111),Z281⟩,⟨Z1124,(R (R Z4789 u78 78) u106 106),Z1124,Z1124⟩,⟨Z1963,Z5540,Z1963,Z1963⟩,⟨(R u117 Z2847 117),(R Z6274 u77 77),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4058,(R (R Z7366 u46 46) u77 77),(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 Z1280 121),(R (R Z4895 u78 78) u115 115),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2121 121),(R (R Z5639 u32 32) u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3002 57),Z6533,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z711,Z4374,(R Z7678 u46 46),Z711⟩,⟨Z1471,(R Z5042 u115 115),Z1471,Z1471⟩,⟨(R (R Z2347 u77 77) u111 111),(R (R Z5782 u106 106) u115 115),(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨Z3321,(R Z6773 u77 77),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3632,Z7043,(R u4 Z153 4)⟩,⟨(R u52 (R u4 Z989 4) 52),Z4610,(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨Z1818,(R (R (R Z5347 u32 32) u96 96) u115 115),Z1818,Z1818⟩,⟨(R u117 Z2740 117),Z6114,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z328,Z3833,(R Z7198 u46 46),Z328⟩,⟨Z1158,(R (R (R Z4830 u32 32) u78 78) u96 96),Z1158,Z1158⟩,⟨Z1986,Z5565,Z1986,Z1986⟩,⟨(R u57 Z2914 57),(R Z6334 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4104 u115 115),(R Z7431 u111 111),(R u4 Z548 4)⟩,⟨Z1328,Z4941,Z1328,Z1328⟩,⟨Z2196,(R Z5663 u106 106),Z2196,Z2196⟩,⟨Z3088,(R Z6586 u46 46),Z3088,Z3088⟩⟩,⟨⟨Z737,(R (R (R Z4430 u32 32) u96 96) u106 106),(R Z7755 u46 46),Z737⟩,⟨Z1518,(R (R Z5116 u32 32) u96 96),Z1518,Z1518⟩,⟨(R Z2425 u48 48),(R Z5807 u115 115),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3380,Z6823,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3451,(R Z6898 u111 111),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R (R Z4458 u32 32) u96 96),(R (R Z7837 u46 46) u111 111),(R u1 Z814 1)⟩,⟨Z1593,(R (R Z5239 u32 32) u96 96),Z1593,Z1593⟩,⟨Z2560,(R Z5867 u115 115),Z2560,Z2560⟩⟩,⟨⟨(R u68 Z174 68),Z3692,Z7077,(R u68 Z174 68)⟩,⟨(R u117 Z1065 117),Z4716,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1877 53),Z5407,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2761 53),Z6182,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3880,Z7272,(R u68 Z371 68)⟩,⟨(R Z1203 u32 32),(R (R Z4854 u78 78) u115 115),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2034,(R (R Z5602 u32 32) u96 96),Z2034,Z2034⟩,⟨(R u121 Z2938 121),Z6409,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z602,Z4158,(R Z7479 u46 46),Z602⟩,⟨(R u91 Z1386 91),(R (R Z4989 u32 32) u96 96),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2241 u111 111),Z5721,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z6664 u111 111),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3503,Z6936,(R u65 Z31 65)⟩,⟨Z897,Z4518,Z897,Z897⟩,⟨Z1718,(R Z5268 u106 106),Z1718,Z1718⟩,⟨(R u52 Z2670 52),Z5998,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z249,Z3733,Z7132,Z249⟩,⟨Z1108,(R Z4747 u78 78),Z1108,Z1108⟩,⟨Z1928,(R (R Z5518 u32 32) u96 96),Z1928,Z1928⟩,⟨(R u53 Z2809 53),(R Z6238 u77 77),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z440,(R Z4006 u78 78),(R Z7333 u77 77),Z440⟩,⟨Z1235,(R Z4875 u78 78),Z1235,Z1235⟩,⟨(R u112 Z2067 112),(R (R (R Z5620 u32 32) u96 96) u115 115),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2954 57),Z6476,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z666,(R Z4274 u106 106),(R (R Z7627 u46 46) u111 111),Z666⟩,⟨(R u91 Z1430 91),(R Z5019 u106 106),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2295,Z5751,Z2295,Z2295⟩,⟨(R u128 Z3244 128),Z6743,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3585,Z7009,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u91 Z948 91),(R Z4582 u106 106),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1787,(R Z5305 u115 115),Z1787,Z1787⟩,⟨(R u53 Z2724 53),Z6068,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z302,Z3797,(R Z7178 u77 77),Z302⟩,⟨Z1128,(R Z4798 u78 78),Z1128,Z1128⟩,⟨Z1969,(R Z5545 u106 106),Z1969,Z1969⟩,⟨(R u52 Z2865 52),(R (R Z6284 u77 77) u111 111),(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨(R Z517 u27 27),Z4074,(R (R Z7379 u46 46) u77 77),(R Z517 u27 27)⟩,⟨Z1299,(R Z4899 u78 78),Z1299,Z1299⟩,⟨(R u121 Z2128 121),(R (R (R Z5643 u32 32) u96 96) u115 115),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3028 121),Z6542,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z715,Z4386,(R Z7719 u46 46),Z715⟩,⟨Z1495,Z5052,Z1495,Z1495⟩,⟨(R u112 Z2388 112),(R Z5787 u106 106),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3333,Z6781,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3641,(R Z7053 u77 77),(R u4 Z157 4)⟩,⟨(R u68 Z1004 68),Z4628,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u52 (R u4 Z1828 4) 52),(R (R Z5351 u32 32) u96 96),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u117 Z2744 117),Z6129,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z333,Z3840,Z7220,Z333⟩,⟨Z1164,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1164,Z1164⟩,⟨Z2001,Z5582,Z2001,Z2001⟩,⟨(R u57 Z2920 57),Z6350,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4108,Z7447,(R u4 Z557 4)⟩,⟨Z1336,Z4951,Z1336,Z1336⟩,⟨Z2210,(R Z5668 u106 106),Z2210,Z2210⟩,⟨(R u128 Z3097 128),Z6602,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R (R Z753 u77 77) u111 111),(R (R Z4435 u32 32) u96 96),(R Z7773 u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨Z1533,(R (R Z5121 u32 32) u96 96),Z1533,Z1533⟩,⟨(R u112 Z2493 112),Z5812,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3386,Z6839,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3470,Z6907,(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R (R Z4464 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u91 Z1598 91),(R (R Z5244 u32 32) u96 96),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2605,Z5958,Z2605,Z2605⟩⟩,⟨⟨(R u1 Z181 1),Z3710,Z7087,(R u1 Z181 1)⟩,⟨Z1076,Z4730,Z1076,Z1076⟩,⟨(R u53 Z1885 53),Z5412,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2781 117),Z6200,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3884,(R Z7283 u46 46),(R u68 Z378 68)⟩,⟨Z1211,(R Z4858 u78 78),Z1211,Z1211⟩,⟨(R Z2052 u48 48),(R (R Z5606 u32 32) u96 96),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2942 121),Z6426,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z615,Z4175,Z7501,Z615⟩,⟨(R u91 Z1390 91),Z4993,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2258,Z5726,Z2258,Z2258⟩,⟨(R u128 Z3199 128),(R (R Z6689 u46 46) u111 111),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3530,(R Z6943 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨Z905,Z4530,Z905,Z905⟩,⟨Z1735,Z5282,Z1735,Z1735⟩,⟨(R u52 Z2677 52),(R Z6013 u46 46),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z257,Z3739,(R Z7142 u111 111),Z257⟩,⟨Z1116,(R (R (R Z4755 u32 32) u78 78) u96 96),Z1116,Z1116⟩,⟨(R Z1948 u46 46),Z5526,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2819 53),(R Z6253 u77 77),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z459,(R Z4026 u78 78),(R (R Z7349 u46 46) u77 77),Z459⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4881 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u112 Z2076 112),(R (R Z5624 u32 32) u96 96),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2976 121),Z6493,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4294 u115 115),Z7644,(R Z677 u46 46)⟩,⟨Z1448,Z5025,Z1448,Z1448⟩,⟨(R Z2319 u46 46),(R Z5760 u106 106),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u128 (R u112 Z3296 112) 128),Z6754,(R u128 (R u112 Z3296 112) 128),(R u128 (R u112 Z3296 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3591,Z7017,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z973 4),Z4592,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1791,Z5336,Z1791,Z1791⟩,⟨(R u53 Z2729 53),Z6082,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z310,Z3803,(R (R Z7184 u46 46) u77 77),Z310⟩,⟨Z1134,(R Z4820 u78 78),Z1134,Z1134⟩,⟨Z1973,Z5551,Z1973,Z1973⟩,⟨(R Z2883 u64 64),Z6306,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4082 u106 106),(R (R Z7388 u46 46) u77 77),(R u91 Z525 91)⟩,⟨Z1310,(R Z4903 u78 78),Z1310,Z1310⟩,⟨(R Z2159 u46 46),(R (R Z5647 u32 32) u96 96),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6550,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z719,(R (R Z4421 u32 32) u96 96),Z7733,Z719⟩,⟨Z1500,(R (R Z5060 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2414,Z5793,Z2414,Z2414⟩,⟨Z3352,Z6787,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3647,(R Z7059 u77 77),(R u68 Z162 68)⟩,⟨Z1023,Z4638,Z1023,Z1023⟩,⟨(R u4 Z1836 4),Z5369,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2749 117),Z6142,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3859,(R Z7234 u46 46),(R u4 Z340 4)⟩,⟨Z1172,(R Z4840 u78 78),Z1172,Z1172⟩,⟨Z2010,(R (R (R Z5588 u32 32) u96 96) u106 106),Z2010,Z2010⟩,⟨(R u57 Z2926 57),Z6362,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4114,Z7455,(R u4 Z564 4)⟩,⟨(R u91 Z1368 91),Z4973,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2217,(R Z5675 u115 115),Z2217,Z2217⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6614 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z758,(R (R Z4439 u32 32) u96 96),(R Z7800 u111 111),Z758⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5125 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u128 (R u112 Z2497 112) 128),Z5816,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,⟨Z3413,Z6856,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3424,(R Z6874 u46 46),(R u1 Z5 1)⟩,⟨(R (R Z781 u32 32) u48 48),(R (R (R Z4449 u32 32) u96 96) u115 115),Z7818,(R (R Z781 u32 32) u48 48)⟩,⟨Z1567,Z5199,Z1567,Z1567⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5834,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z167 68),Z3675,(R (R Z7065 u77 77) u111 111),(R u68 Z167 68)⟩,⟨(R u53 Z1043 53),Z4682,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1853 68),(R Z5381 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2754 53),(R Z6156 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3873,(R Z7254 u111 111),(R u4 Z351 4)⟩,⟨Z1178,(R Z4846 u78 78),Z1178,Z1178⟩,⟨(R Z2025 u111 111),(R (R Z5594 u32 32) u96 96),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2931 121),Z6378,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4126,Z7463,(R u68 Z581 68)⟩,⟨(R u91 Z1375 91),(R (R (R Z4981 u32 32) u96 96) u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2230,(R Z5698 u115 115),Z2230,Z2230⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6642 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3489,(R Z6917 u77 77),(R u65 Z23 65)⟩,⟨Z873,Z4470,Z873,Z873⟩,⟨Z1680,(R Z5253 u115 115),Z1680,Z1680⟩,⟨(R Z2610 u116 116),Z5978,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u65 Z213 65),Z3719,(R Z7115 u111 111),(R u65 Z213 65)⟩,⟨Z1093,(R Z4739 u78 78),Z1093,Z1093⟩,⟨(R u117 Z1907 117),(R (R Z5510 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2786 117),Z6214,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3986 u78 78),(R Z7298 u77 77),(R u1 Z398 1)⟩,⟨Z1224,(R (R Z4865 u78 78) u106 106),Z1224,Z1224⟩,⟨Z2057,(R (R (R (R Z5612 u32 32) u96 96) u106 106) u115 115),Z2057,Z2057⟩,⟨(R u57 Z2947 57),Z6450,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z654,(R (R Z4202 u32 32) u96 96),(R Z7542 u46 46),Z654⟩,⟨(R (R Z1415 u27 27) u32 32),Z5008,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u112 Z2273 112),Z5739,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3230,Z6733,Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3547,Z6976,(R u68 (R u65 Z63 65) 68)⟩,⟨Z915,Z4546,Z915,Z915⟩,⟨(R Z1760 u106 106),Z5288,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u52 Z2684 52),(R Z6038 u77 77),(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨Z277,Z3763,(R Z7159 u46 46),Z277⟩,⟨Z1121,(R Z4775 u78 78),Z1121,Z1121⟩,⟨Z1959,Z5536,Z1959,Z1959⟩,⟨(R u117 Z2835 117),(R Z6262 u77 77),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4046 u78 78),(R Z7362 u77 77),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4892 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2091 57),(R (R Z5630 u32 32) u96 96),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2999,Z6514,Z2999,Z2999⟩⟩,⟨⟨Z708,Z4311,(R Z7649 u111 111),Z708⟩,⟨Z1464,Z5032,Z1464,Z1464⟩,⟨(R (R Z2344 u77 77) u111 111),(R Z5767 u106 106),(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨(R u128 (R Z3312 u96 96) 128),(R Z6767 u77 77),(R u128 (R Z3312 u96 96) 128),(R u128 (R Z3312 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3613,(R (R Z7031 u46 46) u111 111),(R u4 Z149 4)⟩,⟨(R u4 Z984 4),Z4606,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1815 u115 115),(R (R Z5343 u32 32) u96 96),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u117 Z2737 117),Z6102,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z322,Z3827,Z7194,Z322⟩,⟨Z1153,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1153,Z1153⟩,⟨Z1982,Z5558,Z1982,Z1982⟩,⟨Z2901,Z6322,Z2901,Z2901⟩⟩,⟨⟨(R u91 Z538 91),Z4098,Z7424,(R u91 Z538 91)⟩,⟨Z1319,(R (R Z4924 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2190,(R (R Z5652 u32 32) u96 96),Z2190,Z2190⟩,⟨(R Z3075 u64 64),(R Z6560 u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z724,(R (R Z4427 u32 32) u96 96),(R Z7745 u111 111),Z724⟩,⟨Z1509,(R (R Z5102 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2419,Z5804,Z2419,Z2419⟩,⟨Z3373,(R Z6802 u46 46),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3430,Z6886,(R u1 Z9 1)⟩,⟨(R u112 Z791 112),(R (R Z4455 u32 32) u96 96),(R (R Z7827 u46 46) u111 111),(R u112 Z791 112)⟩,⟨(R u91 Z1590 91),(R (R Z5236 u32 32) u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5854 u115 115),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z171 68),Z3689,Z7072,(R u68 Z171 68)⟩,⟨(R u117 Z1059 117),(R Z4698 u115 115),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1865 u116 116),Z5395,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u53 Z2758 53),Z6174,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3877,(R Z7262 u111 111),(R u68 Z365 68)⟩,⟨Z1182,(R Z4850 u78 78),Z1182,Z1182⟩,⟨(R Z2029 u111 111),(R (R (R Z5598 u32 32) u96 96) u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2935 121),(R Z6390 u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4142,Z7474,(R u68 Z589 68)⟩,⟨(R u91 Z1381 91),(R (R (R Z4986 u32 32) u96 96) u115 115),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2238 u111 111),Z5717,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6658 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3496,(R (R Z6928 u46 46) u77 77),(R u65 Z28 65)⟩,⟨Z887,Z4499,Z887,Z887⟩,⟨(R u65 Z1698 65),Z5260,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,Z5989,Z2639,Z2639⟩⟩,⟨⟨Z237,Z3727,(R Z7125 u111 111),Z237⟩,⟨Z1104,(R Z4743 u78 78),Z1104,Z1104⟩,⟨(R u117 Z1914 117),(R (R Z5515 u32 32) u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2806,(R Z6224 u111 111),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z3997 u32 32) u78 78) u96 96),(R (R Z7304 u77 77) u111 111),(R u65 Z427 65)⟩,⟨(R Z1232 u96 96),(R Z4872 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u112 Z2064 112),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2951 57),Z6462,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z660,(R (R Z4262 u32 32) u96 96),(R Z7593 u46 46),Z660⟩,⟨(R u91 Z1423 91),(R (R Z5016 u106 106) u115 115),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u112 Z2285 112),(R Z5745 u115 115),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3235 u64 64),Z6738,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3581,(R Z6998 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z941 u27 27),(R Z4566 u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1764 u106 106),Z5302,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u52 Z2692 52),Z6050,(R u52 Z2692 52),(R u52 Z2692 52)⟩⟩,⟨⟨Z290,Z3782,(R (R Z7167 u46 46) u111 111),Z290⟩,⟨Z1125,(R Z4793 u78 78),Z1125,Z1125⟩,⟨Z1965,Z5541,Z1965,Z1965⟩,⟨(R u117 Z2848 117),(R (R Z6278 u46 46) u77 77),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z493,Z4066,(R (R Z7367 u77 77) u111 111),Z493⟩,⟨Z1288,(R (R Z4896 u78 78) u115 115),Z1288,Z1288⟩,⟨(R u121 Z2123 121),(R (R Z5640 u32 32) u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3010 57),Z6537,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z712,Z4378,(R (R Z7682 u46 46) u111 111),Z712⟩,⟨Z1472,Z5043,Z1472,Z1472⟩,⟨(R u112 Z2376 112),(R Z5783 u106 106),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3323,(R Z6774 u77 77),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3633,Z7048,(R u4 Z154 4)⟩,⟨(R u52 (R u4 Z990 4) 52),Z4612,(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨(R u4 Z1822 4),(R (R Z5348 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),Z6118,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z329,Z3835,(R Z7199 u111 111),Z329⟩,⟨Z1160,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1160,Z1160⟩,⟨Z1988,(R Z5572 u115 115),Z1988,Z1988⟩,⟨(R u57 Z2916 57),(R Z6336 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4105,Z7434,(R u4 Z551 4)⟩,⟨Z1329,Z4946,Z1329,Z1329⟩,⟨Z2198,(R Z5664 u106 106),Z2198,Z2198⟩,⟨(R u128 Z3090 128),(R Z6588 u46 46),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z739,(R (R (R Z4432 u32 32) u96 96) u106 106),(R Z7759 u46 46),Z739⟩,⟨Z1519,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1519,Z1519⟩,⟨(R Z2426 u48 48),(R Z5808 u115 115),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3382,(R Z6825 u46 46),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3452,(R Z6901 u77 77),(R u1 Z14 1)⟩,⟨(R u1 Z817 1),(R (R Z4461 u32 32) u96 96),(R (R Z7843 u46 46) u111 111),(R u1 Z817 1)⟩,⟨Z1595,(R (R Z5241 u32 32) u96 96),Z1595,Z1595⟩,⟨(R u52 Z2573 52),Z5871,(R u52 Z2573 52),(R u52 Z2573 52)⟩⟩,⟨⟨Z175,Z3694,(R Z7078 u46 46),Z175⟩,⟨(R u117 Z1067 117),Z4718,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1879 53),(R Z5408 u115 115),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2762 53),Z6193,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3881,(R Z7275 u111 111),(R u68 Z372 68)⟩,⟨(R Z1207 u32 32),(R Z4855 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2036,(R (R (R Z5603 u32 32) u96 96) u115 115),Z2036,Z2036⟩,⟨(R u121 Z2939 121),Z6418,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z603,Z4166,(R Z7480 u111 111),Z603⟩,⟨(R u91 Z1387 91),(R (R Z4990 u32 32) u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2242,Z5722,Z2242,Z2242⟩,⟨(R u128 Z3196 128),(R Z6673 u46 46),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3505,Z6937,(R u65 Z32 65)⟩,⟨Z899,Z4520,Z899,Z899⟩,⟨Z1724,(R Z5269 u106 106),Z1724,Z1724⟩,⟨(R u52 Z2671 52),Z6002,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z250,Z3735,(R Z7133 u46 46),Z250⟩,⟨Z1110,(R Z4748 u78 78),Z1110,Z1110⟩,⟨Z1937,(R (R Z5519 u32 32) u96 96),Z1937,Z1937⟩,⟨(R u53 Z2810 53),(R Z6242 u77 77),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z446,(R Z4007 u78 78),(R (R Z7339 u46 46) u77 77),Z446⟩,⟨(R u57 Z1242 57),(R Z4877 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2070 112),(R (R Z5621 u32 32) u96 96),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2955 57),(R Z6477 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z669,Z4278,Z7633,Z669⟩,⟨Z1435,(R Z5020 u106 106),Z1435,Z1435⟩,⟨Z2310,(R Z5755 u106 106),Z2310,Z2310⟩,⟨(R u128 Z3246 128),(R Z6744 u46 46),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3586,Z7010,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z954 91),(R Z4586 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1788,Z5311,Z1788,Z1788⟩,⟨(R u53 Z2725 53),Z6070,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z303,Z3799,(R Z7179 u77 77),Z303⟩,⟨Z1129,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1129,Z1129⟩,⟨Z1970,(R Z5547 u106 106),Z1970,Z1970⟩,⟨Z2869,Z6294,Z2869,Z2869⟩⟩,⟨⟨(R Z518 u27 27),Z4076,(R (R Z7380 u77 77) u111 111),(R Z518 u27 27)⟩,⟨Z1300,(R Z4900 u78 78),Z1300,Z1300⟩,⟨(R Z2131 u106 106),(R (R (R Z5644 u32 32) u96 96) u115 115),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6545,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z716,Z4398,(R Z7720 u111 111),Z716⟩,⟨(R Z1496 u77 77),Z5053,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z5788 u106 106),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3337,Z6782,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3642,(R Z7056 u77 77),(R u4 Z158 4)⟩,⟨(R u68 Z1008 68),(R Z4630 u115 115),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),Z5359,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2745 117),Z6130,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z334,Z3841,(R Z7223 u46 46),Z334⟩,⟨Z1165,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1165,Z1165⟩,⟨Z2003,Z5585,Z2003,Z2003⟩,⟨(R u57 Z2921 57),Z6354,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4110,Z7448,(R u4 Z560 4)⟩,⟨Z1337,(R (R Z4966 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2212,(R Z5669 u106 106),Z2212,Z2212⟩,⟨(R Z3102 u116 116),Z6606,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R (R Z754 u77 77) u111 111),(R (R Z4436 u32 32) u96 96),(R Z7788 u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨Z1535,(R (R (R Z5122 u32 32) u96 96) u115 115),Z1535,Z1535⟩,⟨(R u128 (R u112 Z2494 112) 128),Z5813,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,⟨Z3388,(R Z6844 u46 46),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3471,Z6908,(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R (R Z4465 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1599,(R (R Z5245 u32 32) u96 96),Z1599,Z1599⟩,⟨Z2606,Z5962,Z2606,Z2606⟩⟩,⟨⟨(R u1 Z186 1),Z3712,(R Z7091 u46 46),(R u1 Z186 1)⟩,⟨Z1082,(R Z4734 u78 78),Z1082,Z1082⟩,⟨(R u53 Z1887 53),Z5413,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2782 117),Z6202,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3885,(R (R Z7287 u46 46) u111 111),(R u68 Z379 68)⟩,⟨Z1212,(R (R Z4860 u78 78) u106 106),Z1212,Z1212⟩,⟨Z2053,(R (R Z5607 u32 32) u96 96),Z2053,Z2053⟩,⟨(R u121 Z2943 121),Z6430,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z618,Z4178,Z7502,Z618⟩,⟨(R u91 Z1391 91),Z4998,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2264 u48 48),Z5729,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u128 Z3200 128),(R (R Z6690 u46 46) u111 111),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3531,Z6949,(R u4 (R u1 Z37 1) 4)⟩,⟨Z908,(R Z4534 u115 115),Z908,Z908⟩,⟨Z1736,Z5283,Z1736,Z1736⟩,⟨(R u52 Z2678 52),(R Z6014 u46 46),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z264,Z3741,(R Z7148 u46 46),Z264⟩,⟨Z1117,(R Z4762 u78 78),Z1117,Z1117⟩,⟨(R Z1949 u46 46),Z5529,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2820 53),(R Z6254 u77 77),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z461,(R Z4035 u78 78),(R Z7356 u77 77),Z461⟩,⟨(R u121 Z1268 121),(R Z4882 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2079,(R (R Z5626 u32 32) u96 96),Z2079,Z2079⟩,⟨(R u121 Z2977 121),Z6494,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z678 u46 46),Z4298,Z7645,(R Z678 u46 46)⟩,⟨Z1450,Z5026,Z1450,Z1450⟩,⟨(R Z2320 u46 46),(R Z5762 u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 (R u112 Z3298 112) 128),Z6755,(R u128 (R u112 Z3298 112) 128),(R u128 (R u112 Z3298 112) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3593,(R Z7018 u46 46),(R u4 Z144 4)⟩,⟨(R u4 Z976 4),Z4598,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1796,Z5339,Z1796,Z1796⟩,⟨(R u53 Z2731 53),(R Z6086 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z315,Z3806,(R (R Z7185 u77 77) u111 111),Z315⟩,⟨Z1135,(R Z4822 u78 78),Z1135,Z1135⟩,⟨Z1974,Z5553,Z1974,Z1974⟩,⟨(R u128 Z2893 128),Z6309,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4084 u106 106),(R (R Z7389 u77 77) u111 111),(R u91 Z529 91)⟩,⟨Z1311,(R (R Z4908 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2160,(R (R Z5648 u32 32) u96 96),Z2160,Z2160⟩,⟨Z3052,(R Z6553 u46 46),Z3052,Z3052⟩⟩,⟨⟨Z720,(R (R Z4422 u32 32) u96 96),Z7735,Z720⟩,⟨Z1505,Z5072,Z1505,Z1505⟩,⟨Z2415,Z5794,Z2415,Z2415⟩,⟨Z3353,Z6788,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3649,(R Z7060 u77 77),(R u68 Z163 68)⟩,⟨(R u53 Z1027 53),Z4640,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u52 (R u4 Z1837 4) 52),Z5371,(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u117 Z2750 117),Z6145,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3860,(R Z7235 u111 111),(R u4 Z341 4)⟩,⟨Z1174,(R Z4841 u78 78),Z1174,Z1174⟩,⟨Z2013,(R (R Z5589 u32 32) u96 96),Z2013,Z2013⟩,⟨(R u57 Z2927 57),Z6366,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4115,Z7456,(R u4 Z566 4)⟩,⟨(R u91 Z1370 91),Z4977,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2219,Z5677,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6618 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z759,(R (R Z4440 u32 32) u96 96),Z7803,Z759⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5126 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 Z2498 112),(R Z5823 u115 115),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3417,(R Z6859 u46 46),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3425,(R Z6875 u111 111),(R u1 Z6 1)⟩,⟨(R (R Z782 u32 32) u48 48),(R (R (R Z4450 u32 32) u96 96) u115 115),(R Z7819 u46 46),(R (R Z782 u32 32) u48 48)⟩,⟨Z1568,Z5207,Z1568,Z1568⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5836,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z168 68),Z3677,Z7068,(R u68 Z168 68)⟩,⟨(R u117 Z1053 117),Z4690,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1857 68),Z5386,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2755 53),(R Z6158 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3874,Z7259,(R u4 Z352 4)⟩,⟨Z1179,(R Z4847 u78 78),Z1179,Z1179⟩,⟨Z2026,(R (R Z5595 u32 32) u96 96),Z2026,Z2026⟩,⟨(R u121 Z2932 121),Z6382,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4137 u32 32) u96 96),(R Z7465 u111 111),(R u68 Z583 68)⟩,⟨(R u91 Z1376 91),(R (R Z4982 u32 32) u96 96),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2235,(R Z5699 u115 115),Z2235,Z2235⟩,⟨Z3158,Z6654,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3491,(R Z6920 u77 77),(R u65 Z24 65)⟩,⟨Z879,Z4478,Z879,Z879⟩,⟨(R u65 Z1689 65),Z5257,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,Z5981,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z214 65),Z3721,Z7118,(R u65 Z214 65)⟩,⟨Z1098,(R Z4740 u78 78),Z1098,Z1098⟩,⟨(R u117 Z1909 117),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2787 117),(R Z6218 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3987 u78 78),(R Z7301 u77 77),(R u65 Z415 65)⟩,⟨(R Z1229 u96 96),(R (R Z4866 u78 78) u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u112 Z2058 112),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2948 57),Z6453,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z655,(R Z4214 u106 106),Z7567,Z655⟩,⟨(R Z1418 u27 27),Z5009,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u112 Z2274 112),Z5740,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3232 u64 64),Z6734,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3550,(R Z6978 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨Z917,Z4550,Z917,Z917⟩,⟨Z1761,Z5289,Z1761,Z1761⟩,⟨(R u52 Z2689 52),(R Z6040 u77 77),(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨(R Z279 u78 78),Z3775,(R Z7160 u111 111),(R Z279 u78 78)⟩,⟨Z1122,(R Z4781 u78 78),Z1122,Z1122⟩,⟨Z1961,Z5538,Z1961,Z1961⟩,⟨(R u117 Z2836 117),(R Z6266 u77 77),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4047 u78 78),(R Z7364 u77 77),(R Z490 u106 106)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4893 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2093 57),(R (R Z5631 u32 32) u96 96),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3000 57),(R Z6518 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z709,(R (R Z4369 u32 32) u96 96),(R Z7663 u46 46),Z709⟩,⟨Z1469,Z5034,Z1469,Z1469⟩,⟨(R (R Z2345 u77 77) u111 111),(R Z5775 u106 106),(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨Z3317,(R Z6768 u77 77),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3620,Z7038,(R u4 Z150 4)⟩,⟨(R u52 (R u4 Z986 4) 52),Z4608,(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R Z1816 u115 115),(R (R Z5344 u32 32) u96 96),(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R u117 Z2738 117),(R Z6106 u77 77),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z323,Z3829,Z7196,Z323⟩,⟨Z1155,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z1155,Z1155⟩,⟨Z1984,Z5560,Z1984,Z1984⟩,⟨(R u128 Z2905 128),Z6326,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z541,Z4100,Z7428,Z541⟩,⟨Z1325,(R Z4932 u115 115),Z1325,Z1325⟩,⟨Z2194,(R Z5653 u106 106),Z2194,Z2194⟩,⟨(R u128 Z3084 128),Z6570,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z725,(R (R Z4428 u32 32) u96 96),Z7749,Z725⟩,⟨Z1510,Z5109,Z1510,Z1510⟩,⟨Z2420,Z5805,Z2420,Z2420⟩,⟨Z3375,(R Z6814 u46 46),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3443,Z6891,(R u1 Z10 1)⟩,⟨(R u112 Z793 112),(R (R Z4456 u32 32) u96 96),(R Z7833 u46 46),(R u112 Z793 112)⟩,⟨(R u91 Z1591 91),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5860,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z172 68),Z3690,Z7074,(R u68 Z172 68)⟩,⟨(R u117 Z1062 117),(R Z4706 u115 115),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1871,Z5404,Z1871,Z1871⟩,⟨(R u53 Z2759 53),Z6176,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3878,(R Z7268 u46 46),(R u68 Z366 68)⟩,⟨Z1186,(R Z4851 u78 78),Z1186,Z1186⟩,⟨Z2030,(R (R Z5599 u32 32) u96 96),Z2030,Z2030⟩,⟨(R u121 Z2936 121),Z6402,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4150 u106 106),(R Z7475 u46 46),(R u68 Z590 68)⟩,⟨(R u91 Z1384 91),(R (R Z4987 u32 32) u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2239,Z5719,Z2239,Z2239⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6660 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,(R (R Z6929 u77 77) u111 111),(R u65 Z29 65)⟩,⟨Z888,Z4510,Z888,Z888⟩,⟨(R u65 Z1700 65),Z5264,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2667 52),Z5990,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z243,Z3729,Z7128,Z243⟩,⟨Z1105,(R Z4745 u78 78),Z1105,Z1105⟩,⟨(R u117 Z1917 117),(R (R (R Z5516 u32 32) u96 96) u115 115),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2807 53),(R Z6234 u77 77),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z3998 u32 32) u78 78) u96 96),(R (R Z7316 u46 46) u77 77),(R u65 Z428 65)⟩,⟨(R Z1233 u96 96),(R Z4873 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u112 Z2065 112),(R (R Z5617 u32 32) u96 96),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2952 57),Z6470,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z663,Z4266,(R Z7619 u46 46),Z663⟩,⟨(R u91 Z1424 91),(R Z5017 u106 106),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u112 Z2287 112),(R Z5746 u115 115),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3237,Z6740,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3582,(R Z7005 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z942 u27 27),(R Z4576 u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1765,(R Z5303 u115 115),Z1765,Z1765⟩,⟨(R u53 Z2721 53),Z6054,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z291,Z3787,(R Z7173 u77 77),Z291⟩,⟨Z1126,(R Z4795 u78 78),Z1126,Z1126⟩,⟨Z1966,(R Z5542 u106 106),Z1966,Z1966⟩,⟨(R Z2857 u115 115),(R (R Z6280 u46 46) u77 77),(R Z2857 u115 115),(R Z2857 u115 115)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4070 u32 32) u96 96),(R (R Z7373 u46 46) u77 77),(R Z514 u27 27)⟩,⟨Z1291,(R (R Z4897 u78 78) u115 115),Z1291,Z1291⟩,⟨(R u121 Z2125 121),(R (R Z5641 u32 32) u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3011 57),Z6538,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z713,Z4380,(R Z7693 u46 46),Z713⟩,⟨Z1473,Z5045,Z1473,Z1473⟩,⟨(R u112 Z2377 112),(R Z5784 u106 106),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3327,(R (R Z6775 u46 46) u77 77),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3637,(R Z7049 u46 46),(R u4 Z155 4)⟩,⟨(R u68 Z999 68),Z4618,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),(R (R Z5349 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2742 117),Z6122,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z330,Z3837,(R Z7211 u46 46),Z330⟩,⟨Z1161,(R (R (R (R Z4833 u32 32) u78 78) u96 96) u115 115),Z1161,Z1161⟩,⟨Z1995,Z5573,Z1995,Z1995⟩,⟨(R u57 Z2917 57),(R Z6338 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4106,Z7439,(R u4 Z554 4)⟩,⟨Z1330,Z4948,Z1330,Z1330⟩,⟨Z2199,(R Z5666 u106 106),Z2199,Z2199⟩,⟨(R u128 Z3091 128),(R Z6590 u111 111),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z748,(R (R Z4433 u32 32) u96 96),(R Z7760 u111 111),Z748⟩,⟨Z1520,(R (R Z5118 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u112 Z2491 112),(R Z5809 u115 115),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3384,(R Z6826 u111 111),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3456,Z6902,(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R (R Z4462 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u91 Z1596 91),(R (R (R Z5242 u32 32) u96 96) u115 115),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2576 52),Z5914,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u1 Z176 1),Z3696,(R Z7079 u111 111),(R u1 Z176 1)⟩,⟨(R u117 Z1069 117),Z4719,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1881 53),(R Z5409 u115 115),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2763 53),Z6194,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3882,(R Z7279 u46 46),(R u68 Z373 68)⟩,⟨(R Z1208 u32 32),(R Z4856 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2040,(R (R Z5604 u32 32) u96 96),Z2040,Z2040⟩,⟨(R u121 Z2940 121),Z6422,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z606,Z4167,(R (R Z7483 u46 46) u111 111),Z606⟩,⟨(R u91 Z1388 91),Z4991,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2245,Z5723,Z2245,Z2245⟩,⟨(R u128 Z3197 128),(R Z6674 u46 46),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3506,Z6940,(R u65 Z33 65)⟩,⟨Z901,Z4522,Z901,Z901⟩,⟨Z1729,(R Z5276 u106 106),Z1729,Z1729⟩,⟨(R u52 Z2672 52),Z6006,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z251,Z3737,(R Z7134 u111 111),Z251⟩,⟨Z1113,(R Z4749 u78 78),Z1113,Z1113⟩,⟨(R Z1945 u46 46),(R (R Z5520 u32 32) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2817 53),(R Z6246 u77 77),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z452,(R (R Z4010 u78 78) u106 106),(R (R Z7340 u77 77) u111 111),Z452⟩,⟨(R u57 Z1253 57),(R Z4879 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u112 Z2071 112),(R (R Z5622 u32 32) u96 96),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2956 57),(R Z6478 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z675 u46 46),Z4282,(R Z7640 u111 111),(R Z675 u46 46)⟩,⟨(R Z1446 u96 96),Z5021,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2316 u46 46),(R (R Z5756 u106 106) u115 115),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3263 u111 111),(R Z6745 u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3587,(R Z7012 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z966 u115 115),(R Z4587 u106 106),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1789,(R (R Z5327 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u53 Z2726 53),Z6077,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z306,Z3800,(R Z7182 u77 77),Z306⟩,⟨Z1130,(R Z4815 u78 78),Z1130,Z1130⟩,⟨Z1971,(R Z5548 u106 106),Z1971,Z1971⟩,⟨(R u52 Z2871 52),Z6298,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R Z519 u27 27),Z4078,(R (R Z7384 u46 46) u77 77),(R Z519 u27 27)⟩,⟨Z1302,(R Z4901 u78 78),Z1302,Z1302⟩,⟨Z2151,(R (R (R Z5645 u32 32) u96 96) u115 115),Z2151,Z2151⟩,⟨(R u121 Z3037 121),Z6546,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z717,Z4406,(R Z7723 u46 46),Z717⟩,⟨(R Z1498 u77 77),Z5054,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2412,(R Z5791 u115 115),Z2412,Z2412⟩,⟨Z3341,Z6783,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3644,(R Z7057 u77 77),(R u68 Z160 68)⟩,⟨(R u68 Z1010 68),Z4634,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),Z5362,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2747 117),Z6134,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3854,(R Z7224 u111 111),(R u4 Z335 4)⟩,⟨Z1167,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1167,Z1167⟩,⟨Z2004,Z5586,Z2004,Z2004⟩,⟨(R u57 Z2922 57),Z6358,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4112,(R Z7449 u46 46),(R u4 Z561 4)⟩,⟨Z1338,Z4968,Z1338,Z1338⟩,⟨Z2213,(R Z5670 u106 106),Z2213,Z2213⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6610,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z755 u77 77) u111 111),(R (R Z4437 u32 32) u96 96),(R (R Z7791 u46 46) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨Z1544,(R (R Z5123 u32 32) u96 96),Z1544,Z1544⟩,⟨(R u112 Z2495 112),Z5814,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3390,(R Z6845 u111 111),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3472,Z6910,(R u65 Z20 65)⟩,⟨Z859,(R (R Z4466 u32 32) u96 96),Z859,Z859⟩,⟨(R Z1603 u96 96),(R (R Z5246 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2607 u116 116),(R Z5966 u77 77),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u65 Z202 65),Z3713,(R Z7103 u46 46),(R u65 Z202 65)⟩,⟨Z1087,(R Z4735 u78 78),Z1087,Z1087⟩,⟨(R u117 Z1900 117),Z5416,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2783 117),Z6206,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z387,(R Z3974 u78 78),(R Z7295 u77 77),Z387⟩,⟨Z1215,(R (R Z4862 u78 78) u106 106),Z1215,Z1215⟩,⟨(R Z2054 u48 48),(R (R (R Z5608 u32 32) u96 96) u106 106),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2944 121),Z6432,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z619,Z4182,Z7512,Z619⟩,⟨(R u91 Z1392 91),Z5000,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2266,Z5730,Z2266,Z2266⟩,⟨Z3203,(R (R Z6692 u46 46) u111 111),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3534,Z6964,(R u4 (R u1 Z38 1) 4)⟩,⟨Z911,Z4538,Z911,Z911⟩,⟨Z1738,Z5284,Z1738,Z1738⟩,⟨(R u52 Z2679 52),(R Z6016 u46 46),(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨Z270,Z3750,Z7152,Z270⟩,⟨Z1118,(R Z4764 u78 78),Z1118,Z1118⟩,⟨Z1951,(R Z5532 u106 106),Z1951,Z1951⟩,⟨(R u53 Z2821 53),(R Z6256 u77 77),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z462,(R Z4038 u78 78),(R Z7357 u77 77),Z462⟩,⟨(R u121 Z1270 121),(R (R Z4889 u78 78) u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,(R (R (R Z5627 u32 32) u96 96) u115 115),Z2083,Z2083⟩,⟨(R u121 Z2979 121),Z6502,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z705,Z4302,Z7646,Z705⟩,⟨Z1453,Z5027,Z1453,Z1453⟩,⟨Z2321,(R (R Z5763 u106 106) u115 115),Z2321,Z2321⟩,⟨(R u128 (R u112 Z3302 112) 128),(R Z6760 u46 46),(R u128 (R u112 Z3302 112) 128),(R u128 (R u112 Z3302 112) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3594,(R Z7023 u46 46),(R u4 Z145 4)⟩,⟨(R u4 Z978 4),Z4600,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1802,(R (R Z5340 u32 32) u96 96),Z1802,Z1802⟩,⟨(R u53 Z2732 53),(R Z6088 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z316,Z3808,Z7190,Z316⟩,⟨Z1137,(R Z4823 u78 78),Z1137,Z1137⟩,⟨Z1975,Z5555,Z1975,Z1975⟩,⟨(R u128 Z2894 128),Z6310,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u91 Z531 91),Z4086,(R (R (R Z7392 u46 46) u77 77) u111 111),(R u91 Z531 91)⟩,⟨Z1313,Z4912,Z1313,Z1313⟩,⟨(R Z2161 u46 46),(R (R Z5649 u32 32) u96 96),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u52 Z3060 52),(R Z6554 u46 46),(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨Z721,(R (R Z4424 u32 32) u96 96),Z7736,Z721⟩,⟨Z1506,(R (R Z5075 u32 32) u96 96),Z1506,Z1506⟩,⟨Z2416,Z5795,Z2416,Z2416⟩,⟨Z3355,(R Z6789 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3651,(R Z7062 u77 77),(R u68 Z164 68)⟩,⟨(R u53 Z1032 53),Z4646,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u52 (R u4 Z1838 4) 52),(R Z5373 u106 106),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u117 Z2751 117),Z6146,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3861,(R Z7244 u46 46),(R u4 Z345 4)⟩,⟨Z1175,(R Z4843 u78 78),Z1175,Z1175⟩,⟨Z2016,(R (R Z5590 u32 32) u96 96),Z2016,Z2016⟩,⟨(R u57 Z2928 57),Z6370,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4116,(R Z7457 u46 46),(R u68 Z574 68)⟩,⟨(R u91 Z1372 91),Z4978,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2223,(R Z5693 u115 115),Z2223,Z2223⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6630,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z760,(R (R Z4445 u32 32) u96 96),(R Z7804 u46 46),Z760⟩,⟨(R Z1551 u78 78),Z5134,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u128 (R u112 Z2499 112) 128),Z5825,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,⟨Z3418,(R Z6860 u111 111),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3427,(R (R Z6878 u46 46) u111 111),(R u1 Z7 1)⟩,⟨(R (R Z783 u32 32) u48 48),(R (R Z4453 u32 32) u96 96),(R Z7820 u111 111),(R (R Z783 u32 32) u48 48)⟩,⟨Z1569,(R (R Z5222 u32 32) u96 96),Z1569,Z1569⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5837,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z169 68),Z3683,Z7070,(R u68 Z169 68)⟩,⟨(R u117 Z1056 117),Z4692,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1859 68),Z5388,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2756 53),(R Z6170 u77 77),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3875,Z7260,(R u4 Z353 4)⟩,⟨Z1180,(R Z4848 u78 78),Z1180,Z1180⟩,⟨(R Z2027 u111 111),(R (R Z5596 u32 32) u96 96),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2933 121),Z6384,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4138 u32 32) u96 96),Z7468,(R u68 Z586 68)⟩,⟨(R u91 Z1377 91),(R (R Z4983 u32 32) u96 96),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2236 u111 111),(R Z5708 u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6656,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3493,(R Z6922 u77 77),(R u65 Z25 65)⟩,⟨Z882,Z4482,Z882,Z882⟩,⟨(R u65 Z1692 65),(R Z5258 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2618 52),Z5982,(R u52 Z2618 52),(R u52 Z2618 52)⟩⟩,⟨⟨(R Z225 u77 77),Z3725,Z7123,(R Z225 u77 77)⟩,⟨Z1100,(R (R Z4741 u78 78) u106 106),Z1100,Z1100⟩,⟨(R u117 Z1911 117),(R (R Z5512 u32 32) u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2788 117),(R Z6220 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3988 u78 78),(R Z7302 u77 77),(R u65 Z421 65)⟩,⟨(R Z1230 u96 96),(R (R Z4867 u78 78) u106 106),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2059,(R (R (R Z5614 u32 32) u96 96) u106 106),Z2059,Z2059⟩,⟨(R u57 Z2949 57),Z6454,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z657,Z4258,Z7568,Z657⟩,⟨(R (R Z1419 u27 27) u32 32),Z5010,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u112 Z2275 112),(R Z5743 u115 115),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3233 u64 64),Z6736,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3563,Z6982,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z938 u27 27),(R Z4554 u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1762 u106 106),Z5291,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u52 Z2690 52),Z6042,(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨(R Z280 u78 78),Z3778,(R Z7163 u46 46),(R Z280 u78 78)⟩,⟨Z1123,(R (R (R Z4786 u32 32) u78 78) u96 96),Z1123,Z1123⟩,⟨Z1962,Z5539,Z1962,Z1962⟩,⟨(R u117 Z2846 117),(R Z6270 u77 77),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4050,(R Z7365 u77 77),(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 Z1279 121),(R (R Z4894 u78 78) u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),(R (R (R Z5638 u32 32) u96 96) u115 115),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3001 57),(R Z6520 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z710,(R (R Z4370 u32 32) u96 96),(R Z7674 u46 46),Z710⟩,⟨Z1470,Z5035,Z1470,Z1470⟩,⟨(R Z2346 u77 77),(R (R Z5779 u106 106) u115 115),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3319,(R Z6769 u77 77),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3621,Z7042,(R u4 Z152 4)⟩,⟨(R u4 Z987 4),Z4609,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1817 u115 115),(R (R Z5346 u32 32) u96 96),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u117 Z2739 117),Z6110,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z327,Z3830,Z7197,Z327⟩,⟨Z1157,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1157,Z1157⟩,⟨Z1985,Z5562,Z1985,Z1985⟩,⟨(R Z2908 u116 116),Z6330,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z546,(R Z4102 u115 115),(R Z7430 u46 46),Z546⟩,⟨Z1326,(R (R Z4939 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2195,Z5654,Z2195,Z2195⟩,⟨(R u128 Z3085 128),Z6577,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z736,(R (R (R Z4429 u32 32) u96 96) u106 106),(R Z7750 u46 46),Z736⟩,⟨Z1517,(R (R Z5115 u32 32) u96 96),Z1517,Z1517⟩,⟨Z2421,Z5806,Z2421,Z2421⟩,⟨Z3376,Z6819,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3446,(R Z6897 u46 46),(R u1 Z11 1)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z4457 u32 32) u96 96),(R Z7834 u111 111),(R (R Z805 u78 78) u96 96)⟩,⟨(R u91 Z1592 91),(R (R Z5238 u32 32) u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5866 u115 115),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z173 68),Z3691,Z7076,(R u68 Z173 68)⟩,⟨(R u117 Z1064 117),Z4714,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1874 53),Z5405,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2760 53),Z6178,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3879,(R Z7269 u111 111),(R u68 Z367 68)⟩,⟨Z1198,(R Z4853 u78 78),Z1198,Z1198⟩,⟨Z2033,(R (R Z5600 u32 32) u96 96),Z2033,Z2033⟩,⟨(R u121 Z2937 121),Z6406,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4154,(R Z7476 u111 111),(R u68 Z592 68)⟩,⟨(R u91 Z1385 91),(R (R Z4988 u32 32) u96 96),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2240 u111 111),(R Z5720 u115 115),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3183 u46 46),(R Z6662 u111 111),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3500,Z6934,(R u65 Z30 65)⟩,⟨Z895,(R Z4514 u106 106),Z895,Z895⟩,⟨Z1712,Z5267,Z1712,Z1712⟩,⟨(R u52 Z2668 52),Z5994,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z248,Z3732,Z7131,Z248⟩,⟨Z1107,(R (R Z4746 u78 78) u115 115),Z1107,Z1107⟩,⟨Z1924,(R (R Z5517 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u53 Z2808 53),(R Z6236 u77 77),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z436 u77 77),(R (R (R Z4000 u32 32) u78 78) u96 96),(R (R Z7328 u46 46) u77 77),(R Z436 u77 77)⟩,⟨(R Z1234 u96 96),(R Z4874 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2066,(R (R Z5619 u32 32) u96 96),Z2066,Z2066⟩,⟨(R u57 Z2953 57),Z6474,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z664,Z4270,(R Z7623 u46 46),Z664⟩,⟨(R u91 Z1429 91),(R Z5018 u106 106),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2292 u106 106),Z5748,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u128 Z3242 128),Z6742,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3583,(R Z7006 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u91 Z945 91),(R Z4578 u106 106),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1782,(R Z5304 u115 115),Z1782,Z1782⟩,⟨(R u53 Z2722 53),Z6061,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z301,Z3789,(R Z7176 u77 77),Z301⟩,⟨Z1127,(R Z4796 u78 78),Z1127,Z1127⟩,⟨Z1968,(R Z5543 u106 106),Z1968,Z1968⟩,⟨Z2859,(R (R Z6282 u77 77) u111 111),Z2859,Z2859⟩⟩,⟨⟨Z515,(R (R Z4072 u32 32) u96 96),(R (R Z7374 u77 77) u111 111),Z515⟩,⟨Z1296,(R Z4898 u78 78),Z1296,Z1296⟩,⟨(R u121 Z2126 121),(R (R Z5642 u32 32) u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3013 57),Z6541,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z714,(R Z4382 u106 106),(R Z7708 u46 46),Z714⟩,⟨Z1475,(R Z5047 u115 115),Z1475,Z1475⟩,⟨Z2382,(R Z5786 u106 106),Z2382,Z2382⟩,⟨Z3331,(R (R Z6776 u77 77) u111 111),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3639,(R Z7050 u111 111),(R u4 Z156 4)⟩,⟨(R u68 Z1002 68),Z4626,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),(R (R Z5350 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2743 117),Z6126,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z332,Z3839,(R Z7212 u111 111),Z332⟩,⟨Z1163,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1163,Z1163⟩,⟨Z1998,Z5574,Z1998,Z1998⟩,⟨(R u57 Z2918 57),(R Z6340 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4107,(R Z7440 u46 46),(R u4 Z555 4)⟩,⟨Z1331,Z4950,Z1331,Z1331⟩,⟨Z2207,(R (R Z5667 u106 106) u115 115),Z2207,Z2207⟩,⟨Z3094,(R Z6592 u111 111),Z3094,Z3094⟩⟩,⟨⟨(R Z752 u77 77),(R (R Z4434 u32 32) u96 96),(R (R Z7763 u46 46) u111 111),(R Z752 u77 77)⟩,⟨Z1531,(R (R Z5119 u32 32) u96 96),Z1531,Z1531⟩,⟨(R u128 (R u112 Z2492 112) 128),Z5811,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,⟨Z3385,(R Z6835 u46 46),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3469,Z6904,(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R (R Z4463 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u91 Z1597 91),(R (R Z5243 u32 32) u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2585,Z5954,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z180 1),Z3707,Z7085,(R u1 Z180 1)⟩,⟨Z1070,Z4726,Z1070,Z1070⟩,⟨(R u53 Z1883 53),(R Z5410 u115 115),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2780 117),Z6196,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3883,(R Z7280 u111 111),(R u68 Z377 68)⟩,⟨Z1209,(R Z4857 u78 78),Z1209,Z1209⟩,⟨(R Z2051 u48 48),(R (R Z5605 u32 32) u96 96),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u121 Z2941 121),Z6425,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z609,(R Z4171 u115 115),(R Z7497 u46 46),Z609⟩,⟨(R u91 Z1389 91),(R Z4992 u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2256,Z5724,Z2256,Z2256⟩,⟨(R u128 Z3198 128),(R Z6678 u111 111),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3527,(R Z6942 u46 46),(R u65 Z34 65)⟩,⟨Z903,Z4524,Z903,Z903⟩,⟨Z1734,Z5277,Z1734,Z1734⟩,⟨(R u52 Z2673 52),Z6010,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z254,Z3738,(R Z7141 u46 46),Z254⟩,⟨Z1114,(R Z4750 u78 78),Z1114,Z1114⟩,⟨Z1947,Z5524,Z1947,Z1947⟩,⟨(R u53 Z2818 53),(R Z6250 u77 77),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z453,(R Z4018 u78 78),(R Z7343 u77 77),Z453⟩,⟨(R u57 Z1254 57),(R Z4880 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u112 Z2073 112),(R (R Z5623 u32 32) u96 96),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2974 121),(R Z6480 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z676 u46 46),Z4290,Z7643,(R Z676 u46 46)⟩,⟨Z1447,Z5023,Z1447,Z1447⟩,⟨(R Z2318 u46 46),(R Z5758 u106 106),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u128 (R u112 Z3293 112) 128),Z6749,(R u128 (R u112 Z3293 112) 128),(R u128 (R u112 Z3293 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3589,(R Z7013 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨Z970,Z4590,Z970,Z970⟩,⟨Z1790,Z5329,Z1790,Z1790⟩,⟨(R u53 Z2728 53),Z6078,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z307,Z3801,(R Z7183 u77 77),Z307⟩,⟨Z1132,(R Z4817 u78 78),Z1132,Z1132⟩,⟨Z1972,(R Z5550 u106 106),Z1972,Z1972⟩,⟨(R u52 Z2878 52),Z6302,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z523,Z4080,(R (R Z7385 u77 77) u111 111),Z523⟩,⟨Z1305,(R Z4902 u78 78),Z1305,Z1305⟩,⟨(R Z2157 u46 46),(R (R (R Z5646 u32 32) u96 96) u115 115),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6549,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z718,Z4418,(R (R Z7727 u46 46) u111 111),Z718⟩,⟨(R Z1499 u77 77),Z5056,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2413,Z5792,Z2413,Z2413⟩,⟨Z3351,Z6785,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3645,(R Z7058 u77 77),(R u68 Z161 68)⟩,⟨(R u68 Z1013 68),Z4636,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u52 (R u4 Z1834 4) 52),Z5364,(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u117 Z2748 117),Z6138,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3858,Z7228,(R u4 Z339 4)⟩,⟨Z1169,(R (R Z4839 u78 78) u106 106),Z1169,Z1169⟩,⟨Z2007,(R (R Z5587 u32 32) u96 96),Z2007,Z2007⟩,⟨(R u57 Z2925 57),Z6361,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4113,(R Z7450 u111 111),(R u4 Z563 4)⟩,⟨Z1339,Z4970,Z1339,Z1339⟩,⟨Z2215,(R Z5671 u106 106),Z2215,Z2215⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6612,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z757 u77 77) u111 111),(R (R Z4438 u32 32) u96 96),Z7797,(R (R Z757 u77 77) u111 111)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5124 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u128 (R u112 Z2496 112) 128),Z5815,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,⟨Z3412,(R Z6852 u46 46),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3475,(R Z6913 u46 46),(R u65 Z21 65)⟩,⟨Z864,(R (R Z4467 u32 32) u96 96),Z864,Z864⟩,⟨Z1659,Z5249,Z1659,Z1659⟩,⟨(R Z2608 u116 116),Z5970,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u65 Z207 65),Z3716,Z7108,(R u65 Z207 65)⟩,⟨Z1088,(R Z4737 u78 78),Z1088,Z1088⟩,⟨(R u117 Z1903 117),Z5417,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2784 117),Z6210,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3975 u78 78),(R Z7296 u77 77),(R u1 Z389 1)⟩,⟨Z1218,(R (R (R Z4863 u78 78) u106 106) u115 115),Z1218,Z1218⟩,⟨(R Z2055 u48 48),(R (R (R Z5609 u32 32) u96 96) u106 106),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2945 121),(R Z6434 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z621,Z4186,(R Z7518 u46 46),Z621⟩,⟨(R u91 Z1393 91),Z5003,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2267 u48 48),Z5731,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3209,(R Z6727 u46 46),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3540,Z6965,(R u4 (R u1 Z39 1) 4)⟩,⟨Z913,Z4539,Z913,Z913⟩,⟨Z1744,Z5286,Z1744,Z1744⟩,⟨(R u52 Z2680 52),(R Z6018 u111 111),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R Z275 u78 78),Z3756,(R Z7154 u46 46),(R Z275 u78 78)⟩,⟨Z1119,(R Z4767 u78 78),Z1119,Z1119⟩,⟨Z1954,Z5533,Z1954,Z1954⟩,⟨(R u53 Z2822 53),(R Z6258 u77 77),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z464,(R Z4039 u78 78),(R (R Z7358 u46 46) u77 77),Z464⟩,⟨(R u121 Z1271 121),(R Z4890 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2086 57),(R (R Z5628 u32 32) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2981 121),Z6506,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z706,Z4309,Z7647,Z706⟩,⟨Z1458,Z5028,Z1458,Z1458⟩,⟨Z2326,(R Z5764 u106 106),Z2326,Z2326⟩,⟨(R u128 (R u112 Z3304 112) 128),(R Z6761 u111 111),(R u128 (R u112 Z3304 112) 128),(R u128 (R u112 Z3304 112) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3595,(R Z7027 u46 46),(R u4 Z146 4)⟩,⟨(R u52 (R u4 Z980 4) 52),(R Z4602 u115 115),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨Z1813,(R (R Z5341 u32 32) u96 96),Z1813,Z1813⟩,⟨(R u53 Z2735 53),(R Z6090 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z317,Z3809,Z7192,Z317⟩,⟨Z1146,(R Z4825 u78 78),Z1146,Z1146⟩,⟨Z1976,Z5556,Z1976,Z1976⟩,⟨(R u128 Z2899 128),Z6316,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z532,Z4088,(R Z7407 u46 46),Z532⟩,⟨Z1316,Z4915,Z1316,Z1316⟩,⟨(R Z2162 u46 46),(R (R Z5650 u32 32) u96 96),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3062,(R Z6556 u46 46),Z3062,Z3062⟩⟩,⟨⟨Z722,(R (R Z4425 u32 32) u96 96),(R Z7737 u46 46),Z722⟩,⟨Z1507,Z5079,Z1507,Z1507⟩,⟨Z2417,(R Z5802 u115 115),Z2417,Z2417⟩,⟨Z3357,(R Z6790 u111 111),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3671,(R Z7063 u77 77),(R u68 Z165 68)⟩,⟨(R u53 Z1038 53),(R Z4674 u115 115),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1848 68),(R Z5376 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2752 117),Z6150,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3866,(R Z7245 u111 111),(R u4 Z346 4)⟩,⟨Z1176,(R (R Z4844 u78 78) u115 115),Z1176,Z1176⟩,⟨Z2022,(R (R Z5592 u32 32) u96 96),Z2022,Z2022⟩,⟨(R u57 Z2929 57),Z6374,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4118,(R Z7458 u111 111),(R u68 Z577 68)⟩,⟨(R u91 Z1373 91),(R (R Z4979 u32 32) u96 96),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2224,Z5695,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6634,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4446 u32 32) u96 96),(R Z7805 u111 111),(R Z779 u32 32)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5192,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u128 (R u112 Z2500 112) 128),(R Z5828 u115 115),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,⟨Z3420,(R Z6865 u46 46),Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37609 ok37609)
