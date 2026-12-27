import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s21272 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7600878308063751618604) (lf 155653) (lf 155653)) (node (lf 12819243175) (lf 1022435872199081998) (lf 12819243175) (lf 12819243175)) (lf 6241853509) (lf 141304291885296)) (node (node (lf 9887797121270329483268) (lf 8043699249423435006004) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 93696104703966975552176150) (lf 1022425979815510078) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 827491) (lf 3457357)) (node (node (lf 12416393367) (lf 9298194941127789690934) (lf 12416393367) (lf 12416393367)) (node (lf 4228325409) (lf 7969669061156398088212) (lf 4228325409) (lf 4228325409)) (lf 1859755) (lf 3506557)) (node (node (lf 810740302977712260) (lf 8486484171881704013902) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 51132727140427) (lf 936845485825196080) (lf 51132727140427) (lf 51132727140427)) (lf 2023651) (lf 1144016568860000314))) (node (node (node (lf 303109) (lf 9371783753541599313964) (lf 303109) (lf 303109)) (node (lf 11879686289) (lf 1022425977131155478) (lf 11879686289) (lf 11879686289)) (lf 118761350283414) (lf 3326221)) (node (node (lf 2214731791) (lf 9371927873127721943092) (lf 2214731791) (lf 2214731791)) (node (lf 8120639543) (lf 140752723771472) (lf 8120639543) (lf 8120639543)) (lf 108203214782563847118798886) (lf 3391835)) (node (node (lf 12550627475) (lf 927843784531230778) (lf 12550627475) (lf 12550627475)) (node (lf 918844288368394372) (lf 7305703369191469744150) (lf 918844288368394372) (lf 918844288368394372)) (lf 16980517101) (lf 981879285827190828)) (node (node (lf 2751782949) (lf 119854821310554) (lf 2751782949) (lf 2751782949)) (node (lf 8117504253868195217548) (lf 1153035866164822072) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 958517) (lf 113258758340686))) (node (node (node (lf 204817) (lf 9371927868729675431980) (lf 204817) (lf 204817)) (node (lf 12550856883) (lf 1022424878559035428) (lf 12550856883) (lf 12550856883)) (lf 1126020867820175514) (lf 3244315)) (node (node (lf 1812127763) (lf 8043618185729653817398) (lf 1812127763) (lf 1812127763)) (node (lf 1126004372998078634) (lf 7674638245168773726220) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 66527500738601) (lf 3424615)) (node (node (lf 14765162636) (lf 1144016568390025274) (lf 14765162636) (lf 14765162636)) (node (lf 5436416071) (lf 140749299908640) (lf 5436416071) (lf 5436416071)) (lf 17114718439) (lf 98965107179572)) (node (node (lf 12416589993) (lf 138546787582052) (lf 12416589993) (lf 12416589993)) (node (lf 1071971074416623758) (lf 1153049061244076102) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 13872496543863466164312) (lf 8053882887))) (node (node (node (lf 1646745) (lf 8043600170231632674868) (lf 1646745) (lf 1646745)) (node (lf 134702591025317) (lf 124806381682736) (lf 134702591025317) (lf 134702591025317)) (lf 16980353229) (lf 3162419)) (node (node (lf 1252013892092182534) (lf 927841585507975222) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 4228341815) (lf 792711606051405838) (lf 4228341815) (lf 4228341815)) (lf 892971) (lf 3473779)) (node (node (lf 3422904355) (lf 9371927886321861476428) (lf 3422904355) (lf 3422904355)) (node (lf 15638077641) (lf 7674674287159932289060) (lf 15638077641) (lf 15638077641)) (lf 9445818464107210014896) (lf 1144014369366392839)) (node (node (lf 1417261) (lf 1022413881831981068) (lf 1417261) (lf 1417261)) (lf 14027432081) (lf 1153060609606975708) (lf 139647037456504)))) (node (node (node (node (lf 1138821) (lf 8855256905078282829868) (lf 1138821) (lf 1138821)) (node (lf 12819193999) (lf 140754333843470) (lf 12819193999) (lf 12819193999)) (lf 12544308438262711205956) (lf 3416479)) (node (node (lf 13758734477) (lf 9298077846437966217268) (lf 13758734477) (lf 13758734477)) (node (lf 105015777091735) (lf 1022425980218163268) (lf 105015777091735) (lf 105015777091735)) (lf 1892579) (lf 3244369)) (node (node (lf 14564139161) (lf 1135007169977974838) (lf 14564139161) (lf 14564139161)) (node (lf 401441) (lf 6789140490831622602772) (lf 401441) (lf 401441)) (lf 9224444023323630321834) (lf 3441023)) (node (node (lf 10847144904496058220550) (lf 9371927887421373104206) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 51132727140365) (lf 140749300285488) (lf 51132727140365) (lf 51132727140365)) (lf 1859763) (lf 981896878013235276))) (node (node (node (lf 1351813) (lf 918828890037256236) (lf 1351813) (lf 1351813)) (node (lf 132503030833321) (lf 1022424877887946778) (lf 132503030833321) (lf 132503030833321)) (lf 1777753) (lf 3260687)) (node (node (lf 5435957261) (lf 1135006070466183220) (lf 5435957261) (lf 5435957261)) (node (lf 101717107974297) (lf 140752253116508) (lf 101717107974297) (lf 101717107974297)) (lf 9076870068535266394278) (lf 3162463)) (node (node (lf 12550627475) (lf 9298086856935755857978) (lf 12550627475) (lf 12550627475)) (node (lf 1630279) (lf 1153018271696814102) (lf 1630279) (lf 1630279)) (lf 16980484269) (lf 1080958477629521964)) (node (node (lf 3825541157) (lf 9298194960918998990938) (lf 3825541157) (lf 3825541157)) (node (lf 8707854109071898083468) (lf 1153042463637340222) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8121147447) (lf 1144027563506122759))) (node (node (node (lf 1187975) (lf 1135001672419672108) (lf 1187975) (lf 1187975)) (node (lf 12550824083) (lf 1022421580158320678) (lf 12550824083) (lf 12550824083)) (lf 6241869901) (lf 3244321)) (node (node (lf 10403094675) (lf 837769594302578742) (lf 10403094675) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 1153025967607234572) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 108807751488355205487591464) (lf 3359083)) (node (node (lf 12819030159) (lf 9371981919621785370682) (lf 12819030159) (lf 12819030159)) (node (lf 7047028805) (lf 140750239547424) (lf 7047028805) (lf 7047028805)) (lf 2089199) (lf 1144013269854748679)) (node (node (lf 3020251171) (lf 1135033558257041510) (lf 3020251171) (lf 3020251171)) (node (lf 12396576851988690042896) (lf 140751447769168) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1024123) (lf 139647037456484))) (node (node (node (lf 1006739467) (lf 819754096281436212) (lf 1006739467) (lf 1006739467)) (node (lf 1098979476296319140) (lf 140754334122032) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1576329145188302926) (lf 3424567)) (node (node (lf 12282159251) (lf 9371873831031705026614) (lf 12282159251) (lf 12282159251)) (node (lf 12819325111) (lf 1153029266276384782) (lf 12819325111) (lf 12819325111)) (lf 811051) (lf 3408249)) (node (node (lf 8338730055520019054755) (lf 1135019264605716556) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107537483) (lf 1153030367264423972) (lf 6107537483) (lf 6107537483)) (lf 9445818463007429755056) (lf 981886982408585274)) (node (node (lf 26941055082509) (lf 1022431474018287628) (lf 26941055082509) (lf 26941055082509)) (lf 1728595) (lf 14093884496544902529118) (lf 6715425585324827770924)))) (node (node (node (node (lf 1204359) (lf 7527109346167288709164) (lf 1204359) (lf 1204359)) (node (lf 1071953479747289230) (lf 1022424877485293588) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 14564352199) (lf 3211529)) (node (node (lf 1216014781417381894) (lf 927840487338524724) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 9076653869361651925158) (lf 124807723860036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 57731139018789) (lf 3424597)) (node (node (lf 1270046982567772170) (lf 8043699252721969889338) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 13356277955) (lf 7969822183543728963604) (lf 13356277955) (lf 13356277955)) (lf 7584194637) (lf 819749693805658117)) (node (node (lf 12282306727) (lf 1135020364117344334) (lf 12282306727) (lf 12282306727)) (node (lf 100344827939109294114947084) (lf 7969849224932702535736) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8389599349) (lf 112159246712908))) (node (node (node (lf 319495) (lf 8855364991469339918380) (lf 319495) (lf 319495)) (node (lf 3691421747) (lf 124807723647008) (lf 3691421747) (lf 3691421747)) (lf 1777865) (lf 3162391)) (node (node (lf 11879456911) (lf 1080962874669400116) (lf 11879456911) (lf 11879456911)) (node (lf 833265998702641304) (lf 140753059471464) (lf 833265998702641304) (lf 833265998702641304)) (lf 62129454243941) (lf 3514795)) (node (node (lf 10403094669) (lf 8855419042361449857082) (lf 10403094669) (lf 10403094669)) (node (lf 13893181639) (lf 1153042460952985622) (lf 13893181639) (lf 13893181639)) (lf 8523751535) (lf 1135001673158066220)) (node (node (lf 7046897705) (lf 1135026961187274842) (lf 7046897705) (lf 7046897705)) (node (lf 61029271347279) (lf 140750642462788) (lf 61029271347279) (lf 61029271347279)) (lf 17114783975) (lf 1135026961925505114))) (node (node (node (lf 1187973) (lf 9371981911925203976236) (lf 1187973) (lf 1187973)) (node (lf 3825639461) (lf 1044959919260631078) (lf 3825639461) (lf 3825639461)) (lf 14832853197) (lf 3195173)) (node (node (lf 3556941843) (lf 8043699250522946633782) (lf 3556941843) (lf 3556941843)) (node (lf 3959857197) (lf 1153002877996924942) (lf 3959857197) (lf 3959857197)) (lf 131957033582760) (lf 3375473)) (node (node (lf 12751945870) (lf 1135009369001230394) (lf 12751945870) (lf 12751945870)) (node (lf 13490512069) (lf 114355518177312) (lf 13490512069) (lf 13490512069)) (lf 62129454063665) (lf 981884783251111990)) (node (node (lf 11611234467) (lf 1144052852273938552) (lf 11611234467) (lf 11611234467)) (node (lf 132505178595533) (lf 140753058463838) (lf 132505178595533) (lf 132505178595533)) (lf 2072827) (lf 1135039056553410672))) (node (node (node (lf 2885902347) (lf 7600896326860307644468) (lf 2885902347) (lf 2885902347)) (node (lf 1098979476296204436) (lf 972878681226281016) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 17248788689) (lf 3350935)) (node (node (lf 5972893719) (lf 981884782378696758) (lf 5972893719) (lf 5972893719)) (node (lf 17114325179) (lf 936826794127523854) (lf 17114325179) (lf 17114325179)) (lf 1941731) (lf 3506553)) (node (node (lf 88253503491431971867082756) (lf 9298194953222417596492) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698520779) (lf 7231952435987167510576) (lf 14698520779) (lf 14698520779)) (lf 974931) (lf 1035930177937129530)) (node (node (lf 792728653582860428) (lf 1022399588314824718) (lf 792728653582860428) (lf 792728653582860428)) (lf 1794259) (lf 115457101795695841518534718) (lf 810742497637990444)))) (node (node (node (node (lf 1597603) (lf 8486340038001930223660) (lf 1597603) (lf 1597603)) (node (lf 7583703085) (lf 1022407285433204758) (lf 7583703085) (lf 7583703085)) (lf 16577667223) (lf 3178765)) (node (node (lf 13892706443) (lf 8486484157588052852788) (lf 13892706443) (lf 13892706443)) (node (lf 9076653868811560468630) (lf 1044959921408114758) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1892455) (lf 3227993)) (node (node (lf 1269907) (lf 918836586618650682) (lf 1269907) (lf 1269907)) (node (lf 1613893) (lf 140747421237268) (lf 1613893) (lf 1613893)) (lf 7315693613) (lf 918828890909671468)) (node (node (lf 127005875298467) (lf 9372026966613175435342) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724033677) (lf 8117450199120411656248) (lf 114912724033677) (lf 114912724033677)) (lf 8389566565) (lf 981897977524863054))) (node (node (node (lf 1368199) (lf 981879283478380588) (lf 1368199) (lf 1368199)) (node (lf 12282405043) (lf 127558583386144) (lf 12282405043) (lf 12282405043)) (lf 104576584816600607743361050) (lf 3293463)) (node (node (lf 14027202705) (lf 1144013269855305780) (lf 14027202705) (lf 14027202705)) (node (lf 3959840795) (lf 792710503452639244) (lf 3959840795) (lf 3959840795)) (lf 66528037642341) (lf 3457381)) (node (node (lf 10335977612) (lf 1035930175722520634) (lf 10335977612) (lf 10335977612)) (node (lf 15503843527) (lf 936845484885409824) (lf 15503843527) (lf 15503843527)) (lf 16175194343) (lf 837768495797583924)) (node (node (lf 15637749927) (lf 1135033558256894052) (lf 15637749927) (lf 15637749927)) (node (lf 1071971074416656582) (lf 1153035867104346182) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16577781943) (lf 126452897726564))) (node (node (node (lf 1253521) (lf 1144008871808794668) (lf 1253521) (lf 1253521)) (node (lf 93091568007182266614972436) (lf 1022424879364341808) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 16980353243) (lf 3326245)) (node (node (lf 12147957909) (lf 918834387595395126) (lf 12147957909) (lf 12147957909)) (node (lf 1024053) (lf 78071634067470) (lf 1024053) (lf 1024053)) (lf 131957033337000) (lf 3482023)) (node (node (lf 2617548835) (lf 927853681478058060) (lf 2617548835) (lf 2617548835)) (node (lf 14027399365) (lf 7231916400593078714404) (lf 14027399365) (lf 14027399365)) (lf 141303419314353) (lf 100064484589622)) (node (node (lf 1532075) (lf 1022401787203895308) (lf 1532075) (lf 1532075)) (lf 14027448465) (lf 2072701) (lf 138547391594616))) (node (node (node (lf 7453250302387237781643) (lf 8855274923874838855732) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34638307680295) (lf 140749837197368) (lf 34638307680295) (lf 34638307680295)) (lf 17181671640) (lf 3293511)) (node (node (lf 3825475609) (lf 1135007169977810998) (lf 3825475609) (lf 3825475609)) (node (lf 516153) (lf 1153042460416114702) (lf 516153) (lf 516153)) (lf 2056431) (lf 3391869)) (node (node (lf 99517413499043) (lf 9372026965513663807564) (lf 99517413499043) (lf 99517413499043)) (node (lf 13893197963) (lf 8117450194722365145136) (lf 13893197963) (lf 13893197963)) (lf 2056437) (lf 102263642062906)) (node (node (lf 1062944631225090188) (lf 1022418280012775438) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14698569875) (lf 1148555360443678910) (lf 9297969755648862617644))))) (node (node (node (node (node (lf 155659) (lf 8043600165833586163756) (lf 155659) (lf 155659)) (node (lf 11879637135) (lf 1022438071222370318) (lf 11879637135) (lf 11879637135)) (lf 6241853461) (lf 3195139)) (node (node (lf 11610988683) (lf 918833286741590068) (lf 11610988683) (lf 11610988683)) (node (lf 93696104730989123407757334) (lf 1022431477373730878) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 843875) (lf 3490125)) (node (node (lf 14563877015) (lf 9371981917422762115126) (lf 14563877015) (lf 14563877015)) (node (lf 4228259873) (lf 792714901499150356) (lf 4228259873) (lf 4228259873)) (lf 2056395) (lf 3359103)) (node (node (lf 810742502202318980) (lf 8855419053356566134862) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 51132727140421) (lf 1153035865627951152) (lf 51132727140421) (lf 51132727140421)) (lf 2023635) (lf 1144016568389681159))) (node (node (node (lf 565253) (lf 8043699245025388494892) (lf 565253) (lf 565253)) (node (lf 16174686381) (lf 1022438071759241238) (lf 16174686381) (lf 16174686381)) (lf 135254427451542) (lf 3162383)) (node (node (lf 5435957263) (lf 1035926877187637300) (lf 5435957263) (lf 5435957263)) (node (lf 8120639541) (lf 140752723837016) (lf 8120639541) (lf 8120639541)) (lf 108203214782563297027211302) (lf 3440987)) (node (node (lf 12550627467) (lf 8486430117691059191866) (lf 12550627467) (lf 12550627467)) (node (lf 109964384813188) (lf 7674638250666331865110) (lf 109964384813188) (lf 109964384813188)) (lf 16175177933) (lf 94566926286892)) (node (node (lf 3288670247) (lf 1135026961187111002) (lf 3288670247) (lf 3288670247)) (node (lf 8707800064226900869260) (lf 8117540271112959230008) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16980549813) (lf 1135020364721520718))) (node (node (node (lf 335889) (lf 1035922479141126188) (lf 335889) (lf 335889)) (node (lf 12282388643) (lf 1044959919126413348) (lf 12282388643) (lf 12282388643)) (lf 9224362949183415074970) (lf 3277083)) (node (node (lf 3422740499) (lf 837769592960401462) (lf 3422740499) (lf 3422740499)) (node (lf 1126004372998078618) (lf 1153018271025725452) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 66528037642281) (lf 3457383)) (node (node (lf 10403111055) (lf 8855473085556978401338) (lf 10403111055) (lf 10403111055)) (node (lf 7047028807) (lf 855785088431357984) (lf 7047028807) (lf 7047028807)) (lf 16040911055) (lf 1135006071070359604)) (node (node (lf 15637815465) (lf 1144052852273938532) (lf 15637815465) (lf 15637815465)) (node (lf 1071970524325265550) (lf 990906273539784784) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 13872496543863466164280) (lf 138546787418117))) (node (node (node (lf 1646761) (lf 819754094939258932) (lf 1646761) (lf 1646761)) (node (lf 134702591025301) (lf 140749300326448) (lf 134702591025301) (lf 134702591025301)) (lf 69825364451407) (lf 3375413)) (node (node (lf 1252030384833748998) (lf 8855364996966898057270) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 8523341883) (lf 1153018271159943182) (lf 8523341883) (lf 8523341883)) (lf 909411) (lf 3506547)) (node (node (lf 11208532131) (lf 1035940071327170636) (lf 11208532131) (lf 11208532131)) (node (lf 15638143177) (lf 7969822192339821985828) (lf 15638143177) (lf 15638143177)) (lf 8892402629997261095088) (lf 1144014369970962486)) (node (node (lf 26941055131685) (lf 828739303894351884) (lf 26941055131685) (lf 26941055131685)) (lf 16174948553) (lf 1153060609606910172) (lf 1144052852743716988)))) (node (node (node (node (lf 1335429) (lf 819749698234925100) (lf 1335429) (lf 1335429)) (node (lf 12819161231) (lf 1022407285298987028) (lf 12819161231) (lf 12819161231)) (lf 12544308438262711205908) (lf 3514795)) (node (node (lf 7527046280383705464964) (lf 9371864822732938641460) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101717107859607) (lf 1022431477776384068) (lf 101717107859607) (lf 101717107859607)) (lf 1859779) (lf 3260753)) (node (node (lf 1269787) (lf 1144014369366933558) (lf 1269787) (lf 1269787)) (node (lf 3825606689) (lf 1153018271562596372) (lf 3825606689) (lf 3825606689)) (lf 1941613) (lf 3473791)) (node (node (lf 88859811120682653817520134) (lf 1035941170838798414) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132458639373) (lf 1153049059767681072) (lf 51132458639373) (lf 51132458639373)) (lf 1728691) (lf 112159112331340))) (node (node (node (lf 1613957) (lf 9298077842039919706156) (lf 1613957) (lf 1613957)) (node (lf 132503030833297) (lf 124805710135328) (lf 132503030833297) (lf 132503030833297)) (lf 8120901705) (lf 3178773)) (node (node (lf 3288604689) (lf 1144013269855141940) (lf 3288604689) (lf 3288604689)) (node (lf 833265998702641304) (lf 140752723869788) (lf 833265998702641304) (lf 833265998702641304)) (lf 9076843046387410583718) (lf 3277151)) (node (node (lf 14698111123) (lf 9371873833230728282170) (lf 14698111123) (lf 14698111123)) (node (lf 98531217785703672605851654) (lf 1153025968278323222) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906480301) (lf 94566926450732)) (node (node (lf 7046766629) (lf 9371981937213971415130) (lf 7046766629) (lf 7046766629)) (node (lf 1695823) (lf 140750239809598) (lf 1695823) (lf 1695823)) (lf 8523800679) (lf 1144027564110495822))) (node (node (node (lf 1253511) (lf 1144008871808630828) (lf 1253511) (lf 1253511)) (node (lf 1482805) (lf 1022424878693253158) (lf 1482805) (lf 1482805)) (lf 8389369947) (lf 3277089)) (node (node (lf 10403111059) (lf 9297996782744185028662) (lf 10403111059) (lf 10403111059)) (node (lf 483381) (lf 1153029266142167052) (lf 483381) (lf 483381)) (lf 132506789404873) (lf 3391851)) (node (node (lf 104463940632718) (lf 1080966173204283450) (lf 104463940632718) (lf 104463940632718)) (node (lf 5973352521) (lf 990899676335603744) (lf 5973352521) (lf 5973352521)) (lf 1958095) (lf 1144013270459334708)) (node (node (lf 3959791659) (lf 9372081023002843512934) (lf 3959791659) (lf 3959791659)) (node (lf 12396716465226540187664) (lf 140751984640088) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 1040507) (lf 1080990363332509798))) (node (node (node (lf 1812045835) (lf 9297978767246163886132) (lf 1812045835) (lf 1812045835)) (node (lf 1098979476296319124) (lf 855785090914435128) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 192422991355982) (lf 3178809)) (node (node (lf 1499287) (lf 981884781036519478) (lf 1499287) (lf 1499287)) (node (lf 12819325111) (lf 8117459183229922230286) (lf 12819325111) (lf 12819325111)) (lf 614443) (lf 3424633)) (node (node (lf 1351717) (lf 1144026463994675276) (lf 1351717) (lf 1351717)) (node (lf 6107553867) (lf 1153035864822644772) (lf 6107553867) (lf 6107553867)) (lf 974965) (lf 102263507681338)) (node (node (lf 3288702989) (lf 1044959917515800588) (lf 3288702989) (lf 3288702989)) (lf 745555) (lf 14093884496544902529086) (lf 6862999537914772619308)))) (node (node (node (node (lf 1335431) (lf 7600896322462261133356) (lf 1335431) (lf 1335431)) (node (lf 1071961176731369614) (lf 1044959918052671508) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 14564352151) (lf 3227913)) (node (node (lf 1187983) (lf 9298086853637220974644) (lf 1187983) (lf 1187983)) (node (lf 9076653869361651925142) (lf 1044959921273897028) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 107598678076773038304280644) (lf 3473749)) (node (node (lf 1270064574753816586) (lf 918836585276473402) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 13624713411) (lf 8117396136133673811988) (lf 13624713411) (lf 13624713411)) (lf 7584194605) (lf 819749699107340332)) (node (node (lf 15503532199) (lf 9298194954321929224270) (lf 15503532199) (lf 15503532199)) (node (lf 100344827939107644646129676) (lf 855785090578890808) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8121131109) (lf 1135019265209892940))) (node (node (node (lf 581639) (lf 927836089292013612) (lf 581639) (lf 581639)) (node (lf 3959857203) (lf 124808529051680) (lf 3959857203) (lf 3959857203)) (lf 1777817) (lf 3211543)) (node (node (lf 14026940559) (lf 9298239976024551850036) (lf 14026940559) (lf 14026940559)) (node (lf 101717040758936) (lf 1152999579327774732) (lf 101717040758936) (lf 101717040758936)) (lf 66527500755045) (lf 3375461)) (node (node (lf 14832328853) (lf 981886981401952314) (lf 14832328853) (lf 14832328853)) (node (lf 15503794375) (lf 1153018271965249562) (lf 15503794375) (lf 15503794375)) (lf 7584211023) (lf 1144008872412823596)) (node (node (lf 11342766245) (lf 1144034160576233562) (lf 11342766245) (lf 11342766245)) (node (lf 52232238784527) (lf 1153049061109858372) (lf 52232238784527) (lf 52232238784527)) (lf 2089207) (lf 1144034160575987719))) (node (node (node (lf 1253509) (lf 1080958476622889004) (lf 1253509) (lf 1253509)) (node (lf 3825639445) (lf 140752723427366) (lf 3825639445) (lf 3825639445)) (lf 16980353243) (lf 3227941)) (node (node (lf 10182836929063844724740) (lf 918834386253217846) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8389091381) (lf 675618015739559950) (lf 8389091381) (lf 8389091381)) (lf 1080992019110232232) (lf 3408241)) (node (node (lf 12751913102) (lf 1144016568390189114) (lf 12751913102) (lf 12751913102)) (node (lf 14027399367) (lf 140752253059104) (lf 14027399367) (lf 14027399367)) (lf 13577312605488510992464) (lf 981884783385329718)) (node (node (lf 12550774955) (lf 1022395190134030348) (lf 12550774955) (lf 12550774955)) (lf 14027448521) (lf 2089211) (lf 1144046255204073479))) (node (node (node (lf 9597722763) (lf 8043618184630142189620) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 1022435875017654328) (lf 1499191) (lf 1499191)) (lf 17248755921) (lf 3359043)) (node (node (lf 2214797333) (lf 9298140897932261146678) (lf 2214797333) (lf 2214797333)) (node (lf 1564855) (lf 1153035863346249742) (lf 1564855) (lf 1564855)) (lf 1941707) (lf 3187075)) (node (node (lf 88255274378863047984037892) (lf 9371981929517390020684) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758980235) (lf 828759094768107568) (lf 13758980235) (lf 13758980235)) (lf 679987) (lf 1080966174210916410)) (node (node (lf 1062946280693907620) (lf 1022407284896333838) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1728707) (lf 1153061709118619886) (lf 8486313016404165951532)))) (node (node (node (node (lf 7158066364012550996100) (lf 8855274919476792344620) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583703081) (lf 1022408384944848918) (lf 7583703081) (lf 7583703081)) (lf 14161600663) (lf 3195149)) (node (node (lf 1695887) (lf 8855419039062914973748) (lf 1695887) (lf 1695887)) (node (lf 1515577) (lf 1022435876628267088) (lf 1515577) (lf 1515577)) (lf 65427989127239) (lf 3277145)) (node (node (lf 1269899) (lf 9298077849736501100602) (lf 1269899) (lf 1269899)) (node (lf 5167947843) (lf 792716001010778134) (lf 5167947843) (lf 5167947843)) (lf 8389501005) (lf 927836090164428844)) (node (node (lf 15503646887) (lf 1135020364117508174) (lf 15503646887) (lf 15503646887)) (node (lf 121510062301325) (lf 882806688343162936) (lf 121510062301325) (lf 121510062301325)) (lf 1024117) (lf 1035941173053407310))) (node (node (node (lf 1630343) (lf 8855419034664868462636) (lf 1630343) (lf 1630343)) (node (lf 12550840499) (lf 17181728800) (lf 12550840499) (lf 12550840499)) (lf 104576584825607806998102042) (lf 3326231)) (node (node (lf 1204243) (lf 9372080995515052818484) (lf 1204243) (lf 1204243)) (node (lf 3959775259) (lf 936825693675978764) (lf 3959775259) (lf 3959775259)) (lf 62129454227529) (lf 3506533)) (node (node (lf 14765211796) (lf 1080966172667314234) (lf 14765211796) (lf 14765211796)) (node (lf 8486430125394151096454) (lf 972874282441244704) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 17114734831) (lf 981883683873701940)) (node (node (lf 11879653541) (lf 1144040757645852772) (lf 11879653541) (lf 11879653541)) (node (lf 936862535504150670) (lf 990900775981645894) (lf 936862535504150670) (lf 936862535504150670)) (lf 2023607) (lf 131950321729636))) (node (node (node (lf 1384593) (lf 9372080991117006307372) (lf 1384593) (lf 1384593)) (node (lf 101716973740197) (lf 1022431476434206768) (lf 101716973740197) (lf 101716973740197)) (lf 16980353229) (lf 3162407)) (node (node (lf 810731505810817156) (lf 9298077847537477845046) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1024045) (lf 140747018076174) (lf 1024045) (lf 1024045)) (lf 909421) (lf 3359091)) (node (node (lf 2885984291) (lf 9298086866831360507980) (lf 2885984291) (lf 2885984291)) (node (lf 14564270277) (lf 8117360116132747804708) (lf 14564270277) (lf 14564270277)) (lf 132506789224625) (lf 1135007170581987382)) (node (node (lf 1400971) (lf 124803965255692) (lf 1400971) (lf 1400971)) (lf 132505178595473) (lf 14020088513050675347548) (lf 138546787581959))) (node (node (node (lf 1155085) (lf 837768494790950964) (lf 1155085) (lf 1155085)) (node (lf 34638307581975) (lf 140752723574840) (lf 34638307581975) (lf 34638307581975)) (lf 17181671632) (lf 3342663)) (node (node (lf 5972959257) (lf 1144014369366769718) (lf 5972959257) (lf 5972959257)) (node (lf 516145) (lf 140747018584078) (lf 516145) (lf 516145)) (lf 1958091) (lf 3416479)) (node (node (lf 99517413531813) (lf 1135019264605880396) (lf 99517413531813) (lf 99517413531813)) (node (lf 14698504387) (lf 1153029268558086192) (lf 14698504387) (lf 14698504387)) (lf 2007267) (lf 1135009369605242938)) (node (node (lf 1062946280693858444) (lf 1022424877082640398) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 5973368901) (lf 17249067261) (lf 9371756731943835041836))))) (node (node (node (node (node (lf 286731) (lf 819749696892747820) (lf 286731) (lf 286731)) (node (lf 12819243151) (lf 1044959917650018318) (lf 12819243151) (lf 12819243151)) (lf 5973254165) (lf 3227907)) (node (node (lf 13758472331) (lf 8855355988668131672116) (lf 13758472331) (lf 13758472331)) (node (lf 93696104730988573316399126) (lf 1044959920871243838) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 811075) (lf 3178833)) (node (node (lf 12416393365) (lf 9298239977124063477814) (lf 12416393365) (lf 12416393365)) (node (lf 466993) (lf 972858889278324756) (lf 466993) (lf 466993)) (lf 2056363) (lf 3383707)) (node (node (lf 1368103) (lf 981897976518230094) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 1153040263674527792) (lf 44535388872717) (lf 44535388872717)) (lf 2023603) (lf 1144016568994218042))) (node (node (node (lf 1155205) (lf 918828888695078956) (lf 1155205) (lf 1155205)) (node (lf 16174686377) (lf 1044959918186889238) (lf 16174686377) (lf 16174686377)) (lf 135254427353238) (lf 3211535)) (node (node (lf 2214731789) (lf 1080962874132430900) (lf 2214731789) (lf 2214731789)) (node (lf 94300641405253634983526424) (lf 124809334472796) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 128108608413863) (lf 3473755)) (node (node (lf 14698111115) (lf 8855364999165921312826) (lf 14698111115) (lf 14698111115)) (node (lf 112163408068740) (lf 7969786155846221561878) (lf 112163408068740) (lf 112163408068740)) (lf 16175177901) (lf 94567060504620)) (node (node (lf 3825541159) (lf 1144034160576069722) (lf 3825541159) (lf 3825541159)) (node (lf 8707854109071898132620) (lf 1153042463234687032) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523817079) (lf 1135020364855738446))) (node (node (node (lf 598033) (lf 1080958476085919788) (lf 598033) (lf 598033)) (node (lf 12282388627) (lf 140752723410980) (lf 12282388627) (lf 12282388627)) (lf 1126020317460381850) (lf 3178785)) (node (node (lf 3422773267) (lf 8486340043499488362550) (lf 3422773267) (lf 3422773267)) (node (lf 1126004372998013082) (lf 7231952416195958210572) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 108807456308923179341512744) (lf 3228009)) (node (node (lf 12819062935) (lf 1035930176930496570) (lf 12819062935) (lf 12819062935)) (node (lf 5436416069) (lf 101161378447392) (lf 5436416069) (lf 5436416069)) (lf 1958119) (lf 1144013269854748677)) (node (node (lf 15637881001) (lf 9298240003512342544486) (lf 15637881001) (lf 15637881001)) (node (lf 1712209) (lf 1153042464845299792) (lf 1712209) (lf 1712209)) (lf 13872496543863466033208) (lf 138547391594596))) (node (node (node (lf 7379454317793767374980) (lf 8486322028001467220020) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 134702322458773) (lf 140752723509296) (lf 134702322458773) (lf 134702322458773)) (lf 192420910940238) (lf 3359031)) (node (node (lf 1253527) (lf 927841586850152502) (lf 1253527) (lf 1253527)) (node (lf 8523341879) (lf 1153022669206519822) (lf 8523341879) (lf 8523341879)) (lf 909387) (lf 3252619)) (node (node (lf 11476967587) (lf 1080976068271964236) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 8117396144929766834212) (lf 1663051) (lf 1663051)) (lf 9445818464107209818288) (lf 918836587625283642)) (node (node (lf 24741897609229) (lf 1022424876948422668) (lf 24741897609229) (lf 24741897609229)) (lf 16174948497) (lf 1139548161054703836) (lf 1144052852273938439)))) (node (node (node (node (lf 1597573) (lf 9297978762848117375020) (lf 1597573) (lf 1597573)) (node (lf 16040583311) (lf 1022413882368851988) (lf 16040583311) (lf 16040583311)) (lf 12544308438262308438036) (lf 3383707)) (node (node (lf 1215980696489771014) (lf 8043708256622689763380) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 100617327796375) (lf 1022435875822960708) (lf 100617327796375) (lf 100617327796375)) (lf 1859747) (lf 3342673)) (node (node (lf 50031738707987) (lf 9372080996614564446262) (lf 50031738707987) (lf 50031738707987)) (node (lf 4765294659) (lf 7231952420594004721684) (lf 4765294659) (lf 4765294659)) (lf 7584194661) (lf 3506559)) (node (node (lf 10847144912192706764806) (lf 1080977167783592014) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 100344827939109294114947140) (lf 7231979461982978293816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9224480056518695862450) (lf 1080976069681348684))) (node (node (node (lf 122887) (lf 9371864818334892130348) (lf 122887) (lf 122887)) (node (lf 1080961228892078224) (lf 124806381305888) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 8120901657) (lf 3195157)) (node (node (lf 5436088337) (lf 8855473082258443518004) (lf 5436088337) (lf 5436088337)) (node (lf 101717040857256) (lf 127558583386206) (lf 101717040857256) (lf 101717040857256)) (lf 9076870067985174806694) (lf 3318163)) (node (node (lf 14698111115) (lf 981886980059775034) (lf 14698111115) (lf 14698111115)) (node (lf 12027736542807803314182) (lf 891795195900248086) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1957999) (lf 94567060668460)) (node (node (lf 3825606697) (lf 9298239996915272777818) (lf 3825606697) (lf 3825606697)) (node (lf 52232238784583) (lf 1153035866970128452) (lf 52232238784583) (lf 52232238784583)) (lf 8523800631) (lf 119855828107354))) (node (node (node (lf 1384583) (lf 8855473077860397006892) (lf 1384583) (lf 1384583)) (node (lf 31339638579237) (lf 1022425978204897318) (lf 31339638579237) (lf 31339638579237)) (lf 68725718605901) (lf 3326241)) (node (node (lf 7748434236364146507923) (lf 9371783759039157452854) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 483373) (lf 1153035863212032012) (lf 483373) (lf 483373)) (lf 132506789404841) (lf 3457387)) (node (node (lf 10335993998) (lf 9298239979323086733370) (lf 10335993998) (lf 10335993998)) (node (lf 7047094345) (lf 140750642249760) (lf 7047094345) (lf 7047094345)) (lf 1974385) (lf 837769595309211702)) (node (node (lf 3959775267) (lf 1135039055815180400) (lf 3959775267) (lf 3959775267)) (node (lf 12396716465226405969936) (lf 140752253075548) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 1007707) (lf 1144040757645852677))) (node (node (node (lf 2885787659) (lf 9371765743541136310324) (lf 2885787659) (lf 2885787659)) (node (lf 9002839869819446395028) (lf 1022421581366280248) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14832836817) (lf 3391803)) (node (node (lf 1677910037) (lf 8486484158687564480566) (lf 1677910037) (lf 1677910037)) (node (lf 1564859) (lf 1153030365788028942) (lf 1564859) (lf 1564859)) (lf 109412288176133264657432618) (lf 3449251)) (node (node (lf 55528894275619) (lf 8855473095452583051340) (lf 55528894275619) (lf 55528894275619)) (node (lf 13893214411) (lf 1153018272770555942) (lf 13893214411) (lf 13893214411)) (lf 958547) (lf 102263641899066)) (node (node (lf 3020201997) (lf 140752723214348) (lf 3020201997) (lf 3020201997)) (lf 679955) (lf 14093884496544902398014) (lf 7527082324569524437036)))) (node (node (node (node (lf 1597575) (lf 8043618180232095678508) (lf 1597575) (lf 1597575)) (node (lf 1071961176328683662) (lf 140752723279892) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 16577667271) (lf 3260681)) (node (node (lf 13892722831) (lf 9371873829932193398836) (lf 13892722831) (lf 13892722831)) (node (lf 9076626847213796245654) (lf 140752723673156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 107598678076773038304280612) (lf 3490133)) (node (node (lf 1270064576834265106) (lf 8486421110491804434490) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 14161584323) (lf 1153022669609173012) (lf 14161584323) (lf 14161584323)) (lf 8389501029) (lf 819749693805658119)) (node (node (lf 12282290339) (lf 9371981930616901648462) (lf 12282290339) (lf 12282290339)) (node (lf 100344827939109294114897932) (lf 1153025970560024632) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 991349) (lf 1135019265344110668))) (node (node (node (lf 1171591) (lf 9298086849239174463532) (lf 1171591) (lf 1171591)) (node (lf 3959873587) (lf 124809065988128) (lf 3959873587) (lf 3959873587)) (lf 52233044189211) (lf 3227927)) (node (node (lf 11879456909) (lf 9372026952319524274228) (lf 11879456909) (lf 11879456909)) (node (lf 101716906541208) (lf 6789068428839538032652) (lf 101716906541208) (lf 101716906541208)) (lf 66528037642343) (lf 3391845)) (node (node (lf 14832328845) (lf 9298140900131284402234) (lf 14832328845) (lf 14832328845)) (node (lf 127007486173379) (lf 1153022670011826202) (lf 127007486173379) (lf 127007486173379)) (lf 8523735143) (lf 819754097153851444)) (node (node (lf 11879653543) (lf 9372081016405773746266) (lf 11879653543) (lf 11879653543)) (node (lf 52232104501263) (lf 8117504250012521594950) (lf 52232104501263) (lf 52232104501263)) (lf 17114783927) (lf 1144034161180262490))) (node (node (node (lf 1384581) (lf 9372026947921477763116) (lf 1384581) (lf 1384581)) (node (lf 31339638464533) (lf 1022418282294476848) (lf 31339638464533) (lf 31339638464533)) (lf 1810651) (lf 3260709)) (node (node (lf 10268876947) (lf 8486421108292781178934) (lf 10268876947) (lf 10268876947)) (node (lf 8389091373) (lf 1153003977508569102) (lf 8389091373) (lf 8389091373)) (lf 128108541313192) (lf 3441009)) (node (node (lf 104463940632718) (lf 9372080998813587701818) (lf 104463940632718) (lf 104463940632718)) (node (lf 14564270279) (lf 17180639264) (lf 14564270279) (lf 14564270279)) (lf 13577312605488510992432) (lf 100064484425782)) (node (node (lf 11611234443) (lf 1022398488668962828) (lf 11611234443) (lf 11611234443)) (lf 132505178595529) (lf 2056411) (lf 1144046255808168048))) (node (node (node (lf 10403029131) (lf 837768493448773684) (lf 10403029131) (lf 10403029131)) (node (lf 34638441930791) (lf 1022438074040942648) (lf 34638441930791) (lf 34638441930791)) (lf 140752254075088) (lf 3490115)) (node (node (lf 3825410069) (lf 9371927874227233570870) (lf 3825410069) (lf 3825410069)) (node (lf 17114325175) (lf 1153040261392826382) (lf 17114325175) (lf 17114325175)) (lf 1941675) (lf 3219847)) (node (node (lf 88255274414891845003001860) (lf 1080976068808933452) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893198019) (lf 1153022671488221232) (lf 13893198019) (lf 13893198019)) (lf 111830139851395718072385586) (lf 102262634921989)) (node (node (lf 8707655931444491223180) (lf 1022408384407977998) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1728659) (lf 9445881521099734106302) (lf 8855247897879028072492)))) (node (node (node (node (lf 106501) (lf 837764096744439852) (lf 106501) (lf 106501)) (node (lf 7583703057) (lf 1022413882503069718) (lf 7583703057) (lf 7583703057)) (lf 16577519767) (lf 3244301)) (node (node (lf 1187857) (lf 981883682867068980) (lf 1187857) (lf 1187857)) (node (lf 3825655861) (lf 1022438075651555408) (lf 3825655861) (lf 3825655861)) (lf 57731273252903) (lf 3342681)) (node (node (lf 1532059) (lf 9371864826031473524794) (lf 1532059) (lf 1532059)) (node (lf 5167980613) (lf 972859988789952534) (lf 5167980613) (lf 5167980613)) (lf 8389500973) (lf 927836090298646572)) (node (node (lf 8486322021408760414342) (lf 9372081009808703979598) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306155323533) (lf 1153029269094957112) (lf 130306155323533) (lf 130306155323533)) (lf 958565) (lf 1080977169192976462))) (node (node (node (lf 139271) (lf 981879284820557868) (lf 139271) (lf 139271)) (node (lf 12148170915) (lf 1022418281489170468) (lf 12148170915) (lf 12148170915)) (lf 1126020867820241098) (lf 3162395)) (node (node (lf 1543675923) (lf 7527109351664846848054) (lf 1543675923) (lf 1543675923)) (node (lf 32439015923739) (lf 6789140486433576091660) (lf 32439015923739) (lf 32439015923739)) (lf 62129454227497) (lf 3359079)) (node (node (lf 14765211788) (lf 102262635266106) (lf 14765211788) (lf 14765211788)) (node (lf 1646665) (lf 990888681219162144) (lf 1646665) (lf 1646665)) (lf 16175194319) (lf 1080962875676033076)) (node (node (lf 12416524453) (lf 1135039055815114852) (lf 12416524453) (lf 12416524453)) (node (lf 8781587041621250719886) (lf 1153042464174211142) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 66528440295513) (lf 131950455947364))) (node (node (node (lf 1646737) (lf 6863008549512073887796) (lf 1646737) (lf 1646737)) (node (lf 101716973740181) (lf 1022435874480783408) (lf 101716973740181) (lf 101716973740181)) (lf 1810637) (lf 3211559)) (node (node (lf 1237015) (lf 9371864823832450269238) (lf 1237015) (lf 1237015)) (node (lf 8389042221) (lf 1153011674090078222) (lf 8389042221) (lf 8389042221)) (lf 893027) (lf 3391859)) (node (node (lf 3422855203) (lf 981896875664425036) (lf 3422855203) (lf 3422855203)) (node (lf 15638012101) (lf 1153018272636338212) (lf 15638012101) (lf 15638012101)) (lf 141303419117745) (lf 1135007170716205110)) (node (node (lf 12550758563) (lf 1022407284762116108) (lf 12550758563) (lf 12550758563)) (lf 14027432137) (lf 9445872513900345131228) (lf 138547525812344))) (node (node (node (lf 9887652990688889487364) (lf 9297996781644673400884) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93696104730989123407855654) (lf 140749837393976) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 17181638864) (lf 3375437)) (node (node (lf 5973155865) (lf 8855473083357955145782) (lf 5973155865) (lf 5973155865)) (node (lf 516129) (lf 1153049057485979662) (lf 516129) (lf 516129)) (lf 1958059) (lf 3441021)) (node (node (lf 6641602578041397330052) (lf 1144026463994839116) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14698504331) (lf 891809489551409200) (lf 14698504331) (lf 14698504331)) (lf 2007251) (lf 1135009369739460666)) (node (node (lf 12819243179) (lf 1022425976594284558) (lf 12819243179) (lf 12819243179)) (lf 6241804309) (lf 17249067249) (lf 6863008545114027376684))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8486322023603420708908) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040583345) (lf 140752723230734) (lf 16040583345) (lf 16040583345)) (lf 6241689621) (lf 3260675)) (node (node (lf 11611021453) (lf 918833288083767348) (lf 11611021453) (lf 11611021453)) (node (lf 105015777091751) (lf 140752723623998) (lf 105015777091751) (lf 105015777091751)) (lf 811043) (lf 3211601)) (node (node (lf 14563877013) (lf 9372026953419035902006) (lf 14563877013) (lf 14563877013)) (node (lf 466977) (lf 6493992585651732906004) (lf 466977) (lf 466977)) (lf 1663147) (lf 3408255)) (node (node (lf 10846928731713944436742) (lf 9298140911126400680014) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 59929625501773) (lf 1153042462697816112) (lf 59929625501773) (lf 59929625501773)) (lf 1859795) (lf 927853682484691020))) (node (node (node (lf 1220741) (lf 8486421102795223040044) (lf 1220741) (lf 1220741)) (node (lf 16174686353) (lf 1022413882771505178) (lf 16174686353) (lf 16174686353)) (lf 135254024700054) (lf 3244303)) (node (node (lf 3288473613) (lf 98964100382772) (lf 3288473613) (lf 3288473613)) (node (lf 101717107974313) (lf 1044959922884509788) (lf 101717107974313) (lf 101717107974313)) (lf 9076870068535266394310) (lf 3490139)) (node (node (lf 14698373275) (lf 927843785873408058) (lf 14698373275) (lf 14698373275)) (node (lf 112163609419908) (lf 792716004097916950) (lf 112163609419908) (lf 112163609419908)) (lf 16980484301) (lf 1080958477495304236)) (node (node (lf 7046766631) (lf 1035947769116541018) (lf 7046766631) (lf 7046766631)) (node (lf 8707854107422429315212) (lf 140749837156408) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121147495) (lf 1144027563976278094))) (node (node (node (lf 79791760605869320014184452) (lf 94566053871660) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550824099) (lf 1022418281623388198) (lf 12550824099) (lf 12550824099)) (lf 1810525) (lf 3211553)) (node (node (lf 10134659219) (lf 8855274924974350483510) (lf 10134659219) (lf 10134659219)) (node (lf 1126002723126591642) (lf 1153022669072302092) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 108807751456828358694338600) (lf 3309929)) (node (node (lf 12819062927) (lf 9298194943326812946490) (lf 12819062927) (lf 12819062927)) (node (lf 5973286981) (lf 140749836845088) (lf 5973286981) (lf 5973286981)) (lf 17114718415) (lf 1144013270325116980)) (node (node (lf 1400875) (lf 9372026979807314968678) (lf 1400875) (lf 1400875)) (node (lf 62127843434573) (lf 1044949469739335760) (lf 62127843434573) (lf 62127843434573)) (lf 13872496542763149099064) (lf 138547525812324))) (node (node (node (lf 1138699) (lf 8855256909476329340980) (lf 1138699) (lf 1138699)) (node (lf 828761849185206420) (lf 140749300523056) (lf 828761849185206420) (lf 828761849185206420)) (lf 192422991355994) (lf 3408183)) (node (node (lf 1237139) (lf 9298086854736732602422) (lf 1237139) (lf 1237139)) (node (lf 69823216705591) (lf 1153025967741452302) (lf 69823216705591) (lf 69823216705591)) (lf 909355) (lf 3375481)) (node (node (lf 12013854883) (lf 112158239916108) (lf 12013854883) (lf 12013854883)) (node (lf 5302231115) (lf 1153025969217847332) (lf 5302231115) (lf 5302231115)) (lf 9445818464106941382832) (lf 927843786880041018)) (node (node (lf 3288703013) (lf 1022425976460066828) (lf 3288703013) (lf 3288703013)) (lf 8855378520966094717072) (lf 2089087) (lf 1144052852877934716)))) (node (node (node (node (lf 1138823) (lf 9371765739143089799212) (lf 1138823) (lf 1138823)) (node (lf 1071961176731369638) (lf 1022418280415428628) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 12544308438262711091220) (lf 3178761)) (node (node (lf 9961593089371192508422) (lf 8855364995867386429492) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 7010591510958326464662) (lf 1022438074846249028) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 59930430971941) (lf 3375445)) (node (node (lf 50031738707979) (lf 7600977394952135344186) (lf 50031738707979) (lf 50031738707979)) (node (lf 97322144410151951708749891) (lf 7674674278363839266836) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 8389533805) (lf 810742499852582956)) (node (node (lf 11342766243) (lf 113257751543886) (lf 11342766243) (lf 11342766243)) (node (lf 100344827885064449117683724) (lf 7674701319752812838968) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 2007157) (lf 112159112495180))) (node (node (node (lf 188423) (lf 927836087949836332) (lf 188423) (lf 188423)) (node (lf 1466419) (lf 124806918242336) (lf 1466419) (lf 1466419)) (lf 1549304248486395928) (lf 3277077)) (node (node (lf 5436219409) (lf 1035926878395613236) (lf 5436219409) (lf 5436219409)) (node (lf 101717040857240) (lf 17180680286) (lf 101717040857240) (lf 101717040857240)) (lf 1908841) (lf 3342687)) (node (node (lf 14698373275) (lf 8486484160886587736122) (lf 14698373275) (lf 14698373275)) (node (lf 12027736546106405347334) (lf 936831192174034966) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 7584211047) (lf 1135001673023848492)) (node (node (lf 7046832169) (lf 9372026973210245202010) (lf 7046832169) (lf 7046832169)) (node (lf 44535523106831) (lf 1153042464039993412) (lf 44535523106831) (lf 44535523106831)) (lf 7986798647) (lf 1135026961791287386))) (node (node (node (lf 1646727) (lf 9298194935630231552044) (lf 1646727) (lf 1646727)) (node (lf 3557187605) (lf 1022438072832983078) (lf 3557187605) (lf 3557187605)) (lf 8389369933) (lf 3178789)) (node (node (lf 1220629) (lf 7600977392753112088630) (lf 1220629) (lf 1220629)) (node (lf 1024059) (lf 1153042460281896972) (lf 1024059) (lf 1024059)) (lf 131957033582792) (lf 3285391)) (node (node (lf 12751945878) (lf 9372026955618059157562) (lf 12751945878) (lf 12751945878)) (node (lf 7047159881) (lf 108857959956512) (lf 7047159881) (lf 7047159881)) (lf 62129856913489) (lf 918834388602028086)) (node (node (lf 1417387) (lf 9372081028500401651824) (lf 1417387) (lf 1417387)) (node (lf 14027448525) (lf 1153049062720471132) (lf 14027448525) (lf 14027448525)) (lf 1007675) (lf 1144040757645852679))) (node (node (node (lf 1812062219) (lf 7527109350565335220276) (lf 1812062219) (lf 1812062219)) (node (lf 1098977826827436180) (lf 1022424879901212728) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 17248788697) (lf 3440955)) (node (node (lf 2214797335) (lf 8855419040162426601526) (lf 2214797335) (lf 2214797335)) (node (lf 17114325179) (lf 8117504219226196017166) (lf 17114325179) (lf 17114325179)) (lf 1958125) (lf 3473785)) (node (node (lf 55528894341157) (lf 1035940072535146572) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980291) (lf 936839988267057190) (lf 13758980291) (lf 13758980291)) (lf 958515) (lf 1035930177802911802)) (node (node (lf 97318390243469) (lf 1022398488803180558) (lf 97318390243469) (lf 97318390243469)) (lf 6107586579) (lf 14093884496544365527102) (lf 8043591158634331406380)))) (node (node (node (node (lf 1597579) (lf 837764095402262572) (lf 1597579) (lf 1597579)) (node (lf 1450033) (lf 1022401787874983958) (lf 1450033) (lf 1450033)) (lf 14564253847) (lf 3293449)) (node (node (lf 1171595) (lf 981883681524891700) (lf 1171595) (lf 1171595)) (node (lf 9076653869361651826838) (lf 1022438074980466758) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 107598678076771388835266596) (lf 3211609)) (node (node (lf 1270064576834265098) (lf 8855355991966666555450) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 8338874188302428700867) (lf 882786897133862932) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7315693645) (lf 837764097616855084)) (node (node (lf 15503515811) (lf 9298239990318203011150) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082829) (lf 7969876246530466807864) (lf 114912724082829) (lf 114912724082829)) (lf 8121131061) (lf 1144026464598868044))) (node (node (node (lf 1237127) (lf 9371873825534146887724) (lf 1237127) (lf 1237127)) (node (lf 92484965266054652776169490) (lf 124809334456352) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 104576584825608357357961290) (lf 3277079)) (node (node (lf 14026940557) (lf 1135006070466347060) (lf 14026940557) (lf 14026940557)) (node (lf 1531963) (lf 6493929530858903093260) (lf 1531963) (lf 1531963)) (lf 62129454243881) (lf 3424613)) (node (node (lf 14832279693) (lf 9371927876426256826426) (lf 14832279693) (lf 14832279693)) (node (lf 15503777987) (lf 882802288551657504) (lf 15503777987) (lf 15503777987)) (lf 8523735119) (lf 837768495663366196)) (node (node (lf 12416524455) (lf 126451891093604) (lf 12416524455) (lf 12416524455)) (node (lf 114912858267791) (lf 936857580453101638) (lf 114912858267791) (lf 114912858267791)) (lf 2023655) (lf 126452763508836))) (node (node (node (lf 1646725) (lf 1135001672419835948) (lf 1646725) (lf 1646725)) (node (lf 3557072917) (lf 1022421580829409328) (lf 3557072917) (lf 3557072917)) (lf 139103053766861) (lf 3309861)) (node (node (lf 12147925139) (lf 8855355989767643299894) (lf 12147925139) (lf 12147925139)) (node (lf 434221) (lf 1153006176531857422) (lf 434221) (lf 434221)) (lf 1080992019110232232) (lf 3457393)) (node (node (lf 158331889188880) (lf 8043708269816829296716) (lf 158331889188880) (lf 158331889188880)) (node (lf 15638012103) (lf 140753058463776) (lf 15638012103) (lf 15638012103)) (lf 13577312605488510795824) (lf 1080963975053443126)) (node (node (lf 1400995) (lf 1022399588180606988) (lf 1400995) (lf 1400995)) (lf 16174948559) (lf 2056379) (lf 138546787581957))) (node (node (node (lf 10403045515) (lf 8486340042399976734772) (lf 10403045515) (lf 10403045515)) (node (lf 31339772698647) (lf 1044959920468590648) (lf 31339772698647) (lf 31339772698647)) (lf 14765719760) (lf 3227975)) (node (node (lf 5972893717) (lf 1035927976699265078) (lf 5972893717) (lf 5972893717)) (node (lf 2089151) (lf 990869989656068110) (lf 2089151) (lf 2089151)) (lf 1958115) (lf 3375485)) (node (node (lf 99517145063587) (lf 9298239989218691383372) (lf 99517145063587) (lf 99517145063587)) (node (lf 14698537163) (lf 1153025970023153712) (lf 14698537163) (lf 14698537163)) (lf 2023669) (lf 102262634921991)) (node (node (lf 1062946280693907596) (lf 1022413881966198798) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 14698569923) (lf 1153061709118554302) (lf 810742498980167724)))) (node (node (node (node (lf 172037) (lf 9297996777246626889772) (lf 172037) (lf 172037)) (node (lf 11879686313) (lf 1022424877619511318) (lf 11879686313) (lf 11879686313)) (lf 135254427451590) (lf 3260685)) (node (node (lf 1140973581) (lf 9298140896832749518900) (lf 1140973581) (lf 1140973581)) (node (lf 66524279136309) (lf 1044959922079203408) (lf 66524279136309) (lf 66524279136309)) (lf 108203214782563847118798918) (lf 3359067)) (node (node (lf 1794203) (lf 8043708259921224646714) (lf 1794203) (lf 1794203)) (node (lf 6778626117) (lf 7231916392896497319958) (lf 6778626117) (lf 6778626117)) (lf 7315497005) (lf 981879285692973100)) (node (node (lf 1384489) (lf 1035947767908565082) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132676) (lf 8117504242315940200504) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7852564533) (lf 1080977169327194190))) (node (node (node (lf 335879) (lf 9298140892434703007788) (lf 335879) (lf 335879)) (node (lf 12148170899) (lf 1022421580024102948) (lf 12148170899) (lf 12148170899)) (lf 1126020867820241050) (lf 3195163)) (node (node (lf 1812111379) (lf 7600896327959819272246) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124557991190806554) (lf 1153011673955860492) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 66527500738633) (lf 3408231)) (node (node (lf 120956615032972) (lf 1135009369001066554) (lf 120956615032972) (lf 120956615032972)) (node (lf 4899528773) (lf 96763331870752) (lf 4899528773) (lf 4899528773)) (lf 1974511) (lf 98964972961844)) (node (node (lf 15637749925) (lf 1144046255204073572) (lf 15637749925) (lf 15637749925)) (node (lf 1071971074416656526) (lf 140750776680518) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 66527500640313) (lf 8926462052))) (node (node (node (lf 1384601) (lf 7600878312461798129716) (lf 1384601) (lf 1384601)) (node (lf 101716973625493) (lf 1022438073504071728) (lf 101716973625493) (lf 101716973625493)) (lf 2072797) (lf 3309863)) (node (node (lf 10256632912558071889926) (lf 8043708257722201391158) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1564735) (lf 1153012773601722382) (lf 1564735) (lf 1564735)) (lf 893003) (lf 3424627)) (node (node (lf 2886000675) (lf 8855419052257054507084) (lf 2886000675) (lf 2886000675)) (node (lf 14564335817) (lf 7231952429390097743908) (lf 14564335817) (lf 14564335817)) (lf 9445818464107210014928) (lf 1144014369836744758)) (node (node (lf 12550758539) (lf 1022408384273760268) (lf 12550758539) (lf 12550758539)) (lf 16174948557) (lf 1153060609606975724) (lf 139646903238776))) (node (node (node (lf 9887797105876965343236) (lf 9371783757939645825076) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 93696104730989123407855638) (lf 1022424880303865918) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 140752254075088) (lf 3440973)) (node (node (lf 10268893333) (lf 1035927977907241014) (lf 10268893333) (lf 10268893333)) (node (lf 4228325425) (lf 675621310113693716) (lf 4228325425) (lf 4228325425)) (lf 1859787) (lf 3473789)) (node (node (lf 774711505958748292) (lf 9372081008709192351820) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1679437) (lf 1153030368069730352) (lf 1679437) (lf 1679437)) (lf 2007219) (lf 1144016568389681157)) (node (node (lf 11879669903) (lf 1022431474152505358) (lf 11879669903) (lf 11879669903)) (lf 5570600981) (lf 17249050865) (lf 7527091331768779194412))))))
set_option maxRecDepth 524288 in
private def p21272 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ab432b46038dea180a31fc6f50c7d08de37982368ce71bcc354465b8de6196a2bac6e30ae9198637085748c2f1b6c2ba430f8cea0c3a308c673061d08de3308236808f185c023460f8c22011a303c60f008d001e30380068c0b181400346038c06001a65fc31f0a2e16741c9807b03f232d60b584968d431c1c37d86a10875312e2e58c4a857f173c15f45db8b92176a2f8c5cb0be110ee2e6843a886f173421b44398b9a10e224ac4810929125e2408496862f122c18b4c9f8912327a658c3d119612f8e2eb8be298e7073c63945f38ba617ca155c0270555308e2a58c22985b17446164bf38baa2fca609c5d71825067601c819c867700ec19d45f58ba617d22fbc5d30bed17e62e985f889a3174c268417f805205fa220c5d5088110fe2ea843e8593175c16444458baa111221ec5d50879110e2ea84428bc317442f04169891a05a2256c4890959022e012808a81b7009c06d44ab891212aa254c4890951129e24484a682fb00a40be41838052060a0c0c02903010c860158320864b00ac192432380560c8a193c02b064d0b0e2eb82c2858b175c16245e58ba217922f1c5d10bc5177e2e885de8bbb17442ee4caf8b9232d255fc029195d07d629281f483cf07ac0f38abe997b011c069862d0c2132ee28081df03ba16341f9c3f307ea006a65cc50109fe01e46174cb78a6a128265ac5cd0b9626d2659c03b08410c5e1aa835b062d32c629e836d077d32be0268013030132b65ed86b299570b943894ca986d62f72653c53d07ae0f02652c53d07ae1592208c4110b1907d601280290446073c0fa4ca384620a7413e46df8dda0fa436f41ff83fe08141644c95808e32540404ca18a7a0f5c2af4c9f8a7212a235cc6d90d7102460168090993b14d424f46138dca184c023464d8d1a055c338864c98f70f2c63d804698fb011c63e817099371adc37686fc9933105c0a946318de618c236ec6fb0dba15d264bc1571913322431a462d8dea18b264acc850c21186e05e80e0822f045c30d43e587ca0192649c03500720842648c27f0e1219a63768668991f167c646c6ed0dbf1b7c2ba46998dca1a62645c6450c471bcc3114c898dca1922643c2e305ca232a058c0b11805321637a861a990703ac14a4c81810e07da63fc2d9059e21d263ec6510c2131ee30986e50d11194e372865298f302cc0324c77844e019263ac10900c931ce1118c718a7e084a637cbdd0b36137c2ed4c6d8492091c61b4c6b8b9e0b9c6244c69988e21ea361c6d90d85319e239842098c3318445b8c65988e318e167887a98c3311c43d8529059a1fda62fc5ab0a6a17a2622c5d71889317602c8c3b83820ad25ebc36d073d0b1e2eb8bd7058e2f6412382491875316e322863d8de618f20d9c1b3008d2f5e2eb850703ba077c5eb44a5894a135262cc5230abd1b3629885e889db1b342764c3988a617842be843c8be716cc2f946f98bae162c123824918721112304c6090df1315e1e3855698ab07642844c5381360efa621c11d18853146295808903ed313e2eb82ef0a9216cc2fc469f8e0a1a7a2f7c5cb0bdd313619c8bd2989714dc2f74c498b5a17b2623c5d703b20474622c2ed05890b062eb82410581310e2eb824105d60b0a2c1c5d705da0b22212c5bb01d60a620c7c18f04291086212858308410dd61bc8375003531062e585db0c2a17ae2e585ab0a6a17aa251c48309451b262448543067216dc25646a785ea17d2306c60d0d9213b2305c60b0d4d30fe28d844d0e07118c2e5856d0bb61bdc306869f0e062fba2b6c46306d614dc2e5856b0ada17a46008436987b1bec3504c3b86fa30e61bd801a986f0dcc1b7801a986b17a4600cc010d4130762958c1c986708642aa4c318d821c22617c48b091a006a340c6d90d0130b622d85270bc51b465ed86d0981314ac6044c2b87d6112421b4c298a62309e2e585ea984b08642ab4bf18bae0bb45f84c178bae305a611c09b03b20bb41094c218b7603ac14946158c2a1c0a60fc58b084d1b0637686c0855f0abc27642c185d60b0260ec08903f1306e1f885bb01d6109a2f4c5cb0bd130661e28552982f04741644c158d3e185638286f68557031c06d41b38d9e18520b1c0290366058c0c0427185120aaa133c2670afe09c208bc6f50c8d045608b80030229304e11d82c0982308e41494bd38b722f4a607c5850b16107a606c1b5036607ca605c35106a60e7a604c5d703a61422603c039036e0192602c1cf0a560dc42844c0380760d5c03246518dea1942005c039033a002c03243dd87ba01925f5c5d517d504b62a583c2825704ac096801a97bf0fc42ea8bdf088a0dec19d4be98b9608d42d682bf17d217aa600c6090e0d2ffe075815497ab2f542224bfd8136084a5f3c4810b3e14645f34bfb81d6108a5fcc69f07d60c7c306868f08112fde0a7820502992fd622c811f0ba22fce1f8843e97e304741614bef8b9614dc1b585e90ae210da5f6c5d507e22fae1bb843c97d31c1c336c6fb0cd92f9e0b7849697cb172c34f86a10c1a182437b87070bb6136c2f44be383a60b125f0c4af0b852f7e1bb83f108891b2e2768707055f1bec36542ad855e017c1564bdd8b9a0fac225843697b71c143814bd98886162c1634bd788862f561fb83f900352f4e2448545033612b2268c5b50bf1016602c805f0459133e267806309a1) (ReplayFast.packedGroup 6 0x2b440198aed082e101457a428d883a00cc576841715ea0a340188adf01fe09941318add15ca358457487c115fa12960dc84a48f8316fc24887c0883b00cc576841706a611f2146cadb00662bb45048a07051a106e20d841d0b190a360188adf1b7e0a345738d4715c92b9e185830115c608045734dbf836a06dc571830b15c90aae0db819c81ff03fc1554c17848e077460b4d8f8a5607e237cc5931b1d1b9601b803502a9077e09786e5025e077c16446e58b161be20efc50703ba077c3724cfb85ca1b141508cfb0e1136f618f8d9697cb0fac2318be49b7716b46134d819b021b9a6dcc6e70b8915a618085c48acf15a427785669b6f148c1ef855e9b6b176c60a8bd89b67176c668ccd10b8136c619483c5077136be35b86f68df311141be86f897970ce42db841e976312e42e04b1997622c645e54dad88961c0a6d5c7090d5a17026d4c2e5184d369e258852f186536966c685c09b47170c6d0c6ad0da930ce2898c329b3f10cc23e45f38a7617ca330c4ed0cc1367669d8c269b371ae43524d999b2a0e4a6cbc493071a365634186ba830706fc0c14d938462185a6c1c2390b1935ce29885a5097235cc6134bd7879e2f5a669c70b0e121ae435684950b8605ac6694d7f842e35fa369cd830e151ad635a86d29aab35543844d91897212546c685c29b1f12e42494d8d8d6a1ba2671cce30ddd362e35c8d1c9b132f6c6134d87847e035c1354d858962124a6c1c6af0aa936065ed85e89aff05ac0f94cb5863232d265dc5d7197535ce368855287530db42a58d7287430ea427983a09afb02b432683c89af7091c0ee85829af312740c440df8c62037a33dc4f50a0e0e921e0c67b0c750eee1dd83c09aef15042fc4d7589de13ec1d24d738a56344a60fc5bb01d6307c2124d718b7215140cd84a89adf13cc28381f29adb14a46b5c5a30bc90a5e1cb839d0a110a3e14b8585051d35a605e80de8007034c001807c9acf194c30e807c8d5718a43554d65990a18926b1c0c10226038431a86409ac30c441914d5f8b12160414a4d5d837606026adc1bd02fd189e0778d4d0182189c31a80e08ff321f416687f89ab30b5c165881e9aaf0db422e8ce49aab1ab42e14d538b2616942e186ef0dce1ae45ed84931aa3136c6134d4f8c2e1b9a6a6c06f011d352e082826e9a930a246a3c1010565351616689509a8716542d088b89a8319c431d4d3f87e6108a69ec5ab0bd6333469dc6ad0e1134e60ac81709a6f07bc0bf4d3584ae290a699c2db059e0b643f54d318a8606642564d2f89ea160a696c1d9182534ae28b8d109a530da41c94d278b4a17b2692c10b0b05348e0cd82989a43074c60b456b8e1a1c042f785ed09b615ac2ed4d1f8b4a342268ec16b0929346e2a185b70672129a68cc16f0b3e125268bc2311919174e2d185de8b6b16d42a485d29a2b073c0fb4d13839e1422688c31f092d343e11d8cf2997708ec65d8c129a1b0a842e24d0b932e0ce44e24d098bb618542f64d07879e0db4673c54319cd147628e85da9a0b16dc2564d038476160a680c5b7095133fe11d82c299fb077c1624cfb8d5a171267cc6130c4d16ce2d985f889bf137c2ed42c7824e0b1a67bc5290bc933d62a5850899e707642c144378b4a164421b4cf18e0e18242ed4cef8a2a16642ed4ced83a6304a675c17903e533a61f58be488a30dc42284ce786720ee2672c52b01120e925f2c59b089610de3758be5086e1c1c67246898cee1a22672c4e50bd1338e35c849299c3049c2c14cdf895e10a42e04cdd863e10241c686810d25330622d8cc09633101458c447588be11d266dc5c119b31adc3734cd78dba1c1a66ac1d90429334e14d82688aeb182c2ba4bd5863e2f52668c6090dd1333e0e284d2999b164c25985c29997074c2c14cc9808e197c0c34cc783b2305a662c4b30df7145c37d4bd588922f5435e4cc38e0e30f435e46eb987a18243754cc18a4e177265bc5490be517de2a485f6993b124c64ac40918df1a5435d4c498a36176a5f4c37717d130e660a85da98570ddc229843c97df151c2f9445188a210f25f4c45508792f7e1f58bd986d610da5eac4090d221a8a382c3f108791bee18f84928deb070c26b43bb89f60eea379cba70b7e2f2a35ec3690d791bb600e8c948dd7172463746e58baa2f52371c5d518711b8601d8bde8db7175c5ec46d988c62fba36bc2e717d11b3e2418cb68d4f16ec5fd45d38ba61a9a0ffc5d703fd186e017861a8d8f120c64e4271820209c20c7c1d7031d1b162e58c488d7b173461544938902124a069c01f01a5127e241849e82e700840b94175804205d20b8c02102e101f600e807c80ff007403f4081803a0202070c02f01c1038e01780e281bf00bc06f408d805a0232047c02d011d06260188188831700c40c541878062061a0c6c03103190cae019832a865b00cc196432f80660cba2f6c5cb0bd9128624184a08d6b1bec35a46178e0a185a308c7050c211ade38286bc8ccb1c1433240078d9e001a32ac6cf0ca9187e367861e8c531b3c314468b8d9e1a2a302c6e50c091ac637286c48c6b1b9431a46778dca19da187c6b1061d1a5635886948d071ac434144ed8db213b2357c6d90dad1ab637686ea8d231bb434846a98dda1ada338c6710d5d1a76338869c8d1b19c4346467b8ce219ea33ac6ad0d8d197e356865e8caf)) (q (ReplayFast.packedGroup 6 0x39fc2aa84010daa1ab42e34e9b85ae216a74cc5a90b4e24346b889ca9cf3112473c4d178b52345a74bc5b7193d02d605a808a9d2b147c2764e9382f207e25cbcb130806101c5cb4e91836e0ad2588cb0d08022c42747c45d0112050262bc53318ad3a3625a85549cbb397445b829d121139761508e5c937b27344de84b313893a2e25c89c89cf3167418f8e791d0b0fac7424c4583a63112744c6b90d0232fa743c45f1ad936462868d909d0b0da421c4d2188be0bb46904e8380d201f46b28df49d0319943734e7f8a1a12e473e86f89ce711247394e7d8d6a155273dc6170d6539e66cd84969cef0db462944fb89de13ec1cf431386260c9273ac1c1056539ce2ce850d09720fac18f83690926366c21c4e0b9c16160a738c313064139be1768d2c921739a445c829d1215060e25c81829cdb00ec19b801a9cd714342588da70d6a3462691c1c304592e8e2dc8d22830712d44dd41698a8a065c0b4818309512c4e5d18b13080a2e62734c2a3054221b2733c3eb0871399601b803502a5398e05c822c858b076408e82c49cc3169c29784b5094233642e14c3787420e940158c369cbf17341f586dc9cbb0a8c4354da19b421702136c2b304d9396e04d815098a7152c6294e5985ca36ea714c45b1c51362e25c85930a1a1b4c3e082170e16362c0f941c5838a2d9e1ab84d88acb14942b24ac996ce07b45644e578a4a0fdc675c1d119d5393e11c81791c9d39560cd85b91ae20a44257829b0b85394e04a83ba9ca3022409e4e4f83ae06540b44e4d8a2a166424a4e4b897238c2724c45507ed0fe6292845d07be022460e83a502f230da1fbc3f7025610fc22083f906fa006a723c19902d10fde1fb837b087938c62d48e309c8b00a402a802700a60acc1334e43823a32d611d8cca87c30f7c044867b074232d460e43dd87c20f72720c50d09721ae435786f90706154a71fc6d30b4a0c1471ec4b91aab35543e046d38a6214343e084b90da538e62db8e389c77073c29285089c73151404d8339179612b41e183f5032e0dd26abc3cf1aad0b1e22a82c69c6f167c25c83ee9c6b0fc42284d5d8a56363c6ae81f68dc7114c2f184f30dc5368e6d1855487cb14642cf84b907de363468c43e387c60f921f7c29f0b52170a061c3ef01851b2e2e586ca98db143c636425d820a097267dc5a519f530362788c0c9c0303047004df9818237e2047c06f011d3876077815697ab16745ea4dbb8a6236ea6f7c3591c3937660518dee9af306846ec42298a4a08a26b0c1a71af11bae22586ea999b169c6664611890a1842187c485061d0d761ae83209a73068469c46f98a1a1be251ec4f1147934c62dc8d309a6f06ec69b46cf8b561b3a30dc0ed0c351b1e2d586c6851b00b4146435186a23582719c35b1b7d35de2d88d7699e3152c04d82148d97120c36585ea98db33c46dd4121986e31b409085829c630a842e14d1584463452717c5b9095931d60e08c74802f0c8400b808a8ab70d842ad81c309b138b636e866704f938ae1a580af0c0d38a629385e4895716dc2554e278a7a158c712c4f3077d388e2a583bc9c4314942b14e1f89fa141c1e14e1d805602dc1cc8065002a0c82703c0b71c0d1bd62ad86f4847f146c1b4844d071908f611e823f06e9386e2308d6a9c33048c0908c2e9c2f0d9c1c64e15891612242c38581083e384e1a9833a9c23120c297860c9c1f23345e989489a433484294857f0bc9383660985a31c1713d42f24d858a1a361234dc1b30d3610ba704c32106220c4c1dc4e078732022a702c069013e01fa701c159030d38060508df89bff0d540324dfd86b20e641904dfb8366192c0ab41fb86fe0c8206fc0d301be18aa0f8c1f109ea07ea355c0bb1b8511a61e0832c811b01a4046431186220d44190408f81460ecc21a808f0d5611a26fcc0ef192e03826fbc1c500c937d60348261813e023a004c009001e019212dc26104b616321e4c341075a0f22001cc85000537ce1c5807e9be3071426a425d81b60974131858c9bdf0ecc0474ded86ba0c8a2bac54b07710c5618a832482eb06840ac8174818703040618575087137ae037808c94ab0c1c1848a549bd30c1c17e8a6c9bcb01dc61746278142189a51ec5011bc909461288a3d04ae283a4ffc0a113fd379e5ed85ec9bcb07e450581f69bc714a42bd845f0bc937861c280a9010135a60768d689bbf08144fd4ddd8912377418f897512df12c44b74ddd897212cc18f896c9bb7122445188a7096a22926e7cdcf15260d1454f4dd984ae34e26ebc559099d30362808dd50b0e1624244848d0af600e4606819d02c630bc135828b01993756014802503f1374e0528dc580d601f2505c48d1ab9094e6e288ae84a3094c1288a0a9a970ab46a582b29ba3008c0108a409b9f0d341a48a8a98fb056463e4dcd9a7617aa4f4c0a5015a27a26e5c6130c1e1874001c62d0005372600f80231421371e12f8d46999f36842aa40638ab6333a030c06100c60ad26b9c50d1ae5371625888b0822f01f408b81569a8f12346a34dc381de03820dfc1bf0301327628b831f1939370654a8405154536fe2458322808f19d40234229845207142b04ae7804e2b9a6a3c1bd03012b9e0648075185d1f0629885a5184d12961ab84a4851b00bc1468ad4883b13bc27a8212851b00cc576841d051a3584574428d851a) (q (ReplayFast.packedGroup 6 0x22ae0808c3a8eff1dfc77585fd1156310c48e48ab9dd617f43bf88ab188624da455c1630b363bac2fe8eed0a36176c37b869f0efe3a140858c828f0710ac777477f9dd617f43bf81631dda166c16c8ee110fe2284445852503a60da428d85db0dfe1ae43408cbf11551dfe0b18eeb0bfa3bb42cd8e6f12a624dc48e88cd0a360a842d485db0dfe1bf434086910d5a38c42e2834f085a0b6c28d83eb0efe1e0c125859b12820c7c2608c2b047e10340548dca9ddf10b46fd4eed889e112c4b04eeb82c617640c14ee9869e1a6a773ce7711d13b961e284769dc7024c0a94e678896399a70bc31f1c2d3b8616c8edf85b61fea641c2f3190539de1e78e769dbb0bb472d4ec7863e3b1a6cac477027610a46ca4edb9cde228276cc5c107f61be276bc039007612b2746c52f1d193ab61f58eac9dab0da41c844a18a5e12d42d384a09da706647244ed18846061406e82829d9f11540938bf2872b008c00e83949917322c0ab4d7d81de35f2766c0bf01a53b2e00f802308193b2625a85a70b8519ce23586730d09235625a88d487cb0bdc2fc41638b66058c1f285ff13a10f9662385b302c6254c1f282cb11713b061bb8c5287cb16cc1f28ec098df31bc24b4e7d8b3a144473e86fa9d8f10346158ec5819e01ec09c4ec1988e16cc0b18953030635b416688589c370c7c2ce848106d2112428886b90d0213b437d854f07190f9622f8600830716cc300417785e62e8a0b1c18307ca149c62385b302c605dc70d8ec09b2b033c2054d2985e630821f2c1830b6618041ef87e70fc6311c0b1817705960b341f2885b08ba022433d8b9707f304641fc41838306117c2d9897f030611c4623816302ee11544da86010b2a0b3442d85250a7e073c1118e2103ee12bc03d89c3063e145c24988379b2a30aa0c1cc470b66058c0bb8183106e3b020c1c5b3188e058c0bb8ec10b66311c0b1817703060b3442d41838b6625fc0c18601044634a20c1c5b3188e058c0bb890d059a216c300822303053b0e08f843e9d830b2c1f2458d87e2163272bc11f17e534a63f387e30b2a149472781cf03ee07cc4e1807b02d60c7c28b84970d761a0c61583f7136930ae2248d28906f17fc6b682cd10a9060e62385b302c605dc11a85a90c02173c2ca82cd10b614940e781f3138605ac240831f0a2e125c359861707d6060c4da43e5917617fc45a41838fce1f8c72b417792aa17fc4a741638b661534300845f106e05dc1f285b302c630ac1658182990703ac0a741838306320a44ac2450035060e2ca8d57039e060c60e816b0596225275ec4290d4d225645588950a1a12542998e7c9b4336846194c2b82ee0b2c41b81770b6615343008c2b19070b343fd4c2b911614a42f288ab0afa1ad444a8c2b1d8a320a75ac5951d693aae18f86f882c7086441b81770b66058c75e4c83911622ac76188a082c716cc2a686010a52085c0e781f7010e20dc0f981630bca15fc2bb83e51d563b046414ec5911611244504ec182c62afc2bf857700c206f403281011b330bcc14c48378b661534300845f0b6615343008e47106d333e0cd8290906f16cc0bb8ccf0a9a20dc30044418216110241bc5a3106e0b346cc41c59ae207145e94837859a20da0c1c4af1ae2060a723c5271c3520de416884b0d6a20dc5f68ec31081383e29985529b33111c714882d1096112435a884117da20da68ec31f1b321be20bbc5b3188e3474410817705ae21fa0bbc5b3188e3474410821907ca153430085a31c5224740bb845f12821ad4761892b17da24da0bbc5a31c52247411c87850f0209cc2a684470892179449b894109ea3a7c29789491c1e0fdc6b883571c8e05dc26c4eb98b2a0c7c37c8c6f08193a761e385529a3b16cc2a686010a52311c68e893708a617944a0857d185624ac35a8e3512391ad629984b90a1a0c7c1e386f90d6a154a68ecc470b663ae443f82a30a9a180474e85290b2a117c4a0850d09723b0c48e8d5701123b0449585331cfe155418c86d5074e1aa468e81f89d8714341f5859506d20c7c73986f902161aec34186950726103403d80cf027d3a762ca8449123a25046ab850d097224ac2998e9d1d83085c5b3c1cf18a10f962d98c4716ce0f9440782cd119939a62a28d0087cb39a45b385b3188e0f9475fc2cd1d7b0b2c3fd43e5904221fc1f289409cd32d9c2d9854d0c02311c2d18e689d77016473a4e699c5239a4166882d1d52212a734ce29123a3aa44a04b678b662d9c75c8e69059621b2734cb671d7216cc73481cf1d7605ac60e82cb11563aa44454ebb8b5216546c882cb11553ae62d98ccf8a9a3a1c3004b678b6615343008c47119a073c66789490a8a3ae410f8e870a9a2d9c4a081631d52307448e4eb9988e16cc2a68eb90c01333e62385b30a9a18040e78ccf1d712d9e294845f0bca15dc2548b670959333e10b8e8710fe14bc66789409d73165415085a90a5207cc0b58d91128135de17b8d76999f143425c8ccf1c6d3ade0c2829b05213ad624185a71cbd16ce2a482f70b653ace0c2829b1cc13a162248e849d6303dc34d4eaf810604f25cbc45d1ca12c4e06c8e8e96232e5c5888b129d5b0dac21c41f989e6141c0fc4eab805200940f84ea98b2a0c7c7258d8d0df13a9e2a484d185ea1342752c5110a1a25a2751c3cf06da0e92750c2cd107d3a7e18f8e7e9d3b) (ReplayFast.packedGroup 6 0x8d42e784dd07d6397c63586171dde38b433386e90d660b34215842d04fe38c406184af034e038431c867502e613146888d1b109a25b46f183a889bb110422f84dd05ce09f43e082cb113611046b6866e906b042c09e482f88821fcc22082e70b5209f46138537046a0b2c7a3845f059a35b475c48258b6e3d223f9c5210bfe1e8e22f85e28cdf1374173827d0f820b3441d44dd97ea110616784410b2a0b9c2d4827d184e14dc29684e30bd61f0411a85cf054213743d1866f1d420fac71682cd030a341442747a385ce08d42e789ad138a0fac5ec8e2c8cdf08d4173827d0f8217ac2d48c2709c614dc22084dd07ae14b426d85250b2a16a40e7822303e638840b584af1c621bbc37486b91cbe12544d144dd930e264c77f899688830b3c22a82cb0b2a09f417385a9184e14dc27387c1088213cc1bb899711261374166883489bb1e8c3d28485844633ac7244441888219ba142c2231c4109f6384866905ce08d42d482a104fa06141668485050a1ab42ca82cb1c6212bc41285770b461fc426e84b3193e1fca412c2850e121ab422f85951a1a10a438382cd054212142d482351c5217842ff8899104a12047258e5f107520962ca8c3d104a1c94391884510723b242248f17108638e44174899850a117c2f287c389e61c1226ec7f51c961fc2243c5210bfe178a242c2851d0e165438486ad0cd21c1c17385a9046a12141508e3104fa12bc0c282cb1d6a397c2408e691145121638486ad0cd20b9c2d48235054238c413e84af030a121416588971c96333444c889a890b0a1415fc52908b217942be8ec2850b0b3c7ab82350b520b9c3848669050a1c1c33686ad0e161ae4150827f0b2a397c68684e909ba1214243842d057e043c08680e10c66180c01187c29eaf1c24356866905ce16a411a8eeb054209f40c285951c6212bc4d18e4b199a26b474b89a89eab14c42a94d518dd21b9c3048bdb1aa10a16018802f05091a762d185e087df165c1f746598d3a196236fc5cf0396144c27646d7830a39a2337c2e7046a173c15f86d7087a19bc27186de9763164c5d84d138ba2344a75cc8311d7220ba7a9c3d708f52f660c28d048be317c42318bd88ba714a42e94f4d8a963d320b9c15902e53d4619486c69e9f141c1084f4d8136084244cce9711313d2e29085ff194905ce32f8657031233340b947c38042125c3e14f498672109a7a3c7c1184e14dc4474d05867234122f8c53708c617c27a2c1cf04213d0e12f81409e8315542a98e2b0b813cf626585b70a720ccc2534f3b88ba0f7c23d4d958236025c0a8413d9b2a04f41e28f3a9dcb17042a984291dc938de7558d8d1c6d0ae615c84de9db31ab42ca84811db13c1e1f58f069a27152c6894ed99db23232784c5951e113cce0088f3c9e0f112c79984dd09c63c1c2ed4da58b2a0c7c6d24f3f8a1e176a79ec04b01b53cee03d83909d8b0dc422b8ec50afa10f275cceb90f813ce637f86fd0d861ab47648275094136e66c98db89e6f14c46364c6b87d6397c64687070cde31ac79ac435057d3b662ca84b91db1369625c8da50df13a561b38e94998b16546624f338b921b7464687070dfa3542798c4b5093d1b362d286cc9977168c65d4f158912133c5584ec58a4e3c52126c4b90a1a16942ca870b0e123ae435c86ad092a09342e14eb9897212042d285cb0b2a1c2c38486b90d5a3b6464646618b96120c29a86609a3b14441b483eb1ce63ae468e810b1d890f561ea806489fb13f40fb4f2f8b16090c1bd84449aa335442ed4125824a0df42224cdf89661b3a654cd1b19be2f2a251c5350945137e61e860909be399a61ccc3919513cb628684ec97f716ec1f88bfa912b113c624424384862252795c4471cad3ca605081569a8335042324f27824e11642c18f258a0e110a791c029004e09ba790c27f1e3f03742114cc3998617b2622c11d188934961f585cd0dfa1bdc646869f045e34947424f1d82163a1261acc350d793c6e3e08cad1d553c660cd82f308492ffe1798bfe9dff16dc77f4d29847234a2097c12f19e53c5e2318bde9e2b115c2f24f138a6e309a77fc3eb054216942e585951cbe38b437481851dfe38c2788c5131849379e6f386e69e1f1ab472a4f0d85e63952785c36d07a2314a784c4b90df210042e04f079b121bda608c2f318213c162ea853f18092e6e1a88b9a97b330045ec4eb58bd63ad43834f038896176a780c6230121315629f8c549c7714fc71d4eff895e327a538ca711de13bf61e8836d07453bee1118b669df30d6419340df817a03b406f4ef7908a12cc4264ef5817a037a778cef11a193bce16687ee9de31b9c6c9c5a91b253bbe2e782350b52353c68640d984720364154826a9a2714a46f18d1286b70d6c1934da18a5e12d42d38da085e30bc469643e58a920f92776c13704cd34362d48d0c97ab0fac5ea4eeb88aa395a0b1c16308aa2fcc08f81629dc3049c68744938b821004249477f81d20fd4066416382c60b3c3bf4dcb87ae314a641c6910b36172424086fb063e32342de84088eff3bac2fe81630efe372c49b8c8305b621026e5c77f1b963bac2fe81630a460f7c77082db10413b862258941172e3b846774dcb9b961dfa770c6f70d3e1bf4348845d07d6112c2cd810b08720d941cf831908ee10a42044dcb9dd6058c2fe8e6f1dc2320e0e9822318a1)))) (q (q (ReplayFast.packedGroup 6 0x320213ec3611bed064615185970b85063e10c827c816302c449c41678b4a17a20aac5210bb902c60aa894707aa14542d9894901621c0c63541558b662524058894502ce17fc4a186b502aa2454762892e82cf059c05885b3129225142d2818f17ea136c497881908c614645e68c3503223cec48a418f88b6114c48a86f1125d02c662c818f122a315c46282e502ce16b4613870b0d72248c05889430ede2512058c91502ce02c2126c5ef0dd61c1a058c3d7049a11ec058847c849b17fc4a289470b4a309c30a85fc82ab09343e086cd08c6248c0aa82e5122a231404d8bff021639cc49c424d849a1c2c38386b9187a3c5c4918569122a1dbe75589388ad3116c2938bd706321be449c424d889224542ff8e471286251443b8155049a24e20aac6cd08c63162058c94508661dbc236846f02aa0ea44a485a50ad224542918e3508b624bc4a38be512460db429e8ca1194a32c41dc81c3016115a60aa846f08da111c4a284310852059c22a892f08be0fac1bf83a91292251c28d8703124631b42b4831f127105564a1845d122a144422f81548de3118c61a45698b4a16545a684090d1e1a545ed86f10ad2309a636c54b1c111dc62d68da8832316cc4a489450b4a111c4a18167032224e42c984b91dca1bbc3738e4117b624542f48e771c6a248c231892e832316cc4a489450b4a250c36a86a90d5a3c2449c415582aa250c2d98949128e0bcc4628e590e0e18241ea8cef127105564a383d50b6625243b7877102aa10a42198431128a166c2d285db18fa1bf407586ad0b8a0a6c14781911dc601920aac59b0b6625244a18155118a059c6364c7d918a16cc4a48167128631b61728c6c98d73bac4974c599cee248a0aac0eb17f624bc2cd87030bb6248c37b809b1cee1a7c0aa8f1d12290f56227844b122a38d4497416782ce250c298818f8b6625220b3c167031e047c497418f8b66252429b8923013614b43b7877118b2075c1ea819518d60f5c1dd8153066203940c74c6b918a16b429b8923013632c448a82df04020f5c7a58e27128e12bc22689450b22354471843d598b2075c1ea85b3129214dc491809b0ede1dc47a68227044620641eb83bb066201946cf85ff05b6251a62cc5b3129214dc49183d702ce16cc4a485371246026c296876f0ee20efc08c837498af248c1edc09b05e603ac0a943d58b66252429b89230a5a0f520b3c5b3129214dc491852d02ce0f561eb822501360efc713850703723d320b3c5b3129214dc491809b029a16cc4a485371246026c3b7877101ca059c1dd83db07a9059e07380e501ba16cc4a485371246026c5ff88c50b5a1dc43b7852d05ca0cc462b8065077e089c281850709fe0dd47138f4d095e06140b3841b0b1e25141508e311d020a0a0c7c18f18ee084a62bc5b3129214dc1eb892294fb346c45f4a79834231f23fdcb85161610145bd4667999a12cc671466386062e521fbc52307be158a170c5d3063e20da163c429080a0b8212cc3f702c6165413982ad054205cc2d48a7d14f21fec11882d905ae25543f187e710b6074c16389b507d6397c68b8ef11b26199c35184290cc6315c4bf845d183a2e940b5840304b1315e742810b19962f8c2c2858b05be3c823fdc3f711761d2c3a3817310fe165413982ad054216a40b182c714f2228416d844b0ff62e940e9845d1116315669285fc87ef05cc1fb8c03988e21fa1fbcc0304e60ab40b182a102e6315422985e309ea14841fb894f1c6e250262ac16318aa117c26d82d710813156224845f1749300e601816317de117c26d8c0585ae20b2601c88b17df058c6164bd9800e190c0884aa98876042c68143d187a214f462c496d83b233d244cce4d193633ba44ac347069608fa427c66f136920be1b484ec8df7175c62a46db8b3a344234ec5d5180919be22a8ec28cdb167469544a38b56128a2fec59b112917ce2918efc8ba7167437d45cf8a1e3a9222cc5191a310fde22c81270b0615fc1fb86da89d3300c03280350775138e2c98cd2894f12bc25984a71395137628c84b31a32363466644db8a52178a262c3df074a0e846ba836f1bda36da242c4b509662292215c45f0d3904b604d812c87ef13cc2f243a98bfa17ca170c38d04ff0f1423e41738b6605ca0bcc11f029905ce0618179054209cc16582cf059a05cc45d87e30fce216c292827f090a26d213fc17905c20a842ca80c30b5208d42e783eb1386120472f8e2d0dd206147188ccd095e3a5c4e5417382c605cc21541798186058c65b817884fb144462b417984fe115413f827d0752030c16789cf133a0b3442d82cb11761f9c3f183f703a205e460e84c484ff09fc13e83a901860b3c4e7899d08ba13164bf86b5138509fe13e80c304fe0b3c4da427f84fa18042ca83eb04fd11060858b9684ff0b8411a84790852343477786e909d22aa4557866d1e6909f613e80c302c61b8c22f827e88570b2c166842b08a6178c2f085290b461fea0b9c16308be05ca1d4c0c302c62fbc16780c30752273c166885b1aae25fc75489c2885721042e988a087530ea41bb84530e090ea622f827d0186058c13fc5e30bc214a42d182cb1de509f622f80c302c60a841398173985a178c2f085290b460ab45d2844905960b343f640c388821fcc150882f0b2a11042e882e70b5209f461384e309ca136c27385eb0f82) (ReplayFast.packedGroup 6 0x1c0c49383d701360f6c1dd88c906721dfe17285eb01611b6e412833919ce34c407483748ad7112c5ee860b0ad519864978519128515e608583651ccd1466167804689cf085c10943e188ba0f82023c5a3008e16cc4e843f981120f7c5cb845d0cf60fe21bdc3eb063e1124206412b8afa15dc2134047858e011c2bd85a3012a04ac737895106f6139c4d88f051a8a215a273c99b0a6e172c240836b05c60df438584ed0a323bec42b437d88c6312a1bdc2c71e16011e2d1804706f6266c2318eeb13610dee04a85a312f6145c737895102560b1c2c7809b06f626c41f5836907b60f5c48483bb0b5a08d419c86611391011e2d1897b012a04ac3ed87d7058e15342c7857d008e248a1bdc3d71d81011e1b4844907d6145c18f85cb090215a435e8bd50d4a1a8c35c868109da1a442e98393071a14d420681ab069a02a407b80468257168c0958857039639bc4a8412b858e168c1118525025626c427081c7012a07cc0fb816b00f60994628897a84cb0c7c41b866c8257168c09589510afe071c670412b89ce13842d182c7012a15ec2bc81cb10ae3c1471d822312f604ac48485ad05ce35bc0b586db1b121aca095c5a3058e072c42b857b0fb21f742bc8e3b06f60df4727801b044615fc6b7826502561dfa163c2c7125e24e44a28947859e24ca4a2c57f17e1250e737893292730b1c2d1857d124719bc4d846df8afa114225dce6f01610b1e04a85a3058e273434e85e70c021b7c25d89231cee25ea491c3eb012a163c2be8577063e112464e84291796107c2678351176512ee25784b11a362722163c69d0bce168c30086df012a092c2c78515089633bc37b8bdb12460b1c25d8e5907b62362163c6fd0d221bfc34083eb12ea0c7c1b4840d058e1022491ce770dbd23162d685f08dbf168c04a869d118a0fac1718481059e27344cd853308c60dac625870b0e0e1b7c61e88571e2e1af421d844712f6042c72848c58d3a172c04a84810b460fac46289cd13362544286853308c60dac491870b0e0e13b461e81c71551248e34e85a31896317c17289c90df62422462c51508961c0c737892690ef14c42f7465987d6112c6da44bb8dfa1a4437f86810d72112c1f585150b920c7c70d866d0ba630ac206840902b612f425d81e501ee05c432c842e8d3b168c34e89d11cde0b3c4a946fb85e6071437d469d8aee0f9215cc3eb1d8d025615c80950d3a0b6c72188468d3b0ae404a82cf127916d62c7857d19510ae673782b8888b0bb460942b9857215142da85a5012a15ec22288770bfa0b6c167891312461a7243bc5a50b1e15fc37e86ad1e1911162da85a5012a250c43b8537088a1bdc5ed8939184d11162da85a5012a250c43b8be5057215142be857b0bfa0b6c462869d08a211124a1c5b50b4a025415c858f0afa341c5e58d1b118a10a42578cd10bf923ee08588d290ef24840b988e08b6b16d46bb82b88b6b23ec43b82ed0b6923ee17985b491a73a143e3cc150bf91bee2bf8577199d17d65d1841717a516d669682b910ee1526075857f1745128e0198031094513161828554888b05cc47542ef8afe15f409385830a0e1112174c45d011214ac26242b985720bbc17481630b690ba615c82e9012a34b4167894089bf148c37d42ef85d20ae41778d2d10ed0bbe15c85770a92058c2fa42e9857202542c782e905e60bdc43b42e985d20bbc47d89bb09060a842d4816303b23b8468189a50216112c26f86e91c623b2425789bf0a7e36dc62a896a85730ae417682df0b4a025446985eb0e0e18242fe87c71226250c491cce908c6251a469c0b102e60bcc47b42b991a6251415c857d1a5a248a4a2c2b9012a15f44a287070c1217f416a866f12ba20e40e78c1d04ca3a3a4a2c5a50afa17ac613899f0a6e2fa44c542b98b4a02542c78ce908c63c1c4a2817305721c1c2f5898b07b623da15cc44b057125162d2809519d2118c225858f0afe25142f58c410e0e146c26f810b19e6244c4a3ce771241251669680b0928738d449648d391a634b404a89398b4a2f942be82e3124719bc49648d391a639bc171892091a715fc66382e307b60b9446147c7859e025234ec92d0d3a205a3e2c5a70a1e12d46d942f18a1e12846d785da84b714dc23185e8812b168c4e080951386058c178893f0b6a1f1204ac5a31382025417682f304b51f160b988f884b723e40b9893e812b168c4e089390b460254621893e812b179c12d85a30c02234c4e085a50afe15f4171894312461f1c3e283eb0be226441eb8477184203ac2198431054e02540a9494388de1a9a12dc8d30b4627042d287c70f8a15fc2be857704b623e4621893f05c62ea422a89a307d617c44c88c2101d6109c35382a9054e054c1aa8095812a019212dc5a3138215f42bd85790aee05cc15082e5127e2e545d48ced19fe096c09a8ac9109124e647c81731a5a24fa497c57d0cdd234e22385a3138215f44698537132224bc5f589a2925f112473b8968924719bc4d148d38b4634b449f817311f216942c7857d05c6309c38486ad11a6245614d8ebd0b89234e2bf8c208c2b1c2c38486b90d5a185240cc50d09722062462c91302e6234a43bc8fb02e6250240cc5551cfe1b5420086ad17611dbe25a84b113811ad649a893f17aa246a264c1e50725011e02384c88c2b169478445698d7a366c33643d58a4a)) (q (ReplayFast.packedGroup 6 0x14542278cef0dfe1a0470b83c50256058c23e4313975e0c4c1928327062e11fa205c047012a145409581630496163c1f5844b0a321bfc37e86af0d221ab422e847916a63cec23d8429078a102c68680f31dea2cc4075890711d212e470746b78896114449b8c4311e915260958d77008e39bc48e817311ba0bcc023812b1aee39bc48e81730a92237221fc51919de10fc4b046b5885a171407a840e8d3b2fec60d83550dc104ae497812a8bdb0c7c2d2853109721be474f86b30d722f6c3778c2705fe170a177c2ef0bd513162f680b08977306462943f791be030c48f4283926a04be06188f2825704ac16782828257011c09783f708c602542d1858f0afe15f425d8ebd0d4e03ac09583290d3a13144c985f585e617d2262c5a509891a761ed84bb808e04bc1fb84630506030c2d188e7097639dc46d44bb825e118c2d188e707d6025422484bb0d3a24021fbc5a3008e0a0c06188f30afe0b8c17983f70d6a26a2141c5a305061adc73789348ea30b946e68e308d6f0a0c73786b68d3b025402384b30b1e15f42bb869c8d6f011c097846307d602542d1858f0afa15dc4948e771236112425d80b109661a766628c9d0d6610a435b8f51083d12ee2c7857d1a362f2c257842919390a0e023812f0b4a02542c7857f0af61bcc3a88463089633bc37e86f70d3e2f6c1418cf30216399c469836509ca309c17284bb0d3a235c6e588ce8d3b39dc26f88e289771ab402385a509750a0e0238095089633bc37e86ad0dfe1ae409784630b1e1bcc34e87d709660a0c05847d7808e02542c785d31c6222f445f8f0b118d0a0e2bb8545008e02542258cef0dfa1a742c786ad0cd2169409784630afa12bc53e84a905ca0a84686818508523c7c1414751808e169404a858f1cde1d4437e86f70d5a1a745ed88c105ca38c461385eb095e14dc0588d1b123d1d46379893105b617f440a8efb12211a7617980470b4a1ab434e882301611bce28a85a50a6212e43798cef10320bec71f46f38a62169437f86fd0dee1abc3568bdb0aaa170c17f87c08d8f3aac30acc9b0bf917a62198422898b12cc66d86c688071bbc77243f78fae17aa1f0c4b91d39098e35784c4835313040d48e4c825f011c2d283f707c217a429b826319d204bc2be84510fb639dc46f43e18afa04bc023809507ee1c1c304845119de185438586b904c61694674858f07c2100a25dc2eb106d0f861bf8c430a2a0b3c16d83e088071d443a988ef07f20b6c4014263808e0fdc2d2858f012a14544a484bb04c6011c2c78cfb0afa15dc21484010806107c1a88b168cc32d442398b548977011c1fb80950a2a16942c7857d0aee0b941508cfb1a1210a42008b9b083d0fde023809507ee030c17282a11a4e1c243568ccd0976011c2c783f705ca349c38486ad1c6212bc3348cfb08520a842d285e70b4615f42bb841f08460d4406e8283030a327c30086f304c62c621fbc5a30fb60254023857d025e248c48089150cc224142a285a50b1e114473b88f311ce0fac1b5825b0e121c1c3568c3d0b8210ec257810b1cd20fdc101820102a124562d284511cee23cc473825b0e0e30f448a8bdf0c2a2412491c0470b4a02542c7857d0aee12cc62f870b0e121b0c35686c70b820ca4214841e922b10a45e5845107be239c4798bdf088e11da3edc0470fb60b8c69387090d5a169417988368fb7011c2d280950b1e15f43ed8c43016212cc62f87090d5a3af42e048378b1e15fc2be88368fb7011c2d287db1a4e1c2435688238b1e15fc78647db8afe0b7c35ac19b0849199e49480c311cd17b606189008b6b2414061894c85df32b4662412f8afe17b4097804705de199c2d285a30d6a236c47986bd186a1a8c29a85370d5a24042da88e68d6b310c2f6c2ef0cce168c2be892f0bda232c75e86b48bdb24bc02382ef0cce16942d182e30fb60bcc2f647db91b6330c47945ed808e16942f687090d5a0bbc2d1858f0afe1f6c72a8822906f2454610482392e2330c4d442ef812a15f441182ef087e33ba177c66710460bbc02382cf0b4a15f437e86f70d5a2f6c62f85e90bda02c416f8be90a6e16942c7857f1caa22fa21fc11f087d208e41180470cce169467488371886234241bc0470b4a163c04a8515089e248c6844823812a011c16785150cce16942c7857f106e33a405889111182113c2fe8d090dfa0b7c78746678cce208c02385a5012a168c2c7857d0aee0b941508cfb1a4e38f42148709127219a43568e31199a12bc4ba8cc312d225c24bac57d0aee25a44d446679046011c06182730b4a02542d1858f0afa15dc177891b190e0a8467d8d270a2e0c7c754866708521c246a9894d016219a425789699da2327a411c047012a163c4978822887f111c21f48238b4a33a428a8823089e25261728d089047030c488811d196a0b6c411494382160b7c72d4939808e169404a85a30afa15dc4d6897717aa30d421485350a6e342c20f492385be34b230ac6150d99049e2be8126906f14542d284b318be1c2c38487070d721ab4304849319dd1f6e62f87d78d3a1c221f0c91112620f8440a412788aa049c7928d028d3b1ab43608047012a15fc2bb8cdf1d6e3332330c5a50d9a34ec5d844c985ca1b12163c4eb0991011e04a80470cc20b1c38386090a33112c67742c78cc2011c34e8519012a14541638e6f0896) (q (ReplayFast.packedGroup 6 0x1e143b4845307e21c1421384f30aee16dc2dd85dd01621d342ff8773096a1d421c9c42d007600d42148ca707261dcc3b28da50ed9096e3bc8595085a103c3c2853704b6118c3848c350d5a1d942e28e4705461ce2207c779007600d4026804f0bf6103c1d480b109ae1dcc25a8bd115fa0ed45e04377807600d4214877d06ee0e4c3b38e350ef21da4216859108962f943c2840f075202c43e28772887f2f0c57b83af17750e4e1e783ba86ef1df43b283770f0a0e4c01a803b0ece0eec2368473006e2fb43b4844d15f22cc45a9862711a50e4e3b28c3f0ed205e601a803702f10dde3be843f0ee61d94024804f0bce0e4c1bb876707ce0f1c0b1803b006a124e57983b517710dde20780b1087e1dcc3b2803b006a10a41bb8769089a1de4228c5910f890e4e20780b1087e1dcc3b28049007600e401a804d009e0e4c3b383bb06ee11cc2368769089a2f321c9c3ab078e0f9c1c9443f887e0ea43c2443f8eca00d401d8ca70ece00dc61f876907e21de421385fd0b6e1bfc05886b9198a1db221ccbc9177e0ebc57d4393976e2dbc24e84d7178d0dde1bb8392885b16942d38785081e02c20b3c53702cd103e2a085b11dad098e2c8850f0a62169413182f905f6368a131c5910a1e14c42d287c11aaa098c385440b8b5a0b9465143ed806e00ec21343e5807637fa1e8c3d1139a311c167894a87a3311c4a5845f05960b341e843e1889a31221e8c8531ada22c2148c291028a0a521c9c54707850de62f58c310d9d02661bc809907850dbe2408f2c86af02a47584317810a0e9a173c48909a90b2628d844d1da9091e1738dba83bb091c0ee82c886271c1c2d08e5e857b0dbc26f426d836e352a11bc075003507962ea858c83c7011c02a8029004e014c1364193920a05cc4a6415d806229e2023c57707ca011a095c53307c1049e1ab833a812b149468a40478256168c2be8193109e011c2d1812b0326243409380950b1e15f41f5815d12fe112475e8c9c82bb04ac0ae81631e75064e095816302ba3cec0c980470256078c62188dc83c7049c0d480948327049c0958095032606a630a85d283270b3c48e4047808e05cc093812b012a168c2bf857d03261bbc37486b90c12174c189845117e2255428c89368327011c093858f1c610576093812b008e02542d1858f0afa07940ae81931c62241a0aec1e5062e04ac02380950afa1b1c0ae86e90c1210fc28c845111ea05cc737893682bb025402383170d8e0794093812b0b1e15f40ae86fd087e14642288e3111e9057604a8047062e1b1c0f28515024e04ac2c7857d0d52057421f851919de114424985a911e905762c78095024e0c5c28a86a9092a011c37c80230d8e07942e4812b090215f437f86f70d3e078c76c85c3092605740d48e31012a011c18b86c703ca14542e4812702561204125858f0afa1d8446e845111ea3b9c2e0842d0d5e14cc1b58ead1e8213b406282bd046d078e37b869f0dfe1abc2e485710b4e16a448188dd1a0e114447488f50a660dac225855509da10e40f1810b172e203a0f2c31703ca0e4a0c9c6ef0dd21ae430485d303250e4e0958e6f07a10796075857d008e3af4093858f0aee079437e86ad0b8e0a6c60841e5812a011c18b86c7025615f421f81e5062f04ac02385a3128a25540b9890d0b4604ac4e780470b1e15fc17986fb084a308475989ca862710fc4bf41e58afa09cc095809519de0b3c35b4193939e25e428c8451135d049e0238095097204ac0938193062e25e425989c7095e346c1898998824f04ac2c7824b012a011c0c98127062e0fb42a4844d0a2a172426084bf095e12041f5831f0bfa234c37f86fd0dee1ae434086910d3e19b4641823f18560dec2048ecb0d7a0314054806b01ee0e4c069862f1a36187c3d4807d0762079474a43ed898212cc25f824b12e61f3c3e68393863e0fac22485150bfa234c37f86fd0d721a043488c83047e30ac1bd8409018a02a407b8cbc824f025402384b30256049c4d5857d07262fa44ca43938326025402384b302560c5c093831312e5049e2578d1b024e064c18b854902560c4c4c44127824e15dc29c84af1dae327c0c983170a9204ac023857d06262fa43d3892b02e63b4c47443338a0e0e7a18bc3170a8a02540238193097204ac199839305b621521c9c095008e064c25c812b0dbe26bc28c86f70d3e15ec1c983d1859e253a1c9ccb50af23022199c317025612bc29c81631b6d0c9e2be85770866039421143178dbe064c04a8047096604ac4d5840b012a011c259812b0972271c257816307a10a064aa81731219064e2bb85a3012a011c09584b313960c5c25c89cf02c612bc64f81930ace06d43f187e70666367c63b4193812a04ac2d180470972273c1ef897f0aee0c5c1a884af0966272c2be8327012a04ac2d183df12fe145c1eb899d078a385c33f86690d220c7c2bb8c9f030a1f8c3f380470b1e15f474c81931ae20f8c48682a1050210245ce84290202108a140c57d0aee15cc14080dd0bd10c9e224884e862f12cc25c89cf139614e42534313889e025418f837f0a2a04ac2be816319de1bfc3408e17062e0f1422a8312862f011c04a8515089e33bc37f86811c2e0d9c18f839301521ae433680210ba6130425f86fd0d5a1a44095824b0b1e0c5c2148409081e15c41f583ed0d6a1ecc65e4317812a) (ReplayFast.packedGroup 6 0x9d650e82fd0292295a138c341036509861a181b28007000c71982610006122c22e8324838700dc0e142618006145423b4253815602944f04237806600c4526412781f229ca08bc0ad13fd03d61028de880ff12246ed807f0cfe12e445640d581ce30ba03fc48904a6376a03bc4890de9016e08c805a800728c4548807f145201dc4fd80031422028409889e501ea01a4130808f9aca01f203fc0d5022e08dc547807713f62a4421a858709fe042c221806f09ee13c42448a8b073e0efc6ec83b3011e18944ab89810a6a18fc0a883870702045416f82bb0d9501de1388a8b024e01fc50f80350006284403b827480ff09c454580350006284406a8237151e009c0638c2f1522019c03989e50ae602a403f86210d1a0f242ac427181aa045e2398a9481ab000c5088027091a122c518828b022e287c14380ab014229644fd803500e6006c18380d501ae30ec5374117800628441458027006e031c617807313f628c4050811714522a3407d81570c8a188c6a683ab1c2a09c2145c1171462000c508802713ca02941438a1f018e1b7c0018a11146227940528287143e031c01380350c290a1e08b8275945237e45184117951a28c407d80031422063409889fb13ca028407a8069022d09c623b8237946208dc07d8a8d08de2a5211bc003142228c409b89e5026628a407a8dd3190a191c052815683d702946fc41c3818e30ba0c6c03500ed04066428dc481eb07840f681eb1482130452c405b891a122c01282368007000c53780f500b6292c29980c881eb2964001830514dd033e03580a700f9028e28b8d968007000c2bc407580d201f2001c0cf031a18b4246800313ca009403a8d371482095c51880f301a602ec05e8c2f006e287a001c003031a321408080a313f601a407a807c8147028c067818d0c5a28c407980d3017a050c50f4101814a28c207ac1e1038202e4116855d1529033e51480bf031a18b451880f301a6028e1258d4704ae2902001c579031a19440518a4b04ea321400189fb019e2794034807d03c213041438a40819f123469b8a41000607040518a4b031a194431680cf09ee14042c4857b04de095c6bc81e101ea01d451480bf01a603b450f8271042903d627f84f1016a0e7c09a8a29146202fc37040038146292c13a8003038628c40798a410342081453f80f504e609ec50f81011ce9000e01a81c1031a321424680291a8e05fc69b824b03c227940018dc501da28a40658a1e850f07b46bc42759516049e0568a308147070c5458127015e028c52c820313f5070e19e8274824f049c155828b143e03b40e18273003e06cc31b8d68824f123415286370c520a1c52c820313f6023404889e507560ebc69b8a891482049c0d58a92850f0aac14382fb14fd0636319818d054b0a94155418d831a287c319861a84eb1224269418d84ea063452c427584ea29fc27b8501042e052410844d39be2373a13ac2df09ee1404107818d820239d452580310cba007c2c084f709e212341398275006e0a2408085f9152a134c54985c7034e063424e8a89030e056452080291a8e06f40bf8de30c0215041f183551516158c5468d3701ee2794054860e89a713dc54a85010912375c107427584e618cc13a42a5851609cc13acd69143d095601881a70c1d070e018802f14960a2c50f405b80b603e4518405b89a6016c0e181a50062123407a84c11a6e07844f2801d0c1e181c642865b030e001403e40f5806229046e881591991016e0e1805b004e069401884ff0a02123413b8275143e29fc01b80c7185e05240a28079146227ec5148d3701f203d46f58dd119f1070e244833d152a070c5498dcf08e6175207ac0a11bbd016e14d84bf054a09dc50f8a11148209540ac80f51b92069401884d305422a54335860714f2196c0f0818900b62a4c24e8a89082e1a6c546466b89120cf42e381c31525171e2ea83430ab3105c54444bf8b1215ec1358a0a854b284407a8dc9034a06140188a4102b209540c3865d0cb6194433585c7054a134c2ac8607097e2a4a2acc4891bae2a52269c30514b228c418080a11bbe29fa0e1c1c30ab2134a370c0f301a509860348489091637641308a8b07560ed47098a888dbf00dc65c46cf83da34e2363c1a504ee061a35bc0a1015627da35ac5310a6a213233fc4b309620f42313c2d912a9185604b8c2e833b29dc13a8a5080b7156402d40c9891212340da819c80ef009c246848b00ee032400d405b80b6348a2f4ca1b144a127451045d586920d3c54645c7948205d452542ab89121234155454189e214046ea84f700ca08ac710854103e517060e08e628b632ac454a84911489137e280858909bd018e244836100c5168e46e897d02e624722c6c36305cf070c17344c1891a13022bcca59061228c22b9c9e507122a2a2b8c2cb12a9159e16c82cf10fd15266e08a148a8f34cc42d82cd12a91506014850109e207dc0bd80b700c914ce07584d68a2b0d646df44df9c32160a26bc5810b120a4c1008d5e862f13fc278831680bb291453d82551429016e244805d00b6134a093c4890916049a26aca55145e0c1451644c1837605fa253ca7b060e28ea065c0cb1bc9114e2a183391c5d10b61af8c78881f143c381439389de38921bbc5770afa0fb20aac3e708da055212dc77906ee00ec01b84290b2a0e4c3b3840f04b6))))) (q (q (q (ReplayFast.packedGroup 6 0x2d1a031c30b0cc5016e29481f103ee05940c04057958607b45ae4055880e2d6a029c231031501463e386bc80570fac2f840298a621552013c5311865003601382db001900961728f36801b014c028805500ae00340138029004a1c4c0b9871703c60b64387402980b6009c01285d90bce014c015805500ae07d4300806300e614ac3c6802909b20c7c0d484b30f9635c4159875705422e72039c1cf1ba9018e0e78dd503ea016c01380250b22015402b852b09b21bcc02d8027004a1e2c2fe82630dee12d45ed87b71cb235c43aa402983121c8a012c027004a0b6c3954025804e009401481cf00c617f46c7878e80c707d41e8805b00a6014402a80570dee2f6c72c800d0eb1009e06580e103fe009c06580e100e6056402a8053056a0a8c031872303d21c64065872701c2016c012802b011e1c7c2f9818d08c617fc5d341e98546165c02d85a500a6014402a80571c7a0034655415980c61c3a070c0cb004e009401487930e5e073c6c740cb85ae032a047c527004a00ac04740cb80e60b346238736811f0dc422b83a6804f032c12980270f7e311c0704027811e07fc0478253063e015402982b3005200ac01381590e7e05bc5af4027804e00a4133408f863e015402982530566016c028808f04ee09d40f0822d05420094014802b16be2b140f48b7084ef16742f6875684eb3aa40318726811f0c7c02a805304a60acc01581f5011e1c4c15085ff1739023e02a805304a60acc013802904ce0c7c02a805305660094014802b011e1cd41508b5f03da2b12047c029005605bc0478b5e83ff018c39541178526080414a40cb80aa014c0288057001a1f642ca805b0b4a172c0298027004a00ac02a875b022e078c3a182b1019607fc5628ab513c60ffc2028db883ff1f6408b81e30196015402982b1005607fc13a8b9908923b3c3d74275804e00ac588838b070a2e7c2398ba483ff1f6408b81e30196015402982b10e861d6c0ff805b0b9609d413b8385004e09ec5878471162909ee2ca83ff080a29c213bc0270056095c5864275805611bc2368b9d070a2e820ffc7d900a6009c014802b00aa094c08b81e30562032c0ff8b0916be1014203838516c62d942368b6084a70154029805100ae00320ffc053004a00a402a82b101962af20f1c23b03c507960b78898831b1e740fa871a83171204647418983ea1eea039c0731c890566047873f053a1d62047c2a105461cd202dc05b0b66023c3c0807305961d1a0a5c09b1c3e33c208bc75b02e61dea070c75502e61daa02dcc4f00b5032e3ad8743053e1f6202dcc430ebe1f7c02d8258811f1d7c3ef81730f010236034809f011e023202dc7df0ebe078c0b9823b0f01003602d806507b6003417980eb019601cc15a40d58b3a3272065c5bb05260a3c2c5819b0676109a05dc5bb008e08e40f2409d863e2f9a039c04704723c8a031c1cf0a52375202dc03b007200dc2dd84270b163662022c129049233ca021cd1b0161010628b8dbc807b011400180a50142038401e89e913a601dc10189eb13be01044f3830d093a010c4eb805b13b2030419683c11b85016e001804113ce0c340c689d508d2186a021c0a5007a03844f4807713d602844e9820313be01044f3849d00b600d4065804280b7000c24480290f6e12444ee40438086009c0e1803d014a028404b89d2808704e401ec0ad007a038408b820505fa2a0a01ec0e1014200f4021805b0072032410080eb1402000c20289ef15ce052a02dc0a1007a010c02d89fd0006038403b8a05091a34dc4f9849113ea127403181c1091a34dc27b85010b1215ec503855d0b82352c6f1821505ea1802031ca01140a12244fc85bf136d010e050803d00b627f400180e100ee28142468d3713e61244012809d09120d7c02189f100c627d424e87b918ea135c4fc827711ed010e1af8003014200f402d89fd061a038403b8a05091a34dc4f98491004a011404e8037020631d403289f9036a27d424e80430cf20cb2021c159008a010c32f86570cea062c0ba829f098d018e01c80c918ea135a02dc0a1007a16042c3805b00c611b42114063814200f402d84171402000c202813713dd016e01d80031406016c20b84011401016e02d814c80830edc0ce403d807a00d40128073023230ba01ec035004a01cc61780e1040601dc2468d37007a1624031809b03fe01040ce80d50176000c27f85870b12122450b80cd1432286c51085e9026e05641868d610162110c0c4865c833b12242458e1281ab01cc01a802501a901060708073040a018c01a8025185e02ec1018077091a34dc0208043144a29445218a850386284c558855d04a6034c315862f0cb619547018d39033a07842e042539426123469b8d348313000c011848902b21244301810f133d01de1b0807680c701cc01a8025185e161c2c480dd019a1aac0708205006a080c2468d37008618e432f825300c60bf45244063891a34dc0128043013a09ec13b8a3f14da05640e08063020a06240328a8506a6127454042538cbe0bf451f8e031491038605585870b121adc129803500e60094617827501ba038452f8135026e0332070c0ab0d6e094c13a8035004a01cc61780bb0082000c2038a0d15ce289c14383ab14c210d46a080e0850f02ac0568a5b0006100452e835f0d6e09d4244848b0676161c06e8581084d) (ReplayFast.packedGroup 6 0x185628f809f15b50e8e0018319074518262c484c104dd01e60ed80788c0f08e4135460386120c1c5b944fd89fa38822f9c30905fa2dda2f8c0471b0517be0b989008bdb25c433689b88bd3246c4bd80c311b517862c88d1e8b8716946c085c28bb30c1c17e8de70b89175e30485fc8bab0d2c32683ca8b8f02846458d4c8b633ca4780864482eb000c18c8a4514a601742d881748b830f444a78173120d0a3e07582f3051d04260848c3a850726c414189b48b7f000c1a4833f153116e615082a310bd0a0614089d08b27133468d456b8ad61bac27287070bdd089e01a803b07750896112822700c90f8e2d683e2879326041e488de8af3172c2d58cd718bd15d62868da2852316ec213858b052205320fec1fd040e1422283cc890179136626c8ab685c30b842ba43538182370a092c12506a506060568180878711241e144d781e6135a15cc51705710556660815488231aa476c41218a0e0482180c3bb08220efc01d823c80c7018c18044118776104427f84f7077d00060008dc28a8320840b9880e8a2b14542a04573818623aa014cc290da200a210fc221043e01922aec0ad01422bc22acc50d0a26077a2a0c96f12cd14ce4ab844b12b50f9e1af83e6892714cc5da443992520b2c44941e783ce124c21c43e781660f9a299c3b515dd147e05080a51565138e5c58b6d093a2dfa1b9c30717490c1618284e28227316c089407986e601e21cfc4f109fe0e7a20ecc1702521072066c5890b0e033227ec4ef09f9145625c84b512c513ce14e88e489bf34cc6ac43bd85c20ef2242c2190fee0a843f443338a9a121425c88a2815f1dbc74589b8814f029c05584de814f137c05780a715750b1e27a8332819b0334163403180621bb2091c123003506d601c81b500c9136658f83851645130e054809f15e512f605684d8896f130c25e84b7136d01d6566807515e513a66f0807d00d22ba2004c0090115138e5a0830716e9137e26f80a5015a2b0226fcab901522ce226cc0a115e5134e1ac84d286032dd45a0830116ed134e05b84d2860b0c241828b4681db03cc07b80ed1639135e07780fb1601134e0048e0684c300cc13044ad818218d46e143f787ee26121d1c4f109fe0e8a24bcb45060a2cfa05ac1ef0169125614b808a883b33f400d4389883a0e24567838315950e261c28389175d10765d68acd07162f120f3c43907660eb4576405783ce015a1fdc5ad05770aec3834387806a0e1a05ec0bd1b850d867298360878716745fc8e8486a30f641e98064868713cc277803500760f0a161c6d50051092604d841c8477011c11d8e0a83bf092440b82ed03bd092624a82491095077e0ef84951096092416141df8686212424a884b100a0d443f882cf102e08c417285ad03be07fc41c41df8e4a077a1a1c343108a20141a887f1053a125442582e5055a17fc5ca43519a5a125442588170186211a1a1c8470686201424a884b0186205c42482d91a5a1fc21a1c495109620142d682e518521c2435680c3102e165471884af1a1a0a8424b88430cd21c1c2e587250b6e0d0c3f882ad081608c453581850dba12ac1fd83511719125e24a884b18521c2435685951d91125624a8c4f102d1256753880502e6211a234c54b17f90b0e621881684930b3c42482cb0fe20b8c215845f0bfe35ac42388450a16030c3e088050e161abc1248029060a16540c64249895e12d46b888428253092409482c288af164c35486ad092a170c0b5829b04d1084e25c821288a70c7c64a866c888717842f1857f1a5d10b628f8c24883f0b840ca8cf087ff16742d088a687f307040de81f086eb08e41344315813605320ddc1bb04d1093e2408257049e39ec24b419986220c541ad841e81d3346c22981b903320ce42dc85431dae0dd420f882501d2040c170838707850fce2e6882e83f302240fc8ce487cb0b7c16143e385ca17c21eec59d1b090f2617285ea87833d3c71143b78b36112c1f58ecb0d261a0400e80230a3630aa1d3c2d9059e21ba0e1cd7904ae195431780d2801b00340e14387801a10b21c0c00d09bd0dee00683e486eb003436d4371801a0fe21b0c00d09d1090e006824286a700347974343801a32ea19ec00d1cd9077e00681de866300341ee432d801a0f8a090c00d024108f6006823c864b003463a42ff801a34fa17ac00d07e50bc60068cb885c300341ba42c7801a30ba15ec00d180d006e006801a80cb0034032421387de07d4373400b8a7a0f5c03983db18a6026c2838213042a329c11282270662002c0728152857712042cf82310db9059601981648563029470e415d80420572095c50d02550aae27082c6854b166c32c429f8bae25b2145c59d06f50a1e28b82e084cb145c132427d8b220bc213dc5171cf1062e2c9818a81a703b4069427789160af206cc04701b109d60238d8684d3011c134426f808e09ba135c04704d509c602384e284cf112468e42538b2e3bc20ffc59b1e0d05a60eb816883eb165c6c941e98b9a386a0f1c5931b2106a62c98e3e831b16946aa418b8b4a38f20c4cddd000506066458dd881a702f40694165815a09c20acc22d192504b659683af165d038601d803516a22b641d78b4e81971af46cd85d28133003413e408f8136152c1768cd480e700342a585b7067212b40968099032e0dd41f980e7084d018e0318b4905fe)) (q (ReplayFast.packedGroup 6 0x28e2e08953128216541b4831f097209fc0514251924e0b54419424f8cae243a11bc5731259000600085f083fb00040fe422580021252107c001053d02ee00080ba8407000471d41f7800209720f9c001083506f60008296834f000428441a59cb22354131419f88c62f7c600837c833b118c3354117822e0f420c9c5310a6a27120c4c673079505d629f828482ab064c1e841398a6e1dc2093c2cf0efd048e60b8122824b235c0618916822f26bc47780c3126104264a787031249041e26289ca820b254c381892681eb18dc066c5a7019314bc79840b99ae202c2057c927078e246204fc58b024901fe11382e0801b11cc006406180f6185202ec09f1d0500f62d2807e8063167415c402d8b3e093a006c35f02a9000e2ce84528003033401884f10af61794082800108e628ec01e8001020a02bc00183d7033a16fc23984f109ee15840168061001a0cb40cf8a7b01f207ca006c5810b12041c08184bf022e032405c40038062000c18c84ff09e21224245805d17ae107402e84730b0200c400183190b0e101c50a8427062e003202ec47309fe161c018843d00b902be082800108e603d2000c1050062000c18c84f709e21224245839f000200f40578355082e049c19d84330272042451c41398062000c18c839f075613dc27881390213042411285628273000c18c8dcf153e28941c18d7c815f00c40018319073e000401e80af09e213dc27f8587087a04242b18105086610c411240af89fe13dc1dc8587006210f40018319073e2a7c54c8aad07060eb4299405d82123c5201ec10506c612242c6805c800300c40828489091628dc54e803d02722a9c0578355082e0cec51183ab01de055c0778003068a00f4244864b00021a2c25b83ca815f00c455284ff154e000c54e834509ee13c454b83b9061a0eb4057854d0ac60f2c1958685093a188c52782030122280a057c031153a0eb4553800306320e7c2148489015e05d428a831f131e11444c5417580060c341e8832b0966263209cc031091216341b18a5f1be20c2c53a4105820a04e41eb8e14827300c423b4127806213fc3824109891202bc0c4844f08962572082c1830006069c07acaab006300c4066c5810b0e0fb205cc003004628ec5588a5302ea00f411b83490ca2095203bc2cd10e9018605c835f064901766f884d480630174018806100ee11c423684f1019a13c42bd85df0006122451d8aa3156200f41a380fb094e09440578dc704020b6416d868880bb017401840cd99423852030c03108e21b2a02ec46d08e21002018c05d074613dc018846f000613c424480610b1a157c5588aa113da06241c286e880bb04dc018846f09ee13c4030848d1a6e1624137858d0abe042402e4061806211bc365403183ee04e409980cd08be19d40018061020a049c0de81e1147a035c1788203034a03d451989db145602a41c2803081eb117c0668139026607dc08280f5037b162426082690b050416246848b020a06f461d40618912375c25382e7091a122c0de806083ef04e4066850109e207dc099845f091a122c2c181bd81ae006c04b82f08273117c06683810b1204e41358a3d09bd04e622f80cd070204e410784010a9202542c085870c1206f22a4c58109ee161c30085f9028a108a200c00306321522128c2fd150d083e28084f103ee1624107826b09bd083e28084f103ee1aac32441f3807a19e20dec8ab0845033622e845f026e04d40de8589091a34dc137838109be16242468d3704de0e040018083019a22ac1288401074e0c7c63f41bd88be04dc09a83810b1206f432484df0d5609aa0dec50109e2020c0f980cd181a135427b8501037a352410746e98a2a2592200c00311120c7c45441a788022a8a0d2c1a50362069c52341a594ee069452846cb8d9628ea11bc0f301f2283a07aca3d01ae03d4178402d805a080c11b46cb86122992355c48d1ab5160e28085890b06137a344ca4502ba294a324c58904de140427881f309bf34cc26f87f8824f19240938a348cf3000c0118dfa805b00cc01689fc8ceb000c1a283471535192607e80fb145d0f062a583c08a83150442c432b86820cac34483ca8bd317a44bf45a98b760a5220ecc0b0675048e091841c89e716946ce85c4892719e449b4261834e098203fc5a9092500ae4858675005613ca02ecf1500ba01fa2dcc62910f9135e4988463124900be2d285ad005d124e2d3890281db135c07642ff884200ec17f402f8b5623fa000c02f0c8a192431880010c2503c6078849289e71b2c2dc84f28c4b1aac44e40f1875a0ecc57540ed81da18940788afe8dc306bc77446df85ca16b464887708db70bcc0a746d1869610ba365c5b9112119ae3358f168d6f02c40b988648d5721cc0b988608d370a641498061057919d633a88610542227233ac2a30ce919fe25c81de8cf326cc0b988f48ceb227414e88f08cd7182c38681668ccf0dac1b4890e8cc70a8445e465d930a05cc46f46599052030c3ff465792b2030c467464d8a4217fc2ee4579890615e231bccd91d9102be05789bc825f26c409789b48c6b088c71084a51e89127e17288c0829714bc25a84a1093e0614194814a8ae715cc4d0462990d6030c45b46038cce266a2b2c4b908b1107e17981cf083e344a27cc53f0446159224bc603092d0efe27c8503077d189626b80ed1609) (q (ReplayFast.packedGroup 6 0x2d045c38b89086a001456182b100d6044a002cb4116662e1c5c48435016e2e240778a69086637e41a98e011ac606fc31c86330c762b8c03380050cbe18fc338811508ca119c1d582e316ee0824105820d16da06f411286c707ce08a45ba406980d237d47028df3076a0dfc5bd831116fd015e12f8056847b141c0ab41bf815a02845c1838715c5006600c81be8437112422789a2840705142f9401787320d647388a69016e0e641ac8203002d01d62618075098613a2096c12d15a50846108811d1af5084604481d31ab907fe12b828a83e700ac23c41dd896a12c449e41af835e0b2c167889e835f0b8c2938461035e0224165889703ba3bec44d41dd9b1635cc1e2867a835f0b2c3f74197805611da0c7c037196505de224836903d2071c74441618dfa1a4437f86810d720fac227851b0b360c7c33685d3051608fc615840903560d341ab412f8bf632da084c21902121fb462382cb1021042610c8c4710220b8c084823905e603ac0bb8425104e061441484b506f1042610c8c4704b9041e1518484820b12bc25a80b8819f21e40b9886681470a8c279406191e626c40b98934805700bc1d4845f00c200ac0518e6f0501028e22f80610056063c486402b80c200bc22a845d08be111c01588f311b624240ce88e707ae028c4848c8711f20bbc0838f3d0b260ce468d80cf084100ae030802f020a00ac737844708be117408483d7008e321c2f4809b18a601cc1dd8503047a07cc18a810b02663a1413786a50c1605ac35c870d0bd617b2084c3eb1cde0422015c10507d60184017854d08be111c156802b08e2058417682e507c63974097416187d6042403985b9190e08c416589511d6a02c2097cb4317222e3c07d80ad0ba900ae1f585ad08aa117c223826302120bb417282ad00562e52084c3e30c050416030845508be0a0c08e8d0f00c2117c22a802f13620a84141811d025e0b94156889f0462041423882ed01462e4c5c7814f130e0ec406e86de820b0a841318b35168e261c08a85370c8212b436f406180c2041422e844702120584721859b0b46146c16785db11a61bfc37e810b0d021a44018894082c339bc16d85408213042416c886c8213096416c88b8820b018422a8493136623d408e8d0f04b1018662380608147047476e4061805e115422e84470212058403085910b4a14945f280a302e604141eb853d039e088c04d82110ac612941dd4105849e0f8446986ff0dfa042c340869100622382051c52501460f5c29e809b032d028e2d28be50b22093c33383e10dfe073c35c8681197e2482030c06105be31cc04d824f0a360b3c0824061859e0fac2cd80611232146c0514161888e117422a802f021206bc0ee816105be002a0b0c3d70b36058437b8bdb0d3e16942f581ff184e08bc2728e6702160c5410d82d30136314c1dd850300e61adc02381f2843717ac13541dd833a0b3c16d8812835f166c0d783d70136314c1b281610dee1a7c5ed8e670216054416f85eb04d607742d6823503fd077603988fe835f093c61f825082c314741f0825c821301144a385a5021214b429b816107ae026c0d281978c6a0eea03fc3f5032e01fa0d2c2cf05b62052084cc27059e1c1c2eb891080c3249c46288c8808b0b8c24f402f8b6601c4022802f0212115422f8282805f042422f8071005e01140aa402f82120114038845f08ba111c1408c870a6218042f4826906d21444231847d0c060f1404d8073051a00bc614870b0d021abc1ca83910aae154c216805d00c2086c57a8adb0f0603ec370404580e2115422f8045023a3114687883f05ae227a022c07108be111c0228c4307d6273c08e890507c63b744cb404598860474038845f088e069429883eb05da01146798d0f1dba07742c58585045e303c2118d9501ba0cf40d788e71202118c2b68578835f0f8c36f829d1125069608e890d1a1e063e12c89d080e31154038818f135e06941678930834b115422e895f023a17f437b8bdb034a310c47741a58ee214dc76e8982831f04240388455088e063c249859b1e7e1bdc5ed81a505c6091c3e088f0834b3964460418f88aa117422381a50b36063c01288d0831f04742fe86ff0dee1abc5ed82ed008a33cc6228e5b1b2a0774607833d1cb20f240c78802834b04744b085fd0dfe1abc1768c451cb621040c7898880e301c417986a701d616ec6ca858b0532065417f410985e6365435380eb0b76162c17a8195053101c622f860100e1033e072836080e311742238071188e17042cd80cf11ae231c28d82e3187e3104471807311f9033e06782cf122d033e2cd851b059e0b9408480a3988209aa038c45508be32bc22e8447188e028c2cd8f3f0dee2f6c72c8071049e236403981a480e3166c79f86f717b6396420788d300e2042c3e082cf05be396c45f40a3859e028c2d140718b363cfc37f86af0d861a0437b86fd0a62143c469847d078a0b2411f8f550aae0c7418f81af05b6033c30e86b1098e128c038427f88d619c4310426b80e602c20b0c65d123d031616782d910f101c634883b70a360da42cd83eb090616ac7088c8d059e01c40b080c502222f64320831b0d321024206889501ee10ba134c6bd0c161c3443b426387ae11f2021c4af096a010a0f5c1eb1585093e1f58263033a093a131c8d907c6256212ec6591021095649e82a11185) (ReplayFast.packedGroup 6 0x8b4394817d0f7a05bc5b48b6b075e0f043cf40c1859e1dcc16d82d9023a1ca465a873c817b020465b40b7810200d401d83bb03ce02dc3d2847b006a00dc22e84550f0e1e6447d814c816f117c1bb864c815b079c3d540a584b21d8a04cc2d7007902062d98081015a02dc052803b006a063c237844b013102de05287e707d600d401d803708c604b41b587dd01c2059c2ae8df90d4102b604080ad02f21ec2059c03b006e0fc476787dd084e1df40b985bb0eb902b62cd8081014a00ec01c8035006e05e43da85371cca053416f811d0ed2063c3d6842909e6030c14d82910ea502ae01d8037031e3b3c1f88e3504b6109c3c880c30b761d3a052c03500760eec3d2803500760eec01a8037029a04741678766810300d401d83bb0092013422f85ff014a10a41bb8cf7045a058c0568537015603840408303061602dc10c80b30e5902de1e880b38b2a13ca040c03b006a02045be40ad807600e43d0879f0e3a16942ca82190a2636843cd84ab1cca12bc16f80288157117c1bb8cf7006a00dc231814d1dd6047439082cd0ed1029622f8476813303c421f40918b4a36ac3e040859a360d8c36481b90b6e150c76b843306a2394c032408195c20ebc5c0407985420a7401e407582961b0436a809b00ea3a340e384e680eb120c29784b502961afc36082af0daa0d9425d406f917601a62b3857080cf159c45d403d807a319445b845f18c2178a02bc3eb06d2337201ecc691dd6227402b803d0892221a01ec2cf116e3bac01e889c80af0b3c45b8eeb113a015c01e888680af0b3c45b85ff07a23bac44e8c61059a1fdc453805700bb05dc352405798c20b3c45b845f0bca15f42fd88b90bfe0f44775889d05c6015c38682470db217ac434889101d222ba02bc6950d060b3c45b85ff07a21444775889d06d2318422f83eb1d0a1794085858f027900f602e85ff0bf60f4445c8c610fee0b3443d85311c5215dc2be857f07d600f402b889100c70db4107403d914e318422e87f7059a21ec298851304321d04751889106d6118c01e86af1b4e155c45783c502d204841d2405d80ba22dc1088c6280bb355c448836b042221ec2fd88b907d60b8c2318c4b0e0e30f4220843a80af174445385cb18c21d0404487f7059a21ec793889d07d60dac231803d0d5e0dbc6d381c7115e05a42a28121034d00f6352870b087621dc08583e4806700bc23b4023835a06c42aa401f810a01e2004cadb003e002455f8adc8013007c01b8ad501de00ec576803915be012c02680210342002457480231e662b440e1803303c218bc269816515e5008e01c8adf003e00dc56a8ab303da070c01e400980722b7c0d08021006e2b54077803b15da0a3419f80091566147c0f686ed0c1e070c1c58c8515a22be46e9813315ad00260048ad1003e3cca004c03915be0684010803715aa03bc01d8aed00960124026804f038600cc0f0862f0012059402b8af2803f00e456f803715aa012c024804d009e008c568801f0a3e02ac25e800500c62b740e181e109a6017400440578736015a031c04b001e01340f780b509a601761cd8ae900af101c57c401f849600dc56a802315a2034c317861f0c5a007c077803b15da00e456f8015051a098457e805d15ba015c3078ded00722b7c0d18005002601340bf8d3703c22acc2ad807480af00ec5768015067e015a02ec24b006e2b540118ad101a618bc32a801f01de00ec576803915be012c026828d03421b3c0b281b315662bcc19f8def15d1008e125803715aa03bc02e8ae500762bb401c8adf002a013c12f8add00c6008c55981ed0d9e0574329833f0c3a2ba40fd80808047018c01c8adf00ba2b9412f8add0342008401b8ad501de00ec5768015051a019c5798dfd00462ba2033c3411bf5018e02e8ae504be2b74125803915be00dc56a804b009201340278a090a3e02ac25e8131000a2b5c031800903c234e4327863106a5018e1cb839d03fa1b9202ec30715b5015e6f68ae8807b3ccc568403384ae034a011c03300460cfc6fd4017808a124a002c017000a2e1407d8b40800b005c0028b2914d22d0407c80f316ea2c2c0638419082607da00bc0051652005c5998145168201745c28b8902862b8c79486450c46028464c8b7f076a024200bcb41002e171c5718b41000a015c5944017802e2e1c02e8b8500ce2e2421a835f021600145948103006e29a45338a6300d205240598b77082e10642098bf301ce03ac2fb80630536026415e81f709c612ac5b68b0b11da269c01e82790b2a17141fe8d4e80d301745c28b89000a2ca457183b5082e2dfa033c01708f5017600b842908f1005e5a080051652005c02bc1490be5005e0028b29006e2b8c00b8b3300ce015c5c1846d02a200ac144830480af04dc5618005165203fc0378b8903020ecc07c805d00ae2dd2033cae3002e2ccc0508b0b01e6055c32286231a9a019c5c183b31711019e0028b29006e11b4075802a802f00141018b28800b00140338b8308da2d040778069161602f4318864502ae3ca43fd80a515c62b0c01a8017005d01a6099813703d62cca033c067168202b40028df902662cca033cb41015a03bc11e8b0a800b2d045c4847908f600140338ae3028e17ca033c0ef170e028479486450c8e188c642806700d22b0a033c0ef1e52191431881310c362c2a002cb330182)))) (q (q (ReplayFast.packedGroup 6 0x190c054806d06960622036c69f1d0a0da42e680b2800f02a400e868b0c3e0f2c03e83b1075a183418781c9000d002624085cd11160da422485171a860fac060806d050e174c06a804101521acc35d842906960f1434f86951d0a0a2c061806b017e3b34315862f0c7a1a2c30f807d00120f2c059c3b10222072c30640098a9a0022036c88b00da350c37f85fd016622ea036c4af0a2e112418f83690d721a04336838d185606ac054834d017a01b41558d67016d02f618f85170d0230ac1b48449071a02a41e286b90cda03046a187450e9212041f981e90a5a0ec445a83cb18f602f434388bb190a030c347869f1cce07b46e240c387d6112418f828b01ee1022060c51708920c7c1b487450e92120435e80cb17aa15a435286a30c1612bc0d5834f0d021a44380838d18560a2c1e280a901ee183c32880b707e607a429688b5017a146445d40bd82c614842af40b782b60aac0b840b388be058c224847908f610a41e2801281471f0c6b540a18b4a172c25c84110585024625984b51275021e0e88e9280bb1674637840880ab14a402a845f1ad50156622805508be058c26d405b82021a5a02ac2bf00b6021c499845f127a33dc2bb805508c6249c1938d5712320664224831f16960c241838b7918762e6202ac05b010e14a415f8933127a0154048891900ba1af2048c05b010e0afc499845f19ee15fc02a83eb1aae249c1b5809118be02c478c8e59119102463838c3d014210ea043c05b0019017e48982cb1105016e15f80550a6214a42ca805b08be33dc02f808705960a8c048818d0b860b9423188c307b62482048c087059614a402a845f19ee017c25784b5016202441728d711185024604382cb00aa12d405884af0a52117c67b805f0afa15dc1f585950b4a14c461380a30e0e10a461e8d1b1242118c1b58c350876244c0858089027e03fc21140878a52015422f8cf700be15f443a80c310c6021c2578d710665021e43a82e30186218c2ca8ebd0121017e02f808705c6073c6c540878afe073c6c582df05ca21742128c21064e3a4202fc4b90a1a16542d28531010d016e2ca85a50a62078402d850d0972017c43980878546073c0f18d7f1b45017e17182cb1e3606bc440405b925a0b2c44b40558fe6117c6b68d2119ee15f4337805f00b602cc08c810b0fe6117c6b684db02c6348467b857d0cde118c0438055111e3af46ab88850786229202ac2cb00aa135a043c3d107d615f433785cb0aee0ab406782cb0546231c49d84d70902355c193819904a6036c2148b1080b71fcc1e8845f1ada136c0b18d2119ee15f433785a50b9617ec02d8117019e0fac16588c712760b9415d86c480b703ac22f84db02c633dc6b687f300b6021c2bf8577016e0c9c34d40b787a215f42d2858f0afe15dc16f8d270e121ab475e85c505360a54100849680bf226c165893080b702cc08c845f19ee15fc2be85771ada17440a081f701b60a4c14a805f0402016a059c7f308be35b426d81631a4233dc09d80ff0166053c1798bf7055a125a059c57d0cde0f440a6814f0136135c17982cb019d02b600d8000812b181c09b809481570a9c0bd8374800316ec00040a5839e088c179809b18e10286085845b1ca1027e0cd82f304721092045c0ef192e038a042c339010900ce238846f0013002401940818012065a039c00903e501c60048070805f0024017402b801200aa032c0090245015e00483bc80ab002420f404f8012087a026c009013d012e0048c36809300241a8400b8012002a01dc00900e500e60048370806f0024121403580120cc2011c0090659006e00482f4802b002400d401180120192007c5910a1e176c37e86ad0dfe1abc36184830a5e12d413e84510b4e3a34764800f0046154c07e83651c5613b432d815f030d003e29784b5019236c42a94009806a002401b814c801b0b2c01e40098012111c007803b006e00340048011001e0f1400a80390f4a063c21487dd0b4a165405987b108c617643304039831e04740564015801e0f3c00a844b089e00440558788802b111c3ca8bed08921ec2004c03b006e0474004825b0841002608f8009001e00ec01b846d08410036633800d08f1002600482cb059a1cec3908d6d059e1ec2004c015002200d401b800916a62f3459880a108c603bc2d8400d80920ddc2ee834300190056007803b006e319a008c163196e012c0088015009e015c22f842b09b61d2c06d83230f922afc399816f00721ccc024804d0faa08b410c8b5900aa2c1a01cc45f009600e401b804d0c9a1f8415a857f0b52029202bc7e7001e00ec01a8037001205e40a687b50216112c4698797079e11743d58bbd076a2f32009c51700ad003e04080b7017a004c024803b007200d402680c1001e022c11680c7000a086408483c10e3a30fc0bc87208117020405b80bd0182004c007808b188a11fc056c2cf04b5022e045803b006a0eec056408b88aa0b3c0458c450ed1022e223850f0e0600ec01a83bb0ece0bb4732400f801e117c045400f801e136c045c03b006a089c0f387a4801f004c024800f002a0134027822d0116031c002821902121cc422f83210711030605b8015009e117419180c0818f0124026822d0e66086400240c1809201341d082c709f602240ac401381821f44024803b0072004c01a804d0012117c21584db0e7a) (ReplayFast.packedGroup 6 0x39bc3fe401f85420b940c5401d8002077c013801d05ca311c00f4027988600043f582a30b2e04140c682df00ca03d40638e60803f01543fe401d8da6041c0c54001988e007416685ff00020b5c43c4001859a17fc000801d118e0a84172801f1a7a02c40238e29004e00ec02e4027824a231c17285a51dd6330c498401f859a17fc49d801d859a169429882190a2600741508e5905ae0b940c5870b00521abc7888c4700ee391c48983c70086248200ec01d05be0b1400e8001059a144c00f870b0d9a0b7c2d285cb1dd600bc05488be803f144c10c853100021abc2aa84b90139007610c80010da60272000c01d0472310c01381e10bfe00cc17982cd0002026c6b58249072601f473140018ba2169404f80b100ba14d41798239000202ec2128931032a30d400d89170236025c00f401d9886009c2ff801d059a21e200ec01d1886009c15184dd05a217fc49d401d9886009c2ff80c9003a22b2064c2a30b2e0b2c0588d71189a12bc492805d0a6e170a032c01d0161009e621802700c901b616680a0804f0b3403682df013e028405880270daa1b0406684a1018f0ca40c28c1e80db0b3428982190b4a028401440659886086429885a50b2a031c03b86d300da019416f829b045e3082063c5950a26086429885a505460b2c0508da28187169429884b90aca1aa435c86d5080503061758e0c814f20ec33f883c8033006423880048033030c00c80eb0055006622f845d0182030c01582730db615340998135023a03b405380c70496137c0f081f109fa006406481570c8e32140458b23156e378458f40c996762c0c2028b36818f029c07680c71636037c58140c782ae192c345808b164e2c8c592834b079a0f2c26c83ad06222c82061c46f000903060198004817f0da441a88d2817b16d44e740b785ca0a84279406b81120ab4589806a810f046c757404b81562c4c2958089006a021c02540b3895e35c477b40a98076152c03a80b0814312bc0ee80b8813b028404e88f9059e0b6c4618e4303bd028643182d911f2015416b81de813b01540ef82cd188e230a03ec1c1037501be15382a9002101b625c8574803b007478c8bd303ae076c122833c803300641ae406b87f20aca001c00312d501a619c80850841019e2678b5680cb1434050405d9dd6135a00ec2f30039016e2ca83fe808b011c1804031889200c2003c9c3000e26d201bcc87050100be2318044805b00bc23c40218892113c4d4401d8a8a066c5e98f19042a0cdc04b8036802704a40324007800e000c00e80130bfe30b2009c0131dbe22ea00ec003000e058c17440138012084416c8e9a801301a40334007800e2fbc0014007800e01a400382d903b2001c4e782c107d612042e689d104262432003cc031d7e0b3c02a82b700dd000e004859f002611241f5831f000e007400180210812103428b85cd00b616f4016405b803a01544e882d9001100860e9805508920c7c28b836907d612bc2cf84810b9a1a4c34786910d721a04744869f0dfa19b461584ef0a4a3a140b5807b021607c46658be3045e16141208617040212a401084b10b5e241a010c5fd1395000e004801d00aa000c3134013803a002402a806a80070074004806d00261a3c00181ff0011004e02d8009000e0074001806d0d3e3a14087810d0466167c24085cd07d6185c35e844906d212440b6848f0042078402e801308120d34349868118560b4c0548dc50fca187433b86050c220eb424d832e80bb002400382330b3e12042e683eb0c2e016c2de82d313a1016e02a801c8007002400e806d00fa000c27584e1001208cc00e81e1000e167c24085cd07d60c7c224827b0cda099430b805d0d7616f43418695071a030c054805b0da1000e1f5800300fb007400486b30cda01b2001c009003a000c036c05505a625fa001c007090217341b485170c1a0c7c224866d04ca15a400186bb069e1a0c1c680a90a9e0ec40c4401d8012311c00e8c4707d600241b48517063e1124036816f013a000c35d84290d060e342a383c5016501b66238821000e216425784b302e621446b8880e808305bc224809d04f61aec08586830d2a00c2003c041000e1434004859f00da1acc37b8459105a0154781897e80db0104003800907d615342cf84810b9a25f40fa88dd00da247411986170b4e25cc0e2819b051d01b603e806d12fd01f602a8c0480db112c0f28c45105901060048007050e032c224859f06d2010405485d30d661a7c74283c700da09fc6e2406d85ae002201fc0851795001e0038009007e01ae16c897e807f25e429081630f45007641682d11239001e00485d30d761a5414580d1050e1acc34f8e8500d60c7c22483eb0b3e030c06580d506d201041e2834b085202a400e85170902173401f807d05ba02cc3f2800718f6190c03640b382c611d203ec5d30d761a5414580d1050e1acc34f8e8500d611241f5859f018603541b48041069602a400e8dc50c3a1864309863d0fa61fcc3f282d3022100fe00485d30d761a5414580d1050e1acc34f8e8500d60c7c22483eb019603541b4859f00820d2c054801d0a2e12042e6803f000e190c03e8dc50c3a188434683cb07620eb4088860d061e0734302407d8b9a12041f58369063e145c14380cb0012167c22480410ba61acc35d80d506961a5434f8e8500d60a2c068803f000e)) (q (ReplayFast.packedGroup 6 0xc7c5a6404f886610c402740678446004a018c37316a5005e17e8eeb0b660b3c2cd801700be058c2258b5308ba00941f088d30dfe1bf408586810d2200660188940802f0be417d82fd1dd6004c2d9800f059e0b940e78019044608840678b47002e232403784310059005e06780670162027c00b806b118e0274133802480cf126404880668033314400c8b3d0093113c01240038472169437e800308ad004e77582cf05b6004c40d859b0b66208428781a5017a112c2ed86f717b6396405d40138b660b3c16d88210092204428d85fd0dee2f6c77580bd07ae004c09380bb87b6002a024c2cf05b601242d988211c6a069440e819d1e16204a024c44b089e205471a8024801f0b3c16c804901760094226800f018a16cc0048c3f10e20f6c01d885d016203c401e40bb817616cc2b340bb803a003c062850f059e0b640248d571b5a21c2007c01d059e0b640078efb10dd003e05d8009059e0b640248c3f10e20f6c00740bb85b214ec268800e80933bac439402581de009445e804901760e9a077c5b3123a24440798025117a118c07740f392220fac024844b0b66247421b891881df0f6c48740258b66247402480ef12263bac488859908960092077c91301de09cc2d9891d122e246433182e51a7a009c05840f18b223cfc79c8f3681df16cc48e8049121e16b45f28eeb122102f640a8dad1025017e02f80bd059e24da05ecedb05b2017a000c0010179001e00080068043000401040ed80020552004c001001103a6000821a81cf0004301406180020182072c0010325038e00085e881c3000431440df80020a0206dc0010871035600085ce81a7000465740d18002321a067c0010305033600089008197000446540c9800223ca063c0011251030e00089c08183000442b40b380022542057c00110f902a600089b0814f000449a40a3800226a2050c0011165026600088e6812f0004486408f8002242203fc00113a101f6000895480f3000448240778002265a03ac00112fd01b600089ce80cb00044a640638002261a02fc0011369017600089ac80b7000445d40598002227a02ac00111b5014e00088888093000448d4043800220aa020c001107d00fe000881e806f00044d14033800224fa007c03d006616cc0074033800200f4019887d0b4a1654775862517ca21c401780b1006e39dc43740378896146c4698943188100ce00082cf0c5100be03480850d92346c072808103720122007c87f02e621b2005c001101a002c775844b1005002e000880d0016003c017880107b20f4c16787fd1846023c02c81b4805f000440685b3101e002c404840f1dd6200a007c001101a16cc407800b1012143c2e487110e2a3bac40187031002152c0098807001e202a005c5b3101e002c29a8537100e2004013c3d7002700fc364833900fd002e00085b3101e20347758803101616442d280130ffe30fc1f088010dee2f6c61382df0015004e000880d1dd6200c29182cf0ffa09dc0318801004e0b7c0094027800216cc407880d08c6093200fc001006d007600084de803700044e485ef016100361798425032a006c08d809717fd000e25784b301710006097845f0006000423d4003988e015422f848708be007400f8001185a3be40018449001a2eba001c3c5004e15640014027922e0b2c442400d863e003401788a4801b077c2248219000a31742ad8ba5179e01e4036809c8007016c001805f001a009a017c2cb12750036171805f1ae60032013c86f1022030c48c401f80021b8c00f8027126e000421588a100aa0b44420401f803e009e000845f023a110a00fc0010dc6007401385370a6200bc00f82cb113500be000845f1ea6247c165888c804f0004215802705c61fcc00685a5184e1c243568bf500aa3bcc2d2819105a2029a013c01d003f2fd443982d700aa205200ec42b0003058c00e82cd004e17fc00083d1003a311c49e802f007a39ac058801f12321bec714401f80020074623893d005e00f4020801e805f17fc00083d1003a311c49e8027043214c47238919014239f2013c5ff006600041e8801d188e14c416b803d1ad6391c0138e590e161abc78882cd078a02bc04d8392804f0b34464401f803a00042ff8033003e047411d8098803f007400085ff0066395c1668932803b000402a801f1016310c40e82cb000201542ff83d1003e202c621881d05c600744148033007a028c41e826908c60f6c419401f80aa17fc01981df090200041e885cb1cb216b43848707003e00f46b5859d09ea111440e8235191a397c1f4866f1079007e2ff800107a2396438485ad00aa077c2e5805307d219bc1f5883c803b01542ff81df00020f442e58e471c6a00f441e83eb003a202c1fd8e58803b000402a8e47007a310c165881c8003015400e85ff0002007c40d81df0b4a310c40482a105ca34f442680270fea00bc25781910dce2f6c3328c27081614dc0c286c9106100be17282a11a7a21342d2802f0e12309c29b8d1b106100be17282a11a7a213433486d70815009e737881a803f17fc000801d0066077c2d2817305c60b2c40487f50472011c2f2850b0166027c13886b5184d0076000801d00aa0b8c0d481de803b01542ff8033000216942e581df0ab212e400e80471c521794277801f0472030422b88110daa027c179812b016201d4409401f803e) (q (ReplayFast.packedGroup 6 0x14dc37840098002002c165803d00b2001400e80070b4a0b8c006804900110036003846307b60062004ccc3004900060058c4700c2004c0008009000a001c00f8013004e1324384866908160614356823107de12bc75a804b0035000601380050462001c2d6846301ce007c000801b09060c4c2f5400b8006002c00780410022310c001800b001e0104008811d0019004616680a6801f00140018007001602a42d28c4500c2029c05580d905c600dc00a8c270e161ae40078011009a028c6628038802b0014003853700ae018a006cd0f00c1002e0028003000e005c2238021002a008c0178c47001a039c0058463059a02cc065859519f610a423b40238892009200bc003188e005400b800d003d005e6238003001a001c0cf80e6801f0014032800e802b0f6c002802b002e0202003c007007600a40168e6f0065001e00a800d000d002e005803e80433cac6228039006a036479580050072311401a8043004202ac011805d039e003c018404380863cac6228039089e058c07484490152029c17182ee8073001401c8024808700147958c450086009401a80d90156008c0284043800a00e2009c5b30025007e2d9801e800f16cc003403b8b66037a019c5b304b100b62d98096805316cc03f4009807a0b2c0594005801200a40228005009e00b2013c2cb0195002600485b31dd6034c0198029188a073c0138217000600ec06580a7015e39642d6823107d6168438487070dba19a420581851e9a031c0228463155d00ee013800300660b2c07040339dd600a40e7821705e611a4622800300660c0c00482e3014e031c231804516a900262d98029188a009c004403385e609cc10e80eb008a2cac0458b48804f000c013805300661c2472c800d01a217ac77580cd019200ec1be80988067003435480270006010c019809d02e6030a021c027000600a410b8b6700a603440128f1b063e174c33683dd0aa205ac0f8807b004e000c0148b6700a6034406a80251dd6010c0478e590e161a04023803b0145010e021838f0cfa2f6c72c887700aa0322014c029056e00740068003059a002e02f800a8053000c2d98c47003a0034014405588c60262013ce43004e34b2029c5b301be00342d9807d0596016a021c36706d2018a012c025000616cc03a40258006010c02a8c43004a0b2c00680528087179c13980e3188a010c16b8e6f00a5019628281d503a202b201ac44f08920182018c03500620042023c369071d00a6013807d007e034410c8045000a2d2418380471729009e0018026802f026c2a583bb082a005a013c02705ee01141768065007e0b7c17980cb0a2608642d68029095e001410382011a0202c425a80b280cb0bb403e4027859a009c001805f82e60302013c2f3001500060138000801f003c000405d82ea0002016c54d0059015e052800080a313e4000404d9e7a000201cc0390001012e74b800080933bec00040478a9a3aea011c023000101162a680ce806b1334000403189960002017c3df000100ae1eb80008033000c06d4017877e011200acbfb023e01342fa869c8003000c067801500020036179800c802b02840008c4305960192000c01700da0f440008079002a0b941768baa802f313c07640159dd6017400a807708c616cc03640158b6601b406783db00f20f4400a806901ca00b42148595016d005615080dd005e00b407284290dbe15bc05b401380b60384057400d847234a407585bb084a00340db82a902a6109c211809306f5003e11583d48007311c00b8eeb002616cc00782cf002a011c2cd8049000601ac012851b0bfa006437f86fd0dee015c34086910d5a1a7c5ed802b00be0fdc09c88c0805700943338031117e0fac7428d0d021610a4015813c8063118c0b188cd1a1a10a40394003859e003c2d980131dd6005c00a8047009200c422e80250006006628d804b12660a9449340039dd60b3c2d9800f0026005c00a80470062117401285fd0dee2f6c02b800300be247c2d28f1280071bdc34f86fd0d221bfc340851b0032000c231892080333a140858018806301242cd829b006a0094018805100af24cc4a98463124d00d605580d9011200d47a181f880a3166c28d8031126630e449340318bfa1bf435686910dfe1a0428d8031188216945f080b8806300c402f404b8a361784028805e8093111c024806b0096035c747404780ce0b3c0098d57004a005414d85b3001e011c2fe86fd0d5a015c4a9806f016233344a04057859e005c0098d570092009428d859b00ad01be3648339189a0214607826c80cf0b3c0098d57004a012400b85b302d6166c2fe86ff0d72146c336894100af310401d80b08063146c2cd83eb017d00560098067002e3bac167806f002a24cc2b58463124e355c0388024802b019c03785a5059e166c0098087001e09d400b8031019e149401c80250092146c2fe8c410dfe1bdc0588bdb0a72309c2728537039e088c7448ceb124200541eb809b066a015a018c06700de003c13a80171dd6004c16780310092112c174804b126206a411b406f9dd616cc02f8163089600c2033c013001e01bc033846f012a00aa038c5fd12661ddc3ba81611279019e182806700df117400b80130b66003c16d80cf00e20c140378b95040a2b940468ac7010602d4776406f819e0b3c0128017060e2d24179825506b6) (ReplayFast.packedGroup 1 0x1dd6000c62380050016007402480090166001c2d280a70002009400383db018e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21272 : (runProg 6 (evenMask 217) (s21272,get4 s21272 0) p21272).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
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
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h42 h64 h78 h79 h87 h96 h106 h107 h112 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u112 (R u79 (R u78 Z788 78) 79) 112)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u111 := (R u112 (R u107 (R u79 Z2434 79) 107) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s21272 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5091,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z1160 87),Z6082,(R u87 Z1160 87),(R u87 Z1160 87)⟩,(R u42 Z2147 42),(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R Z254 u14 14),Z5355,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1365,Z6574,Z1365,Z1365⟩,(R u57 (R u53 Z2512 53) 57),Z3675⟩,⟨⟨(R u68 Z580 68),Z5501,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1612 32),Z7048,(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u117 Z2748 117),Z3878⟩,⟨⟨(R Z914 u114 114),Z5727,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1926,(R Z7675 u111 111),Z1926,Z1926⟩,(R u121 Z2936 121),Z4418⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5114,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 Z1211 87),Z6206,(R u87 Z1211 87),(R u87 Z1211 87)⟩,(R (R u107 Z2237 107) u111 111),Z3380⟩,⟨⟨(R u4 Z339 4),Z5396,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1401 32),(R Z6670 u64 64),(R u32 Z1401 32),(R u32 Z1401 32)⟩,Z2635,Z3735⟩,⟨⟨(R u78 Z631 78),(R Z5536 u114 114),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1760 u106 106),Z7231,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 Z2781 117),Z4160⟩,⟨⟨(R u4 Z973 4),(R (R Z5825 u114 114) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1972,(R Z7722 u64 64),Z1972,Z1972⟩,(R u57 (R u42 Z2956 42) 57),(R Z4544 u124 124)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5171,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 Z1274 121),Z6370,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2345 u111 111),Z3445⟩,⟨⟨(R u1 Z398 1),Z5423,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1495 u94 94),Z6823,(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2681,Z3787⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R Z5576 u114 114),(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R u4 Z1825 4),(R (R Z7433 u64 64) u80 80),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2843 117),(R Z4304 u124 124)⟩,⟨⟨(R u68 Z1013 68),(R (R Z5860 u114 114) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2028 u111 111),(R Z7832 u64 64),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R Z3073 u64 64),(R (R Z4683 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5319,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1329,(R Z6482 u111 111),Z1329,Z1329⟩,(R u78 Z2394 78),Z3553⟩,⟨⟨(R (R Z515 u15 15) u43 43),(R Z5458 u114 114),(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨(R u32 Z1554 32),(R Z6979 u111 111),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u53 Z2725 53),Z3839⟩,⟨⟨(R u1 Z828 1),Z5686,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u68 Z1863 68),Z7516,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2907,Z4367⟩,⟨⟨Z1076,Z5982,Z1076,Z1076⟩,(R u112 Z2071 112),(R Z3207 u94 94),(R Z4728 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5098,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1169 87),(R Z6100 u64 64),(R u87 Z1169 87),(R u87 Z1169 87)⟩,(R u42 Z2157 42),Z3331⟩,⟨⟨(R u78 Z274 78),Z5361,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1373,Z6602,Z1373,Z1373⟩,(R u121 (R u117 Z2544 117) 121),Z3691⟩,⟨⟨(R u68 Z592 68),(R Z5506 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z7084,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,(R u117 Z2752 117),Z3883⟩,⟨⟨(R Z940 u23 23),Z5731,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1939,(R (R Z7686 u64 64) u111 111),Z1939,Z1939⟩,(R u121 Z2943 121),Z4484⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5135 u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1221,Z6262,Z1221,Z1221⟩,Z2242,Z3386⟩,⟨⟨(R u4 Z347 4),(R Z5406 u114 114),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1423,(R Z6697 u64 64),Z1423,Z1423⟩,Z2661,Z3750⟩,⟨⟨(R u79 Z637 79),Z5540,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1765,(R Z7237 u64 64),Z1765,Z1765⟩,(R u117 Z2788 117),Z4176⟩,⟨⟨(R u4 Z984 4),Z5830,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1976,(R Z7793 u64 64),Z1976,Z1976⟩,(R u57 Z3003 57),Z4551⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5181 u114 114),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1280 121),Z6414,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u42 Z2353 42),Z3471⟩,⟨⟨(R u65 Z418 65),(R Z5428 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1499,(R Z6855 u64 64),Z1499,Z1499⟩,Z2691,Z3801⟩,⟨⟨(R u79 Z748 79),Z5580,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u4 Z1834 4),(R (R Z7460 u64 64) u80 80),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 (R u87 Z2847 87) 117),Z4311⟩,⟨⟨(R u53 Z1030 53),(R Z5866 u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z2052 u48 48),(R (R Z7841 u64 64) u111 111),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4692 u114 114)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5324 u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1336 u94 94),(R Z6492 u64 64),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R (R Z2425 u15 15) u48 48),Z3575⟩,⟨⟨(R u107 Z535 107),Z5463,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u87 Z1590 87),(R Z7015 u64 64),(R u87 Z1590 87),(R u87 Z1590 87)⟩,(R u53 Z2732 53),Z3859⟩,⟨⟨Z859,(R Z5696 u114 114),Z859,Z859⟩,⟨(R u53 Z1879 53),(R Z7551 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2911,Z4392⟩,⟨⟨Z1088,Z6006,Z1088,Z1088⟩,Z2083,(R Z3232 u64 64),Z5073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5103,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1178 87),Z6138,(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u107 Z2217 107),Z3352⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R Z5370 u124 124),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨Z1389,(R Z6618 u111 111),Z1389,Z1389⟩,Z2576,Z3710⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5524,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u65 Z1689 65),Z7123,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2756 53),Z4129⟩,⟨⟨(R u87 Z948 87),(R Z5741 u114 114),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1948,Z7700,Z1948,Z1948⟩,(R u57 Z2947 57),(R Z4504 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5144,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u57 Z1239 57),(R Z6318 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u112 (R u107 Z2273 107) 112),Z3422⟩,⟨⟨(R u68 Z366 68),(R Z5412 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1444 u124 124),(R Z6710 u64 64),(R Z1444 u124 124),(R Z1444 u124 124)⟩,Z2667,Z3763⟩,⟨⟨(R u78 Z683 78),Z5562,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u107 Z1796 107),(R Z7289 u64 64),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u53 Z2808 53),Z4184⟩,⟨⟨(R u4 Z990 4),(R Z5835 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1985,(R (R Z7816 u64 64) u111 111),Z1985,Z1985⟩,(R u121 Z3036 121),Z4644⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5186,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u30 Z1299 30),Z6442,(R u30 Z1299 30),(R u30 Z1299 30)⟩,(R u112 Z2376 112),Z3489⟩,⟨⟨(R u42 Z450 42),Z5446,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u30 Z1505 30),(R Z6900 u64 64),(R u30 Z1505 30),(R u30 Z1505 30)⟩,(R (R Z2714 u114 114) u124 124),Z3826⟩,⟨⟨(R (R (R u79 Z755 79) u80 80) u111 111),(R Z5584 u124 124),(R (R (R u79 Z755 79) u80 80) u111 111),(R (R (R u79 Z755 79) u80 80) u111 111)⟩,⟨(R u68 Z1848 68),(R (R Z7476 u80 80) u111 111),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2878,Z4338⟩,⟨⟨(R u117 Z1056 117),(R Z5872 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2059,(R (R Z7852 u64 64) u111 111),Z2059,Z2059⟩,(R u121 (R u117 Z3136 117) 121),Z4716⟩⟩,⟨⟨⟨(R u1 Z192 1),Z5329,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R Z1340 u94 94),Z6513,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u112 Z2494 112),Z3613⟩,⟨⟨(R u4 Z555 4),(R Z5485 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u79 Z1595 79),(R Z7024 u111 111),(R u79 Z1595 79),(R u79 Z1595 79)⟩,(R u117 Z2738 117),Z3863⟩,⟨⟨Z885,Z5700,Z885,Z885⟩,⟨(R u117 Z1905 117),Z7635,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2921 57),Z4404⟩,⟨⟨(R Z1123 u94 94),Z6034,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u121 (R u107 Z2121 107) 121),Z3237,(R Z5082 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5110,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u32 Z1197 32),Z6178,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u107 Z2225 107),Z3372⟩,⟨⟨(R u79 Z322 79),Z5392,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1393,Z6646,Z1393,Z1393⟩,Z2613,Z3727⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z5529 u124 124),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1712,(R (R Z7171 u64 64) u111 111),Z1712,Z1712⟩,(R u53 Z2760 53),Z4142⟩,⟨⟨Z958,Z5749,Z958,Z958⟩,⟨Z1963,Z7708,Z1963,Z1963⟩,(R u57 Z2951 57),Z4524⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5166 u114 114),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 Z1265 121),(R Z6342 u80 80),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2320,Z3428⟩,⟨⟨(R u68 Z379 68),(R Z5416 u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u30 Z1453 30),(R Z6781 u80 80),(R u30 Z1453 30),(R u30 Z1453 30)⟩,Z2677,Z3780⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R Z5572 u114 114),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u107 Z1808 107),(R Z7428 u80 80),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u117 Z2833 117),Z4260⟩,⟨⟨(R u68 Z1006 68),(R Z5855 u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2024 u111 111),(R Z7822 u64 64),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u121 Z3040 121),(R Z4676 u114 114)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5191 u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1312,Z6462,Z1312,Z1312⟩,(R u78 Z2384 78),Z3496⟩,⟨⟨(R u78 Z478 78),(R Z5451 u124 124),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R (R Z6943 u80 80) u111 111),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,(R (R Z2718 u114 114) u124 124),Z3830⟩,⟨⟨(R u1 Z814 1),(R Z5660 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1857 68),Z7504,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2903,(R Z4358 u124 124)⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),Z5966,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,(R u112 Z2065 112),Z3158,(R Z4722 u124 124)⟩⟩,⟨⟨⟨Z225,Z5336,Z225,Z225⟩,⟨Z1352,(R Z6529 u64 64),Z1352,Z1352⟩,(R u112 (R (R Z2503 u80 80) u111 111) 112),Z3649⟩,⟨⟨(R u4 Z563 4),(R Z5497 u114 114),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z7033 u64 64),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,(R u117 Z2743 117),Z3874⟩,⟨⟨Z895,Z5704,Z895,Z895⟩,⟨(R u117 Z1913 117),Z7663,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2931 121),(R Z4412 u124 124)⟩,⟨⟨(R Z1127 u94 94),Z6058,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u121 Z2128 121),(R Z3263 u111 111),Z5086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5094,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z1161 87),Z6086,(R u87 Z1161 87),(R u87 Z1161 87)⟩,(R u42 Z2149 42),Z3319⟩,⟨⟨(R u78 Z262 78),(R Z5357 u114 114),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1366,Z6578,Z1366,Z1366⟩,(R u57 (R u53 Z2518 53) 57),Z3677⟩,⟨⟨(R u68 Z581 68),Z5502,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1614 32),(R Z7070 u80 80),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u117 Z2749 117),Z3880⟩,⟨⟨(R Z916 u114 114),Z5728,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1935,(R Z7677 u64 64),Z1935,Z1935⟩,(R u121 Z2937 121),Z4419⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5130,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u87 Z1212 87),Z6218,(R u87 Z1212 87),(R u87 Z1212 87)⟩,(R (R u107 Z2238 107) u111 111),Z3382⟩,⟨⟨(R u4 Z341 4),(R Z5403 u114 114),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1407 32),(R Z6686 u64 64),(R u32 Z1407 32),(R u32 Z1407 32)⟩,Z2639,Z3737⟩,⟨⟨(R u78 Z633 78),Z5537,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1762 u106 106) u114 114),Z7232,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,(R u117 Z2782 117),(R Z4166 u114 114)⟩,⟨⟨(R u4 Z976 4),(R Z5826 u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1973,Z7723,Z1973,Z1973⟩,(R u121 Z2979 121),Z4546⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5178 u114 114),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 Z1276 121),Z6394,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2346,Z3446⟩,⟨⟨(R u1 Z401 1),(R Z5425 u114 114),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1496 u94 94),(R Z6828 u64 64),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2684,Z3789⟩,⟨⟨(R u79 Z742 79),Z5577,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u4 Z1828 4),(R Z7435 u80 80),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2844 117),Z4306⟩,⟨⟨(R u68 Z1015 68),(R Z5862 u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2029 u111 111),(R Z7837 u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R Z3074 u64 64),(R Z4685 u114 114)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5321 u114 114),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1330,(R Z6489 u64 64),Z1330,Z1330⟩,Z2415,Z3563⟩,⟨⟨(R (R Z518 u15 15) u43 43),Z5460,(R (R Z518 u15 15) u43 43),(R (R Z518 u15 15) u43 43)⟩,⟨(R u32 Z1557 32),(R Z6981 u64 64),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u53 Z2726 53),Z3840⟩,⟨⟨(R u65 Z840 65),(R Z5693 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1864 68),Z7517,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2908,Z4368⟩,⟨⟨Z1077,Z5985,Z1077,Z1077⟩,(R u112 Z2073 112),(R Z3208 u94 94),Z4730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5099 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1172 87),Z6114,(R u87 Z1172 87),(R u87 Z1172 87)⟩,(R u42 Z2159 42),Z3337⟩,⟨⟨Z277,Z5362,Z277,Z277⟩,⟨Z1375,Z6606,Z1375,Z1375⟩,(R u121 (R u117 Z2550 117) 121),Z3692⟩,⟨⟨Z599,(R Z5507 u124 124),Z599,Z599⟩,⟨(R u32 Z1623 32),(R Z7117 u64 64),(R u32 Z1623 32),(R u32 Z1623 32)⟩,Z2753,Z3884⟩,⟨⟨Z941,(R Z5738 u114 114),Z941,Z941⟩,⟨Z1942,(R Z7687 u64 64),Z1942,Z1942⟩,(R u121 Z2944 121),(R Z4490 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5136,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1224,(R Z6298 u80 80),Z1224,Z1224⟩,(R u42 Z2256 42),Z3412⟩,⟨⟨(R u4 Z351 4),(R Z5407 u114 114),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1441 u96 96),(R Z6698 u64 64),(R Z1441 u96 96),(R Z1441 u96 96)⟩,Z2663,Z3754⟩,⟨⟨(R u79 Z638 79),Z5541,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1788,(R Z7264 u64 64),Z1788,Z1788⟩,(R u117 Z2789 117),(R Z4178 u124 124)⟩,⟨⟨(R u4 Z986 4),Z5831,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1977,(R (R Z7795 u64 64) u111 111),Z1977,Z1977⟩,(R u57 Z3010 57),Z4552⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5182 u114 114),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1288,Z6418,Z1288,Z1288⟩,(R u42 Z2354 42),Z3472⟩,⟨⟨(R u65 Z424 65),Z5429,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z6862 u64 64),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,Z2698,Z3803⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R Z5581 u124 124),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R u4 Z1836 4),(R Z7464 u80 80),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 (R u87 Z2848 87) 117),Z4312⟩,⟨⟨(R u53 Z1032 53),Z5868,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2055 u48 48),(R (R Z7847 u64 64) u111 111),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u57 (R u53 Z3116 53) 57),Z4694⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5325,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1337 u94 94),Z6497,(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R (R (R Z2426 u15 15) u43 43) u48 48),Z3581⟩,⟨⟨(R u107 (R u79 Z538 79) 107),(R Z5482 u114 114),(R u107 (R u79 Z538 79) 107),(R u107 (R u79 Z538 79) 107)⟩,⟨(R u79 Z1591 79),Z7018,(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R u53 Z2735 53),Z3860⟩,⟨⟨Z864,(R Z5697 u114 114),Z864,Z864⟩,⟨(R u53 Z1885 53),(R Z7556 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2914 57),(R Z4398 u114 114)⟩,⟨⟨(R u30 Z1090 30),Z6022,(R u30 Z1090 30),(R u30 Z1090 30)⟩,(R u57 (R u42 Z2089 42) 57),(R Z3233 u64 64),Z5074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5104,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1179 87),Z6162,(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R u107 Z2219 107),Z3353⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z5371,(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨Z1390,Z6622,Z1390,Z1390⟩,Z2581,Z3712⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5526 u114 114),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u65 Z1692 65),Z7124,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2757 53),Z4130⟩,⟨⟨(R u87 Z950 87),Z5745,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1949,(R Z7702 u111 111),Z1949,Z1949⟩,(R u57 Z2948 57),Z4506⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5145 u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 Z1242 57),(R Z6326 u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u112 (R u107 Z2275 107) 112),Z3424⟩,⟨⟨(R u68 Z367 68),Z5413,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z6730 u64 64),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,Z2668,Z3775⟩,⟨⟨(R u78 Z685 78),(R Z5563 u124 124),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u107 Z1799 107),(R Z7342 u64 64),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u53 Z2809 53),Z4188⟩,⟨⟨(R u68 Z999 68),(R Z5836 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1986,(R Z7817 u64 64),Z1986,Z1986⟩,(R u121 (R u107 Z3037 107) 121),Z4647⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5187 u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u30 Z1300 30),(R Z6446 u64 64),(R u30 Z1300 30),(R u30 Z1300 30)⟩,(R u112 Z2377 112),Z3491⟩,⟨⟨(R Z461 u14 14),(R Z5448 u114 114),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u30 Z1507 30),(R Z6914 u111 111),(R u30 Z1507 30),(R u30 Z1507 30)⟩,(R Z2715 u114 114),Z3827⟩,⟨⟨(R (R (R u79 Z756 79) u80 80) u111 111),(R Z5585 u124 124),(R (R (R u79 Z756 79) u80 80) u111 111),(R (R (R u79 Z756 79) u80 80) u111 111)⟩,⟨(R u68 Z1851 68),(R (R Z7485 u64 64) u80 80),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R Z2880 u64 64),Z4340⟩,⟨⟨(R u117 Z1058 117),Z5954,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u112 Z2061 112),(R u121 (R u117 Z3142 117) 121),Z4719⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5332,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1341,Z6514,Z1341,Z1341⟩,(R u112 Z2497 112),Z3621⟩,⟨⟨(R u4 Z557 4),Z5486,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u87 (R u79 Z1596 79) 87),(R Z7026 u64 64),(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,(R u117 Z2740 117),Z3866⟩,⟨⟨Z887,Z5701,Z887,Z887⟩,⟨(R u117 Z1907 117),(R Z7640 u111 111),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2928 57),Z4408⟩,⟨⟨(R Z1124 u94 94),Z6046,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u121 (R u107 Z2123 107) 121),(R Z3258 u111 111),Z5083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5111,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u32 Z1200 32),Z6182,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u107 Z2230 107),Z3373⟩,⟨⟨(R u87 (R u79 Z327 79) 87),Z5393,(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨Z1394,Z6654,Z1394,Z1394⟩,Z2621,Z3729⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z5530,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u42 Z1717 42),(R Z7190 u80 80),(R u42 Z1717 42),(R u42 Z1717 42)⟩,(R u53 Z2761 53),Z4146⟩,⟨⟨(R u87 Z961 87),(R Z5750 u124 124),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1965,(R Z7709 u111 111),Z1965,Z1965⟩,(R u57 (R u42 Z2952 42) 57),Z4536⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5168,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1268 121),(R (R Z6346 u64 64) u80 80),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2321,Z3430⟩,⟨⟨Z387,Z5417,Z387,Z387⟩,⟨(R u30 Z1455 30),(R Z6787 u80 80),(R u30 Z1455 30),(R u30 Z1455 30)⟩,Z2678,Z3782⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R Z5573 u114 114),(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨Z1814,(R Z7429 u80 80),Z1814,Z1814⟩,(R u117 Z2834 117),Z4284⟩,⟨⟨(R u68 Z1008 68),(R Z5856 u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2025 u111 111),(R Z7827 u111 111),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u121 (R u107 Z3041 107) 121),(R Z4678 u114 114)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5192,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1316,Z6470,Z1316,Z1316⟩,(R u112 Z2388 112),Z3498⟩,⟨⟨(R Z490 u106 106),Z5452,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R (R Z6945 u64 64) u80 80),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,(R u53 Z2721 53),Z3833⟩,⟨⟨(R u1 Z817 1),Z5661,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1859 68),Z7508,(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2904,Z4362⟩,⟨⟨(R u117 (R u87 Z1065 87) 117),(R Z5970 u80 80),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,Z2066,(R Z3179 u64 64),(R Z4723 u124 124)⟩⟩,⟨⟨⟨Z228,(R Z5337 u124 124),Z228,Z228⟩,⟨Z1358,(R Z6530 u64 64),Z1358,Z1358⟩,(R u112 (R (R Z2504 u80 80) u111 111) 112),Z3651⟩,⟨⟨(R u4 Z564 4),(R Z5498 u114 114),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R (R Z7035 u64 64) u111 111),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,(R u117 Z2744 117),Z3875⟩,⟨⟨Z901,(R Z5705 u124 124),Z901,Z901⟩,⟨(R u117 Z1914 117),(R Z7666 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2932 121),Z4414⟩,⟨⟨(R Z1128 u94 94),Z6070,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u42 Z2138 42),(R u112 Z3293 112),Z5087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5096 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 Z1163 87),Z6094,(R u87 Z1163 87),(R u87 Z1163 87)⟩,(R u42 Z2151 42),Z3321⟩,⟨⟨(R u78 Z263 78),Z5359,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1367,Z6594,Z1367,Z1367⟩,(R u57 (R u53 Z2524 53) 57),Z3689⟩,⟨⟨(R u68 Z586 68),Z5504,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z7077 u80 80),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,(R u117 Z2750 117),Z3881⟩,⟨⟨Z917,(R Z5729 u124 124),Z917,Z917⟩,⟨Z1937,(R Z7681 u64 64),Z1937,Z1937⟩,(R u121 Z2938 121),Z4420⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5132 u114 114),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u87 Z1215 87),Z6226,(R u87 Z1215 87),(R u87 Z1215 87)⟩,(R (R u107 Z2240 107) u111 111),Z3384⟩,⟨⟨(R u4 Z345 4),(R Z5404 u114 114),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1418,(R Z6690 u111 111),Z1418,Z1418⟩,Z2649,Z3738⟩,⟨⟨(R u78 Z634 78),Z5538,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z1763 u106 106) u114 114),Z7233,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,(R u117 Z2783 117),(R Z4168 u114 114)⟩,⟨⟨(R u4 Z978 4),(R Z5827 u114 114),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1974,(R Z7729 u64 64),Z1974,Z1974⟩,(R u57 Z3000 57),Z4548⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5179 u114 114),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 Z1277 121),(R Z6398 u64 64),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2347 u111 111),Z3469⟩,⟨⟨(R u1 Z404 1),Z5426,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1497 u94 94),Z6831,(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2689,Z3795⟩,⟨⟨(R u79 Z743 79),(R Z5578 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u4 Z1831 4),(R (R Z7441 u80 80) u111 111),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 (R u87 Z2845 87) 117),Z4309⟩,⟨⟨(R u68 Z1016 68),Z5864,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2030,(R Z7839 u64 64),Z2030,Z2030⟩,(R Z3075 u64 64),(R Z4686 u114 114)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5322,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1334,(R Z6490 u64 64),Z1334,Z1334⟩,(R (R (R Z2423 u15 15) u43 43) u48 48),Z3572⟩,⟨⟨(R u107 (R u79 Z526 79) 107),(R Z5461 u124 124),(R u107 (R u79 Z526 79) 107),(R u107 (R u79 Z526 79) 107)⟩,⟨(R u32 Z1560 32),(R Z6991 u64 64),(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u53 Z2728 53),Z3854⟩,⟨⟨(R u65 Z843 65),(R Z5694 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z7518,Z1871,Z1871⟩,Z2909,Z4376⟩,⟨⟨Z1082,Z5998,Z1082,Z1082⟩,(R u112 Z2076 112),(R Z3209 u94 94),Z4731⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5100,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1175 87),Z6122,(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u42 Z2161 42),Z3341⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z5365,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1381,Z6610,Z1381,Z1381⟩,(R u121 (R u117 Z2551 117) 121),Z3696⟩,⟨⟨Z618,Z5508,Z618,Z618⟩,⟨(R u1 Z1663 1),Z7120,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2754 53),Z3885⟩,⟨⟨(R Z942 u23 23),(R Z5739 u114 114),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1945,Z7697,Z1945,Z1945⟩,(R u121 Z2945 121),Z4498⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5137,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1234 u96 96),(R Z6302 u80 80),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u42 Z2258 42),Z3413⟩,⟨⟨(R u4 Z352 4),Z5408,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z6702 u111 111),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,Z2665,Z3756⟩,⟨⟨(R u79 Z640 79),(R Z5560 u114 114),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1789 u43 43),(R Z7275 u111 111),(R Z1789 u43 43),(R Z1789 u43 43)⟩,Z2806,(R Z4180 u124 124)⟩,⟨⟨(R u4 Z987 4),Z5833,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1982,(R Z7807 u64 64),Z1982,Z1982⟩,(R u57 Z3012 57),(R Z4640 u124 124)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5183,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1290,Z6422,Z1290,Z1290⟩,Z2356,Z3475⟩,⟨⟨Z436,Z5430,Z436,Z436⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z6873 u64 64),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,Z2699,Z3806⟩,⟨⟨(R (R (R u79 Z753 79) u80 80) u111 111),Z5582,(R (R (R u79 Z753 79) u80 80) u111 111),(R (R (R u79 Z753 79) u80 80) u111 111)⟩,⟨(R u4 Z1837 4),(R (R Z7467 u64 64) u80 80),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2859,Z4316⟩,⟨⟨(R u53 Z1041 53),(R Z5869 u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2056 u48 48),(R (R Z7850 u64 64) u111 111),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u57 (R u53 Z3122 53) 57),Z4705⟩⟩,⟨⟨⟨(R u1 Z181 1),Z5326,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1338,Z6498,Z1338,Z1338⟩,(R u112 Z2491 112),Z3591⟩,⟨⟨(R u4 Z548 4),Z5483,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u87 (R u79 Z1593 79) 87),(R Z7021 u64 64),(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,(R u53 Z2736 53),Z3861⟩,⟨⟨Z873,Z5698,Z873,Z873⟩,⟨(R u117 Z1900 117),(R Z7577 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2917 57),(R Z4400 u114 114)⟩,⟨⟨(R u30 Z1093 30),(R Z6026 u64 64),(R u30 Z1093 30),(R u30 Z1093 30)⟩,(R u57 (R u42 Z2093 42) 57),(R Z3234 u64 64),Z5076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5107,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1181 87),(R Z6166 u64 64),(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u107 Z2223 107),Z3355⟩,⟨⟨(R u79 Z316 79),Z5372,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1391,(R Z6626 u64 64),Z1391,Z1391⟩,Z2582,Z3713⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z5527,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u65 Z1694 65),(R Z7127 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2758 53),Z4131⟩,⟨⟨(R u87 Z954 87),Z5746,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1950,(R Z7704 u64 64),Z1950,Z1950⟩,(R u57 (R u42 Z2949 42) 57),Z4508⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5146,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 Z1248 57),(R Z6330 u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2299,Z3425⟩,⟨⟨(R u68 Z372 68),Z5414,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6737,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,Z2671,Z3776⟩,⟨⟨(R u78 Z687 78),Z5564,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1803,(R Z7352 u64 64),Z1803,Z1803⟩,(R u53 Z2817 53),Z4254⟩,⟨⟨(R u68 Z1002 68),Z5837,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1995,Z7819,Z1995,Z1995⟩,(R u121 Z3038 121),Z4648⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5189,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1302,Z6450,Z1302,Z1302⟩,(R u112 (R u78 Z2378 78) 112),Z3493⟩,⟨⟨(R u78 Z467 78),Z5449,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u30 Z1509 30),(R Z6916 u64 64),(R u30 Z1509 30),(R u30 Z1509 30)⟩,(R (R Z2716 u114 114) u124 124),Z3828⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5586,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u68 Z1853 68),(R (R (R Z7487 u64 64) u80 80) u111 111),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R Z2881 u64 64),(R Z4346 u114 114)⟩,⟨⟨(R u117 Z1059 117),Z5958,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2062,(R u121 (R u117 Z3148 117) 121),Z4720⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5334 u114 114),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1346,Z6518,Z1346,Z1346⟩,(R u112 (R Z2501 u111 111) 112),Z3629⟩,⟨⟨(R u4 Z560 4),Z5487,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u87 Z1597 87),(R Z7030 u64 64),(R u87 Z1597 87),(R u87 Z1597 87)⟩,(R u117 Z2741 117),Z3868⟩,⟨⟨Z888,(R Z5702 u124 124),Z888,Z888⟩,⟨(R u117 Z1909 117),(R Z7642 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2929 57),(R Z4409 u124 124)⟩,⟨⟨Z1125,Z6050,Z1125,Z1125⟩,(R u121 (R u107 Z2125 107) 121),Z3259,Z5084⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5112 u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u32 Z1202 32),Z6186,(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R u107 Z2235 107),Z3375⟩,⟨⟨Z334,(R Z5394 u124 124),Z334,Z334⟩,⟨(R u32 Z1395 32),Z6658,(R u32 Z1395 32),(R u32 Z1395 32)⟩,Z2623,Z3732⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z5531,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u42 Z1723 42),(R Z7197 u80 80),(R u42 Z1723 42),(R u42 Z1723 42)⟩,(R u53 Z2762 53),Z4148⟩,⟨⟨Z967,Z5752,Z967,Z967⟩,⟨Z1966,(R Z7711 u64 64),Z1966,Z1966⟩,(R u57 (R u42 Z2954 42) 57),Z4538⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z5169 u124 124),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u121 Z1270 121),Z6358,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2342 u111 111),Z3441⟩,⟨⟨(R u1 Z389 1),Z5419,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1464,Z6795,Z1464,Z1464⟩,Z2679,Z3784⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R (R Z5574 u114 114) u124 124),(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z1818,(R Z7430 u80 80),Z1818,Z1818⟩,(R u117 Z2835 117),Z4300⟩,⟨⟨(R u68 Z1010 68),(R Z5858 u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2026,(R Z7829 u64 64),Z2026,Z2026⟩,Z3060,(R Z4680 u114 114)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5313,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1317,Z6474,Z1317,Z1317⟩,(R u112 (R u78 Z2389 78) 112),Z3500⟩,⟨⟨Z493,Z5453,Z493,Z493⟩,⟨(R u30 Z1518 30),(R Z6958 u64 64),(R u30 Z1518 30),(R u30 Z1518 30)⟩,(R u53 Z2722 53),Z3835⟩,⟨⟨(R u1 Z819 1),(R Z5681 u114 114),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u68 Z1860 68),(R Z7511 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2905,Z4364⟩,⟨⟨(R u117 Z1067 117),Z5974,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u112 Z2067 112),Z3205,(R Z4724 u124 124)⟩⟩,⟨⟨⟨(R Z249 u14 14),Z5338,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1363,(R Z6531 u64 64),Z1363,Z1363⟩,(R u112 (R (R Z2505 u80 80) u111 111) 112),Z3671⟩,⟨⟨(R u4 Z566 4),Z5499,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z7036 u64 64),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,(R u117 Z2745 117),Z3876⟩,⟨⟨Z911,(R Z5706 u124 124),Z911,Z911⟩,⟨(R u117 Z1917 117),(R Z7670 u111 111),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2933 121),Z4416⟩,⟨⟨(R u87 Z1157 87),Z6074,(R u87 Z1157 87),(R u87 Z1157 87)⟩,(R u42 Z2143 42),(R u112 Z3298 112),Z5088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5097,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1164 87),(R Z6098 u64 64),(R u87 Z1164 87),(R u87 Z1164 87)⟩,(R u42 Z2154 42),Z3323⟩,⟨⟨(R u78 Z268 78),(R Z5360 u124 124),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1372,(R Z6598 u64 64),Z1372,Z1372⟩,(R u57 (R u53 Z2525 53) 57),Z3690⟩,⟨⟨(R u68 Z587 68),Z5505,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z7083,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,(R u117 Z2751 117),Z3882⟩,⟨⟨(R Z938 u23 23),Z5730,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1938,(R Z7684 u64 64),Z1938,Z1938⟩,(R u121 Z2942 121),Z4472⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5133,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u87 Z1218 87),Z6246,(R u87 Z1218 87),(R u87 Z1218 87)⟩,(R (R u107 Z2241 107) u111 111),Z3385⟩,⟨⟨(R u4 Z346 4),(R (R Z5405 u114 114) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1422,Z6694,Z1422,Z1422⟩,Z2660,Z3739⟩,⟨⟨(R u78 Z635 78),(R Z5539 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z7235 u111 111),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,(R u117 Z2787 117),Z4174⟩,⟨⟨(R u4 Z980 4),(R Z5829 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1975,(R (R Z7731 u64 64) u111 111),Z1975,Z1975⟩,(R u57 Z3001 57),Z4550⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5180 u114 114) u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1279 121),Z6406,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2348,Z3470⟩,⟨⟨(R u65 Z415 65),Z5427,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1498 u94 94),(R Z6838 u64 64),(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2690,Z3799⟩,⟨⟨(R u79 Z745 79),Z5579,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u4 Z1833 4),(R (R Z7443 u64 64) u80 80),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2846 117),Z4310⟩,⟨⟨Z1023,Z5865,Z1023,Z1023⟩,⟨Z2033,(R Z7840 u111 111),Z2033,Z2033⟩,(R Z3078 u64 64),(R Z4688 u114 114)⟩⟩,⟨⟨⟨Z175,Z5323,Z175,Z175⟩,⟨(R Z1335 u94 94),(R Z6491 u64 64),(R Z1335 u94 94),(R Z1335 u94 94)⟩,(R (R (R Z2424 u15 15) u43 43) u48 48),Z3574⟩,⟨⟨(R u107 (R u79 Z532 79) 107),Z5462,(R u107 (R u79 Z532 79) 107),(R u107 (R u79 Z532 79) 107)⟩,⟨Z1566,(R Z7008 u64 64),Z1566,Z1566⟩,(R u53 Z2729 53),Z3858⟩,⟨⟨(R u65 Z851 65),(R (R Z5695 u114 114) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1874 53),(R Z7538 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2910,Z4380⟩,⟨⟨(R u30 Z1087 30),Z6002,(R u30 Z1087 30),(R u30 Z1087 30)⟩,Z2079,Z3211,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5101,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1177 87),Z6126,(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u42 Z2162 42),Z3351⟩,⟨⟨(R Z303 u15 15),Z5369,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1388,Z6614,Z1388,Z1388⟩,Z2573,Z3707⟩,⟨⟨Z619,Z5521,Z619,Z619⟩,⟨Z1680,Z7122,Z1680,Z1680⟩,(R u53 Z2755 53),Z4126⟩,⟨⟨(R u87 Z944 87),(R (R Z5740 u114 114) u124 124),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1947,Z7699,Z1947,Z1947⟩,Z2946,(R Z4502 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5142 u114 114),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1235,(R Z6306 u80 80),Z1235,Z1235⟩,(R (R Z2267 u43 43) u48 48),Z3417⟩,⟨⟨(R u4 Z353 4),(R Z5409 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z6705 u64 64) u111 111),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,Z2666,Z3757⟩,⟨⟨(R u79 Z641 79),Z5561,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1790 u43 43),(R Z7280 u111 111),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u53 Z2807 53),Z4182⟩,⟨⟨(R u4 Z989 4),Z5834,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1984,(R Z7814 u64 64),Z1984,Z1984⟩,(R u57 Z3014 57),Z4642⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5185,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u30 Z1294 30),Z6434,(R u30 Z1294 30),(R u30 Z1294 30)⟩,(R u42 Z2365 42),Z3488⟩,⟨⟨Z440,Z5443,Z440,Z440⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z6880 u64 64),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,(R (R Z2713 u114 114) u124 124),Z3823⟩,⟨⟨(R (R (R u79 Z754 79) u80 80) u111 111),Z5583,(R (R (R u79 Z754 79) u80 80) u111 111),(R (R (R u79 Z754 79) u80 80) u111 111)⟩,⟨(R u4 Z1838 4),(R (R Z7471 u80 80) u111 111),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2865,Z4324⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),Z5871,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u112 Z2058 112),(R Z7851 u64 64),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u57 (R u53 Z3123 53) 57),Z4707⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5328,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1339 u94 94),Z6502,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u112 Z2492 112),Z3593⟩,⟨⟨(R u4 Z551 4),Z5484,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u87 Z1594 87),Z7023,(R u87 Z1594 87),(R u87 Z1594 87)⟩,(R u117 Z2737 117),Z3862⟩,⟨⟨Z882,(R Z5699 u124 124),Z882,Z882⟩,⟨(R u117 Z1903 117),(R Z7620 u111 111),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2918 57),Z4402⟩,⟨⟨Z1114,Z6030,Z1114,Z1114⟩,(R u57 Z2102 57),(R Z3235 u64 64),Z5080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5109 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1182,Z6170,Z1182,Z1182⟩,(R u107 Z2224 107),Z3357⟩,⟨⟨(R u87 (R u79 Z321 79) 87),(R Z5391 u114 114),(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨Z1392,Z6638,Z1392,Z1392⟩,Z2585,Z3726⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z5528,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1706,(R Z7149 u111 111),Z1706,Z1706⟩,(R u53 Z2759 53),Z4134⟩,⟨⟨(R u87 Z956 87),Z5748,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1954,Z7707,Z1954,Z1954⟩,(R u57 Z2950 57),Z4512⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5147,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1256,(R Z6334 u80 80),Z1256,Z1256⟩,Z2316,Z3427⟩,⟨⟨(R u68 Z373 68),(R Z5415 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1447,Z6752,Z1447,Z1447⟩,Z2673,Z3778⟩,⟨⟨(R u78 Z696 78),Z5565,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u107 Z1805 107),(R Z7426 u80 80),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u53 Z2820 53),Z4258⟩,⟨⟨(R u68 Z1004 68),(R (R Z5854 u114 114) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2010,(R Z7820 u111 111),Z2010,Z2010⟩,(R u121 (R u107 Z3039 107) 121),(R Z4674 u114 114)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5190 u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u30 Z1305 30),Z6458,(R u30 Z1305 30),(R u30 Z1305 30)⟩,Z2382,Z3495⟩,⟨⟨(R u78 Z472 78),Z5450,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z6931 u64 64),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,(R Z2717 u124 124),Z3829⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z5655,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u68 Z1854 68),(R (R Z7488 u64 64) u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R Z2883 u64 64),Z4354⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),Z5962,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,(R u112 Z2064 112),(R u121 (R u117 Z3149 117) 121),(R Z4721 u124 124)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5335,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1349,Z6526,Z1349,Z1349⟩,(R u112 (R (R Z2502 u80 80) u111 111) 112),Z3645⟩,⟨⟨(R u4 Z561 4),(R Z5494 u114 114),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u87 (R u79 Z1599 79) 87),(R Z7031 u111 111),(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,(R u117 Z2742 117),Z3873⟩,⟨⟨Z892,Z5703,Z892,Z892⟩,⟨(R u117 Z1911 117),(R Z7659 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2930 121),(R Z4411 u124 124)⟩,⟨⟨(R Z1126 u94 94),Z6054,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u121 Z2126 121),(R Z3261 u111 111),(R Z5085 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5113,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 Z1209 87),Z6202,(R u87 Z1209 87),(R u87 Z1209 87)⟩,(R (R u107 Z2236 107) u111 111),Z3376⟩,⟨⟨(R u4 Z335 4),Z5395,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1398,Z6666,Z1398,Z1398⟩,Z2634,Z3733⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z5534,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u42 Z1729 42),Z7230,(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u53 Z2763 53),Z4158⟩,⟨⟨Z970,(R Z5823 u114 114),Z970,Z970⟩,⟨Z1971,Z7719,Z1971,Z1971⟩,(R u57 Z2955 57),Z4540⟩⟩,⟨⟨⟨(R u4 Z146 4),Z5170,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u121 Z1271 121),Z6366,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2344 u111 111),Z3443⟩,⟨⟨(R u1 Z392 1),Z5420,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1473,(R Z6805 u64 64),Z1473,Z1473⟩,Z2680,Z3786⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5575 u114 114),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u4 Z1822 4),(R (R Z7431 u80 80) u111 111),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 (R u87 Z2836 87) 117),(R Z4302 u124 124)⟩,⟨⟨(R u68 Z1012 68),(R Z5859 u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2027 u111 111),(R (R Z7831 u64 64) u111 111),(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z3072,(R (R Z4682 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5316,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1328,Z6478,Z1328,Z1328⟩,(R u112 (R u78 Z2390 78) 112),Z3505⟩,⟨⟨(R Z514 u15 15),Z5456,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1553,(R Z6970 u64 64),Z1553,Z1553⟩,(R u53 Z2724 53),Z3837⟩,⟨⟨(R u1 Z823 1),Z5683,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1862 68),Z7514,(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2906,Z4366⟩,⟨⟨(R u117 Z1069 117),Z5978,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u112 Z2070 112),(R Z3206 u94 94),(R Z4726 u124 124)⟩⟩,⟨⟨⟨(R Z250 u14 14),Z5339,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1364,Z6570,Z1364,Z1364⟩,(R u112 (R Z2506 u80 80) 112),Z3674⟩,⟨⟨(R u68 Z574 68),(R Z5500 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1611 32),(R Z7038 u80 80),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u117 Z2747 117),Z3877⟩,⟨⟨(R Z913 u114 114),Z5707,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1924,(R Z7672 u64 64),Z1924,Z1924⟩,(R u121 Z2934 121),Z4417⟩,⟨⟨(R u87 Z1158 87),Z6078,(R u87 Z1158 87),(R u87 Z1158 87)⟩,(R u42 Z2145 42),(R u112 Z3304 112),Z5090⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21272 ok21272)
