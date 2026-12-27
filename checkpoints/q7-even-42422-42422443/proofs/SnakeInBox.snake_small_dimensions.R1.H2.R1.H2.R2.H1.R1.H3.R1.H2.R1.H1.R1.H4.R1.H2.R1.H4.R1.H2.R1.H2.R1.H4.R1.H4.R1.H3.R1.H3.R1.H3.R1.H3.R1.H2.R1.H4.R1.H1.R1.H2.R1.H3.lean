import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s20436 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1144037459110920199) (lf 286725) (lf 286725)) (node (lf 11476983951) (lf 1022407285298987028) (lf 11476983951) (lf 11476983951)) (node (lf 52232775720983) (lf 6936696429023057936404) (lf 52232775720983) (lf 52232775720983)) (lf 16577798329)) (node (node (lf 13624270987) (lf 12482936884) (lf 13624270987) (lf 13624270987)) (node (lf 1405154423445192728) (lf 1130525563401519142) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 53332690018385) (lf 990883187553255446) (lf 53332690018385) (lf 53332690018385)) (lf 3260721)) (node (node (lf 5972959257) (lf 117660227125332) (lf 5972959257) (lf 5972959257)) (node (lf 1630279) (lf 6789068428839538032652) (lf 1630279) (lf 1630279)) (node (lf 132506789388489) (lf 999920074293493792) (lf 132506789388489) (lf 132506789388489)) (lf 3539315)) (node (node (lf 56628540153895) (lf 131956428636256) (lf 56628540153895) (lf 56628540153895)) (node (lf 8707854109071898132620) (lf 5903624714399380570126) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718415) (lf 990910678565584966) (lf 17114718415) (lf 17114718415)) (lf 139650460065918))) (node (node (node (lf 1597603) (lf 102266124533804) (lf 1597603) (lf 1597603)) (node (lf 16174686381) (lf 1130491477466808342) (lf 16174686381) (lf 16174686381)) (node (lf 122609976631447) (lf 7010510426915794632724) (lf 122609976631447) (lf 122609976631447)) (lf 2056379)) (node (node (lf 3288473615) (lf 139646433132596) (lf 3288473615) (lf 3288473615)) (node (lf 8389107757) (lf 1130511271226540092) (lf 8389107757) (lf 8389107757)) (node (lf 123709890896033) (lf 7674701301061115166742) (lf 123709890896033) (lf 123709890896033)) (lf 3162439)) (node (node (lf 172045) (lf 17047175294) (lf 172045) (lf 172045)) (node (lf 1646665) (lf 8191029985643268849676) (lf 1646665) (lf 1646665)) (node (lf 1941731) (lf 990906278371524646) (lf 1941731) (lf 1941731)) (lf 3244417)) (node (node (lf 3825606697) (lf 9372081019704308629600) (lf 3825606697) (lf 3825606697)) (node (lf 122609439694991) (lf 7969669057857863204878) (lf 122609439694991) (lf 122609439694991)) (lf 1085497268139327664) (lf 13825515598))) (node (node (node (lf 1368199) (lf 1135009372222488620) (lf 1368199) (lf 1368199)) (node (lf 33538930286629) (lf 1022418281220735008) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564384921) (lf 990895282047123476) (lf 14564384921) (lf 14564384921)) (lf 8523849841)) (node (node (lf 14027071633) (lf 1144052852273938484) (lf 14027071633) (lf 14027071633)) (node (lf 12819341489) (lf 1022425980218163268) (lf 12819341489) (lf 12819341489)) (node (lf 107598678076773038304280644) (lf 6789194540624220913696) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490133)) (node (node (lf 6375612431) (lf 123158993305676) (lf 6375612431) (lf 6375612431)) (node (lf 14564270277) (lf 990883186882166796) (lf 14564270277) (lf 14564270277)) (node (lf 8389533805) (lf 8191210153817619808312) (lf 8389533805) (lf 8389533805)) (lf 8926167092)) (node (node (lf 1400971) (lf 1022418279878557708) (lf 1400971) (lf 1400971)) (node (lf 114912858316945) (lf 990888684574605326) (lf 114912858316945) (lf 114912858316945)) (lf 2056371) (lf 138547391594580))) (node (node (node (lf 1384583) (lf 139649520484396) (lf 1384583) (lf 1384583)) (node (lf 93696104730989123407855638) (lf 1022420480512458788) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8523620447) (lf 1044956069761974292) (lf 8523620447) (lf 8523620447)) (lf 3211543)) (node (node (lf 10256777044238889312262) (lf 131953610063926) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 13356277955) (lf 138003475005528) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288199) (lf 7231979448788838760480) (lf 135805324288199) (lf 135805324288199)) (lf 3506533)) (node (node (lf 2617548835) (lf 8486529207877977800782) (lf 2617548835) (lf 2617548835)) (node (lf 12249124497688531337228) (lf 7674701295563557027852) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16980484301) (lf 7969930291925018607676) (lf 16980484301) (lf 16980484301)) (lf 112162669371468)) (node (node (lf 130304812884109) (lf 1022405085873045518) (lf 130304812884109) (lf 130304812884109)) (node (lf 8855446076609906933904) (lf 8191291195521168441358) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 8523800663) (lf 15301910628)))) (node (node (node (node (lf 1138821) (lf 1135032458745249797) (lf 1138821) (lf 1138821)) (node (lf 855780697633505422) (lf 1130506870495608852) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 103367511432038939215151174) (lf 7969714097152671875092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 15638143161)) (node (node (lf 112711552868493) (lf 125356808634420) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639129) (lf 124809335144496) (lf 12416639129) (lf 12416639129)) (node (lf 6510288977) (lf 8191147084731138834454) (lf 6510288977) (lf 6510288977)) (lf 3473717)) (node (node (lf 12416393367) (lf 131953878499412) (lf 12416393367) (lf 12416393367)) (node (lf 98531217821732469624815622) (lf 7674512144379207122956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145161) (lf 7010591500505180471332) (lf 16175145161) (lf 16175145161)) (lf 3219847)) (node (node (lf 10847144912192706764806) (lf 138553766936676) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 52232238784583) (lf 7010429358823966933006) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584161873) (lf 8191327260602071187536) (lf 7584161873) (lf 7584161873)) (lf 963882479503720524))) (node (node (node (lf 303109) (lf 1135001672419278892) (lf 303109) (lf 303109)) (node (lf 11879686313) (lf 1022424877619511318) (lf 11879686313) (lf 11879686313)) (node (lf 8191327264458147414166) (lf 7674638249566820237332) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1139548161054703804)) (node (node (lf 5435957261) (lf 16912449588) (lf 5435957261) (lf 5435957261)) (node (lf 138551150198956) (lf 1022435875286089788) (lf 138551150198956) (lf 138551150198956)) (node (lf 1013431976714764448) (lf 8191246163922941165590) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3342663)) (node (node (lf 4093911061) (lf 1144037463137697888) (lf 4093911061) (lf 4093911061)) (node (lf 7047028807) (lf 7010483400919983849484) (lf 7047028807) (lf 7047028807)) (node (lf 1958115) (lf 990896383437815856) (lf 1958115) (lf 1958115)) (lf 94566925893676)) (node (node (lf 12416524455) (lf 9372081023002843512934) (lf 12416524455) (lf 12416524455)) (node (lf 8781587041621250719886) (lf 6789122473134578204686) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 111830139851395718072385586) (lf 1135020364117164037))) (node (node (node (lf 204805) (lf 9371864818334892130348) (lf 204805) (lf 204805)) (node (lf 93091568025198314593337380) (lf 1130507970812559392) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103322218701) (lf 990896381558767636) (lf 139103322218701) (lf 139103322218701)) (lf 1729451534465237088)) (node (node (lf 14161191059) (lf 1008908583326974006) (lf 14161191059) (lf 14161191059)) (node (lf 12819243169) (lf 138003474841668) (lf 12819243169) (lf 12819243169)) (node (lf 130307766132933) (lf 990888685782564896) (lf 130307766132933) (lf 130307766132933)) (lf 3490135)) (node (node (lf 516111) (lf 9298167931624653324364) (lf 516111) (lf 516111)) (node (lf 15638143177) (lf 990888684440387596) (lf 15638143177) (lf 15638143177)) (node (lf 7315693645) (lf 990906279579484216) (lf 7315693645) (lf 7315693645)) (lf 126452763508788)) (node (node (lf 24741897609229) (lf 1130507969470382092) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178595473) (lf 990893082621181966) (lf 132505178595473) (lf 132505178595473)) (lf 9224480056518695862450) (lf 14362386518))) (node (node (node (lf 1384581) (lf 8855464070661142249516) (lf 1384581) (lf 1384581)) (node (lf 135802102669463) (lf 1022425978070679588) (lf 135802102669463) (lf 135802102669463)) (node (lf 8523604047) (lf 6936696430122569564182) (lf 8523604047) (lf 8523604047)) (lf 3440925)) (node (node (lf 963853893275631750) (lf 9371954895824997842998) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8338874188302428700867) (lf 5460875833932270125068) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 990896382364074016) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424615)) (node (node (lf 1351717) (lf 16912449620) (lf 1351717) (lf 1351717)) (node (lf 121510062301381) (lf 7674728317161321299980) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584211047) (lf 8191327249606954909756) (lf 7584211047) (lf 7584211047)) (lf 12483354708)) (node (node (lf 8707709976289488486540) (lf 1022413881966198798) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134467) (lf 8560289127390813863950) (lf 14430134467) (lf 14430134467)) (lf 7986667575) (lf 16107044869)))) (node (node (node (node (lf 1204359) (lf 1135033558861054054) (lf 1204359) (lf 1204359)) (node (lf 1071961176731336846) (lf 1130511268542185492) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 122610110882003) (lf 6789140490831622602772) (lf 122610110882003) (lf 122610110882003)) (lf 1108019664322756792)) (node (node (lf 918828891648401540) (lf 13690830900) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1126004373065261234) (lf 1044959919931719728) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123710025212121) (lf 7010609507207108591638) (lf 123710025212121) (lf 123710025212121)) (lf 3178809)) (node (node (lf 14563877013) (lf 1008923976758198358) (lf 14563877013) (lf 14563877013)) (node (lf 118211393151171) (lf 5903633720499123699724) (lf 118211393151171) (lf 118211393151171)) (node (lf 893027) (lf 990899681167441956) (lf 893027) (lf 893027)) (lf 3441021)) (node (node (lf 8486322021408760414342) (lf 139653412798566) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912858300615) (lf 5903633721598635327502) (lf 114912858300615) (lf 114912858300615)) (lf 132507192074449) (lf 1008918475777507404))) (node (node (node (lf 1351813) (lf 8264961094718503436332) (lf 1351813) (lf 1351813)) (node (lf 16174686353) (lf 124809334931478) (lf 16174686353) (lf 16174686353)) (node (lf 9076798001593970114710) (lf 6936804515414115024916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8523604031)) (node (node (lf 9731956877) (lf 1135030259721961524) (lf 9731956877) (lf 9731956877)) (node (lf 1564859) (lf 1044959920737026108) (lf 1564859) (lf 1564859)) (node (lf 827491) (lf 6493992592248802672672) (lf 827491) (lf 827491)) (lf 3244369)) (node (node (lf 270359) (lf 1135039059975962736) (lf 270359) (lf 270359)) (node (lf 5973352521) (lf 990879888347234316) (lf 5973352521) (lf 5973352521)) (node (lf 1859787) (lf 990900781484392496) (lf 1859787) (lf 1859787)) (lf 11543814188)) (node (node (lf 15637749925) (lf 1022398488668962828) (lf 15637749925) (lf 15637749925)) (node (lf 1712209) (lf 7305631307199385174030) (lf 1712209) (lf 1712209)) (lf 2007251) (lf 117656804573268))) (node (node (node (lf 335889) (lf 1135001672419541036) (lf 335889) (lf 335889)) (node (lf 93091568025198314593222676) (lf 1022435873407041568) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16913244364) (lf 7674737328758622568468) (lf 16913244364) (lf 16913244364)) (lf 3514795)) (node (node (lf 5704458261) (lf 8265060179407863906358) (lf 5704458261) (lf 5704458261)) (node (lf 12416589985) (lf 1022435875957178438) (lf 12416589985) (lf 12416589985)) (node (lf 9003074085041039229092) (lf 990893083829141536) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3293529)) (node (node (lf 6375530511) (lf 13825114190) (lf 6375530511) (lf 6375530511)) (node (lf 13893198019) (lf 7010591487311040937996) (lf 13893198019) (lf 13893198019)) (node (lf 7315497005) (lf 990896384243122236) (lf 7315497005) (lf 7315497005)) (lf 139646432870405)) (node (node (lf 90673421238057828838834188) (lf 1022431474018287628) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 123709085556881) (lf 7674701296663068655630) (lf 123709085556881) (lf 123709085556881)) (lf 7852564565) (lf 1080981565829988357))) (node (node (node (lf 1646737) (lf 9298239971626505338924) (lf 1646737) (lf 1646737)) (node (lf 9076653869361651925142) (lf 124809335046180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202699579599) (lf 7674566193072293806102) (lf 140202699579599) (lf 140202699579599)) (lf 3162407)) (node (node (lf 1253401) (lf 112162668970060) (lf 1253401) (lf 1253401)) (node (lf 97926090784102505085681668) (lf 7010402336126691033100) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243941) (lf 990900780410650656) (lf 62129454243941) (lf 62129454243941)) (lf 3457387)) (node (node (lf 88255274414891845003001860) (lf 1144039658134208596) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 121510062301325) (lf 990906276626694156) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735119) (lf 8191291221909447508030) (lf 8523735119) (lf 8523735119)) (lf 123157785649248)) (node (node (lf 11879669903) (lf 1022431474152505358) (lf 11879669903) (lf 11879669903)) (node (lf 12544182333624451366932) (lf 6936651393026784149524) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 2023607) (lf 16912523388)))) (node (node (node (node (lf 1335435) (lf 1144046255808168048) (lf 1335435) (lf 1335435)) (node (lf 1369155862660448272) (lf 138003474448404) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 122610110881943) (lf 990882087907393556) (lf 122610110881943) (lf 122610110881943)) (lf 1024123)) (node (node (lf 927820697673220230) (lf 1144026463994478644) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1548349) (lf 138003474743352) (lf 1548349) (lf 1548349)) (node (lf 123710025179297) (lf 7969840199041750106134) (lf 123710025179297) (lf 123710025179297)) (lf 3350935)) (node (node (lf 7969822190145161576596) (lf 15302344804) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7896134315035445444742) (lf 7010438364923710062604) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909387) (lf 8191327236412815376420) (lf 909387) (lf 909387)) (lf 3383707)) (node (node (lf 3825541159) (lf 8855464099248444571744) (lf 3825541159) (lf 3825541159)) (node (lf 131405666967751) (lf 7010438366023221690382) (lf 131405666967751) (lf 131405666967751)) (lf 1085498367919587536) (lf 113255335444485))) (node (node (node (lf 319495) (lf 12483657772) (lf 319495) (lf 319495)) (node (lf 12282388627) (lf 1022407286104293408) (lf 12282388627) (lf 12282388627)) (node (lf 12691792317210438467608) (lf 7010609506107596963860) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1148555360443678910)) (node (node (lf 10805715085) (lf 1135033558256894004) (lf 10805715085) (lf 10805715085)) (node (lf 2089151) (lf 138003474792510) (lf 2089151) (lf 2089151)) (node (lf 1859779) (lf 990882088712699936) (lf 1859779) (lf 1859779)) (lf 3375445)) (node (node (lf 2214780943) (lf 13690896460) (lf 2214780943) (lf 2214780943)) (node (lf 14027399367) (lf 7231862344203410636812) (lf 14027399367) (lf 14027399367)) (node (lf 1663147) (lf 1044956071641022512) (lf 1663147) (lf 1663147)) (lf 1135001673023848492)) (node (node (lf 1417387) (lf 1022405085738827788) (lf 1417387) (lf 1417387)) (node (lf 101553901350691461298454544) (lf 8191075022739054264334) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2023635) (lf 125353251864660))) (node (node (node (lf 79791760605869320014184452) (lf 125355869110316) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 31339772698647) (lf 1130525562998865952) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825498701911) (lf 8560226080294565445652) (lf 69825498701911) (lf 69825498701911)) (lf 3260681)) (node (node (lf 10000416900) (lf 12214501430) (lf 10000416900) (lf 10000416900)) (node (lf 104465954111648) (lf 124809335406672) (lf 104465954111648) (lf 104465954111648)) (node (lf 108203214782563847118798918) (lf 7969840204539308245024) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3514795)) (node (node (lf 6509830161) (lf 123159127523406) (lf 6509830161) (lf 6509830161)) (node (lf 12249124497688531386436) (lf 7674692288364302270476) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175177901) (lf 8191237177614407335996) (lf 16175177901) (lf 16175177901)) (lf 100064484294710)) (node (node (lf 103915728511141) (lf 1022439170599796748) (lf 103915728511141) (lf 103915728511141)) (node (lf 8855446076609906966728) (lf 7674737325460087685134) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 2007269) (lf 1144031962157006934))) (node (node (node (lf 9597722763) (lf 100061195714612) (lf 9597722763) (lf 9597722763)) (node (lf 1515577) (lf 1022424878693253158) (lf 1515577) (lf 1515577)) (node (lf 139653010940110) (lf 6789140491931134230550) (lf 139653010940110) (lf 139653010940110)) (lf 3440941)) (node (node (lf 2214797333) (lf 1026932877709574220) (lf 2214797333) (lf 2214797333)) (node (lf 8412634141899923931268) (lf 5534689831825006821388) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175145191) (lf 8191291205416773091360) (lf 16175145191) (lf 16175145191)) (lf 3391859)) (node (node (lf 1026913085091496068) (lf 138552827412566) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 130306960629901) (lf 8191327223218675843084) (lf 130306960629901) (lf 130306960629901)) (node (lf 1974511) (lf 7674737355146901635140) (lf 1974511) (lf 1974511)) (lf 126456320532582)) (node (node (lf 12819243151) (lf 1022439170734014478) (lf 12819243151) (lf 12819243151)) (node (lf 1761367) (lf 6051252713483388846100) (lf 1761367) (lf 1761367)) (lf 16577781975) (lf 1026943869269082208))))) (node (node (node (node (node (lf 548869) (lf 1144037459715145824) (lf 548869) (lf 548869)) (node (lf 12819193999) (lf 792714904921833492) (lf 12819193999) (lf 12819193999)) (node (lf 48934106488855) (lf 7010483405318030360596) (lf 48934106488855) (lf 48934106488855)) (lf 16577667257)) (node (node (lf 3020038157) (lf 117660227125300) (lf 3020038157) (lf 3020038157)) (node (lf 1405154423310975000) (lf 1022420481317765168) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6510338137) (lf 6936768487716607623190) (lf 6510338137) (lf 6510338137)) (lf 3309873)) (node (node (lf 5973155865) (lf 1523796) (lf 5973155865) (lf 5973155865)) (node (lf 56630687948871) (lf 6936642381429482881036) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789388457) (lf 1044956070567280672) (lf 132506789388457) (lf 132506789388457)) (lf 3252619)) (node (node (lf 10846928731713944436742) (lf 138553498501216) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8707854107422429315212) (lf 6493920524759159963662) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2089199) (lf 8191327255104513048646) (lf 2089199) (lf 2089199)) (lf 139650460082302))) (node (node (node (lf 7158066364012550996100) (lf 11543150636) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450153) (lf 1022420479572934678) (lf 1450153) (lf 1450153)) (node (lf 122609976533143) (lf 990883187419037716) (lf 122609976533143) (lf 122609976533143)) (lf 2072701)) (node (node (lf 5435957263) (lf 15033172020) (lf 5435957263) (lf 5435957263)) (node (lf 12685107373) (lf 1022425979681292348) (lf 12685107373) (lf 12685107373)) (node (lf 123709622460577) (lf 7969849206241004863510) (lf 123709622460577) (lf 123709622460577)) (lf 3211591)) (node (node (lf 499733) (lf 1026943872825852000) (lf 499733) (lf 499733)) (node (lf 4899528773) (lf 6125039685380314759180) (lf 4899528773) (lf 4899528773)) (node (lf 2056429) (lf 990893084902883376) (lf 2056429) (lf 2056429)) (lf 9060384773)) (node (node (lf 7046832169) (lf 9371981942711529554020) (lf 7046832169) (lf 7046832169)) (node (lf 122609439662223) (lf 990874390923231246) (lf 122609439662223) (lf 122609439662223)) (lf 958547) (lf 13825531982))) (node (node (node (lf 1630343) (lf 1144016571477245996) (lf 1630343) (lf 1630343)) (node (lf 33538930286613) (lf 1022420480244023328) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101272265) (lf 8191201126827155750932) (lf 15101272265) (lf 15101272265)) (lf 8523849825)) (node (node (lf 14027202705) (lf 918836590779400246) (lf 14027202705) (lf 14027202705)) (node (lf 12819341473) (lf 1022431477776384068) (lf 12819341473) (lf 12819341473)) (node (lf 107598678076773038304280612) (lf 6936768493214165762080) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359063)) (node (node (lf 188431) (lf 125358016593996) (lf 188431) (lf 188431)) (node (lf 15638012101) (lf 6936768482219049484300) (lf 15638012101) (lf 15638012101)) (node (lf 7584194637) (lf 990899682509619256) (lf 7584194637) (lf 7584194637)) (lf 425989)) (node (node (lf 12550758563) (lf 1022420478901846028) (lf 12550758563) (lf 12550758563)) (node (lf 123709085573321) (lf 8191147080333092323342) (lf 123709085573321) (lf 123709085573321)) (lf 1859795) (lf 139646433132549))) (node (node (node (lf 1646727) (lf 8855446056262632734764) (lf 1646727) (lf 1646727)) (node (lf 101717107957911) (lf 1130506871569350692) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825364418639) (lf 6125039690877872898070) (lf 69825364418639) (lf 69825364418639)) (lf 3277079)) (node (node (lf 118207768879251) (lf 138550679928886) (lf 118207768879251) (lf 118207768879251)) (node (lf 14161584323) (lf 1022439175700070488) (lf 14161584323) (lf 14161584323)) (node (lf 128108608413863) (lf 7305766425083811184672) (lf 128108608413863) (lf 128108608413863)) (lf 3539301)) (node (node (lf 11208532131) (lf 8855464089352839921742) (lf 11208532131) (lf 11208532131)) (node (lf 121510062301387) (lf 7969849200743446724620) (lf 121510062301387) (lf 121510062301387)) (node (lf 16980484269) (lf 990906279847919676) (lf 16980484269) (lf 16980484269)) (lf 113262180999246)) (node (node (lf 6936768500368374268044) (lf 1130491476929937422) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8855446076609772716176) (lf 990910674807488526) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 8523800631) (lf 15301927012)))) (node (node (node (node (lf 1204357) (lf 1135032459349426276) (lf 1204357) (lf 1204357)) (node (lf 1071961176731369638) (lf 855765299705135124) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 103367511432038939215151126) (lf 990879888884105236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 135256306680024)) (node (node (lf 774698310208405636) (lf 131953878499380) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1515689) (lf 138003474677808) (lf 1515689) (lf 1515689)) (node (lf 6510288929) (lf 6936804516513626652694) (lf 6510288929) (lf 6510288929)) (lf 3506485)) (node (node (lf 14563877015) (lf 138550948364372) (lf 14563877015) (lf 14563877015)) (node (lf 98531217821735768159698950) (lf 7969660049559096819724) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175145129) (lf 7010609514903689986084) (lf 16175145129) (lf 16175145129)) (lf 3375485)) (node (node (lf 15503532199) (lf 139653278580836) (lf 15503532199) (lf 15503532199)) (node (lf 44535523106831) (lf 7969660050658608447502) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584161841) (lf 999920077514719312) (lf 7584161841) (lf 7584161841)) (lf 13690830853))) (node (node (node (lf 565253) (lf 837769597792206892) (lf 565253) (lf 565253)) (node (lf 11879686289) (lf 1022425977131155478) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061571222) (lf 990888684977258516) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1139548161054572732)) (node (node (lf 3288604689) (lf 17046683700) (lf 3288604689) (lf 3288604689)) (node (lf 1564735) (lf 1130522266342981692) (lf 1564735) (lf 1564735)) (node (lf 1013431976714698912) (lf 990906277297782806) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3440973)) (node (node (lf 4093911053) (lf 1080989267377651812) (lf 4093911053) (lf 4093911053)) (node (lf 5436416069) (lf 7231844329804901122060) (lf 5436416069) (lf 5436416069)) (node (lf 2056431) (lf 8191210149419573297200) (lf 2056431) (lf 2056431)) (lf 102266125197356)) (node (node (lf 15637749927) (lf 9372081028500401651824) (lf 15637749927) (lf 15637749927)) (node (lf 8781650092566125297806) (lf 6936696425724523053070) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2023669) (lf 1144027564110495822))) (node (node (node (lf 335877) (lf 113261241024556) (lf 335877) (lf 335877)) (node (lf 93091568025198314593337364) (lf 1022424878290599968) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138553499295948) (lf 8191210134026410508308) (lf 138553499295948) (lf 138553499295948)) (lf 3162371)) (node (node (lf 12013723795) (lf 1080966177365033014) (lf 12013723795) (lf 12013723795)) (node (lf 12685090993) (lf 1022439174357893188) (lf 12685090993) (lf 12685090993)) (node (lf 134705812644037) (lf 8560081971703559094304) (lf 134705812644037) (lf 134705812644037)) (lf 3178841)) (node (node (lf 778255) (lf 9371954907919625748556) (lf 778255) (lf 778255)) (node (lf 5302231115) (lf 8191147079233580695564) (lf 5302231115) (lf 5302231115)) (node (lf 7315693613) (lf 990910677626060856) (lf 7315693613) (lf 7315693613)) (lf 131948911951877)) (node (node (lf 26941055082509) (lf 1022424876948422668) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556937) (lf 7674692289463813898254) (lf 123709085556937) (lf 123709085556937)) (lf 8389566565) (lf 14362402902))) (node (node (node (lf 1646725) (lf 9371972904725949218860) (lf 1646725) (lf 1646725)) (node (lf 105015642841239) (lf 1022431475628900388) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025162959) (lf 7010483406417541988374) (lf 123710025162959) (lf 123710025162959)) (lf 3490077)) (node (node (lf 7896026202252887867526) (lf 8486529194683838267446) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1613893) (lf 5534662810227242549260) (lf 1613893) (lf 1613893)) (node (lf 9076843046387410583718) (lf 8191210140623480274976) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457383)) (node (node (lf 55528894308389) (lf 17046683732) (lf 55528894308389) (lf 55528894308389)) (node (lf 130306155323589) (lf 990899679556829196) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523751535) (lf 999920076172542012) (lf 8523751535) (lf 8523751535)) (lf 1523717)) (node (node (lf 8707709974640019669132) (lf 1022418280012775438) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 5903633724897170210836) (lf 14430134419) (lf 14430134419)) (lf 2089207) (lf 16107217008)))) (node (node (node (node (lf 1335431) (lf 1144040758250029158) (lf 1335431) (lf 1335431)) (node (lf 1071961176328683662) (lf 936830092997951508) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 119311441748119) (lf 6936714443421567451156) (lf 119311441748119) (lf 119311441748119)) (lf 135255501242552)) (node (node (lf 1171471) (lf 1008918473160097844) (lf 1171471) (lf 1171471)) (node (lf 1126004373065261226) (lf 1130506872911527992) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 123710025212113) (lf 7231970436092025864214) (lf 123710025212113) (lf 123710025212113)) (lf 3227961)) (node (node (lf 12416458905) (lf 1080981570796257366) (lf 12416458905) (lf 12416458905)) (node (lf 127007486173379) (lf 6051207673089068548108) (lf 127007486173379) (lf 127007486173379)) (node (lf 893003) (lf 8191237164420267802660) (lf 893003) (lf 893003)) (lf 3473789)) (node (node (lf 1384489) (lf 138554572243056) (lf 1384489) (lf 1384489)) (node (lf 122609573945547) (lf 6124994650483552600078) (lf 122609573945547) (lf 122609573945547)) (lf 132507057856721) (lf 1135019264605519877))) (node (node (node (lf 1613957) (lf 918836590108311596) (lf 1613957) (lf 1613957)) (node (lf 1466419) (lf 138003474464790) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 7010591491709087449108) (lf 1777753) (lf 1777753)) (lf 115457101795695841518534718)) (node (node (lf 10805715087) (lf 1144037459110920244) (lf 10805715087) (lf 10805715087)) (node (lf 17114325179) (lf 1022424880303865918) (lf 17114325179) (lf 17114325179)) (node (lf 843875) (lf 6789140497428692369440) (lf 843875) (lf 843875)) (lf 3260753)) (node (node (lf 270351) (lf 1144046259230720112) (lf 270351) (lf 270351)) (node (lf 7047094345) (lf 8191075021639542636556) (lf 7047094345) (lf 7047094345)) (node (lf 1859755) (lf 990906279042613296) (lf 1859755) (lf 1859755)) (lf 11543085063)) (node (node (lf 12416589993) (lf 1130484879725854732) (lf 12416589993) (lf 12416589993)) (node (lf 62127843434573) (lf 7674566188674247294990) (lf 62127843434573) (lf 62127843434573)) (lf 2007219) (lf 688133))) (node (node (node (lf 598033) (lf 1144008871808499756) (lf 598033) (lf 598033)) (node (lf 1499191) (lf 124809335013408) (lf 1499191) (lf 1499191)) (node (lf 138553499295948) (lf 990900779605344276) (lf 138553499295948) (lf 138553499295948)) (lf 3178761)) (node (node (lf 5704687637) (lf 8412634131997808754742) (lf 5704687637) (lf 5704687637)) (node (lf 104466222612656) (lf 124809335324742) (lf 104466222612656) (lf 104466222612656)) (node (lf 9003074083391570215076) (lf 7010609512704666730528) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342681)) (node (node (lf 6375858191) (lf 1080977167783460942) (lf 6375858191) (lf 6375858191)) (node (lf 13893197963) (lf 990893082486964236) (lf 13893197963) (lf 13893197963)) (node (lf 16175177957) (lf 8191210156016643063868) (lf 16175177957) (lf 16175177957)) (lf 139646903238708)) (node (node (lf 90673421238059478307602444) (lf 1022435872064864268) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 132505178579089) (lf 7969849201842958352398) (lf 132505178579089) (lf 132505178579089)) (lf 7852564533) (lf 1080981567373705302))) (node (node (node (lf 1384601) (lf 9372026947921477763116) (lf 1384601) (lf 1384601)) (node (lf 9076626847213796245654) (lf 138003474579492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1144037465621446862) (lf 7969714098252183502870) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3211559)) (node (node (lf 1677910037) (lf 963882482926272588) (lf 1677910037) (lf 1677910037)) (node (lf 97926681079912863791333380) (lf 7674485122781442850828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454227529) (lf 8191246169420499304480) (lf 62129454227529) (lf 62129454227529)) (lf 3285391)) (node (node (lf 88255274414894044227608580) (lf 1135039055815114836) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 130306155323533) (lf 8191291194421656813580) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194343) (lf 990910678028714046) (lf 16175194343) (lf 16175194343)) (lf 123157785665632)) (node (node (lf 12819243175) (lf 1022435872199081998) (lf 12819243175) (lf 12819243175)) (node (lf 12544308436063486623764) (lf 7010438369321756573716) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 17114783975) (lf 17046683653)))) (node (node (node (node (lf 1597579) (lf 1144052852273938437) (lf 1597579) (lf 1597579)) (node (lf 11216124826914660876304) (lf 999880487781253140) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804250415303) (lf 8191093040436098662420) (lf 135804250415303) (lf 135804250415303)) (lf 1040507)) (node (node (lf 1187857) (lf 1080977167783411764) (lf 1187857) (lf 1187857)) (node (lf 4094074925) (lf 1130525564609478712) (lf 4094074925) (lf 4094074925)) (node (lf 123710025113761) (lf 990895282181341206) (lf 123710025113761) (lf 123710025113761)) (lf 3547567)) (node (node (lf 270357) (lf 15436562534) (lf 270357) (lf 270357)) (node (lf 8486430125394151096454) (lf 7674521151578461880332) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 614443) (lf 990888686185218086) (lf 614443) (lf 614443)) (lf 3408255)) (node (node (lf 7046766631) (lf 9298185957018279116896) (lf 7046766631) (lf 7046766631)) (node (lf 114912858267791) (lf 7231799294908138962958) (lf 114912858267791) (lf 114912858267791)) (lf 1085498367919587504) (lf 963883575726948357))) (node (node (node (lf 581639) (lf 1008908582655885356) (lf 581639) (lf 581639)) (node (lf 12550824099) (lf 1130493677161185312) (lf 12550824099) (lf 12550824099)) (node (lf 15101272279) (lf 7231970434992514236436) (lf 15101272279) (lf 15101272279)) (lf 1148555360443547838)) (node (node (lf 11879456909) (lf 1144040757645852724) (lf 11879456909) (lf 11879456909)) (node (lf 17114325179) (lf 1022439173955239998) (lf 17114325179) (lf 17114325179)) (node (lf 1859747) (lf 6936723457217891975200) (lf 1859747) (lf 1859747)) (lf 3391829)) (node (node (lf 4228128791) (lf 1135019264605585484) (lf 4228128791) (lf 4228128791)) (node (lf 14564270279) (lf 990882087370522636) (lf 14564270279) (lf 14564270279)) (node (lf 9224444023323630321834) (lf 7010609525898806263864) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 1144008872278605868)) (node (node (lf 12550774955) (lf 1022407284762116108) (lf 12550774955) (lf 12550774955)) (node (lf 101553901350691461164236816) (lf 6789140487533087719438) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2023603) (lf 131948912214021))) (node (node (node (lf 1106053) (lf 126455380754476) (lf 1106053) (lf 1106053)) (node (lf 34638307680295) (lf 1044959918857977888) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510338135) (lf 990910675210141716) (lf 6510338135) (lf 6510338135)) (lf 3293449)) (node (node (lf 10201768068) (lf 1008906378532257846) (lf 10201768068) (lf 10201768068)) (node (lf 103366442483872) (lf 1022439175163199568) (lf 103366442483872) (lf 103366442483872)) (node (lf 108203214782563847118798886) (lf 990895282852429856) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375461)) (node (node (lf 15100813465) (lf 131955220676686) (lf 15100813465) (lf 15100813465)) (node (lf 12248998395249496195084) (lf 7969840193544191967244) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16980484325) (lf 7969885255928744820796) (lf 16980484325) (lf 16980484325)) (lf 1080963973643681797)) (node (node (lf 97318390243469) (lf 1022398488803180558) (lf 97318390243469) (lf 97318390243469)) (node (lf 8265082710607389065360) (lf 990900779202691086) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16980549861) (lf 15033475168))) (node (node (node (lf 11476770955) (lf 1026920777309929524) (lf 11476770955) (lf 11476770955)) (node (lf 31339772813337) (lf 1022425978204897318) (lf 31339772813337) (lf 31339772813337)) (node (lf 1144037465621446862) (lf 6936714444521079078934) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3457325)) (node (node (lf 3825410069) (lf 1080976073238118476) (lf 3825410069) (lf 3825410069)) (node (lf 1026930679425286276) (lf 5903624713299868942348) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257865) (lf 8560226086891635212320) (lf 15638257865) (lf 15638257865)) (lf 3424627)) (node (node (lf 1026915284114751620) (lf 139652339056726) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854109071898132676) (lf 999920072951316492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718439) (lf 990906280384790596) (lf 17114718439) (lf 17114718439)) (lf 138550948364293)) (node (node (lf 16040583345) (lf 1130525561790906382) (lf 16040583345) (lf 16040583345)) (node (lf 48934106587207) (lf 6125039689778361270292) (lf 48934106587207) (lf 48934106587207)) (lf 16577781943) (lf 1026943869403299936))))) (node (node (node (node (node (lf 548899) (lf 1035953267547095140) (lf 548899) (lf 548899)) (node (lf 12819161231) (lf 1022413882368851988) (lf 12819161231) (lf 12819161231)) (node (lf 52232641470535) (lf 7231844334202947633172) (lf 52232641470535) (lf 52232641470535)) (lf 16443580633)) (node (node (lf 5167521805) (lf 1523764) (lf 5167521805) (lf 5167521805)) (node (lf 1515703) (lf 1022424879364341808) (lf 1515703) (lf 1515703)) (node (lf 6510338129) (lf 7010555464011580047382) (lf 6510338129) (lf 6510338129)) (lf 3375413)) (node (node (lf 10268893333) (lf 123157785346132) (lf 10268893333) (lf 10268893333)) (node (lf 98530627489893313900199942) (lf 7010429357724455305228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241481) (lf 6789149506826970382372) (lf 15638241481) (lf 15638241481)) (lf 3449251)) (node (node (lf 10847144904496058220550) (lf 139653010145376) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8707854109071898083468) (lf 6789068429939049660430) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958095) (lf 999920076843630662) (lf 1958095) (lf 1958095)) (lf 927853682484691020))) (node (node (node (lf 106501) (lf 1008900880973856812) (lf 106501) (lf 106501)) (node (lf 1450129) (lf 1130506870629826582) (lf 1450129) (lf 1450129)) (node (lf 135804653068439) (lf 6936768486617095995412) (lf 135804653068439) (lf 135804653068439)) (lf 14020088513050675347516)) (node (node (lf 2214731789) (lf 15301640244) (lf 2214731789) (lf 2214731789)) (node (lf 16980091067) (lf 1022431477239513148) (lf 16980091067) (lf 16980091067)) (node (lf 1013431976714764496) (lf 990896381692985366) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3260743)) (node (node (lf 499725) (lf 1080987068354396256) (lf 499725) (lf 499725)) (node (lf 5436416071) (lf 6493974566855176880140) (lf 5436416071) (lf 5436416071)) (node (lf 1941707) (lf 990895283926171696) (lf 1941707) (lf 1941707)) (lf 138547525812229)) (node (node (lf 11342766245) (lf 9372026978707803340900) (lf 11342766245) (lf 11342766245)) (node (lf 8781650092566125297862) (lf 8191029986742780477454) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 974931) (lf 1008919575289135182))) (node (node (node (lf 598023) (lf 112161729380396) (lf 598023) (lf 598023)) (node (lf 31339638464533) (lf 1130506871300915232) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272217) (lf 7674701299961603538964) (lf 15101272217) (lf 15101272217)) (lf 8523751521)) (node (node (lf 10134659219) (lf 102266795884598) (lf 10134659219) (lf 10134659219)) (node (lf 12819308721) (lf 1022435875822960708) (lf 12819308721) (lf 12819308721)) (node (lf 107598382910851810972958756) (lf 7010555469509138186272) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3424599)) (node (node (lf 516119) (lf 131955086458956) (lf 516119) (lf 516119)) (node (lf 14564335817) (lf 7010555458514021908492) (lf 14564335817) (lf 14564335817)) (node (lf 7584194605) (lf 7674737348549831868472) (lf 7584194605) (lf 7584194605)) (lf 1089588)) (node (node (lf 12550758539) (lf 1130506869958737932) (lf 12550758539) (lf 12550758539)) (node (lf 132506252353743) (lf 6936804512115580141582) (lf 132506252353743) (lf 132506252353743)) (lf 1859763) (lf 139647037456468))) (node (node (node (lf 1187973) (lf 9298167914032467279916) (lf 1187973) (lf 1187973)) (node (lf 105015777091751) (lf 1022424878559035428) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376054863) (lf 6493974572352735019030) (lf 6376054863) (lf 6376054863)) (lf 3293463)) (node (node (lf 118209782161559) (lf 139650191573046) (lf 118209782161559) (lf 118209782161559)) (node (lf 13624729795) (lf 124809469722718) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 7674701306558673305632) (lf 135805189808295) (lf 135805189808295)) (lf 3359079)) (node (node (lf 12013838499) (lf 15033172052) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082829) (lf 990896381021896716) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906480301) (lf 8191291220809935880252) (lf 15906480301) (lf 15906480301)) (lf 12482936837)) (node (node (lf 8707709976289488486564) (lf 1022407284896333838) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728595) (lf 8191327224318187470862) (lf 1728595) (lf 1728595)) (lf 7986798679) (lf 15435874309)))) (node (node (node (node (lf 1335429) (lf 1144039658604183652) (lf 1335429) (lf 1335429)) (node (lf 1071953479747289230) (lf 1022421578950361108) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 103367511432038939215052822) (lf 8191075026037589147668) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 135256306679992)) (node (node (lf 918813498284261508) (lf 138550948364340) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1515673) (lf 1022439173015715888) (lf 1515673) (lf 1515673)) (node (lf 6510223393) (lf 7010591492808599076886) (lf 6510223393) (lf 6510223393)) (lf 3522869)) (node (node (lf 10805780629) (lf 139650460008532) (lf 10805780629) (lf 10805780629)) (node (lf 118211393167559) (lf 990873291277369356) (lf 118211393167559) (lf 118211393167559)) (node (lf 8855486620552901755048) (lf 8191201135623248773156) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3391869)) (node (node (lf 15503515811) (lf 131956831289446) (lf 15503515811) (lf 15503515811)) (node (lf 52232238784527) (lf 990873291411587086) (lf 52232238784527) (lf 52232238784527)) (node (lf 62129454063665) (lf 1044956073788506192) (lf 62129454063665) (lf 62129454063665)) (lf 13691297868))) (node (node (node (lf 1155205) (lf 819749695819005996) (lf 1155205) (lf 1155205)) (node (lf 16174686381) (lf 1022431474689376278) (lf 16174686381) (lf 16174686381)) (node (lf 9076770979996205891734) (lf 8191147083631627206676) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1139548160517701820)) (node (node (lf 5436088337) (lf 1026943867054456884) (lf 5436088337) (lf 5436088337)) (node (lf 8523341879) (lf 138003474776124) (lf 8523341879) (lf 8523341879)) (node (lf 1013431976446263456) (lf 8191291199919214952470) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3457357)) (node (node (lf 4093812749) (lf 1135032462906196068) (lf 4093812749) (lf 4093812749)) (node (lf 5973286981) (lf 7674566187574735667212) (lf 5973286981) (lf 5973286981)) (node (lf 1958091) (lf 7674728336952530599984) (lf 1958091) (lf 1958091)) (lf 94566926155820)) (node (node (lf 11879653541) (lf 124807858315334) (lf 11879653541) (lf 11879653541)) (node (lf 8781650092566125265038) (lf 7010483402019495477262) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2056437) (lf 117653516222469))) (node (node (node (lf 598021) (lf 8855364991469339918380) (lf 598021) (lf 598021)) (node (lf 93091568007182266614972436) (lf 1022425977802244128) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15034196172) (lf 990899680093700116) (lf 15034196172) (lf 15034196172)) (lf 3416479)) (node (node (lf 14161207443) (lf 1144016572148334646) (lf 14161207443) (lf 14161207443)) (node (lf 12685090977) (lf 1044959921273897028) (lf 12685090977) (lf 12685090977)) (node (lf 128108474179749) (lf 6936804522011184791584) (lf 128108474179749) (lf 128108474179749)) (lf 3227993)) (node (node (lf 778303) (lf 9298185946023162839116) (lf 778303) (lf 778303)) (node (lf 13893214411) (lf 8560081960708442816524) (lf 13893214411) (lf 13893214411)) (node (lf 8389501005) (lf 999920075904106552) (lf 8389501005) (lf 8389501005)) (lf 138546787024901)) (node (node (lf 33538124849165) (lf 1130511268005314572) (lf 33538124849165) (lf 33538124849165)) (node (lf 132505178579145) (lf 990895281644470286) (lf 132505178579145) (lf 132505178579145)) (lf 8389566549) (lf 1008923973335646294))) (node (node (node (lf 1253521) (lf 8855473077860397006892) (lf 1253521) (lf 1253521)) (node (lf 7010591510958326464662) (lf 1022435873675477028) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202833862871) (lf 7231844335302459260950) (lf 140202833862871) (lf 140202833862871)) (lf 3178789)) (node (node (lf 963870386017198214) (lf 9298239977124063477814) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 55531042054213) (lf 6493893502061884063756) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 8560145022098342395936) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506535)) (node (node (lf 55528894341157) (lf 1080987063388209236) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724033677) (lf 8191237151226128269324) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735143) (lf 8191237178713918963774) (lf 8523735143) (lf 8523735143)) (lf 1523845)) (node (node (lf 8707709976289488437388) (lf 1022424877082640398) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933972254741) (lf 6124994653782087483412) (lf 48933972254741) (lf 48933972254741)) (lf 2023655) (lf 16107233392)))) (node (node (node (node (lf 1597575) (lf 1135039055815114757) (lf 1597575) (lf 1597575)) (node (lf 1450033) (lf 1022431474555158548) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 7010501419716539875348) (lf 122610110881991) (lf 122610110881991)) (lf 134155989614776)) (node (node (lf 13892722831) (lf 1080976068271767604) (lf 13892722831) (lf 13892722831)) (node (lf 1126003273486450858) (lf 1022424879901212728) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123710025212065) (lf 7305757412386998288406) (lf 123710025212065) (lf 123710025212065)) (lf 3277113)) (node (node (lf 14563942553) (lf 1144031965579558998) (lf 14563942553) (lf 14563942553)) (node (lf 127008023044291) (lf 6124994649384040972300) (lf 127008023044291) (lf 127008023044291)) (node (lf 892971) (lf 7674737337554715590692) (lf 892971) (lf 892971)) (lf 3506557)) (node (node (lf 2751782949) (lf 139654083887216) (lf 2751782949) (lf 2751782949)) (node (lf 114912858300559) (lf 6493929531958414721038) (lf 114912858300559) (lf 114912858300559)) (lf 132507057660081) (lf 1135019264605519879))) (node (node (node (lf 122887) (lf 102266124795948) (lf 122887) (lf 122887)) (node (lf 3691421747) (lf 1022439171270885398) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 7674674278363839266836) (lf 53332287348821) (lf 53332287348821)) (lf 140203773386943)) (node (node (lf 11879456911) (lf 1135032458745249844) (lf 11879456911) (lf 11879456911)) (node (lf 1564855) (lf 1022431477373730878) (lf 1564855) (lf 1564855)) (node (lf 1876195) (lf 6936714450018637217824) (lf 1876195) (lf 1876195)) (lf 3293521)) (node (node (lf 516129) (lf 1144052856300486780) (lf 516129) (lf 516129)) (node (lf 7047159881) (lf 6936714439023520940044) (lf 7047159881) (lf 7047159881)) (node (lf 2056395) (lf 990910677089189936) (lf 2056395) (lf 2056395)) (lf 1008900883457245228)) (node (node (lf 15637815465) (lf 1022399588180606988) (lf 15637815465) (lf 15637815465)) (node (lf 62128917192781) (lf 7969714093854136991758) (lf 62128917192781) (lf 62128917192781)) (lf 2056439) (lf 1106004))) (node (node (node (lf 598041) (lf 117659287601196) (lf 598041) (lf 598041)) (node (lf 34638441930791) (lf 138003474546720) (lf 34638441930791) (lf 34638441930791)) (node (lf 1826911) (lf 990906277163565076) (lf 1826911) (lf 1826911)) (lf 3211529)) (node (node (lf 83572884127876) (lf 8486421108292781178934) (lf 83572884127876) (lf 83572884127876)) (node (lf 104466222612640) (lf 1022439174492110918) (lf 104466222612640) (lf 104466222612640)) (node (lf 1892455) (lf 7231970441589584003104) (lf 1892455) (lf 1892455)) (lf 3318163)) (node (node (lf 1318945) (lf 117661569302606) (lf 1318945) (lf 1318945)) (node (lf 1679437) (lf 7010609501709550452748) (lf 1679437) (lf 1679437)) (node (lf 16980517101) (lf 7969876248729490063420) (lf 16980517101) (lf 16980517101)) (lf 102266796286006)) (node (node (lf 97318390292621) (lf 124809334849548) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353737) (lf 990896381156114446) (lf 132506252353737) (lf 132506252353737)) (lf 7852433461) (lf 1135024762163740677))) (node (node (node (lf 1646745) (lf 9372080991117006307372) (lf 1646745) (lf 1646745)) (node (lf 9076653869361651826838) (lf 1044959919126413348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160269340878) (lf 990879889018322966) (lf 123160269340878) (lf 123160269340878)) (lf 3260711)) (node (node (lf 3825410071) (lf 13691732044) (lf 3825410071) (lf 3825410071)) (node (lf 97926681115941660810297348) (lf 990869992742436876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282128667113555558440) (lf 7969930276531855818784) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3482023)) (node (node (lf 774711505958748292) (lf 123159664394326) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 130306960629957) (lf 8560226075896518934540) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114734831) (lf 8191327250706466537534) (lf 17114734831) (lf 17114734831)) (lf 125356808904804)) (node (node (lf 11879637135) (lf 124809334865934) (lf 11879637135) (lf 11879637135)) (node (lf 12544308434414017740820) (lf 990874391325884436) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17114783959) (lf 17046741118)))) (node (node (node (node (lf 1335443) (lf 1144052852743716988) (lf 1335443) (lf 1335443)) (node (lf 1450157) (lf 1022439171136667668) (lf 1450157) (lf 1450157)) (node (lf 119311441649815) (lf 6789149498030877360148) (lf 119311441649815) (lf 119311441649815)) (lf 2072827)) (node (node (lf 1140973581) (lf 131948912214068) (lf 1140973581) (lf 1140973581)) (node (lf 68723570810925) (lf 1022421581634715708) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709890961617) (lf 8191201127926667378710) (lf 123709890961617) (lf 123709890961617)) (lf 3195205)) (node (node (lf 270349) (lf 16107651184) (lf 270349) (lf 270349)) (node (lf 8486466154191170060422) (lf 7969669056758351577100) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133264657432618) (lf 6936804525309719674918) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3441023)) (node (node (lf 3288670245) (lf 9371972933313251541088) (lf 3288670245) (lf 3288670245)) (node (lf 131406606508239) (lf 7305586271203111387150) (lf 131406606508239) (lf 131406606508239)) (lf 1085498367919390896) (lf 963883579015348302))) (node (node (node (lf 1171591) (lf 1026922981165400108) (lf 1171591) (lf 1171591)) (node (lf 12550824083) (lf 1022408385615937568) (lf 12550824083) (lf 12550824083)) (node (lf 123709622509721) (lf 7674692292762348781588) (lf 123709622509721) (lf 123709622509721)) (lf 1148555359906676926)) (node (node (lf 14026940557) (lf 1135039055815114804) (lf 14026940557) (lf 14026940557)) (node (lf 17114325175) (lf 1130525565012131902) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 7010510433512864399392) (lf 1876069) (lf 1876069)) (lf 3424597)) (node (node (lf 6375612439) (lf 1144026463994544204) (lf 6375612439) (lf 6375612439)) (node (lf 15638012103) (lf 8191093036038052151308) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 8191201146618365050936) (lf 1941613) (lf 1941613)) (lf 12483338292)) (node (node (lf 1400995) (lf 1022408384273760268) (lf 1400995) (lf 1400995)) (node (lf 123709085573325) (lf 6936768483318561112078) (lf 123709085573325) (lf 123709085573325)) (lf 2056419) (lf 131950321729620))) (node (node (node (lf 1187975) (lf 131952938975276) (lf 1187975) (lf 1187975)) (node (lf 30239992635415) (lf 1022408385884373028) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825498701903) (lf 8191327227616722354196) (lf 69825498701903) (lf 69825498701903)) (lf 3326217)) (node (node (lf 1237015) (lf 1026920777310175286) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 1044959922079203408) (lf 1597507) (lf 1597507)) (node (lf 108203214782563297027211302) (lf 8191201133424225517600) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3424613)) (node (node (lf 15100813457) (lf 138552290541646) (lf 15100813457) (lf 15100813457)) (node (lf 12249124497688531386380) (lf 990895281510252556) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906676941) (lf 990900782289698876) (lf 15906676941) (lf 15906676941)) (lf 1135007169977434117)) (node (node (lf 103915728511117) (lf 1022399588314824718) (lf 103915728511117) (lf 103915728511117)) (node (lf 8855378520966094717072) (lf 8191246159524894654478) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2023543) (lf 15033491552))) (node (node (node (lf 13624254603) (lf 1135007169977434164) (lf 13624254603) (lf 13624254603)) (node (lf 11511025036863824265240) (lf 1022431475763118118) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 139652943757518) (lf 8191093041535610290198) (lf 139652943757518) (lf 139652943757518)) (lf 3211569)) (node (node (lf 5972893717) (lf 1144026468021420108) (lf 5972893717) (lf 5972893717)) (node (lf 1026932878448541828) (lf 6124985642184786214924) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257833) (lf 990910676015448096) (lf 15638257833) (lf 15638257833)) (lf 3473779)) (node (node (lf 1026915284316102788) (lf 8412724221582542372950) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8117504253868195217548) (lf 1044956069225103372) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911055) (lf 999920076709412932) (lf 16040911055) (lf 16040911055)) (lf 138550948438140)) (node (node (lf 16040468623) (lf 1044959917650018318) (lf 16040468623) (lf 16040468623)) (node (lf 48934106587159) (lf 6493974571253223391252) (lf 48934106587159) (lf 48934106587159)) (lf 16577650871) (lf 1080987064931844192))))) (node (node (node (node (node (lf 1161964990027055108) (lf 1035953267681312868) (lf 1161964990027055108) (lf 1161964990027055108)) (node (lf 16040583311) (lf 1022420479438716948) (lf 16040583311) (lf 16040583311)) (node (lf 52232641372183) (lf 7674566191972782178324) (lf 52232641372183) (lf 52232641372183)) (lf 16443449529)) (node (node (lf 5167751181) (lf 123157785346100) (lf 5167751181) (lf 5167751181)) (node (lf 12416639145) (lf 1022431476434206768) (lf 12416639145) (lf 12416639145)) (node (lf 6510338081) (lf 990888685111476246) (lf 6510338081) (lf 6510338081)) (lf 3424565)) (node (node (lf 10805780631) (lf 125356808634452) (lf 10805780631) (lf 10805780631)) (node (lf 98531217785703672605851654) (lf 7231790286609372577804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241449) (lf 6936804524210208047140) (lf 15638241449) (lf 15638241449)) (lf 3187075)) (node (node (lf 88859811120682653817520134) (lf 131956697071716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695823) (lf 6936642382528994508814) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 990910679236673616) (lf 1974385) (lf 1974385)) (lf 112159112200268))) (node (node (node (lf 172037) (lf 1080958476085526572) (lf 172037) (lf 172037)) (node (lf 1974449) (lf 1130507970141470742) (lf 1974449) (lf 1974449)) (node (lf 9076798002144061571270) (lf 7010555462912068419604) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1139548161054703836)) (node (node (lf 3288473613) (lf 16107044916) (lf 3288473613) (lf 3288473613)) (node (lf 16980091053) (lf 1130517868296405052) (lf 16980091053) (lf 16980091053)) (node (lf 8302034753247350751392) (lf 8191210135125922136086) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3293511)) (node (node (lf 2214764557) (lf 1135030263882940512) (lf 2214764557) (lf 2214764557)) (node (lf 5973286983) (lf 6936696424625011425292) (lf 5973286983) (lf 5973286983)) (node (lf 1941675) (lf 8191201142220318539824) (lf 1941675) (lf 1941675)) (lf 139647037456389)) (node (node (lf 11879653543) (lf 9372081021903331885156) (lf 11879653543) (lf 11879653543)) (node (lf 8191291231262545068174) (lf 6493974567954688507918) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 679987) (lf 1080977167783411717))) (node (node (node (lf 139269) (lf 9298077842039919706156) (lf 139269) (lf 139269)) (node (lf 33538661720085) (lf 1022421579755667488) (lf 33538661720085) (lf 33538661720085)) (node (lf 1008925627905540248) (lf 7969849205141493235732) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 8389533793)) (node (node (lf 12013707411) (lf 12483739702) (lf 12013707411) (lf 12013707411)) (node (lf 12819308705) (lf 124809335308356) (lf 12819308705) (lf 12819308705)) (node (lf 107598678076771388835266596) (lf 7674638256163890004000) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473751)) (node (node (lf 778263) (lf 139651667968076) (lf 778263) (lf 778263)) (node (lf 15638077641) (lf 7674638245168773726220) (lf 15638077641) (lf 15638077641)) (node (lf 8389501029) (lf 990900782021263416) (lf 8389501029) (lf 8389501029)) (lf 123154228576308)) (node (node (lf 1417261) (lf 1022421578413490188) (lf 1417261) (lf 1417261)) (node (lf 123709085573265) (lf 7010591488410552565774) (lf 123709085573265) (lf 123709085573265)) (lf 1728691) (lf 14362001413))) (node (node (node (lf 1253509) (lf 9371954890327439704108) (lf 1253509) (lf 1253509)) (node (lf 101717107859607) (lf 1130511269615927332) (lf 101717107859607) (lf 101717107859607)) (node (lf 8523604055) (lf 6789122477532624715798) (lf 8523604055) (lf 8523604055)) (lf 3326231)) (node (node (lf 819738705199775878) (lf 9298167919530025418806) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 14161600707) (lf 138003609256030) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394310) (lf 7969849211738563002400) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408231)) (node (node (lf 12013854883) (lf 16107044948) (lf 12013854883) (lf 12013854883)) (node (lf 121509793849485) (lf 8191210129628363997196) (lf 121509793849485) (lf 121509793849485)) (node (lf 9298240007367613317292) (lf 990910677894496316) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 12483338324)) (node (node (lf 8707655931444491223180) (lf 1022408384407977998) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839167571) (lf 999920073085534222) (lf 5839167571) (lf 5839167571)) (lf 7986798647) (lf 15436144742)))) (node (node (node (node (lf 1138823) (lf 1144039658738401380) (lf 1138823) (lf 1138823)) (node (lf 1071961176731369614) (lf 1022424877485293588) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 103367511432038389123694614) (lf 6493992585651732906004) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 135256306548920)) (node (node (lf 7527046280383705464964) (lf 139650460008500) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9224227824150620029098) (lf 1130525564072607792) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12986944728738332016672) (lf 990893083158052886) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3424567)) (node (node (lf 12416393365) (lf 14362820694) (lf 12416393365) (lf 12416393365)) (node (lf 127007486189767) (lf 8191020978444014092300) (lf 127007486189767) (lf 127007486189767)) (node (lf 909421) (lf 990896382632509476) (lf 909421) (lf 909421)) (lf 3416479)) (node (node (lf 15503646887) (lf 138553901154406) (lf 15503646887) (lf 15503646887)) (node (lf 52232104501263) (lf 8191020979543525720078) (lf 52232104501263) (lf 52232104501263)) (node (lf 7583965233) (lf 999920078051590232) (lf 7583965233) (lf 7583965233)) (lf 13691314252))) (node (node (node (lf 1220741) (lf 100067101294636) (lf 1220741) (lf 1220741)) (node (lf 16174686377) (lf 1022435872735952918) (lf 16174686377) (lf 16174686377)) (node (lf 9076798002144061472918) (lf 8560081965106489327636) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8523800639)) (node (node (lf 5436219409) (lf 1080987063388209204) (lf 5436219409) (lf 5436219409)) (node (lf 12819325111) (lf 1130525564877914172) (lf 12819325111) (lf 12819325111)) (node (lf 1013430876934635680) (lf 999920073622405142) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3490125)) (node (node (lf 1279055281669701644) (lf 1144039662160953444) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 7047028805) (lf 7969714092754625363980) (lf 7047028805) (lf 7047028805)) (node (lf 1958059) (lf 990899681972748336) (lf 1958059) (lf 1958059)) (lf 11543085061)) (node (node (lf 12416524453) (lf 1022395190134030348) (lf 12416524453) (lf 12416524453)) (node (lf 8781650092016033906830) (lf 7231844330904412749838) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2007267) (lf 117656670355540))) (node (node (node (lf 204817) (lf 11543412780) (lf 204817) (lf 204817)) (node (lf 93091568025196665124454420) (lf 1022431475360464928) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16913268957) (lf 8191237155624174780436) (lf 16913268957) (lf 16913268957)) (lf 3449251)) (node (node (lf 945853788350218387) (lf 918834385179476022) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12685025441) (lf 1022431477910601798) (lf 12685025441) (lf 12685025441)) (node (lf 9003074085041039229124) (lf 7010591498306157215776) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277145)) (node (node (lf 4228046863) (lf 9371972922318135263308) (lf 4228046863) (lf 4228046863)) (node (lf 13758980291) (lf 6936804511016068513804) (lf 13758980291) (lf 13758980291)) (node (lf 8389500973) (lf 7231979464182001549372) (lf 8389500973) (lf 8389500973)) (lf 138547391594548)) (node (node (lf 90671650296583557193433100) (lf 1022425976460066828) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 132506252353741) (lf 8191201123528620867598) (lf 132506252353741) (lf 132506252353741)) (lf 8389566517) (lf 1026938371845161046))) (node (node (node (lf 1384593) (lf 9371981911925203976236) (lf 1384593) (lf 1384593)) (node (lf 9076653869361651925158) (lf 1130522264732368932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202833862863) (lf 7305631311597431685142) (lf 140202833862863) (lf 140202833862863)) (lf 3195173)) (node (node (lf 963870385950048390) (lf 9372080996614564446262) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 55531042086981) (lf 6936615359831718608908) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908841) (lf 990899680899006496) (lf 1908841) (lf 1908841)) (lf 3309929)) (node (node (lf 88253503491431971867082756) (lf 1135032458745249876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130306960662733) (lf 990900779068473356) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449927759) (lf 7969930293024530235454) (lf 7449927759) (lf 7449927759)) (lf 1523847)) (node (node (lf 11879669927) (lf 1022425976594284558) (lf 11879669927) (lf 11879669927)) (node (lf 12544308436063486623812) (lf 6789077440436839301140) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2023639) (lf 16912449541)))) (node (node (node (node (lf 1204363) (lf 1135039056553410672) (lf 1204363) (lf 1204363)) (node (lf 1369121227708629008) (lf 124809334915092) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 135804653084887) (lf 7231862348601457147924) (lf 135804653084887) (lf 135804653084887)) (lf 2056315)) (node (node (lf 13892706443) (lf 1135019264605519924) (lf 13892706443) (lf 13892706443)) (node (lf 1126004372998078634) (lf 1022431476971077688) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123710025179345) (lf 7674692293861860409366) (lf 123710025179345) (lf 123710025179345)) (lf 3309881)) (node (node (lf 14564139161) (lf 15033909344) (lf 14564139161) (lf 14564139161)) (node (lf 127008023109831) (lf 6936651388628737638412) (lf 127008023109831) (lf 127008023109831)) (node (lf 909411) (lf 990906278237306916) (lf 909411) (lf 909411)) (lf 3359103)) (node (node (lf 3288670247) (lf 139654889193596) (lf 3288670247) (lf 3288670247)) (node (lf 122609573945543) (lf 6936651389728249266190) (lf 122609573945543) (lf 122609573945543)) (lf 132506789224625) (lf 1144026464598868044))) (node (node (node (lf 188423) (lf 963872586382098476) (lf 188423) (lf 188423)) (node (lf 12550856883) (lf 1130525562327777302) (lf 12550856883) (lf 12550856883)) (node (lf 103971162662587912732344344) (lf 990893083023835156) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1148555360443678942)) (node (node (lf 14026940559) (lf 1144039658134208564) (lf 14026940559) (lf 14026940559)) (node (lf 17114325175) (lf 1022435875420307518) (lf 17114325175) (lf 17114325175)) (node (lf 1892579) (lf 7010501426313609642016) (lf 1892579) (lf 1892579)) (lf 3342673)) (node (node (lf 778273) (lf 8855365009061525962828) (lf 778273) (lf 778273)) (node (lf 13490512069) (lf 7010501415318493364236) (lf 13490512069) (lf 13490512069)) (node (lf 2056363) (lf 999920075367235632) (lf 2056363) (lf 2056363)) (lf 1135001672419213317)) (node (node (lf 15637881001) (lf 1130485979237498892) (lf 15637881001) (lf 15637881001)) (node (lf 101553310987325458780586000) (lf 990879888481452046) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2023651) (lf 123154228576340))) (node (node (node (lf 598057) (lf 123156845821996) (lf 598057) (lf 598057)) (node (lf 34638441930775) (lf 1022439171941974048) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332690001999) (lf 8191291198819703324692) (lf 53332690001999) (lf 53332690001999)) (lf 3227913)) (node (node (lf 83572884127876) (lf 9298077847537477845046) (lf 83572884127876) (lf 83572884127876)) (node (lf 104466222547104) (lf 1022435876628267088) (lf 104466222547104) (lf 104466222547104)) (node (lf 57731273252903) (lf 7674692299359418548256) (lf 57731273252903) (lf 57731273252903)) (lf 3490145)) (node (node (lf 794657) (lf 8855401038958056620110) (lf 794657) (lf 794657)) (node (lf 44535388872717) (lf 7231970430594467725324) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177933) (lf 990899682778054716) (lf 16175177933) (lf 16175177933)) (lf 100061195714565)) (node (node (lf 103915460059277) (lf 138003474382860) (lf 103915460059277) (lf 103915460059277)) (node (lf 132506252353681) (lf 8191210130727875624974) (lf 132506252353681) (lf 132506252353681)) (lf 2072821) (lf 1135024762902249558))) (node (node (node (lf 7379454317793767374980) (lf 102266795638836) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 9076653868811560468630) (lf 1022420480646676518) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139653010940118) (lf 8191075027137100775446) (lf 139653010940118) (lf 139653010940118)) (lf 3309863)) (node (node (lf 5972893719) (lf 1008918479200059468) (lf 5972893719) (lf 5972893719)) (node (lf 918844288368394372) (lf 8190993956846249820172) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257893) (lf 990906277968871456) (lf 15638257893) (lf 15638257893)) (lf 3359091)) (node (node (lf 8412490009117514285188) (lf 131955757547606) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 121509793800333) (lf 990910674673270796) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194319) (lf 999920076306759742) (lf 16175194319) (lf 16175194319)) (lf 125356808921188)) (node (node (lf 16040468647) (lf 138003474399246) (lf 16040468647) (lf 16040468647)) (node (lf 12544308436063486509076) (lf 8191029990041315360788) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 17114783927) (lf 17046757502)))) (node (node (node (node (lf 1597587) (lf 1144052852877934716) (lf 1597587) (lf 1597587)) (node (lf 11879686289) (lf 1022405086409916438) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415255) (lf 6936723450620822208532) (lf 135804250415255) (lf 135804250415255)) (lf 2089211)) (node (node (lf 2214731791) (lf 138546787287092) (lf 2214731791) (lf 2214731791)) (node (lf 8389107765) (lf 1022424880169648188) (lf 8389107765) (lf 8389107765)) (node (lf 123709890961569) (lf 8560136009401529499670) (lf 123709890961569) (lf 123709890961569)) (lf 3293509)) (node (node (lf 499745) (lf 16912957564) (lf 499745) (lf 499745)) (node (lf 8486466157489772093574) (lf 990874390789013516) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958125) (lf 7010609516003201613862) (lf 1958125) (lf 1958125)) (lf 3473791)) (node (node (lf 3825541157) (lf 9298240000213807661152) (lf 3825541157) (lf 3825541157)) (node (lf 122609573945487) (lf 7674521152677973508110) (lf 122609573945487) (lf 122609573945487)) (lf 1085498367650955440) (lf 13825064965))) (node (node (node (lf 1237127) (lf 1080966176693944364) (lf 1237127) (lf 1237127)) (node (lf 837769598262853778) (lf 1022413883174158368) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14564384969) (lf 7969840197942238478356) (lf 14564384969) (lf 14564384969)) (lf 9408965512754617893054)) (node (node (lf 11879587985) (lf 1144046255204073524) (lf 11879587985) (lf 11879587985)) (node (lf 12819341497) (lf 1044959920871243838) (lf 12819341497) (lf 12819341497)) (node (lf 57731139018789) (lf 990883188224344096) (lf 57731139018789) (lf 57731139018789)) (lf 3473749)) (node (node (lf 4228128783) (lf 8486466156383682871372) (lf 4228128783) (lf 4228128783)) (node (lf 14027399365) (lf 7010510422517748121612) (lf 14027399365) (lf 14027399365)) (node (lf 7584194661) (lf 990896383974686776) (lf 7584194661) (lf 7584194661)) (lf 5637570565)) (node (node (lf 1532075) (lf 1022413881831981068) (lf 1532075) (lf 1532075)) (node (lf 132505178595533) (lf 7010555459613533536270) (lf 132505178595533) (lf 132505178595533)) (lf 2056403) (lf 138546787287045))) (node (node (node (lf 1253511) (lf 138550008840236) (lf 1253511) (lf 1253511)) (node (lf 34638307581975) (lf 1022413883442593828) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338127) (lf 999920073488187412) (lf 6510338127) (lf 6510338127)) (lf 3162391)) (node (node (lf 5838921751) (lf 1144014369366638646) (lf 5838921751) (lf 5838921751)) (node (lf 4765294659) (lf 124809335472216) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777095) (lf 8560136014899087638560) (lf 131407277777095) (lf 131407277777095)) (lf 3457381)) (node (node (lf 123156108083344) (lf 139651802185806) (lf 123156108083344) (lf 123156108083344)) (node (lf 12249124496039062568972) (lf 8191201122429109239820) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906676909) (lf 8191246184813662093372) (lf 15906676909) (lf 15906676909)) (lf 1144014369970962486)) (node (node (lf 103915460010125) (lf 1130485979371716622) (lf 103915460010125) (lf 103915460010125)) (node (lf 8855446076609906966672) (lf 990906276760911886) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 8523800679) (lf 15301640197))) (node (node (node (lf 11476787339) (lf 112162668904500) (lf 11476787339) (lf 11476787339)) (node (lf 11511025036863824265240) (lf 138003474595878) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1843297) (lf 6936723451720333836310) (lf 1843297) (lf 1843297)) (lf 3244337)) (node (node (lf 3825475609) (lf 13825949774) (lf 3825475609) (lf 3825475609)) (node (lf 1026932878649892996) (lf 6493920523659648335884) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16175145189) (lf 8191327234213792120864) (lf 16175145189) (lf 16175145189)) (lf 3506547)) (node (node (lf 1368103) (lf 8486529212276024311894) (lf 1368103) (lf 1368103)) (node (lf 8707800064226900869260) (lf 5534689832924518449166) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958119) (lf 990906280519008326) (lf 1958119) (lf 1958119)) (lf 138550948454524)) (node (node (lf 12819194023) (lf 1022405086275698708) (lf 12819194023) (lf 12819194023)) (node (lf 52232775721031) (lf 6789122476433113088020) (lf 52232775721031) (lf 52232775721031)) (lf 16577798361) (lf 1135030260460388448))))))
set_option maxRecDepth 524288 in
private def p20436 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbb63bb868f125a28242cb82ed079211cc2da85ad1b56183a1e4ca090eee24b434782ed097a188406083d707a60bfc2258ae115922954245896505de23da176c2ed01820f5c05b83c907a6112c22b8ae713ee050452a44578c3e11e2176c6090b2e13e428585370a560bb45508e2085db161c22b844b097a0bfc239807701e2045408581110c3e17042da88d10c862b245198a8b1532295450c802b006e0684055869304e628dc46f82ed1bad23465648a8b1532295450c80ab11a21a4e0d082190cfe1c0c34982810506094c1228db714e523462e085b504e628dc46882ef11b528de53f8a3304b22a62239c5370a562a8222bc5370a560efc55080770882115c30f8473089e2b9a22bc61f08ae261422ec95908c625d222bc61f08b225ec22b895e88b3116422e89548d1f24b427c850b141214ac113859d0d1e16d42d6860f0a5614dc30f8aa11c4229bc2df8535056a28dc106819100420074714831b08f237847134a378b6a16b43078e210c3e161c05b820500ee03c42208115021611dc6f28a9b151e28dc52c8a81034202ac12c8e2b84320a046ffcdff0cfd37966f283bf0896260c2438a549c4f389c2188de49c5338841e48077088211dc18e83ae9c4f187c23c89fb028628da710c4451c3f0f5c03b4aa1807a01041064a6f8b6a16b430785370a560b6408a80c100ee00f4107468f925a182429582270b3a142c3bb84bd141214dc146868f14de36ac6e28aa094df14ac2ce8537017a07a40f382bf147708e4105468f947601dc060868e947718843bf468f897a05f403b83d70c422104310888d124e05b4537848b14750986130871d0e0a1a3a70dc5d30df71c1437d85a88d9b1c0c3664de58c3e265c4bc846312b936d62ef856d07560ea422a83010c66379426c4aab8bca102436384d8954f0454549c0bf00ed24b62958dec8eef28242de85b50a5616b4496877709fe166c2cc84cf0c1a13440d980c3006601dc00981b3045a05d23bbca090a56387c3bb81b30a16166a504c5b50a5616b42848599107b0d143054777844e387c4968db50a6e14ac310859d0b3613e4304898914121ddc05e81e9107a22223bbc7770eea36aa504c5370a562aac1428a93001a2824550c03d041928265558dab1ba200cc5048aa107da1ee2549c61f01820f5c5228e1b09162672531c0c100ed24b653184ff1259298e2da85ad0c16045c306492d9b6a14ac710859d125a0a342da85ad0c1e111408a8111045a187c549806700e618840be8a63107b0a7441e4a93916e190c4564a63952629145048aa714c6123412288ac925b18844964e21851a16d42d6860d0c1e165c08a82da9c37190c7104db59b6a386c70fc9890c3e387c4c54e258a56089c2ce4e1f8b5a16d430685090a16183c2958643044e167470f8e2107ae1f863f187e100ed388631089229c3f188422289228ff71ae41f947f98ff21fec03b4db59c3e142427c828d0a560afc16582850b3a38946da8e209c4b14dc29580b7041d388e33786549c4314ac29b820a9c3f14ac70ec2cb0b352036406880f00ed386e2da852b0b5a13fc2cd82cb0c19386605b80769c2f045c03b4e15844e0b62709c231045e01da708c2211c1f15e41074def8c3e160c6f74e0d8c3e17cc2bd86389bf737ec31c46c58e0a1b12375c6f50dd5382e18b84e689bb12cc26e4e09816a0262703c30309b138162aa86289c07188411b82af052d38061a180768cb3196402c4dff8e061a4a34bc6d50d2d37f62ab85989bf716ec14746f18af2167228ec6f10a391c362ba86368c9b19343864deb8c4206fc6f54df9837e14ea6facdf50d8937de038807502bd1b5e18b8d928ca3194436b442f8c420acc31e4429885e16e42144df58e0a1c721a9c35306a2008a6f9c4b70afa0c5c2fc84ec9be317d431b4def857618e26f6c2270b3537ae15882929bd308b42cd4de789e2136a6f2c6e90e391ab637a86ac8c5b112431645458a8a0ecc1a5808706b9378e0df820e9b9312d42af8dc88dd31c1437444dd86061372363c6eb0dea1b1a6f0c10b01cd377e1f384089bbb33140988c849bb715fc0c84dd98afe36da6ebc28100b21a5432cc6f30cb13756170831a847300c40d2816302f1022e01681dd0115031e06480c70b9101f603e81c10a750356017823901a9036e01780da9b2717ec6c94dd38b76171c21344178822105c2e44dd1805e043c03b4dcf82c605d2172c04305ca0d3418c4dcd99c60ca46764dcb8aba155c2864dc98c4206ec29d4dc7869a14ea6e2c041035201da6e1c339072e0f826e0c043067a01da67dc58b0b1e33ea6dfc1df1b7536f66dd808d0aca07926ddc02d011536e633e866f8e1219ba006c041001936de0d2804102c606426dac041035200360c8800d00ed1a8638386a09b67187c2f58db18b060ae431c4daf83760a52327c16d0536193a6d6c61d0ab6176c3144dab85160a3403b4d9b8c36178c15686328cf3031406c464f85de174404384b1098e1b7432786790d56366c28d835e87bf01b422343d987b201c41ef4da98c4206ec15182929b3715446cd4d998962174c2a58d989b4f034c1f94da58ac211326d1c4b5099d36862fe85c88c5b15843164d9f853605b40698c129b3b0d043054d9b810e07426ccc16d098d365e17083370bb20bea6cac7190e2d364e25b857f031e13b26c8c5f70c7d) (ReplayFast.packedGroup 6 0x18a26c8c581164535860d08dd699b306b40be4c6d8bae1832115c1b50a1908a6115822900ed2aae18d801f01cd2a2e32d868304350fae214842707d6039a540c1b514ff17642864a1185de1302504c0bf02bd1dde2f585810c6d0e9e29683a68ea70b8418e47198ba6282212ec4b304b91c3e30d8db48e1318846d7421f843e29fa32fc4b31555170632f85c08e0f0f5471047058062373a381c02d1b791c062f28e068dff187c6fd46f586c62a2a379c4b315011bbe2dc8a108dcb18843bb46dd89661c0a36cc2370ea5130625884c089b312cc26c4171805205c20b7c02902dd0bce01582f285e300ac17842f580560bd2070c03701c1061601c8184830f00e40c341838072060a0b9c02902e5062601c8188860f00ec183430980760c22182c03b06090c2e01d830a89b712cc26d46bb8e1e1aea32ec7190cb91b0e38c86e48d671c6436146758de619d2340c6f30d011a9637986b28d371bcc352468d8d361a32364c6d90d911b0636c86c08d5f1b64357466b8db219aa28ec6f50a391a1e38286868d7b1c1435e46d38e0a1b7234cc6990da51ade34c86b68d531a6435446d58daa1bba341c6d50d0519de36a86768d3b1c2434e40078e0e001a338c7070ce116a638085a88dfb1bfc2d446f78dfa16a232ec6f70b51016632e80588cb7196c02c46558caa0162329c65300b1193e2b484b31bcd18ce30d8632898712c426144c589621312263c4b1098d15462a8864e810300f40404bfb807e37824f1c61f13c51d1e30f8746971f00f47044771877e1dc202dc55700b50bb630e82ec96d706e47084b258c3a3812386c61f0e1910be2c1842e9647187c6f84b118082376a045c0bb01152b860218dd48c5b18743164ac98c3e36c20c8c04103210c76021831c8637010c18d431980860c6218fc043063d18ee30f863a8c73187c31c463d8c3e18f231bc61f0c6d18fe30f863e9537187c6c84177806205da14bc621052d18ae30e862a811b00b404642e989720ba206cc02f01b113b625b84ec8cf300bc33c40e9807e03a2075c03f01d503be01f80ee81db00fc0764099807a0262047c02d011d0246016809081af00bc06b40e7807e039a268c4b509a113ae25b84ea89d312dc27444e7896e139a0bac03102e905f6018817c82f300c40bc417b806205ea17cc03305f10bde01982f685fb00cc17e42fb80660bea17fc03305fd0a3e310828e8523188414842938c420a4a14ac6210529134e25a84d28c53187431446278c3a189a1cac03d0729299e30c8a66899f154c26742218ab20882325c0331b2d001e325800685cf0c7425c82e70b912a66588812117d52a4e1f483eb00452a3e5478cd709123362547c48d09163582545c39309260f6a540c56d09b50e5605b8395010129fe0dc80b7017a08346db81e694e716bc2db860a8103020404c4735896e063c39a4a6f8bb213fc3054a678c36265a519c5ef0aee12dc27c8e0a8c2b1854144c04308510a1e14482868f0317bc21585b10c1d18562f7842908560b9c18d46138c2616ac30a477996ca31240938ce888af110c22b47758216042430747718aee0d341d54763888210a2143c28700ed1d562f8850b050e183239ecbaf028631b238bc2ef0e2d1ce65c7812115ed1cae63a8143176d1c5e626812116d5016e2bb83bf0b390036035806900b600240328067044e15e42ce861709f2003439c8033099e1cac519877500ca01a4033861709f201ac02d8009044e15e42ce800d09de36cc2e584b10a9e1cf43bc87810ee21d540b6856d078a130c3b186db08d21c6438b8d9a946701ac034805b0012019403382270af2167430b84f9001a08845194a379b2a1b6a3b8c7710f011cae035806900b600240328067044e15e42ce861709f20034110872a94670a1415a8a32801b089c2bc81bf0562083c105800d050a0b640af83c5013128ce15482d28ee3190c3b84a2181f6375a508c5b10826183a504c4b10db61a14261824909de09e430649fb8b96151c312c6190c49278e2f5874693bf17ac6f7467b8dea19ea496cbfd02422c9240ec577078a0eb2408cb2302422fea39ac4f90bda1cd2405c577078a16723bec4f90ae6166a3a7c11b02422c9a39cc61709f220442778033099e202c2bc82210e72089c6d9881d13be1d3c2b685df0a9612c42e984c30db61c64372892d09b605fc10581bf0ef9277e0b6874e939b128c0af492d85621df246fc2490dbf1b7c37a8688844300b401882210372079a46dc52f0b39234623584ac8eef07c40fc82968ec315dc1e285988ea70a14157826e8e8f15d431c47358ae613a2394c5ef0876182a30bc5791bd914de14285f10c19133e25a85d909fe133a176c2ed005a00c449684ef0eee14dc712859703ce1ca41e787f10c3e1cd42a386168e5318843b087f109de188439487668c2f172c258861f0c2e1d1c14e816d0c4a1a4c261473b8dea1b7a39ac73b0c861cd23a3c7530c861d1a394c5cb0a8e00bc0168031006612c430b82ef098227345088a670dba1c143888625039a091c39447038ada136232bc7030cae016237cc0591c4605ba349c6dd0e0a1c42347c10900ed0bb61768e248cbf04cc4fd84230262277a225caa70896183a2e0ca5913c6108c0a18a2088e71c1c32f4457888a01da225c113152509762b785e71c0e1b9c12e870f0df216a21e4c4030f39)) (q (ReplayFast.packedGroup 6 0x23e1968ce1064e338c170833119ca0c8402ace8905ed001e0038ce7065a33841938ce305c20c8402a82f680af031c06c4055800e339c1968ce106623a2a003c0570642042c08b811118d6333c6018441011e001c672832506560ccc6718ce119da1d4c18984e309aa32f412c82fb097a133465b824502c205c40c386710cd9001e7188007021631ac0478e87022e01b41908e831d0233a2022c25902c2061a003c111021631ac0478e87070e300c08b8ccf00da01cc190831f19c60c8c6708e9105ee0bfc6d38021097a32dc12282dd008a001c2038ceb092e13fc1f140078d42001c26a830a808b2ca402b83210cda05cc67481cb093a33142cb83e2800f0154026804508e6001c070816104a6064465e4e91863e338c1918e8919c13a3e170875309ee0bea743cdcd063f0e5c743408f88820c847468ce5011e3384197832319da338c18f806d09f20f84718c49d19d1023e2208e8d19ca04446018117199e01b41908e311b9a3a3c1ee85870b2e369c6628cb7048a023a747c4411d163a3619083250656338c7188ce09d173394744c36919d13a1e1cd8ceb02a22eb2742c32119da3734197831105ee3382741c3e31b73165c16c408f86420bfc17b84bd003636e40e381cb011e2ca26dcc05300ae05cc6dc821a9d030dc41bb8ce50656338273ecceb093a0da4670832319c60e6c5d68e81021639f2740cbad19d60c842238e7f883a39f60a88c6a9cf7182416c4e7989920bea73bc4cb05f539d603c80b1013139c62e285b704e501ee03d80bd0119396e0d681788a2f0d4c28b4e038be209ba700c0331c01369e26682fe982f009c0158029182d2a4e549842a8ea70cdc3a9416f82c205ba6d0c1db02ed251631082371b4124de08880da909b06ec149470b822a111c038815e8e130a9449b81bb0b660a52097c087025d1b3611e8294886b10d46d346b181720242317c10701d914760df8e028a2f15f429d450f816202420e4c50f0a2e11244a28967092a36cc4ca82a51b5a261c0e4851d046e0abc72086b08a3b25dc15288e1055a037c1588e6f1cb6229c42e829b1921072628782a51b5a261c28b8449128a259c6d989950c3611ac4ad85710696072438f8709109907264a282a51b5a261c17785490ba212c439d86ad0a3a131c1af81c90e1224dc42e45178d9a143e4c98db3132a143c2278491092a145c389870b0dd6365473a89770bc239c42f8862e9ce318cc2b6898d0bda39c273ac46b0bfa256c2b88e750c5f18bc14286d90c2605fc0c784ef0de6263273ac6330bbe39c44c64e7382862eb2724c6870495379e069824a8e1325142d987090d63229c2a8885c8a2f264c35885169b4b0a842e68de6933306fc14b4863915e26640b6886285770aec7244963846e17224a9c5d7126f158c44dc2a70c5121a611b82af051d21361528dad0c5221a42b188e11cd221344a98963126e154444d489d8afa17e418b84e690d308dc15782908d9b0a946d286cc898705b42e984c28d9b175c31446b1846e0abc72085f1050a183c16a889d0bb20a6443443bb87761ac4366843890d321a43124e4185463902738c18f0db1392e14282d48dff0acc1528e4b0dfe18a2564c5f7159139b614285d70c1d38ee0dc820e9c7306e429d48698a8e153c4344517923a143e71c88e1085e26544b3844f08a217342f18619114e08d4287829f01a61a1c12781691cda1c2c6ca8e691b36256c28b856d069a0ef437d898d1c760f9c4bb4e6d9c5e398429e854710ba261c15181bb03d617641bb84d29c7715f471d4e618b9e153c7304e6780f2008a71cc9931cda36cc533844f092223844ca8977114e08d42e7850f1cce178c72f8e390bda2632287c7110e3a38bc2878d9a9cbf15b472f871d1b3510262ec8408913b173c2e6889c9cdb36cc227849111c211ac4ca899312b639a438e871b0d0e19347364e6f8562087416b4e399cbe1bec4c684b11c72261a736ce6d12cd38be2e78e2e9cdb17342f788a7046a0a7c06986250496151c13c89871cd717643074e698ae2366a71cc5d91c71399e1f389669ccb037c181840e9cc704140734e61853a189272fc4b30bce1bea72ec131026a328a72dc0ef01960a4272cc65d0e15395e11a888a9cab14e40f44e53821603b2728c931053e222a2d4c68d0b51393e1a684749c9b01bc039815e8dff147c29386fe9c9716ac2d986390a5e0a3a724c583037e1bfa413c827053e0a6c4384827917a0a844134dff9bfe086a723c06d07c5391608380e69c87161429d4e4183760a3a71fc07b1b7538f608980769c6b17b471a4e3b862e0e9271cc4f70c1538de2e482e305ed37d61588290881737d42054e3589ee38ce2bf84e689d705940ba44098bda13dc305860d08660a2c204830109ce13ac28f8b1102c61342718c2e10631375e2248dd69c5f0a7c3124e2d8ab6176c3134e2986760cf43054e278692183a6d3c3e71b4d38961e384ac9c47007c18d4e2182ba36aa708c1b70a19382e33b8182837b083c10881bd03213826341865a9c0f043c06b4e0582da1c626fdcdb308f137c606380d69bdf196c3418218942315245084de78a9e18926f2c0e11bc311cc3294ddb8bde01cc220861314fe183a6ebc5610c4d37561de834d0749373e2f586369b7b089411180769b6b160c5914db1857218f62c1863c9b5f17d45644d978ac2) (q (ReplayFast.packedGroup 6 0x327c1928c9706420e9c1b584c905fd0e9e0b88c950652327c19083a705fe132c64d862908a50e9e0b88c95064a3c2c64b4333818202dc6348133172d0b8606083e282e33c341708321192e0cc464c8333193e39dc1d381710066326c7438f0f1d1e0cc464c83210666327c1d38043082a3274788813718d13c465f88c7b093e182427f85070896322c6418245090a163c4574f0f866232645128a231be304446f8417185c23c3464b833302e2327a786ced91e170da464d4f09873e02dc1ed4f078aae14ea531c10714c53c162ab834d03a61dc21acc34b06b13c0e2eb8dd69cb338bc11a8e589e0316c42dc860e9dff10a42f786ef084d3bf625c84b70b8616dc2138efb86720c6a108c97b08ca257a104c2110a5e082277cc2b504e13bde2c283a89deb13e4309437d86fa0dea720c237055e39026c1c237055e360a354c53f0d513bce1138e0e9de316cc1384eef8aae06d42cb8e0106f5360e142827097cb2f946c4838b1b050df62b28dbb06f93bb632c86cf08710eb6122827f075a1a42705c09d1685199670586649dd705840c14ee984da0232773c3871ce9330e6618c249dcb0ce41cd83189d8b02f47624ee387360262770c121168507b61a48ede83c7078c29381ec870303841c083089dbf04542384edd867a0c72661c11b19853b6e05c8dba9db30b8419b82f69daf06dc03b4ed589c203a2058c079016202326c8c0c501d11d860db82da8013002400780768e0b0d140858419088d05c61a18170834b0694382430785be135c1834515816236ea238c02d017201da178c32305be0c14178869d0d450b8e2388d9083fb0b8c17e41f18aa61d820e9c1f103fa14ea0e7c1cf0a2a074a32dc49502bd108632d869704f90bee038806f05f600840bc40cd88420334074469b87460c621efc07107bd13460db81af09a1000e34d865900060c12769c11b023e2c0a44dc5630b5e226a768c11f15613b3e01f80411ce13b360fa8e029d97027c4f84ec19d822b341958adc82df091c0b741eb806200b40f54e5b896a12ec72d4ec9815e02844f84ec784b221e2762c37101193b0e015802914c93b06199832f15851be60b086f89d7f047c08d8a069d7b009c0158a0e9d6f3adc4e18127140d3ade0948eb69d77003c02e808c9d733aac0f24eb7825626c275ac11b14953ace08d8a4e9d63161c7084a1d87da2872757c4a10c4d283650683ed15653ab608680da9d5712d425d8e909d53005c0464ea7897e292a752c03b006e28aa751c01701ad3a6e2db85c3096e12e4216842b072e0c6a56bcad71d353a8625a84bb036205e274fc39f1ce93a7625a84b905f53a6e527848914a12b5e245848d15ad3a6612c8a1e9d2f043c06d4e95896a12dc03180610a1938260c8820a86cb02f41b242179c12085a548cadd0b1e2a42749c0bd07b520f62db85af068e20f2714c5b70b5e38a2329c6710ca53a460d78178946b2b54571840314693a3625a84b71d1701d4039850c9d13147c293820e9d0f0b8417d41a983520642272c4e309ca182a742c0bb1b753a0e59a812118250ace2f582b29d03167c73fc2d10c2539f66d580770a16184a2b9c57309f2166273dc5f104e11686709859f8b42147c2cf470189661c02592c5d7164939e608380e885670acc31c4e6d8bea18ea718c3170bf2109a4b1c5f112c537362af81e890d30a9443449638c42258a6e5c5f909cd2c8e2ba8b229b8f17c4736477788de1dda6cec2ff068636726d3c1b102f933b61a182fe952713dc30846a989e21302135c6a9021603a45fd841304d6199a4e6c50b001a01da354c0cb019a199a336c0c11399199e30285ff0b9117ee00e801701c62a4a063c0c708e5157607584e1819a032c2e4430b80f202c46dd808d1cea0d342c2830a870b147c296837e86fb0e14292837c86cf0de41b3853a899b08ec0e1829488e7043406b418589ae061220dc2fb05ee15746e343ad8ce2060a1d3c4e108360c721ccc5930b2214ea1c8c49d0b390e06354866686e70e9c1d6436586e20f8a18fc0bd07c10c4e0da86128617159471c42e58bf615fc0c784e884eb149429c81e484db0d941b9853a84d309d42dd826c811f03f402ac40301c1001e1908055198a09a40618ce5064a0cac6718ce105c20bdc02a8cc504d2030c67280b5175a0c94671808f19ce001c172849106150b96190808f19ce01546628269018633941958ce1066633b41928ce305c2001c73c80bb07020b9420a84aa800f01546628269018633941928ce3011e339c003832106261054223431380aa331413480c319ca02d45d6832519c6023c673830b99d60c2c73f8e8c861733ac02a8cc504d2030c672832b19c202d45d6833319da0c94671808f19ce0d341d584df1cfe1d4a134c055198a023c673800706420c2c670832f06460cac6768ce319ca06d42cb8dc1005a0c4c13483e11b860e641cd83911cfa0e0c2938dcb09c6084a134c30b04d23382189c30b19c20cbc6768055198a0cac6728597011e339c1908e3107c50c2e02a8cc5000e00cc1858ce5064a0ccc6718ced036a3702185cce9011e339c0038321093a0da417f844707c60f6c27f8e8485bb0db405e801b0119015619082dd19da3734199832f19ca3384170805485bb08540478e7b19cd09a60478ce7065638c467241878bb213420b9c26904c617220b8c4cd05f5) (ReplayFast.packedGroup 6 0x3efe7df8e269f8314a4290859c9f7f0ad470a431d896e12e420e831c9ce316dc2e2827103e639c2753cea714713a3e74789a690eb269c0b688749f7b12d425b88b709e222ea768c2991da13eee2db85c51df118960808eec87f72a94554861908fe290c05681010c4a3bb438883fb0df53ee61bf84509f6f12d425b807100de14327dac5b70b5e3eb2435c4b5096e21aa7d9c4b5097607640d6817690e705b44394fad8c1e0d241154e27856a3eb414285b70b8a389c1374fb18166083a713c5b7096a12dc2d781ab1c4d3ebe1a4850c9c4f389c2864fad850a3eae2db85af0c193ea615a82d89f4f3e9c246848b1b0d3e9e67e848919ed3e96293852f0b3538661a28e1886d7147c1b5463d8a12142c03b45f39b162f9c1c58d848af715ec2f9867488df11bc31e4fa381a62c0a53fca7f0c253e760bf86d892af119c23489569ba716ec6e94e63843a079a28dc2ef1f39074628d81d0818b03147314d519aa22d940968c489c5706847154d579aae31041f68d669f430d341de83a89f3f153c15086249f3b034c626463b88da18ea7cdc13317ad3e665b1848316cd3e3e7c7871e9f2f0ce418e45138bca13721b0c5df0c650d6e1b0851306b53e5639d84c29f27178423386328adf01f404544dd8ade1372127c5d501a6093a366c6cd01b115362a68e2e9657021c5958129160d117e22f895e9f2315dc1d24f8f8e7628427c6c4510949103e1f68c3884ef09dc2074f8b89e21c027c4ca110d2618927c3c02700560fda7c2c07500e614343094f838aa628927c0c43b0bde29ba7bfc6d314213df61d28f7b86760c72328c6510dc13b5e1a38ed69ef30d1c70846f9832a1be27bbc1d903493dd607680e70bde13827b9c5551ee3175c3134f6f8c0e104c2e44f6d847a0a5a124ce61053a05b412487109c8706fc72142f38aae3db211dc32f05e5070e0e1823a8bf7017c2fd4f5b8bc23d6a79bc5571e6d28462e88a108987152c2614e598b9e396246fc54b098605b446f4f6d879e1672777c5570b323bbc2ce4f6b87ce25ea79ac55b1e692c8e2368b22886317e42184f69803e035a6f4c5590af237a271cc61d1c713d9e23584a480f7156411681e3074e079403d8e769ecb161471d4f6388ce25e27aac3cf1ea93d862bc820c9ebf14e41064431862e10c26fec5771bf93d762aa86169eb715c423186329eb306e41064f578bf215fc2744f558aae1bc27a9c3cf0b3d0fbe25882ef07dd37360dd8dcc9c73161471c4dcb8afe372a41dc83b12453b660088ed89ea3032c07742498d0e092276cc05f01ad0c4618882e89c6738cc7174e498226057a719ce490e21368e6d18ed91c6516a625985a89e8b034c32e8f449e9f0ab44644f4d8aa6185a6fec3bf1bf93d2e10481ab03793d266db820a9e8f0f9c37d871c9e8b1a141254f43821a057a6cfc17b1b3d23de74b8ead05a91b7e0b684c30dbe093a41dc83b0aa223da7a0c22700b53cfe0b6829b18251bc611386f08ff719743fd4f3d8a5e07a23a3c0b3013117de2fb82b70e8d3cee233897492b3261423489589cd315e47344f39867a10a2782cf0500b53cde1df834d06fd38e62b1889b1c710bfe1a082fe9e6b00cc01884d299ab2c9c66b835719a93cce2e6861907ce1bea13bc0dd02fe09da179c4bf05e53cc6222843b01d52ade0908b30941b283455b486b90d613c44374f2f8bda139a796c5b30b761842795c14317cd19d6020804309d9198e33a86629e53009c01583f48df712cc37d4f2780da3aa21acc3b306b13c961f68cfc8983152c26043ef87de1b0437e4f23984a3c5c5814a9b85d60fd237dc5e50df50af62c182bd15350d2e1a5835e9e43309c0908b449e3f2edc63a81511a0132360988c8c9e3b30ac78dc12116912d4e668811d16a53c6603e808c9e2f02ec0484f158a3e14b41bd4f138bda13a2788c01f01b11ade02c86b7076d3c3e664811b18553c3661b812116a53c2e021831500453a3e27889a89a97042c0744d439a9630dc1f68d429d0f07a405882089ba7374c5fd84309a6b006c04c423b84760a5a697cd3518560fb46974e77845a15642ce4db588da36d2737c5eb0c7139a60dc85590a75397e043829b1669387e30984a30b3d385e1ea8e1e939b14244e64517896e145a387c4b30e1d000e01d80029bb7186c72f42e780860b9a2fdc0670bf5298e03a8dda80ab03dc02a4307807e298a0cdc32f060d05be0ca816e830b066c0c241c988aa07226d0c2a31cdd36460828d908e0b125c38247018ade1c0264fc1ad1b41324e2348e688de7177c37946dd8bbe1b7236cc5f10db1145603c851495c30d0474e42ed8a460bb219bc33715c1289627f8616944706cc70b4175835a05d23b0c0bd012119b62c28e7487c700dc07b865686d714941d54365887610a2199c0c102bd05c608a815e818f0454336402f82e2324c1968c99065e327c5128a2306ca2fc401786050bfe031a017c17119260cbc64f8323192a0cb464c836517e20444199802f1b8206d43b0436582e2324c1968c990656325c1f18364866705c4649832b0666325a1b2c36b193605c4649832d19320c8c64a8043065e327c1b281ed0997048458b436582e2324c1978c9f0656325c1908121162e142c1b2436b823631a20b8c171192a0c9464b832719320dac1f1c49d19350e9e28f852f03c90dae0b88c950652)))) (q (q (ReplayFast.packedGroup 6 0x65401380390cc20ca432a85b70b8a16f425b85af022e2b1474d82e7158219f4047411794f20cd451480f3032a009c01c86610652195408b887507f226b45658497088d21d607980e10cfb097c55982c50cfa2a12194ca29096e12e419083ad10ea1824566832915820c6c1cb839b159605444f64875864216dc2e285bd096e16bc56283271d3621d21d6ca4115850cd61d68ab3066a0b145424335875a2acc19a867d8156296a19aca79032e0eb455980390cfa009c19a8a5d0ca90cd625a84b706420cd44e68acc94bb03e452dc2c7149529061988ec10c122b124e9c2c515650866057858f04310eb61d685290a660aac10549cd9d6208621d6c2d10596292c094c129153d065625a84bb032a065c5328a851f66327c1d689ca935b0fe425b84b90802101c5628f7b158126ae0d984b7097606440f9826703ea2acc51489a9829e27b24d2c039006e29e41338a28875b04b454f427f85a2292a13ec0bf096a148425b85af04562734167862881ff03fc13e825304b20314514427d84f216dc25a84b70b5e396c13e8259145209fc1908335159a08ac3078597063a2b0c1928ac084ff396c13e8255156609fc52583ad141e299412280fb1d7a066401c86590d2a0a0a1d6c09f03f227b219ac321066a0ca418e8ac084ff396c13e825505922aca13eca0f01f606645328161075903fe0cc8e5b14ca05840c186710d2203fc52589a504fe283c07d827c84ff396c53280ff149626940cc8161030619c43488679145203d413f40ff81fe29940b081990306269e33886910501269672d8a650482268e1678a9e934301e474248e980f2022a31fc2ab0c7d21d61738ac090e7066412c81828c7f18fc318810090df027c05589e890db15ac2b6886c8df3089c2db85290a66171429085af10d6183437886f9056a09c410782d90eea02dc7678eaf02bd21ae14283fa8e4f1c9c098813313b9204e01e804104251c862948533096a12dc37c820b044e3ed2080c81302021c841558e270b6e14a429985af04161be430648678c8e23a2390c72110270404113880f8b6e12d425b85af1f5a18323afc4b70976069c0c8429d853a2902393ca1f02862782390c72105622482390ce270e4214a4299820b0df22afa390c1010b6e16bc277860c8df312dc25d8649835606422f3cfc512690a7674c8a3c820308c4080829d1562179c1688ed114b5179e080829d04622ac42d785210c5214cc2e284b51d5629d40f28df510e90a7614e86490b8a08c429982c5051e179c4994649853a148471383fb020214a42cd86f912650a762d78521046218a432481171c4e0fec29984b509760a7414581790df21c840f28fc50b162a0a390cfbd097612d40bc85af0a4218a414e821d044a21ac7e28a610b1205b4552834510191be629485330b8a37d415882cb041519260808a728463389c1fd85290a660b2c11845e7820237b22b4c569159d0ff61fe8a4c8ad32b7426b8a7c87fb28f426b8a5a866b0cbc19a8ac487f712dc25d81a887c7272c4e983ed13610a7625a84b71d1d09767538a5a830317447c44101896e389c25d81b7032214a42998101030208c615f820a8303040475084b5096e08c470883470a6614842d7862903ca060412e8a83154a29842c789a510e622fa12ec4b510ea3f145358a5f0b1e26aa0c0c5330b8a0a52080c2311d2a3edc0db8e8d1c023a8476184b5096e384471483470642219c3048e270976064427782790a66171429085af058a0b44165828f0c5224cc0808a5d14ee087443a41018b8a14cc1478e27119a16bc2908629096a12dc12e89a3134e22dc0c085410b9e040212ec5af0a4218a412e85d30b96230212ec53f0b5e1484314825d0302040212ec4b7135222ec11a8249043a21ba080c0390b5e148431485c50a660a3c2b485e7126a097426c8acf15a229a45268aa30dce0404056829d0c9a38bc37c425d8b8a14cc147825d043a3f1212ec039153a096c1fd423190ce11fc30484b71c4e12ec0db819109de14842d7858713422b5c12e828d04623f1c554425d9c4e16dc29485310b8612d425b803f007a010c393875f101e204c1d4842d0f561f6418189ad159e29ec4f78ad114560cc40c080a307fa0f8c12e87210b9619224d0c8670a5214842ce83d7096e389c25d81b7032214cc2d78aa104160a3415f8aa890cf219c53682b11251219e2948533096e389c25d81b70322082c53688e9096a267427782790b8a14842d782cb043a22cc314828f10ce08d42e989a11f8a237a56bc4b5096e3de2536c609096e389c25d81b7032214a429984b50a4216bc1468a6d058a0afc1638aa1041a18a456b80b7068e27347084a6d896e389c25d81b7032214a429984b5041629b47bcc2271ef12aa631489cc889706dc2db84b5096e16bc708844b1f8129b675086090a66171425a85210b5e2b5c16682d10c520a3c0f28aa910ea29ac2448a6c95532aa42448aa49c4f0a147138fbf0b5e148431385b70a523eec113859d1b8e1dd41c882b506660b626f6c5290a4237b2004c0091b753f0e08e8fc29f7f0a147df4fc78a521484165859c9c3b14a42908e1c90eb3f1443a88c09f8b210c14ec29d111d3e262a38f88947328e4520824114853f0e09089fe9d9f3b3c7e14fbf9c4e089c15a8fbf1d9e389c7e1c5b70b8a09c408385290a4216742cd80c11399) (ReplayFast.packedGroup 6 0x114527811504fa1832042c09f013a02a405689f1007a01145278115014e2a1c1688085069209f2042c09f014e02a4543809d13e207d42b4809f0152029c543809d13e207d453e8a2d000a0bac298852106fe12dc54b8e7104b2021446a40ad80a2026c0b88345013e029c04e80450136001417584b5096e278451f803d07360fec0fa83fd1f56288c018825d1009014604f804500a202b4251849d14a502b605380a9008a16dc2948a4f150e126456d8637020218c41648ab480a316dc2e184b709720144216842b08d638a418d4051813e029c02280ad03360144133823b143e1284518426794a2128456f4051800a0bac2988521070612840288a3e847711fc053809d008a013c0298005096a12dc11d89e1147e29341fd81f505be100c1fe8309127e25fc35082ef0d9610da11dc49b0942051c572419b813e02a40228a4f145a2b6424a814715b502b625b84b90335027e4da809f015a273a0cdcedd14e5056619c8e9a815b05140a189c7135e0e6c4e880af03f226fa04fc9b5028e027c02289b913b202b44d7815913a202bc4df81f5137a08ec0cd849513a908ee4d889b5000a0bac08981151cb6270473883e313760914763419b808a26e404d815e82b3276402289b9015a26bc04f809b09360e7c0b883010b6e170c216834308f502b64ec80451372028c05089d1137e056405689d482b30fec2db85af0226045430840ad808a26e404d865a813f26d404f814713b1027e02289b901362754086865a808b02940228657013e26bc09a81f9138d011632b80ad008a19540fc813515690116022865700a30fec5394045813e1b7c18e89ef000a195c1fd89fd097612d464f89e5097e00b404d84b7068a01144ee887313ce135c4038a231ce227ac12c88ea808b0d140228005013e1b7c18e89ef05be195c1fd89fd097612d464f89e5097e00b4029809b0b6e12dc01f810b00ee069c4f384d712c2014434f823b06aa0f74382870d0d4e27e408084630611014602980510daa13d2022c09f0dbe0c7432b84bb096a327c4f2802d0a5214c41d780450e0a00b436f84bb0cae12d464f809f13ca0c7402289ef07f627f429985c5096e056413382cb13ce0a5426b891a82b3195c087c3fb0cf901161c3809f13de001432b83fb13fa12fc2db85c3096a27740228345078627cc216840302b225f2022c09f13ba001416f865707f627f425f8053013612d425b804513e63a6c201830512fe1f3c35184d70d3a279c17a875f034e0fb47388077021e276a022c09f13ba001425f865700a2026c25a84b710e6279c0cd84d70d4e201c33b8a23008a27aa439c0410ebe288c738431d813e1b7c437839710e6195c1fd8339063a29ca439c9f9027a27721cdc39b10dd1b7e03c86570dbe2e3a437c4b709723bea36fc39f026e1b7c32b43fb868e0fea36fc13503f22aea32bc0ab10de195c0568a871d3e04dc546467f896a12ec0c9819d02f229c233ec5b70b5e1842339c1b71c0119be08d8a168cc3174c36f4657815602944df4655815a3b2a31fc4b5097639340bc46398b122a4222ec64111cd1166083815e87f712d425b85970455099e13383fa88432b7c2018a30875b0f9c1fa434386860eb4091812113850eb64d88125140d0d0e2db8529058618e219ac15114610ca622c845c84ff09fc56d838b15a90c8651a832107fe1004515432195a2101c5174005800a2b840028e9d068629ca173c0c5085909fe1c6838f159d099601f8043085908b601e8e66832f02e40af419586e2114a0c2c22d0a2905be07a8259134e21ca094c3710ec1045e00b8472800b001450785b70b5e3a5c49b860e81f312dc25c8f96811f0dc422640059d6a023c00285b70b5e03fc563408f811e272c05c80050b6e16bc0af81150c1d023e093812d14962a7c1618005011e049c5258117030a39342948533096e12ec0c880f9056a3ec208bcac7024e292c00285b70b5e03fe24f860e81f316dc2e2815f020e3be2047c08f1396049c09689a31495023e0028a95096e12ec05d8eb501fe29e40f981a7032203e45598e71022e041c561808f02bd03e607c8005152a396c5328245025203ec01384b7097601040d3819104a639c421080bb005a16dc2d783210eea01da07cc039006a03e2094c005152a06840cf8a851cb6299208bc005152a02bc051811681f303e44f64117950a27b407f80f983ea29e2047c5b70a52126c31f8aca800b001409089ca800b0014091816e800b292c002813313d9001652580051d3e04dc5654005800a19bc013808f14f200e408b8129150a065c0ca8a4b01f22b0c2c783ad1bdd0656094808f058e06162948533041505be1668a9e825309fc09489ed027e274a094c2d1149605bc474812882df023c53c80050cde3aac53289cb02de0b2c54f416f839a05ba08bcac3096a12ec05780a301522a144f689cb11d2327c4d08a9f14ca071c0b7408f875a2b0c04780af01462a140fa89ec811f023c1fd8267145203cc4d280270cae19fc4d582191509023e1fd82651566099c514808f150a07d44d4408f833a3aac5324005800a0fec133826514520514559400594f20cd451480f3032a009c01c83290caa023c0028ac2811f02bc056827f1509001619a8329145229e433986a3011e0d1419c8347158a2b045668403030a135c0028308811f29e419a8a2901e6)) (q (ReplayFast.packedGroup 6 0x254c39786770f6615443a146779e061e2a262c029005613c426246538af239da1a5c02500560d2a263c0290056172c26341e5805200e432981e48017002c70c444b8016112a31ec00b0c79168600585a08cc3002c785465b8016385a183c00b060d195e0058e7c8a2f002c28b4655801636f2328c00b1c4108a60058228850f002c14344578016115a31fc00b0e0d18ee0058e1286a7002c1a946398016371231bc00b1b81008e005802280ef002c03b46118b76183a2fac43b0949176e2f78f6e82df06640b745c58b8e374a2d1c54b0cc115a63108e4280a317d40284563876218e22a1c0b71dc50fa62fa863a86230fa418843ef8ba20fba286c1b91d0d13d630c8e5888373a7420d44e38ba6237a26bc5d51bcd0d662a18358897f002c1a481b5154d06b60d682d2891f0a6c44444358baa10d221bc6410ffd10860998ba287fb0d3477b43f78c8e207a1f8c51f0a4e08321f1c5790de2089c2938aa087b716ac2d8842c87370d5c677438199520e2c6564365808600f467c8bb9071633ca0c2cdfd00b60efc1a68577097212dc0028edd05d60ea40c28f3685e3002c6fe805b036a0efc2bb834d0ee20e9478280b51b8216bc2e185b708821dd421541739b6e13e46f481a48213106472940cd821203340b980e701da1094270425d801636aa124c39501320f841ed807f0af23c1a110c00b1dad07960ce8eea83ab002c2dc860b1e0206dc71e4195843a38ec1048dd9074d061e5b48f171a5903fe2eb84ef09e2182c2f6891a80d70fdc2d183f080d306fc1054067801601dc51181b50c1901962a984ff030d00ce005803f0d1d00c63588f1705ad003629c837e8017002c00680ff0fd500b611a82f0801700c412e86410fd600c41108033099e002c033806500d201ac3c687310fc20bbc0168744801b00c4311800c82b3089c15a819482ab0bbc01640ff8062190412e400d8aae0032018c7f10eda0a946f5402d9cc21a4c6cc400b81fe1d640ea87b902b21ef4110872d02aa1f0400685570f0e1d040b682350b96019c016800b0062021c72f82a904920ac40738b3704ae2c4a0aac5d702b21ef42aa81550c5105660ea87b904ba190432287c10f6e0564781872d0f0e1d04016803102da397c0aac2a50ecd03fe12e806700ca01a403580ff0e8207543dc83650f82175c0aa87bd0c8a1edc6e382b502b214dc0cd84330e5a13bc28687af0986364c0f285e10db60c0406e86b3081905561b287c10bae07543dc874100d2019c032806b01fe08842aa872d07021edc6e382b5050a14dc11386f1086613bc16c83b109860554328848e870307543dc874104421cb40b683650f8215547b8806900ce019403580ff005a00c47818787010e2cf424986f086cb07543dc874104ba188c32086430f7a1edc2bc82210e6a003411382b5050a3d54396852705b21e1c1058e1f02fe13bc1b287130a99075612e803303aa133c3e086410f790d9639d86eb09861bcc3a4434389f23d7219cc08701a62c3218ec2ef02da3442184c2b105b10c16588820885eb00dc6f242f18962386a172c16d1cbd0b7e6048121165d0ade0a5814318ed0a9e5dc814717210a76248863684fb32cc1238ccc84cf39cc635425d9b661fd211dcab7181508b66778f251815084e581811d180107ae74486f083cb0b940c7860904d1065614282d881ff03fc0ca807683ab176c79a419588aa0af43fa846708d211843e487a10fb606540cdc43b1b8d05661538158832b0af43fa843b0fe219043f58f55078a3e320acc1b90ac607aa07fc455057a027e04f87f681f3119c234879c815b11a43d1409f813e1154021803f08c20d943ee409f88ce1f2a04ec1ab067a138c286408583aa38fa028c2b70c75013e3188210808b0114028809d009e128c056404f809e014404f876106e2145404280510136027402283fb02e219f204fc045013605c404e80510b6e16bc04f83fb0c21027e022809f0a4214cc31f81e4813f01440ac80f9013e0014022804f03ba2a2456f8ad3014210844fa80b106aa03fc1f68ead142d03fe0028ee705e1027e44d8051032a013a04ec045013a14cc29082d1059a3ae204ec04f00a21d841b88515008a0b44042ca89014227d2028c045009e027407f809f010a170c2e2805081ff001417585310a420dec0588ad9014627d204fc0450b6e16bc07f809e821f16dc2948637020200141758a0d0c622874571409f813e39c43af804f008a14a4299810f13420b24109410f9136113a04fc09d009e170c2e2805300a3033c028409d9d5a0112042c2d100a73b244f480a3150d011602780450b8614cc2e284b50976014c52780a3015e278451f81f500a2327c47480cf052a3a5c7388a39053a21da029c053009e01443934053808a013c00b8ec514a5014601684bb097208b2027c09f00a2013c0538045147e026c7a180a702422812027c09f013a0114087804f04a61d7c1688a1f13c228f412f81f9148d013e087809f013a011402781f505a22782027c10f03360fec042815901f201140278053000a08ec1688a5107fa293416f8403070108ee087804505a2287a087c19b010a043a0acc5b70b860564216419b810a027c05380a9008a293c54382d1015b16dc2d7860e810b027c05380a9008a02b45278a8705a216dc2d780850676027c05480ad014e2a1c04e89f1007a) (q (ReplayFast.packedGroup 6 0x18a4290861d05560b4c142828d1eea0b5c0d68d9712a600c4315855502be02cc7444555892a05340a28c8918fa072c59041ad855636b44a9817d051606b22a6c8e1055a152e1b689328a93118422d897a8a7f17bc79c860a8a73149c28f88128a3300ac0148025167113de2f685d70ab613dc6d14505889a38b226ec4dd091612346b744dd99ce1224672423f803e008411f432386462a2a26dc0fb02063172194c3290421136667584638262329a134cf5d09fe2c941528919164a0a941348884868715b42ef8a1105de021c36d86e11b2a1abc26c863284d30d0c7ae826908c50d0e11a8f5d09de0d0c59282a50532254c41c80d30b450d0e2aa8a2506851366242835a86870d0c7ae44c7918608d443f4343964a0a941a18269081513164428235118d102e4408235118905be4668235111d05860b0816e84d3142c2aa82691b8d0d0e2638dc712a613bc59282a50686246c2eb8db308160afc30785ef121a22044628835120e24042b684c3146e0d62101c203072a14ea205c5550de2089c2bc8dc70a122c9415283430816254c30e8f4b007a145405b825d05b20fd42628f09106a241447880871f3109a615a8268898f089c7b985550af20e446d985ff164a0a941a1891b08160a644a985d7121a220441a8907120a177c2b6854b02da1c646ca84610c65102e2aa85d70556102c6e385370eaa09a61a482850de205640608307022a09a4020863c898b14242bc82270de23d2c7a083d3007a097439082488817102c231cb25054a231a205c2ad0815103627785a288170aac4f18b2505e30a94490418585e2061478244059a1634ec1228c3887eb05740ad83f50c7a110c25185a087eb05740ad86570c7a0f5474043b987ae0f5412e8db90c250db61b686ff11550db61528dad06da254c37f8861054a25ac2eb8d970aa2251a1b6c6ff13150d8603a8e4686bf191c45f434f86da0bda1a5c07d1dd10c0601b8055064e3782174c4b50bb21722130c1bf0562083a12dc5ed09ee1764306424d911620fc261892a83e30a9444541cf8ada0d820c1c2a50c5901461a782e8809b17ac30740478ba21aa2001c677008e000c6d9881a80071f9433b8003008e202439285df0ada01343ea8051088a110c0c184ef0a0e182422b815d039e0aac32a82d8839f10cc3df83e703e2073c3d441f18ada0c0c231865e839f1c943df8443088a10cc0e786f302fe07c20e7c02b004e1b9c35d806a83071efc1f384330bb214dc3ae846701be102c1ac40518fca19dc0238003101201343ea856d0bbe17640c185370c261d7413c80510e99060e02687d50bb213bc28285070306183c2dd85f10eba15b4392802500520ab41ac871f0cf61bac379870102fe1ea40f8815b049a085410e8737039e0a646fa877a849b0b64158877a83e3161403b8655078e025410685390e1d060e2b685df04f20a143a6875d00a308d415680df04c20d62026c56d0bb210ec2f7860f0e9a09e4142875d009a1c746498d9b0f521154024404d846a00a40138687049a17543df4047808e36cc3f9404b9ebe3bda024c5d9087617bc305860f0a0a141c142828d0092010c0258636809317bc21d83ea808f000c02387df009219047c187a68093000c3ef80490c821fa2025c6511c49012627f81f0808f000c3ef86410fca011c23183030bb2177c02484ef09fe1c0437686c900961d6c14285f10c1e10cc6ef87ba80971c04374871d055a3d6a024c6410fca011c18185d90bbe14dc7a6875b0e96173c11a84630052009c1568f5b0e3a037c34386c5081a093421982790c25011e02386411f061f42023c5d9087617bc3078a6f04f20a143208029004e1d6c3a585cf046a09343428d951925000e0c187e504b601441808549098e1b8435786d30e221b0436d86c30b9611fc012802b06be0d6c1a585190006153439f4003808e0124026804b0056009c7c383f50872169436786a500060ee427884d88603172c2a484c70dc21b0418087570fca36cc2e58549098e1b8436083010db636543e1856d06b3119c6cd43018056009c1d640518a92096c26386e10d5e1b6c36183010eee17dc028879f1f161fa2180c25b0b96152426386e10d5e1b0418086db0d8600ac0138359075a1c8c3e1856d080a111422184c502fe193c26d84dd0f7613bc3cc83c50b41131636c8764880b0a14202435986020a1423f83590f861eb42b6843b080b184c27784db1f3a1d921acc04700920134025802500560d7c1a58f870a3210cc21c86130d9e13bc00184d8860316942ef85e500a23ca43e1405180561ddc2fb80510f360d643e8425b8cee1fba0c1c7e50cee19f43c98db31eaa206c40a85df0a7e131436d86e30d861a34327867104b61d7415a818284b736cc40d8f55102a13c429f84c50db61b0c36e85df0c9e1b8c3468d950e7615b430d84b304b618cc3a683010052009c2e982350dee093420282790faa10ec77f425b8052009c12d82550e9a174c12646718cee3d5440a8db31036177c29f84c50db61b0c32786e30d1a36542b684550c660aac0c182ad0eb9060e0bf80010092012c014802704a60a140c18e030e9a19c411985d30d220a04126467d8cfa1e2a347c28505a519f66d9868f0cfa151c26386d30e2227ea347cf550a8e131c36987110c8238bc3a5467d853e1d4233bc6770fbe36b4152876a8cef) (ReplayFast.packedGroup 6 0x66e30d84b1081622044808e050ba6178432e416799d2046c624403180520afc2eb86270a3e0a2c293852105960a1414680470c3a00c430186090b92066c01485d70c4e0a94142861d0a4200c430185c9047e0a2c30482bf0a3e149c165828d008e110c0b3851f09d2139c31c8319012a3a220cdc4470676139c0b3c20b01d7059c0c84031850a00a415f82cb0bae189c018861d0a4218042e4851f0a4e03ac10581670c9103ae1348029054a011c1468285057e0b2c16685d70c4e147c73780310c021874290819b1c5a03ac48b84fb0cea0974744809508f60ca41d640eb8c02147c25783471c2219d41728220806300a42eb86270ac238b41428279054a0a6413489530c1617b417e80eb006221fc48d88fb098e23e427188328063175c30585ed005238b474b82cd050a09e4152829904d2254c0188881106a246c20589071212138e27884e28063175c31385611c5a00c4445888710422224257808701fe1d845be40318062034c2578c4d0ec21306177833910b111362878e8881d700a416682bf01d633a42458d7281d70a1414680470516175c30585ed0c4e149c28f802905960afc1058191003a03ac23f8e6f059a113217ec0291c5a175c313856105fa149c28f82cb057e0a2c14280211c11123e06e81310e5511d62c78dee889b051402381cd08ee04d463b43c78242047460143c388ee11d42c08e6e875b0eb42458ceb076b051463b43ad9aea04d467f41cd8a923cec4c241ad96f6048462f419b851a18042ae4047808e061e01482a51205049e01482a511e1011e0e683c3008e049c6d98898824f066c13481cd078606b4023c3c3005209a40f8895304d200a409381cd03360f0c2f785d7075a36741e3818705c60bbc2e883b5010e0d6c35586d30982011c277889d0c8a22ea0c3c47f07b207c41da808705de0d6c0c386ab0b163dfa1e3c3c300520a9444443c3833607340938029054a09a41d6891d0c8a36cc497855111f90eb60cd847f039a14120cdc1cd00520a944a9819b110e141441d419b80520a94442819b00520a9426285ef024e07342eb872909de10ec307827900520a9414c826909c6135c34486ad11ea247448c854511fe0126235804885cb02dc74441cd839a00a478182a5122d0b5e11a88c8842b01040d58076839b08540e6424b9d2e183a10ac029054a09a40b541cd80520a946d98920824f254c01482a5107101ae3228886805336b40148deb123100a62eb80290496073431485271b5a365c4a9855112061334366817b042900a612581cd0052175c31485270a4236b46cb862b04d2254c30e88590ba601ac16b8857109e0bbc06981270b7617742f585ef0be217b414a886110aa216c43684c50c363d1c31941279b3a015c0938495189d0b5e4a9826910ba19146d9886080d7254c134885d0bae18a428f84551b9e2184035864510ad049e6ce80571876047c602406b92a6175c314851f08aa373c43085211b5a09a430e846708d2215442585ef033610ec03581270c1d01ae0358780849737ac4424215853605b479f8e8302361ac465a41cd8bae18a42938dad1b2e254c4488943108a23d449c84cd0d9a367a0d6c645112905960b2817a82d7191448e413b878e0f0c03b4127851a3dd2035c5ef085214fc30583171c21013e246848b1b1100c641d89048053175c3158d97089a0aac47b82d7035a175c6cb8953006218a428f8e6f0a4e14946d6862b00520b4405f849f094212540ad860f0c2616ec2f781b519da18dc14783a5009e01ac093816b039a0fb460d813b161d07365b6813b1a2505ae68c8b790277073441c41279ab2310c1f68d6880d70b5c01482d10bae18ac24f860f0bde18a428f82ab1cde128424a8525017e056c30981b50c6e0e9402785270b760a3c2aa88f7035a254c41a816b1a7a310c686824500d500a615585550bae18a428f8e6f12a600a4093813b02d70a6c035413b8b4620b2093c0290bae365c4a98127108a0a6c448412780520aac2eb88f71b2e254c01886290a4e36b409382ef0276221414785bb1b3a2cac411413b8052254c09d829b107104ee09382ef00520aac2eb88f71b2e254c01886290a4e36b414785bb1b3a034c583812b1809049e01482ab0aaa36b44a98859091e0db414d82ad10f500a66d68029114a175c6cb80291122175c3158d971b5a0aac4a9803111ee155416a828d04d218a428f8e6f005201ac177816b05ae148430e854d1eea049c249849d0a72195419f83c30a7e013c6ac4127824e162464b813b19ad049e10a813b024e2fc210accdf19da33520b5cb2716ae33b417e8729003e03ac09d8b1680d721e415688a080530aac16a82790aaa175c23f88f705ae08540d68d9712a600c4314851f1cde09a42b682e5046a16946008c131e460294014816b02da213c2e9824b0d161b04344873b108a0bbc508873310ba01ac1d684f30c491696155803111ee0b9406982ab0062168c0b68cb5024e2cd22d1c2ad10a50b962d180d3119e0b9441645a3982605b4417456d8556155447b85d71b2e254c0188dad10b215b446e88d3010e3e8a2b6c9531b5a216415585d711ee0b5c10a8d970c52147c737856d1e46021c4a1456d81a60ab44b845558bae18ac6e3849f1c950b5e15585d70c52149c14982ab05a60a142eb86290a3e39bc4a982d710860ab441542d78bae))))) (q (q (q (ReplayFast.packedGroup 6 0x15346dd41df86c20fdc401417b9b162dec1ab8d7c82ef05ec658819f198101be0ef8dbf00de05da2c0ce75016214541a68e388adb12e425b85310a523df22b3c51f0a4e082a2b2c1a509d609ba2b0c5610aca047c605456582461586620811b19b5157e08f8aac87370e6c598455d804e28822adcb8d02422bd2149cda91c7e0a4a269c55b026e134a2adcc75028e3402239cea908e50e3e1c78d7e886f04dc0998be8871f0e3c5ef43ab886e163c1d54437886e046c08e8b08886f10dc60344359c1a2b2421a4555857208ba2a8c4f7058a08ba2a6c56503ae14ea1d5c3ab1259139e227850e84770c64273811b0475152e62a858f18551526090812316b914f62b281e889e314f42788b9e8a7b05240a18ca089e72ef40a18c828993325c0a18bca898b2f040a18c8687433c3c2c784f2863b13242628cda80cf02ec03342e5863a162c17242fd8742074a16bc2fd0b160b5a29cc2cb101d143e29e85388a0b1cf40998131173513de282850f09ed14f62c7853c8a8b00a4229453d8b1234e229ccd330b163632287c1330262163c5cf44f78b1e13da282c505026604c45ca4505974e050c63244f798e2050c5d9423b85fa163416b4213842608ea279cc55023633da247ceb31429108624784210e55139e18c84e70236162c62c44f1828a2f42274c4fd00ed139e614811b198d138e62a812116e10c6667d831889a704c4657400d8a4e0032264c11f023a2d721d5c11b023a2bfa1bdc5210a620dea1c1c5210a620e0a13ac1c5004508ce13a83aa8427046c08e8b0c825704ac1198212898f3f0c4dc811d023626c2262c125166112f663a814519d10df61be808c8967046c61e444d8a4a3952223c51f1e7910de0908b2c80ff006403f8e08886b160c0de440d991634ec12f8d1c881735c40a58bd084fb09f45fc8bff048230021f7c0270056009458343e5834206746084039806e00e20bdc19d034232ca0b2c16502f612ec2e44039807200d45c941a78082069c03b43b9877231e41238c8a84fb09f4121824519690ee6121824518f50eb60a481431909013e243804e86c3191421b433b96c205245794329865204cc0988b7e86532fac0a18b80863b2d342c48b468633331c2c48cca85fb30bc2c48c2885e313242b342e58b1e2dd216bc58f18b10ade30b82271d110a9e30f847684e7121462f4269997e066466842678486091c684425189260dbc1b0424d847a1712095c21302563b4a11fcbab028631a2119c123024a2bea109c74f042508be1178149026a05145c8422f84ce04cc0988b98806308bc0188131026e2e92117c031054d08865768121170507f61dc83d507ae18fc12e822f05b107c621d88d0830f044c060822082ff06e425a855f0a75002e01e800a82df14c429483a8824f1a6c1d18d3481ff030c2cb834707b9011e2708e78806304cc15b40299b6603fc093856b03e2011c0bf818701a600a4152829912a620e447a80310cd21c7409781351f2500c630d8187008e0f9c0bf80d30baa00c401482a50bae1af41f984331b8e183c2f6891b02de1bea0f8c029054a248478180ff00520a943228916808f00a41528047121d05fe01482a5110905a66878d3f048a312207fc0ff0062011c01482a504d2254c2eb854b1212232c0f88913107e14dc277816904b624ac12685510dc223ec3608f03086a24920b4c5d70a6e371c1a4843304d200a415280471226178448483e703e21754069861b12a620fc48d84b302d208cc0bf892b1d1615442238dd711f505fe2eb853709de371c21985f10062187425a83f30d7e1bac379817f04e609ac70141698baa1fea07fc031008e00a4152829904d2254c2eb8e570a9624240f88913107e186c2f180d30baa0f9c07f891b0966197434286b9049e05a40b6892b0ab62a6c26940ff8bda096c636840d125501ae1f385e91cc900c601482a5120636cc01482a5110a01ac1aa80ff050a09e40238029054a0a6413485d5024e186c018892b1196244c72b84f70bc60f9c26b85a91235049e17880288063011c01482a5121e03fc01880291d2e0b2c15f828504f20a9414c812702df0a94262406b84d200a41528047050a01ac07f8279053205bc0fe88cb1226395c47d84d71e061a2c11f892482df24540b788fd09ae3c0c3458929047f1b0421a41fd808e00a415281fd11e63c0c322891083fb00c40148e9705960afc1428279054a0a6409384c71e06191416b41278bc20f9c30d80d30baa135c34286b30cba19142598a0b1406246c318858f0812286c5098493124503fe142804700520a94134895301fe049c035c88f10fe222c781806a824f254c134802905320a940238279050a0a2c25e817d0ba212c474b82cb024e232c2a589131cae178c30d83e71e89049e2e880d3107205b460782510b163e5434440ff824e210c41b883f1056208430d83e70bc208d407f41278aa2223c43b88831116186c2f183e7098a03fe2e884b107de197421986db01fe2842018c0290bae189c14589531c5a05f42b08e97054a00c4093887f11f220cc0cdc0d302da3062018ce2d0bae189c2b0803103fa16e41f28029057e147c737828b12a605f429e8e9705960a1402382a505320bf4172823f033620d2172c31910b20b94444431985de3134069888485fb2434421888f063a24ba172c44d067108fe01482a5120d) (ReplayFast.packedGroup 6 0x275a0b4cc4902422d9209ec13d181a0484599416596e6048462b413d8236047458740cf819e070c13a8296827302dc12440ab9e5632ba052c5791e96166a032c4bd026204d46524045808a33240538b30808b02ac0528b48805700a401585ef00ca16bc022860d0a161be429485330a42110421f81690b3a002c10640458c123872015c02b00ca170c2de84b50b5e17bc09e82a302ca24dc022896d115e218c0698a00808b019401585290566040449b85390c8610da015c13d13020aa40e380650a5204f429c844f126e2a2450b867f0056373c09c8100805700140158419082a01145188ea515a603cc19141398c86264a032c065044e04e20cdc1d3075104fe01e804306e504e609e81390ffa07b403241398052113c09f8065088210fc09c8419059e18ec01e84208273019409f844f088210fc167863b007e00f409c418182662f9a09fc0291b6604fa0b4c2cf058218ec0aac03f007a08ba09fc065088210fc09e81fb0ca902262a58cc4810f1494296859c80cb36cc044808700ca04be321896480cb021c10f843f0bde135c0e882a300ca0bfc0148453011224dc097859f0ec2190c09f8825115a0554449413f81a631342608940825f021c10f843f0bde135c0e882a300ca0bfc014845301120bb449b8441053213bc30286091b4e13ac32181e701363dd4097816901a604fa0b4c8ad0302224a09fcc17185630dc6268bf518aa0f9401b80f5065611d2097c2a30ec203041094087843e10fc2f784d703a20a8c03282ff0052114c49b8441027a021c2cf896900520a8c3b083ef115204bc0698c2b186e31846268b0d03460cbc05384c1129a211c09f819b034a1b6209fc79511ae09ec6f7412f8ec20b3414582bf0016034c3bc8c0b027e2e32043c43f0bde135c0e882a3043e0194014845305da11043028da709d604bc49d8851113e25bc043816d16763dd43588515084104be0e8860509d610fc2f784d70546087c0328da70c1213e428584ef05fe00a4229808905da24dc0978169112e20a445c88b510fa0ab41a1416981a630646158c4d02d231543b08b0d03962164177884682d330dc60c819f015e0cac24682731816106420b82c317ea03ac0b480f518460fdc0f2421f89ae155c30b84d70aae0744220850b0af20ac4378800b1bc5074626b8029055237a426b8029055211040e841e789fe142c277863d0ff206043c841d18ab21df42bc81b91542087a097c9491162146c4cd40898bde135c49b8029087e0a6421980890546265c0f38453025e167c1d8876100ca0bfc1848853114224f44b8854f1cc2021c0b687130d5a19ec0e8835c86130c24424871710b10c262e68da50e261c4435686bd0d0e0c2445b889905de021c1ad430986720c244a7406585da17642a9806509a2141a097c02908a604bc42988a11cc21a4c1f9412f89fe369c27783850aca133c6d287150cd6034c0cd8157025e253a1f9c4ef09fe130c4b841e789ae155c0f386168613034c0b683f30b4e093a0f3c4d7011218242a6817106110226276802909ae24dc220843f05320aa42ac877d0112114c2c481e70f8a087e10f863c8b1315642cf859b066615dc749821283cf15643be821f03cd159644c8181116d087e2ac85790de20ccc0ac821e870b252c0c0899c83cf13fc28584ef0c7a20340c087968113110426b8029055215643c186170ab213fc31e83d3011239dc1c2852f05f6079a2a6c55707a61bc2276c029132d13ae2f78d830826251226bc13d09ae13ac321898089d7135c2758937086d135e09e899488c308d426b4437854600a42f7813d133e22f44b9887101a613b416182cd1c9a098c230854d055a23b46c18565083210dc616454d9892072462544ed805225cc069899f02ae118460581c9181913ae09e80291261133e424818110b105560aa88a280cb01942ec84cf09d638da273c7fd03f720643218816810302040e9413d805204f20f9c1fb03e613b20f6c43f09cd04f60f6813d087e00f4273413d887e07b416082cf027a1064117413d83da0b04736854c82733c7c09e8caf02722f9a2a6c1df09cf110432a44c582962eb2239cb61024231121d6c3ad0b4509166a28c51048a345222ec45d1762050c637445d826604c45ce41ed8052113c0f643518052113a1a7c54d14b205345244263817205c20f6c34f08ba00fc1a8860905b2098c726867903da0d8222ec263069e0d4430482d90882057c05984c50707163c278435184c600a4273434f8586098c49b83a0849b08dc1264345817211ca0cbc10d032d0cfe19f834e86230d44188431f8372398a171c5cf1c65098e21f858704c60c7c17180290202191422e431f87b20c7c1c14263888216241a2826288bb26143208982886f306c0e58b0e868b19e4199845c84c7162420e8419068a11041d782630cf20ccc16c826b1e1e162c21b8d028b472efc0a28b948b130d1422083330b1216361cf84d28b13110419984208a9b04dc09a8abc88bb084c1858a19023629520a0c1410c8a11720a0c86711dd04f609e814117450d1649b8587068a10fc18f821284c7181c22085db04c63dd222fc11d13a90d5e4ac846108bd01f603e8356807700ec01a8bda875f14ac29a83ae87072b841c145078bb2141c3064345868a03041f0454b9652072c65b43f784ae095464043618a96138c2c78f1a86af)) (q (ReplayFast.packedGroup 6 0x1ae2b3850c80cf1194035405380ea036a019c49f02e100ae21d802a800b00140298033022a0ccc0298033022a001450485290a4216740198053000a16dc25a84b70b5e39340b88faf0166183429b82c7037900ce02989370065014e2db85af0c1e3a5c2db85af0c1e00cc029807100ba03042258a7280a700142db85af1c92183a019c48b0052113c002c16f0066019c33c8005093e2b940a38a30800b019c029800505d614c42908345093a0dfc1184067849600ce02985c30052014c019849d000a0bac29885211f7100ce0198029000a0bac02985310a4212847dc4033817a014c096816f0b6e12d429084b70b5e182c307883d07f606dc708880b07ae3bf44378033064216bc2db860f057e097408787b080a7024449b8053091614c40b78053012210ec00282eb0172128c1bd837d0162005c4fa8ae51a960cd2029c5b7012214a414e8101087605bc24e856d093e14842d784871cea123c02985990c1a0b2c2b1895703c9014e0b78091087612dc25c8f7b093a16dc294829d020216bc23f82310ada39d413f8005093e123c1958355090e110c22284b50a4212ec30482f3007e03a40338017072213ac029806f1f6e05dc1db8dbb0d6a071c341858f04350bce048849f02de10ec24e856d1cea00c213fc27f08d227e205ec16f095902462db85290a6616bc307809105a221ac163820a812305bc25682f3017a0dc40488450846300a4228416f8b5e117c2db84910c1e3a5c0b78231090f121c75f812313fd0246781889b012108c62d7845f0b6e1244118860e88bf117c0b7800505d60bcc24b837b0162122c33c872685e716dc29484b5096e16bc30584af0c1e0d1c0db83fb017a38441798ebb1ba2122a22fc16f068a1244263824b8b5e16dc125434588be294a0b7c00505d616dc2d784950932126c539860f06f606dc08985c501720d14058863702de2b6456f8a1715a627d41f6838b12a1171624a8ead0b8727540908a1680971614025455f8abe29521ecc39f07b10cb6198832c83db07b42a945bd823a2d02276c4ed16ed0f962c783e48b4b169412b8255162a047463145a58b4a096459f811d197916e622381e3089a37240bc42f186ea0bc22d4c3311515169e0a2813518cd169663585a3823a2c621c9c5770a760e4c2ce459b847a2662096ceb71372290c09689fe8b2b03046e1458b8b1604d40a28c688a0f141c5d5458b99a604c4648454f8a9e33f22c4c1031c5515360a18af08a27194c15443e59986047c289417782ee046c1f2419d83420674683419b9e6e0d343a9819a87070e0c1d642d785ae087a2a5c44f042514fe05c8e4889d7281408d8a3e85cb1534172442b82922eda0eac5ef085213ac21580430a7e07521ddc3310775139e0dd8e3e881b152c2068c9104b2347a0efc1df09cd12ce77f86370c250b7e25982de8acb17bc780842c8397343c69481cb16c9154e29388da879f0f3c228454f823a2dda2a6c12502462c022a5c40d04ae095463f454398be04b45bd434b817a0d2a288cbef183a097c6194501806a37ba220c441102113ae2d585b1085513662808b5c871f361c62a83ed1af50e3619883251b010e261c78389071a2f6a259c11b023a2c2a220c11b023a2bf21d3c511096508ce1d3823283f713ac26c81fa865b0c9c1968d78887f110421f80768a7300dc01a8b9689f7334c08d8c3889d313ec274452d96b6048461f44cb86620cac6aa44b38966335a133c4cb17e109061338c15048230ca28dcc3d02422d62289c12317f9144608f8123180d141e08d8b868a07036c06c89370bf50d9e6b48403193902ee621812116bd021605d808506cd14060908c4089ff03f45f844f59dc23092276c12118b513ae44684d985360a7c42044078c8622f21ffc3ff080e32621afc35f1181135e664811d169100b62f4802c86071c542e78e2f0a221bf213bc3030e2609dc388420f8afe083a187c57d061e13ec797418b831613f478944019abe356c2008c9484ef1bac36282770a2513462f484f4899f192430544c18bda176454944bd99ee04745b8448d8c4237c2245c66f14a5121e75f8a42890b044475144838c8224921e3c3c71652046c58244639696048461644379ae2163c6954433987204845aa42e5969e048461842d785ae04841724417828e31a219cc33909b10fbe1f78c02882b009c0128b0287ef01d403683e087e70fcc5ea814319490fce0a4814517450fbe0a48b8087a73974673814518e50ed61da8ca302862f4a1dac14502922e82027c04f07a50d761da83bf028a2e920bfc17f037228ea027c04f06b90f4e0278cff090a33d21e6c5030a0201da1a1c34317510c8e1918ce7064605245da41d3872a16540e943b582920efa19cc33907690efe5eb8143194d0ec607b80fd02062fba1d4c54300363b921c2c1351f350d76244848319f10d6e0a3814d18d50d0e0a48cce867304d4231432f826604c45cb4323826a04cc5e9427b84f60a7c15088248613249c14f888685ff381c78042ef9e9e24a2159c25d05b509ee432829b116109d62f88d8284e722c44598641115d09b60ed8cd8849302f43b08e3f04d9087e49982ad11c108360df82b11de507ee150882083db0f4c1e6807683cf079c241848719f9079e6c7848b1a01079652b813313f10746625812116cd066e2bb83bf0336016a0d1ca55023a) (q (ReplayFast.packedGroup 6 0x340aa87cb0fee06f424d83e28537017c02e815f02a90a36021803f19e631dc67f83650791055601e8155051a08343b9428d807a00fc210803d007e00c424983e282ab055409d828d05621e0a146c643007a0834014877e84bb19043eb41bd808600fc2338caf1b0a100c6c741ab81ea09720d3c043007a00fc22e413b8bee15d42bd803d00c2089c15c81bc81870e242f9409588d2265a005c13b0afa22746f981ab012a10c408586d70c0a030c00583af034d030e1d285350601025644e83491be606ac2fc857d0cea0a3403b84f90056182404a80c307820b8416d428d88261d8a09dc89d069237cc0d585f90afa19d421e813b00ee025604a837284ff125413f4289829a051c64842618b0a0982132c0b31e85094619c82e6834f0a6c20f8e52800b0d1c03686f5000a0fdc128839d034d09760cc825905e9080e1cf8138839f17bc307864b1dfd06ce2ec8e9082ff078c223844d02fd05ce1a38214823306dc31b40c187022e9204ec15d02b601da006c43b0bde003439485b104ca184c04e859f07aa0f5c12e409d813a10ec0068613036617bc39485b104ca0a340b7865b05fd027621d800d0c260b4421d800d0b3e126c19a400d80523d54228809d023210ec0e783f5001a0ac4060411988760a240e785090a1613e47aa82ed07ea003415483d70b2e164c2c8865b0182097408c80e50656080c7ac8173063d02767aa8451039e10ec04e83f5095d02767aa8451063610ec0e7849b01390c6e21d82890a12142c27c85f509520c1c30a4289878a3d9a08cc56502323c4418d41cf9eaa1e3c21d8b231f0213bc14484550fee13e41a682ab0fc61f9c3da8f8f039d0d360aa843b051200fc0218565092a00f401f82c707e50cd614483f4801b003425742ff8c260b44257429b85362fea174c16f09510b8e3ba8334856705bc253402d892a12440164289807e0a22157c29b01dd09fe248816e84ef16146ea41e583ca32740988cdc84eb188c0cd4207840e26520fbc16f088611140fb82850caa3ea20fbc16f092207dc21d8e53056202f2103c46712ed07de6d9820703ed08462d9826e80cf019c108420782de1114221849d0c76168430482d9056205bc22284430c7612742d0860905b6188c28941fd9aea35b41f68c4a831f194c174839516d5027606083c507ae0f5404e82b283170334307416f805200b207fc40107fe0d9a04ec0ff05fd00b600684931b6200340b784930bde140c04e802d08a20ef41b8895d08d204f20b7c02d001a0a740b785f112d222a40698275123d05be4bc849311c6037c0b78371027a19e40c5409d805a265a042c1a11bfe0a02033c46904fd016e1038202805b00341e7800d092600b4228836306de0f441e583bd010a027410d402d801a11441de83d10796016c320825d12ce25dc4ad8957025a17841f3802d11c217c4453860f053e176448e8987055e1b644fd8277031e2632016c61309de15c41f3861906b2019c38e898d0982229c016898680b726542a081fd0be2016a0fec2e3132905be0b781fd1b22062a002c00507310d2e002834a868b00141c94339800a12320e9c00503a50926002824880fb001403e4335800a3b52195c0051e310bf600282fc840700141014047800a011a066c00501990c8600285688273001409c430b800a15ba180c0051ee9015e002805685d30014734429b800a1382138c005061509ae002826a83e3001433341c9800a25120d3c0050a75027604e80050c42097430987811dfe069c26f8df8834f298c555409d846e0abc14385fd05b209bc13880e5034d019e03386c70e0100366d9800d0bde072404e84ad03e2247c4ae8571115225a406984550c4209d44718d9b0e3a1a1c14d8da110bd0a6e11a829b08c2093c13c816d1e0204b4174898884eb1884454828504ea1b6415782371c823c0433c81a510be0ba44c4816d17f204d460a41c988a202740e48f550437190448e41c9895a19047aa81c8813b02744cb419b9eaa114204ec00d010b17bc02d85410a8e26547c0898a80b725ac455829f1c5e1c4c388873b0d0e016c3098f01025a13bc49088ab0c420ba44c584c31b42218202dc279050a1184472400d800a1144256847d001a155c176805b0aee15cc042819a801b1144006891f095a11f422a8a67013a07244cb896912f222a4471856b07ce17842ea823506b2376c38e898f0d8a00b42048988801b001422884ad08fa0d340fb800d06ea15a204ec5f1050a39ac04e41f7923a190449040c9850a087416c400d88a212b423e800d0bb2027417181c8813b0a1436c82af0c260b6404e81f503ee3e82006c4510602171c78080c9095a07240028621095a033410d8da9052e003428a8550860312b40e4800512c60b8e2a0864112d622ac4bd88e51ed60a7c0698e2f046a134438882e31e6612c413c89910982262a17fc2c50c250406058810085e706fc175c12d052d0a767b1899684ff119c4aa4101820208ba125c32907da1412040c005016a020210dc2c5057e0f941d341fd82de04f20f2c137082d02f605e833883172c8408e8c7682ef05dc0a68177070a05245dc417782ee04dc2624177870a33aa0b7c0b1020200c2096c5b30c21043e2c78826820303b479380ee8193032417f40c187ea07f205ec13706b502462bf818a80ff02bc23a407180fe06f2037c0f70601) (ReplayFast.packedGroup 6 0x232204dc0610052022c33c862f020e057c059809b0396113c6bb408b9bee06f404580b31e86057c7248171031603c40e8820308e6032401b8135160a2d445b1802702460cc421982cf168a068405781010ab904d601b8025024a04840548433188e30cc1678331184e35840d0810181be3bb2064cbf302422c62045c07d0242022c7568bf28117050c7568b8880fb153458c406180fa06f41388e4d1bee010c0838135032e01841e1407d837a09c40cb8177045e059c064806101da03bc27d810100e601b400e80170116393c1bc830500f9065e0628197045d072e0a58b8902422bc20dec621122d062e0a38bf3144e04841388b1882b3031405e8f43016604d61df80d38296051c5cc40d185e60bba067c0290a9503360d08eec80c3018404d80cd026a00a4117841906460fbc4b283ed0856114c1bb8149175d0336030809b045e1064191842502ce033c1f78a49019a259422983ed06ee3382067c11b02662e22066c5d70315032608f8158814b04d41a1409b80c204ac6d983c7005208bc20c809b05520324177409b8c4206fc14b85b3019a04b2030ce4d1bee17bc014806100560b34167860f0bb202942118459020e0c1c05c809b037a05a204dc9651b660fe422983550136034406988b31162190445780cf1c1d034662381491715026e4b2809b01a2040c5c281491865026e04d822102923c8204dc09b03be072c19d81ed08720c9c0a48bd883db009404d86d10d2e07dc0d081ed05060cb419382fb048907de0908c3483db1b4434b86cf03420a0432c82ad1001077e23981cb8b1e0eea052c02900c20b342f7802b0c1e3c0416783f907e60ed4216816508a60ec41aa81cb06de165477a80a483970eb42788383015e0eea030c0291bee39346d9896503960fcc22981df017214fc030837705260ed40f6820d03ee0bba106c40f1a9d077e6d981df1c9205c40f6843303ee0bbc096829083ef04b473d41ed805207b20efc0291b6602fc0ef81ed861236a413d41df88661a3c6f582ee8397116405c83511aa206f60a4855a807b183430781b1088a027401e82da834f128407f418786be22ca0c1c029118105ee2a18d6a82df24dc75680fe82cb16ac77841598246300a097c12f120505562a980c31f4904be0978db312d504be0ac88d9037e21a4097896502ca05544b3415982b2259c0b2c0290c8225a20acc2ad037e15e46f582a505620a8c1068227109e145410581a512d2089c158864312ca01dc07c81ca825f11fc097415580ee0562097c12f12d1002e18b800a827f0ac410e819504e205fa004c00904fd04ee00482b2821f0024174409d80120272016c009005903fe004816e81f300240fb40cf801207b2061c009030d030600484e8815b002421f409f80120f32046c009019d01de00483f480c70024339406180123b7a02fc009097d0176004863c809f0024777404b8012196a021c00908e101060048e00807f002428b403d801208a2011c009050d00560048456802700241a940118012008a007c0770013002409d800f0052077a007c03d00be0174004815f0095002600a804300260104004805f00ba0044007803d007e069c056870901ae36ec04f401580860104004805f00ba004400780ad002a12bc03083bd011a013a00ac0090082010c00780ad00ba005401e803f00c6112404682f71db2141416f832907da1da2056c4911db2084c7818eba809f035c109404380260fe402780410012010c01e803f08fa108424983fd007a010401f84510841027e19482df0236100c54c4013809e00f4020803f0012108404f84910276010c00985650fda00f4020803f001210842498550813f002401e8041007e1084248805d001e00540318449011a0bdc76c82df04961ed2030c009092e013c09d805d008600fc03183dd1bae0f6c23e404f808200f4025c03f0aa901060048499092a126c020803d007e0ae41f94041807a00fc1f980090086010401e803f058e0b242b2804b08f9004e09d87d304ba1f62004c00900be017401e803f02be00c2004c00f00ba010c0048277011a004c09f805f002200f401f80310942035c0d64013813e10bc3b74009808600fc05684290276017c02e80630012057c1f0801300c2013c3e6406188ca116c3d2401380ba018c09d800907c2017c0af8043007e02b4214828d02ae1f3406087a4801300f401f8031002600f401f835d00ba0184009800f001202340568043007a00fc16180ff024a2c840a18af6818302b4021803d007e2f94060840302862f72030c01300c604ec02e800907ba010c01f80ad085200f43c4879d0fa603041d9814317c1004e021803f015a10a46d880f88013010c01f80ad085200243e584650f4500263b7818300be00fc01e8031015a04ec008801300c2035c00481ad05ce128416482c302ca118c05d85b9021d002602e805f00c2018c00484e70546213414a82c7025902b66d880430186017402f803f007a00c40af8277093e055405687f682ab00fc01e80aa8187017c02e800f011a05540af84a3093e36c401e804306e63b640d680ad0185055601e803f0061030e06187aa82770174021800f002a00f4031815505363d5404681bd0932128c24f881d01860bdc3c2817b053604ec00680f981f21eac23287d885cf00f401f835c837b0a6c0aa81bd09420f8a0dec29b0276)))) (q (q (ReplayFast.packedGroup 6 0x3e02082c71d1202cc0af8077005201e42b38deb03f6149428f8db300d6018424a800f0e8e005c03880d7018203e2007c15f00ee003c6f582c700820c3c1d281a90c6e007406b80f985ae10ca03cc1b903d2148c0bf406b80d606e410e8117058e0654059815f001e110c03c81e3088e03e4105407980f239d43368703061e3d22035c06b022f3a5c2b0406b805237ac0fd8041058e01ac74b84d91db6145400c8191041101ae02082c700d6083c28a80db09b101ae0e080db1db6136202bc2b1013100f66fa803d058e213201ec23d0b7616cc2178e4100d6188402b81170876110c79884a3007a09c411980670155045e131806a80af015c035411183c606ec26682950b7206c4796406b83c637340dd82390a7a0ac403540f98472058c0d98db709ca38d2027cf15009d03d6014819a81c303fc25740dd81f212aa06ac2ef000d02fe28e828500520ad405f82ed056a063a053c0a70142382a053cbbd014e2bba05fc2a9013100162498004816f00042ad40ad89361652005c00b1c6102a624e81a681330b4c02082d480bf02b4259404d8c320c0a020c22705920b440208e0d009a176405481151f09010602f8041017e0b4416480290222026204dc407117d02660af81071cf601b60a088e080bf017c08680a880bf0b4408882cf1bea00a405f804102be041c10e8099059e0b441648db303f6103404d806d110e2234321888e809b17ac02f804c8133035412982cf05a20b2404c80b701c2322a05bc0dd029e10340fa8bc48133035404c82ad01ea091c10e8253059e0b4408b8dad06da02dc3178cd90772097c0a78d0503ea2eea08bc21d059e0b446d985e71bea044609685b30b76017e02f860c81eb0ab416782270082044407a88b30576221a088c8bf0576222a07ac647005236cc46040d581320104167822701aa090c07a82bb055a0db40c340f59b66026406a8243055a223a06ac253059e0354070c62f1bd602da06ac2cf04ae0b44164840d03ea05245cb40b78082089c6d782ef043e02c63238645005224d204cc099020e02a60208a08813708740d2409985920b44167809b013200a402080bf02e207bc16782d1059202a4096828e815308740fd409b986230e412b8bf08133144404c8c2104b22fca04cc25704aa2fb2048c1fb0d621362036c241080901962d5821080b7248410d891e808300a47568065017e088c0ad805b0082017c10e8227059e0b44164806d1b620024037cd57025d01b60368d57025a37d4486890b0c822422036c00902b612cc036806f1cf2005c0a68edb086501be6a980bb029214545e7406d851232740a28d5280cb016c02f821d059e0b440fd812d1be9016e11180bf002a39fa02ac091018200543094053800227dc029813314a9014e30e8621123e27dc029805502962b9a029c6210c3e014c49040558b6a16b402a81491571015624c82c70c1d014e32189168003000405882710b0239d4310861f1242247c7a0821a804b163c10f400180ca04d418e82bf00a600040128139013619e42b283a31bf5014e0008135004a04e42a7809b034619e408b804501b601d403680530806049c0c540539f4e25d2022c0530405009609a809b0cf2134a000c13516a6026c0128159026a01940fc84d70342011404d8679022e03d405b8099040a006c06a825900b6153c000818b07523bec1fc84d501c2198c0c4400180de0154000866480b7026c05b84850131009609a809b0cf2009423584d2804b04d40cb8025074612aa012c13500b62d4c04d81a30cf2045c07a8197097a0e1c01b847f03160c940cc84030a9e04440988b53063a2cc401280a907361adc092826882230444293851f06823da420d4199864a04d404d8679022e01940988b310f8e02a40d5820501a9065e04d81350cf216320c5ccf1023a2dba0acc937095d016e09a81a300ca016c09a84af027324dc04d41359d5a026a092c19f034204947bb84d680cb026c0328b65023a3ab467440d58b7a32fa032c0d500ca026a092ccb9023a2cea08bcb1f023a31d2032c67900c904062f7802b0c1d03661a4821481ab026c06c80d5028a323c58f82cd024a326a06ac11f01663d0c06a892108de045c04c40d584f2043408080d51cf5047e086859b01ad040615688c681b319e404dc2130166040416682c31e1a05a40a2809b020e057c08f825304aa039c31780d9002e032c1f48747040211ac14b81ad0c62248208fc213016604041678f1d059a3c341618169028a026c083815f034204d4276810305021a54340821909c6126c08f4135842602cc08082c302d2051404d810702be126408fc14d0359040626c8549024a2c3206ccb410242308a04dcbf502422c7a044c39f093637dc09c408385ba0cfa030c4a10665015e05c8032808306d4020401f989605145fb400780c2026c1e380c5026a001c74b8cce800f06f404d8061078e0564062822f026a2ca46748083000e047c2c58057004a31ac01b80f5003e32dc0cf80d91bba022410b40d9845e1b940fa81008107029c0548cc519ca074c1ec839f06de020200fcc6b01ea2ca4012822f078e24dc1e9818b003e029c0418cc51eee07642d28830803f001c01b8eed07f2100c06d80d919c601d400f869a831706840cc8cc51eee32f202bc3c7037a16cc2dd8056826b04c42d1411f824a047c59441018b4a) (ReplayFast.packedGroup 6 0x136404380c280db01b4035810702be02cc6fb8e4d060e006c20e83731b660d5a036c06b1bee393408380430cf2019c1a8817a80cf019c0af810700d70d44000807a80cf0b0c05980b906a2019c33c807a80cf0d4405b81ad02a605a202fc05f04ca0b0c08f80df00cb01dc02d405f80be19e403281e500ee36c4038406580be19e413281e480bf3ab414c8271063a3ab402cc93701fe0d4202bc00b05b100f62d982d9025a040400d400b801600f202ac929016224ca023c5ad02020a9a005cdb300160b2c16080410c42385428e805503ea01b413880470a4e188414b85b30b76040415785a500f901563108db300160b2c16080411c2a1474036807f045e19e4084812d052e149c29781ef0616110412a83c6807f05ac01f404785fa020201ec21d0095002e6d8800b05960b040208047007a17c40bb834f05c607d4032403d8016011c01e80411ca60d440f3403d807a002c16582c10082011c07480ed01963b340bb40478582010405e403d8582010401e810b017900fe2418054807b0b2c096804105820b2c0bb8ecd00820b040bb86e501a9002e16582c1008200f4015803f017a041407280e31c2a17bc08086ef039e184c0968eff14c617644b2800b062a07f403582ee807f00ac02082c102ee02d4165831300bd00f61a880410056079a016c02b00371c2c00bc02d003601dc24f80170876022c24c84a3001e030401e82071b16353462f8d6b015e03ec161804b1aee071c10f8253010900f606f82bd058618bc00080a4805b006c03b80170876126424f8041001e34dc0168207057a17ac31780410c1a030469282c301be059410f8d28805b010424f843b093234dc0078d230036057403b8053005a17fc3028d1b008e321c12c88e1057a081a00dc15d002a127c21d80530932128c020800f0a1e00b42ff86050362011c00d8d37028e321a00dc58f1956345c69081611a91005e21d851d0932127c08a804109460574045801713be06b402c8361040d005e02b82c3008200f44ef862102ba12642518edb04e238fc0e1801b002e00fc033862f09320d7202bc00f00ad004604b801081b304740908cbb1d5a307a04dc09b01b100f61518499007902ae197823e801707344ac800b084e0c34115409b8136191c322818280f701ec05540e781ce2edc0a58d0081cf04dc0c040df8b0639ba06dc6130c1e0d1c540409d8c4211ac0c2408b811605741ef408b82e2031c04e403f86e60dac01f8f7a805300a4045409b8052026a048c0290121016e014805a80db00a403640d9805209ca069c0290539034601482f0819b00a40fd40c380520c22060c0291ca101e6014891e80ab00a4493404f8052264a025c029055100ee01d8c9901e630fa01dc0f709fd00e60a6813719a500b608a80d8801b000c21d85ef00e6056c0ae800f07d6075402f8613067a039c27e8e22800700a40168001005200340608499093600ec235802d02b601040ae800f0aca184c02a8337067a18dc06d812f0006350c10a8193009600e4104838f1a5e01e4161858f1ca2013a060c029005a0004014803b005a1082051c001084101e615881bf001e0baa01dc6790052108c20c802d07f211fc000803b01462f6c5c68be3004e046c09180fd064e01e45e6849b17be01045e082cd015e03345e440a38052030c2118419005a0fe4051849b042604bc04181330459028e000803b08fe12bc02080c11b02314c6bf8d31004e048c07e838d0146163c6ae82cd1a8e068428040c1871603046c340c3805211b4235895d12be1904006895a8183315469983270142009c09180fd1ac60b340668d48814b35ac5e68151193501ae0e1806b052d027e2ce8391034d02760b78ead02b102560b7815881273d5c6e5818d0cc1022e04a895c80230c440084087835a13b424084e280ff0d0c0528133178d01f62d38c8d199d01ee0a3814b174501e60008bb680eb082415b817303d501ce21d810e80d70714008405980ba167a007c113001d00de083810d006e024c0a4814300fa016457c4037820e00dc0868af900d62c840a68059163101ae0898107006e056c5758115163a043457c89b700ea080c58d8059163212240968e7b1b66034202cc2c302462c5a01bc113021a051c0a2806b00e6010401b8b5105860b9201bc145022a00dc5b182c300f100de0a28107021a00dc574807d0586048c5774037828a041c089810d022a01ec161803713662c0c0448b09091200a413d8111061100de0788059006e048c4e28b43011202bc5ac40598662048c4e2808916b100de0918027006e27145a1808903422d6402c855d09121a6406f843880f727240448b610912022a03cc10d022a2c2c0918b5a80e72d9c0868b0f0586048c5af406b80e601d404e4063829a034a027cd671ac60cc403f404b820603ec62d4025977a163c5e5401989360cca007c041001e006414582c7059a02e4149802900b60b1c30f827108690066007853f059a010400c859f1ea6012c35881af00f50066007853f0082055405c82cd058e06dc061809f00c604640438019092a3e4473a8e0e803302e41be804f00321ac40bc807a801f0a2c14282cd1bd601041638079001e030421a806b005201840fd86f11d5a0092060c0b302be01dc02082c700f236cc0148deb00d607ec0308e97004b13d421980250a3501c60148deb00b5)) (q (ReplayFast.packedGroup 6 0x3400a401b805a006400b827100360054090805f003d006e590814516cd003628e81bf001900663108004802b008400c852b069e148c00a861f0c42008c0134019800a006415881768033006400d8026803300141388027003202a410940198052009c00e813b083a0ac400c401d805209c405e8027085e0054109813d04620eac04e801c805300140df8029005b0ac40024029817a01b414b402780860d44010c00101cd00661268998802f018c1ae400d9eda3912002c00506a20082002c0050042005c07f80a9001a0064012c60900e100660068021000a03fc49b80a9003208ea006c005002e01e416580150072003200cc0170042001430480fe802f001400b802100d6012c0ee81e1003214ac30f802380b6027a00cc005004201ac02580a901820014010806b0096005c0ee80a904e2006401882d901fe24dc135823a8043001400c801700a609c4073401980320024029801708aa003402581d703c236cc010801704e21154006804b018200640048455001a012c00b81dd000a0e8433c84f68033005c22a800d0096001400c8679004636cc0ee802504e213dc060402588aa16d42df82a701b600ac21683a30b81008e00c867908aa003400b804b03c2075c01180250b6a16fc15380db00560e5c2164025802e1154006804b03ae0784011802186960e7406d401988aa003400b804b03c2075c00c80210047187c06f86350695008600b8455001a012c0eb81dd03c200fc6d9808f0161006622a800d0096030422a800d0096005c0ee800506a20e8200bc0050032084c00b80050032084c09e835108aa084c05480731b660374069401d819600a200bc009002d006600280190cf2028a00dc937021d00660028058802f0014067400d800a01e40068017148a33740048917003204ac33c8937015601145474019800a01e400b800d19ba002448b8019015601ac142810900aa2a3a00bc00500f2005c09580190266141a00cc2711cea145430f8aaf073e016c060401782ae0034002893701fe245a006c00500f20c742b0855f0cf209c40554005808200140a580790032001400b800d028e2e5c33c8107170e0184090802515de01c405c805c8033001400b800d00960b0c0208063020e01840a5801b003205345df401b829a2f4200cc58f010d001600b800d000a01e400c8bcf0286327433c81070176010403080b91a4e35940af858f01a9006600b800d000a003c02582c3038e0104016835d0cf2041c030801902921ce45e18be10172163c03a401997ae10dc6a08d2b1aea312c205803509b6068405080270b51005e00b800d016600cc002800f00f2023c309827100ba041c08680190176051c133401980960b0c0614017800a36c402d400d800200341618017000a01e400c84a51d5a1364041806e803300140214017800a005c021400d801e02640168005003201ec007812d0c2600140838043094a05740b983470046003431740198082003c04c8f65009500166d98065001e36cc002804b058600b4023807d003202cc22c80e1074615941e1401983720b0c6d980411eca083c033847a800b00146d9803e800b3934020800f017e023c002801900e2021400e801b082205c40f880b301d60fc200ec041001e001400c8071010a36cc03c808f00fa01dc3588527019a39340be8099017e007402482650a8a024200ecdf71c9a01041028191014e008400e82f91c8a146429c84f3099206742658def01e2035c01d4019818e02043094005819a39346d98079011e01f40be800f013201fc6fb8041014a022c04480c70032092418384f301e2043426c80a70a5a10541728539033a00142c48def03fe00bc12c80d9006d01f602081b900fa02c2070cdb301b711e4001847c80f3221414f8078816302c423c40499ec20122033c58700cd00fe2c3803e813b0274024409f813e012206ac0f50091034670a804880eb01d402440bf817e012202dc58700b503367c18048819709d402440c3831e0122060c653009102b62c380ac816f161c06840b5844e0122058c345009102be2c382e080bb017402440a58de2012204dca330091023e17680488117185c024408796d60122042c4f9009102062c9804880ff15e4024407d8ab2012203bc557009101c62cf804880db08dc7a840558152023a011c5f1004609ba027c1c904a101360018072809304bc6d9899500aa229c03b806d11c236cc4ca85e107ce0124103804f0b9a08d46ed898d009a1b242048071130d01de024897680e312c42a384d080930124036c51d123901ae16d80150131012648e862100da01ac453804f1b4a1c4434382a11302238411a824f02da01244c3406d8c4223840368995009e17344ad8c930e3619347cf806b80d62172036cdb5130101ae72082a3027d0156321804e807f00fc02a401585820104035807700da19e41608041044a088c00a80ff0ac101b6038806b044e0ae416082c50082026c03e8679025607e4283807f00da0ad4076407f826609f203ec06b0582010403b407180d60b04020807100ef07e40554071858a17bc11382c1008219e4038843b01c2043c06d842303e501c61a8856080db089c16281db02ea09b415a801d04b6298c077406b843a0ac4066405780ae0262033c02b059a37dc7268a7f0201010e035806d06a2019c33c8df71c9a041c02183071bd6) (q (ReplayFast.packedGroup 3 0x2bc183810d1e0204b41b4805101190056008851d000e055c00a8017801e026401e8998802b015c26e86090631004e0068129078e19e4022822e8007000c00640118026004400b804c8027004400b82ab0026277c0068da90a2a002423e8213073e0252009c0170a3a06fc1558015052d004600b851d055606fc4ef8621001a36a40e18deb052e036c23b800b0b6616ec2e3823d0b0a09840098321002200ac0348271012e0e8c267804f0126026c05b8212802f003c15581bf0082026401e8296802b3d44117400d800a00541588019001a005a00cc2b1002a006c0a68147003209c4006811f0191006e01680050036) (ReplayFast.packedGroup 2 0x282b1000e0004004800c8003000c00083f28007001c001851d018a00443178166800f1474008800702ae002c6748ead00020fcc0b480b908b1002e00580b5002e002c05a80110a3a001c6d486210026034401284dc8017003c0058dea801f00346d480110c420054009800f1c9a37dc19980c7015a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20436 : (runProg 6 (evenMask 217) (s20436,get4 s20436 0) p20436).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5960 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5964 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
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
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h13 h14 h15 h46 h64 h78 h79 h87 h90 h96 h106 h109 h124
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u77 := (R u13 Z599 13)
  have u9 := (R u15 (R u14 (R u13 Z600 13) 14) 15)
  have u5 := (R u15 (R u14 (R u13 Z601 13) 14) 15)
  have u29 := (R u15 (R u14 (R u13 Z602 13) 14) 15)
  have u45 := (R u15 (R u14 (R u13 Z603 13) 14) 15)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s20436 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4671,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u87 Z1167 87),Z6114,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2196,Z7072,Z2196,Z2196⟩,(R u124 Z3087 124)⟩,⟨⟨(R u65 Z214 65),(R (R (R Z5330 u29 29) u90 90) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1419 u32 32) u60 60),Z6440,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2459,(R Z7223 u46 46),Z2459,Z2459⟩,Z3548⟩,⟨⟨(R u4 Z564 4),(R (R Z5542 u29 29) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1765,Z6737,Z1765,Z1765⟩,⟨Z2704,(R Z7483 u46 46),Z2704,Z2704⟩,Z3841⟩,⟨⟨Z926,(R (R Z5819 u45 45) u109 109),Z926,Z926⟩,⟨Z1974,Z6886,Z1974,Z1974⟩,⟨(R u117 Z2846 117),(R Z7823 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4418 u29 29)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5074 u29 29) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 Z1212 87),Z6176,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2228,Z7098,Z2228,Z2228⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z340 4),(R (R Z5381 u90 90) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u14 Z1520 14),Z6540,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2495,Z7259,Z2495,Z2495⟩,Z3642⟩,⟨⟨(R u14 (R u13 Z657 13) 14),(R (R (R Z5565 u29 29) u45 45) u109 109),(R u14 (R u13 Z657 13) 14),(R u14 (R u13 Z657 13) 14)⟩,⟨Z1818,Z6761,Z1818,Z1818⟩,⟨(R u117 Z2738 117),(R Z7619 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3889⟩,⟨⟨(R u4 Z987 4),Z5852,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2018,Z6912,Z2018,Z2018⟩,(R Z2911 u128 128),(R (R Z4522 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5113 u29 29),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1299,Z6306,Z1299,Z1299⟩,⟨(R u124 Z2278 124),(R Z7133 u46 46),(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u64 Z3266 64)⟩,⟨⟨(R u68 Z378 68),(R Z5417 u90 90),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1634 96),Z6602,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2581,Z7423,Z2581,Z2581⟩,Z3713⟩,⟨⟨(R u15 Z714 15),(R (R Z5680 u45 45) u109 109),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u68 Z1859 68),(R Z6814 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2755 53),Z7702,(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R (R Z4274 u90 90) u106 106)⟩,⟨⟨(R u117 (R u87 Z1065 87) 117),Z5986,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2060,(R Z6978 u46 46),Z2060,Z2060⟩,(R u121 Z2941 121),(R Z4582 u106 106)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5171 u45 45) u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1364,Z6362,Z1364,Z1364⟩,⟨(R u15 Z2411 15),(R Z7168 u46 46),(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3424⟩,⟨⟨(R Z517 u9 9),(R (R Z5484 u45 45) u109 109),(R Z517 u9 9),(R Z517 u9 9)⟩,⟨(R u65 Z1689 65),(R Z6676 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2647,Z7453,Z2647,Z2647⟩,Z3782⟩,⟨⟨(R u1 Z814 1),Z5738,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1950 u46 46),Z6850,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2787 117),Z7754,(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4374 u29 29)⟩,⟨⟨Z1122,Z6042,Z1122,Z1122⟩,⟨Z2081,Z7024,Z2081,Z2081⟩,(R u57 Z3011 57),(R (R Z4626 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4685,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1176 87),Z6132,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2210,Z7077,Z2210,Z2210⟩,(R u124 Z3098 124)⟩,⟨⟨Z270,(R (R Z5334 u29 29) u90 90),Z270,Z270⟩,⟨(R u124 Z1430 124),(R Z6478 u46 46),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u64 Z2471 64),Z7235,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3568⟩,⟨⟨(R u68 Z580 68),(R (R Z5547 u29 29) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1789,Z6742,Z1789,Z1789⟩,⟨(R u124 Z2709 124),Z7513,(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3868⟩,⟨⟨(R Z942 u23 23),(R (R Z5826 u45 45) u109 109),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1982,Z6892,Z1982,Z1982⟩,⟨(R u64 Z2876 64),Z7834,(R u64 Z2876 64),(R u64 Z2876 64)⟩,Z4480⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5086 u90 90),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u96 Z1219 96),Z6202,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2237,Z7112,Z2237,Z2237⟩,(R Z3206 u128 128)⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5395 u45 45) u90 90) u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1551 u78 78) u90 90),Z6550,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R Z2503 u128 128),Z7275,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3651⟩,⟨⟨(R u14 Z664 14),(R Z5571 u29 29),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u4 Z1828 4),Z6784,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2742 117),(R Z7656 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R Z4126 u90 90)⟩,⟨⟨(R u68 Z1004 68),Z5868,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2026,Z6935,Z2026,Z2026⟩,(R u57 Z2929 57),Z4545⟩⟩,⟨⟨⟨(R u4 Z149 4),Z5137,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1310,Z6316,Z1310,Z1310⟩,⟨Z2388,(R Z7141 u46 46),Z2388,Z2388⟩,(R u64 (R Z3285 u60 60) 64)⟩,⟨⟨(R u65 Z422 65),(R Z5424 u29 29),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1640 96),(R Z6616 u46 46),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2598,(R Z7430 u46 46),Z2598,Z2598⟩,Z3722⟩,⟨⟨(R u15 (R u13 Z719 13) 15),Z5691,(R u15 (R u13 Z719 13) 15),(R u15 (R u13 Z719 13) 15)⟩,⟨(R u68 Z1864 68),(R Z6825 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2759 53),(R Z7719 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z4294 u90 90)⟩,⟨⟨Z1082,Z5996,Z1082,Z1082⟩,⟨Z2066,(R Z6988 u46 46),Z2066,Z2066⟩,(R u121 Z2945 121),(R (R Z4590 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5179,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1377,Z6374,Z1377,Z1377⟩,⟨(R u15 Z2421 15),Z7192,(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3454⟩,⟨⟨(R Z541 u79 79),Z5493,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1706,Z6713,Z1706,Z1706⟩,⟨Z2661,(R Z7457 u46 46),Z2661,Z2661⟩,Z3787⟩,⟨⟨Z864,(R (R (R Z5766 u45 45) u106 106) u109 109),Z864,Z864⟩,⟨Z1961,Z6857,Z1961,Z1961⟩,⟨(R u53 Z2807 53),Z7760,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R (R Z4384 u29 29) u106 106)⟩,⟨⟨Z1126,Z6054,Z1126,Z1126⟩,⟨(R u121 Z2123 121),Z7034,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3015 57),(R (R Z4633 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4702,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1180 87),Z6140,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2216,Z7084,Z2216,Z2216⟩,(R u124 Z3102 124)⟩,⟨⟨(R Z280 u78 78),(R (R (R Z5355 u45 45) u90 90) u109 109),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1496 u77 77),Z6486,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2481,Z7248,Z2481,Z2481⟩,Z3581⟩,⟨⟨(R u68 Z587 68),(R Z5552 u29 29),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1802,Z6749,Z1802,Z1802⟩,⟨(R u53 Z2722 53),(R Z7542 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3876⟩,⟨⟨Z967,(R (R Z5831 u45 45) u109 109),Z967,Z967⟩,⟨Z2004,Z6902,Z2004,Z2004⟩,Z2891,Z4488⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5095,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u96 Z1228 96),(R Z6218 u46 46),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2241,Z7118,Z2241,Z2241⟩,(R u64 Z3221 64)⟩,⟨⟨(R u68 Z361 68),(R Z5401 u90 90),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 (R u87 Z1581 87) 96),Z6562,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7399,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3691⟩,⟨⟨(R u15 (R u13 Z706 13) 15),(R Z5582 u29 29),(R u15 (R u13 Z706 13) 15),(R u15 (R u13 Z706 13) 15)⟩,⟨(R u4 Z1836 4),(R Z6789 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2747 117),(R Z7669 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R (R Z4158 u45 45) u109 109)⟩,⟨⟨(R u68 Z1012 68),Z5958,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2030,Z6939,Z2030,Z2030⟩,(R u121 Z2933 121),(R Z4556 u106 106)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5155 u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1314,Z6330,Z1314,Z1314⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z7152,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,Z3337⟩,⟨⟨(R u14 Z453 14),Z5447,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u96 Z1649 96),Z6634,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2608,(R Z7440 u46 46),Z2608,Z2608⟩,Z3730⟩,⟨⟨(R u15 Z723 15),(R (R (R Z5709 u45 45) u106 106) u109 109),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u117 Z1909 117),Z6830,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2763 53),(R Z7737 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z4309 u90 90)⟩,⟨⟨Z1101,Z6006,Z1101,Z1101⟩,⟨Z2071,Z7003,Z2071,Z2071⟩,(R u57 Z2954 57),Z4605⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5188,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1390,(R Z6386 u46 46),Z1390,Z1390⟩,⟨Z2444,Z7196,Z2444,Z2444⟩,Z3498⟩,⟨⟨Z546,(R (R Z5522 u29 29) u106 106),Z546,Z546⟩,⟨Z1734,Z6722,Z1734,Z1734⟩,⟨Z2667,(R Z7470 u46 46),Z2667,Z2667⟩,Z3806⟩,⟨⟨Z888,(R Z5778 u106 106),Z888,Z888⟩,⟨Z1965,(R Z6870 u46 46),Z1965,Z1965⟩,⟨(R u53 Z2820 53),Z7784,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4394 u29 29)⟩,⟨⟨(R u87 Z1158 87),Z6078,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R Z2158 u46 46),Z7043,(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u124 (R u121 Z3029 121) 124),(R (R Z4642 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4720,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1207 u23 23) u32 32),(R Z6156 u46 46),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2222,(R Z7091 u46 46),Z2222,Z2222⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z329 u79 79),(R Z5362 u90 90),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1500,(R Z6520 u46 46),Z1500,Z1500⟩,⟨Z2487,Z7252,Z2487,Z2487⟩,Z3613⟩,⟨⟨Z595,(R (R (R Z5560 u29 29) u45 45) u109 109),Z595,Z595⟩,⟨Z1813,Z6755,Z1813,Z1813⟩,⟨(R u53 Z2728 53),Z7558,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3881⟩,⟨⟨(R u4 Z978 4),Z5839,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2009,Z6908,Z2009,Z2009⟩,(R Z2906 u128 128),(R Z4513 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z5107 u29 29) u45 45) u109 109),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u121 Z1277 121),Z6294,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2267 u60 60),Z7128,(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u68 Z371 68),(R Z5410 u90 90),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 (R u87 Z1588 87) 96),(R Z6588 u46 46),(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7407 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3707⟩,⟨⟨(R u15 Z710 15),(R (R (R Z5664 u45 45) u106 106) u109 109),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u68 Z1851 68),Z6798,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2751 117),(R Z7683 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z4182⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),Z5970,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z2055,Z6943,Z2055,Z2055⟩,(R u121 Z2937 121),(R Z4566 u106 106)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5166 u45 45) u109 109),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1349,Z6340,Z1349,Z1349⟩,⟨Z2407,Z7161,Z2407,Z2407⟩,Z3355⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z5465 u45 45) u106 106) u109 109),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z6658 u46 46),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2634,Z7448,Z2634,Z2634⟩,Z3763⟩,⟨⟨(R u14 Z773 14),(R (R Z5725 u45 45) u109 109),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R Z1945 u46 46),Z6842,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2783 117),Z7745,(R u117 Z2783 117),(R u117 Z2783 117)⟩,(R Z4330 u106 106)⟩,⟨⟨Z1113,Z6018,Z1113,Z1113⟩,⟨Z2077,Z7016,Z2077,Z2077⟩,(R u124 (R u121 Z2974 121) 124),Z4620⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5317 u90 90) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1394,Z6418,Z1394,Z1394⟩,⟨(R (R Z2451 u79 79) u109 109),Z7204,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,Z3530⟩,⟨⟨(R u4 Z557 4),(R Z5526 u29 29),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1761,Z6731,Z1761,Z1761⟩,⟨(R u124 Z2697 124),Z7476,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3835⟩,⟨⟨(R Z914 u90 90),(R (R Z5794 u45 45) u109 109),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1970,Z6875,Z1970,Z1970⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7797,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩,(R Z4402 u29 29)⟩,⟨⟨(R u87 Z1163 87),Z6090,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2189,Z7068,Z2189,Z2189⟩,(R u121 Z3039 121),Z4650⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4672,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u87 Z1169 87),Z6121,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2198,Z7073,Z2198,Z2198⟩,(R u124 Z3088 124)⟩,⟨⟨(R u14 Z242 14),(R (R Z5331 u29 29) u90 90),(R u14 Z242 14),(R u14 Z242 14)⟩,⟨(R (R Z1420 u32 32) u60 60),Z6454,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u64 Z2460 64),Z7228,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3550⟩,⟨⟨(R u4 Z566 4),(R (R (R (R Z5543 u29 29) u45 45) u106 106) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1782,Z6738,Z1782,Z1782⟩,⟨Z2705,(R Z7484 u46 46),Z2705,Z2705⟩,Z3854⟩,⟨⟨(R Z938 u23 23),(R (R Z5821 u45 45) u109 109),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1975,Z6889,Z1975,Z1975⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7824,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩,(R Z4420 u29 29)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5080 u45 45) u90 90) u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u96 (R u87 Z1213 87) 96),Z6194,(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2233,(R Z7103 u46 46),Z2233,Z2233⟩,Z3158⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5390 u45 45) u90 90) u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1528 96),Z6542,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2498,Z7260,Z2498,Z2498⟩,Z3644⟩,⟨⟨(R u14 (R u13 Z658 13) 14),(R Z5566 u29 29),(R u14 (R u13 Z658 13) 14),(R u14 (R u13 Z658 13) 14)⟩,⟨(R u4 Z1822 4),Z6780,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2739 117),(R Z7639 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,(R Z3934 u106 106)⟩,⟨⟨(R u4 Z989 4),Z5856,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2021,(R Z6913 u46 46),Z2021,Z2021⟩,(R u57 Z2917 57),(R (R Z4524 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5114 u29 29),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1300,Z6310,Z1300,Z1300⟩,⟨(R u124 Z2285 124),Z7134,(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u68 Z379 68),(R Z5419 u29 29),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1635 96),Z6606,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2582,Z7424,Z2582,Z2582⟩,Z3716⟩,⟨⟨(R u15 (R u13 Z716 13) 15),(R (R Z5681 u45 45) u109 109),(R u15 (R u13 Z716 13) 15),(R u15 (R u13 Z716 13) 15)⟩,⟨(R u68 Z1860 68),Z6819,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2756 53),(R Z7708 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R (R (R Z4281 u45 45) u90 90) u109 109)⟩,⟨⟨(R u117 Z1067 117),Z5990,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2061,Z6979,Z2061,Z2061⟩,(R u121 Z2942 121),(R Z4585 u106 106)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5174,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1370,Z6364,Z1370,Z1370⟩,⟨Z2418,Z7189,Z2418,Z2418⟩,Z3427⟩,⟨⟨Z523,(R (R Z5486 u45 45) u109 109),Z523,Z523⟩,⟨(R u65 Z1694 65),Z6678,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2649,Z7454,Z2649,Z2649⟩,Z3783⟩,⟨⟨(R u65 Z840 65),Z5739,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1952,Z6851,Z1952,Z1952⟩,⟨(R u117 Z2788 117),(R Z7755 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R Z4378 u29 29)⟩,⟨⟨Z1123,Z6044,Z1123,Z1123⟩,⟨Z2082,(R Z7027 u46 46),Z2082,Z2082⟩,(R u57 Z3012 57),(R (R Z4628 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4686,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1177 87),Z6133,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2212,(R Z7078 u46 46),Z2212,Z2212⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R Z275 u78 78),(R (R Z5336 u29 29) u90 90),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u124 (R u96 Z1438 96) 124),(R Z6480 u46 46),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R u64 Z2473 64),Z7238,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3569⟩,⟨⟨(R u68 Z581 68),(R (R Z5549 u29 29) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1791,Z6743,Z1791,Z1791⟩,⟨(R u124 Z2710 124),Z7522,(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3873⟩,⟨⟨(R u87 Z950 87),(R (R Z5827 u45 45) u109 109),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1984,Z6896,Z1984,Z1984⟩,⟨(R u64 Z2877 64),(R Z7837 u46 46),(R u64 Z2877 64),(R u64 Z2877 64)⟩,(R (R Z4481 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5088 u29 29),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u96 Z1222 96),Z6206,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2238,(R Z7114 u46 46),Z2238,Z2238⟩,(R Z3207 u128 128)⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5396 u45 45) u90 90) u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1553,Z6552,Z1553,Z1553⟩,⟨(R Z2504 u128 128),(R Z7279 u46 46),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3674⟩,⟨⟨(R u14 Z666 14),(R Z5573 u29 29),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u4 Z1831 4),Z6785,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2743 117),Z7657,(R u117 Z2743 117),(R u117 Z2743 117)⟩,(R Z4134 u29 29)⟩,⟨⟨(R u68 Z1006 68),Z5871,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2027,Z6936,Z2027,Z2027⟩,(R u121 Z2930 121),Z4552⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z5140 u45 45) u109 109),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1311,Z6318,Z1311,Z1311⟩,⟨(R (R Z2395 u106 106) u109 109),Z7142,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,Z3317⟩,⟨⟨(R u65 Z427 65),(R Z5427 u29 29),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1643 96),Z6618,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2600,Z7432,Z2600,Z2600⟩,Z3725⟩,⟨⟨(R u15 (R u13 Z720 13) 15),Z5692,(R u15 (R u13 Z720 13) 15),(R u15 (R u13 Z720 13) 15)⟩,⟨(R u53 Z1874 53),Z6826,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2760 53),(R Z7723 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4297 u90 90)⟩,⟨⟨Z1088,Z5998,Z1088,Z1088⟩,⟨Z2067,Z6995,Z2067,Z2067⟩,(R u57 Z2951 57),(R (R Z4592 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5182,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1379,Z6378,Z1379,Z1379⟩,⟨Z2432,Z7193,Z2432,Z2432⟩,Z3456⟩,⟨⟨Z543,Z5494,Z543,Z543⟩,⟨Z1712,Z6714,Z1712,Z1712⟩,⟨Z2663,Z7458,Z2663,Z2663⟩,Z3789⟩,⟨⟨Z879,(R (R (R Z5767 u45 45) u106 106) u109 109),Z879,Z879⟩,⟨Z1962,(R Z6859 u46 46),Z1962,Z1962⟩,⟨(R u53 Z2808 53),(R Z7763 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R (R (R Z4389 u29 29) u45 45) u109 109)⟩,⟨⟨Z1127,Z6058,Z1127,Z1127⟩,⟨(R u121 Z2125 121),Z7038,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u124 (R u121 Z3026 121) 124),(R (R Z4634 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1181 87),Z6145,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2219,Z7085,Z2219,Z2219⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨Z281,(R Z5356 u90 90),Z281,Z281⟩,⟨(R Z1497 u77 77),Z6496,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2482,Z7249,Z2482,Z2482⟩,Z3583⟩,⟨⟨(R u68 Z589 68),(R Z5555 u29 29),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1803,Z6750,Z1803,Z1803⟩,⟨(R u53 Z2724 53),Z7543,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3877⟩,⟨⟨Z970,(R (R Z5833 u45 45) u109 109),Z970,Z970⟩,⟨Z2005,Z6904,Z2005,Z2005⟩,Z2897,Z4505⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5103 u29 29),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1235,(R Z6220 u46 46),Z1235,Z1235⟩,⟨Z2242,Z7119,Z2242,Z2242⟩,Z3237⟩,⟨⟨(R u68 Z365 68),(R Z5402 u90 90),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1583 96),Z6570,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7400,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3692⟩,⟨⟨(R u15 (R u13 Z707 13) 15),(R Z5583 u29 29),(R u15 (R u13 Z707 13) 15),(R u15 (R u13 Z707 13) 15)⟩,⟨(R u4 Z1837 4),Z6790,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2748 117),(R Z7674 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R (R Z4159 u45 45) u109 109)⟩,⟨⟨(R u68 Z1013 68),Z5960,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2033,Z6940,Z2033,Z2033⟩,(R u121 Z2934 121),(R (R (R Z4557 u45 45) u106 106) u109 109)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5156 u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1341,(R Z6334 u46 46),Z1341,Z1341⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z7154 u46 46),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3351⟩,⟨⟨(R u14 Z459 14),Z5448,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z6638 u46 46),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2611,Z7444,Z2611,Z2611⟩,Z3732⟩,⟨⟨(R u15 Z725 15),(R Z5713 u106 106),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u117 Z1913 117),(R Z6835 u46 46),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2780 117),Z7738,(R u117 Z2780 117),(R u117 Z2780 117)⟩,(R Z4310 u90 90)⟩,⟨⟨Z1102,Z6010,Z1102,Z1102⟩,⟨Z2072,Z7004,Z2072,Z2072⟩,(R u57 Z2955 57),Z4608⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5189,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1391,(R Z6388 u46 46),Z1391,Z1391⟩,⟨(R Z2448 u109 109),Z7197,(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3500⟩,⟨⟨(R u4 Z548 4),(R Z5523 u29 29),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1735,Z6725,Z1735,Z1735⟩,⟨Z2678,Z7471,Z2678,Z2678⟩,Z3823⟩,⟨⟨Z890,(R Z5784 u106 106),Z890,Z890⟩,⟨Z1966,Z6871,Z1966,Z1966⟩,⟨(R u117 Z2833 117),(R Z7787 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩,(R Z4396 u29 29)⟩,⟨⟨(R u87 Z1160 87),Z6082,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R Z2159 u46 46),Z7044,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 Z3036 121),(R (R Z4645 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4729,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1208 u32 32),Z6157,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2223,Z7092,Z2223,Z2223⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z334,(R Z5369 u90 90),Z334,Z334⟩,⟨(R u14 Z1517 14),Z6524,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2489,(R Z7253 u46 46),Z2489,Z2489⟩,Z3620⟩,⟨⟨(R u14 (R u13 Z653 13) 14),(R (R (R Z5561 u29 29) u45 45) u109 109),(R u14 (R u13 Z653 13) 14),(R u14 (R u13 Z653 13) 14)⟩,⟨Z1814,Z6758,Z1814,Z1814⟩,⟨(R u53 Z2735 53),(R Z7574 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3882⟩,⟨⟨(R u4 Z980 4),Z5841,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2010,Z6909,Z2010,Z2010⟩,(R Z2907 u128 128),Z4517⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5108 u29 29),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 Z1279 121),Z6296,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2274 124),Z7129,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u68 Z372 68),(R Z5411 u90 90),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u87 Z1594 87),Z6590,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7413,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3708⟩,⟨⟨(R u15 Z711 15),(R Z5670 u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u68 Z1853 68),(R Z6802 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2752 117),Z7688,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z4186⟩,⟨⟨(R u117 Z1058 117),Z5974,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2056,Z6948,Z2056,Z2056⟩,(R u121 Z2938 121),(R Z4573 u106 106)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z5167 u45 45) u109 109),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1352,Z6342,Z1352,Z1352⟩,⟨(R u15 Z2408 15),(R Z7163 u46 46),(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3357⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z5466 u106 106),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6662,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2635,(R Z7449 u46 46),Z2635,Z2635⟩,Z3775⟩,⟨⟨(R u96 Z803 96),(R (R Z5728 u45 45) u109 109),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1946 u46 46),Z6843,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2784 117),Z7749,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z4353⟩,⟨⟨Z1114,Z6030,Z1114,Z1114⟩,⟨Z2078,(R Z7018 u46 46),Z2078,Z2078⟩,(R u121 Z2977 121),(R (R Z4622 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5321 u90 90),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1397,Z6422,Z1397,Z1397⟩,⟨(R Z2452 u79 79),Z7205,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3531⟩,⟨⟨(R u4 Z560 4),(R Z5528 u29 29),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1762 u106 106),Z6733,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u124 Z2700 124),Z7477,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3837⟩,⟨⟨(R Z915 u90 90),(R (R Z5795 u45 45) u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1971,(R Z6878 u46 46),Z1971,Z1971⟩,⟨(R u117 Z2843 117),(R Z7804 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4413 u29 29)⟩,⟨⟨(R u87 Z1164 87),Z6092,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2191,Z7069,Z2191,Z2191⟩,(R u121 Z3040 121),Z4652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4674,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u87 Z1172 87),Z6122,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2200,Z7074,Z2200,Z2200⟩,(R u124 Z3092 124)⟩,⟨⟨(R u14 Z243 14),(R (R (R (R Z5332 u29 29) u45 45) u90 90) u109 109),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u124 (R u96 Z1427 96) 124),Z6462,(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,⟨(R u64 Z2462 64),Z7229,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3563⟩,⟨⟨(R u68 Z574 68),(R (R Z5544 u29 29) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1787,Z6739,Z1787,Z1787⟩,⟨(R u124 Z2706 124),Z7490,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3861⟩,⟨⟨(R Z940 u23 23),(R (R Z5822 u45 45) u109 109),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1976,Z6890,Z1976,Z1976⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7827 u46 46),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩,Z4472⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5081 u90 90),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u96 (R u87 Z1216 87) 96),Z6196,(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2234,Z7108,Z2234,Z2234⟩,(R Z3183 u46 46)⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5391 u45 45) u90 90) u109 109),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1530 96),Z6546,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2501 u128 128),(R Z7261 u46 46),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3647⟩,⟨⟨(R u14 (R u13 Z660 13) 14),(R Z5568 u29 29),(R u14 (R u13 Z660 13) 14),(R u14 (R u13 Z660 13) 14)⟩,⟨(R u4 Z1825 4),Z6781,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2740 117),(R Z7648 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3966⟩,⟨⟨(R u68 Z999 68),Z5859,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2024,Z6914,Z2024,Z2024⟩,(R u57 Z2921 57),Z4528⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z5130 u45 45) u109 109),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1302,Z6312,Z1302,Z1302⟩,⟨(R u124 Z2287 124),Z7139,(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R u64 Z3272 64)⟩,⟨⟨(R u65 Z415 65),(R (R Z5421 u29 29) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1637 96),Z6610,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2583,Z7425,Z2583,Z2583⟩,Z3719⟩,⟨⟨(R u15 (R u13 Z717 13) 15),(R (R Z5683 u45 45) u109 109),(R u15 (R u13 Z717 13) 15),(R u15 (R u13 Z717 13) 15)⟩,⟨(R u68 Z1862 68),Z6820,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2757 53),Z7712,(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R (R (R Z4282 u45 45) u90 90) u109 109)⟩,⟨⟨(R u117 Z1069 117),Z5992,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2064,Z6982,Z2064,Z2064⟩,(R u121 Z2943 121),(R Z4588 u106 106)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5176,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1372,Z6370,Z1372,Z1372⟩,⟨(R u15 Z2419 15),Z7190,(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3428⟩,⟨⟨Z529,(R (R Z5487 u45 45) u109 109),Z529,Z529⟩,⟨(R u65 Z1698 65),(R Z6690 u46 46),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,Z7455,Z2659,Z2659⟩,Z3784⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5761 u45 45) u106 106) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1954,(R Z6852 u46 46),Z1954,Z1954⟩,⟨(R u117 Z2789 117),Z7756,(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R (R Z4381 u29 29) u106 106)⟩,⟨⟨Z1124,Z6046,Z1124,Z1124⟩,⟨Z2083,Z7028,Z2083,Z2083⟩,(R u57 Z3013 57),(R (R Z4629 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4690,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1178 87),Z6134,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2214,Z7079,Z2214,Z2214⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R Z276 u78 78),(R (R Z5338 u29 29) u90 90),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u124 (R u96 Z1439 96) 124),Z6482,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨(R u64 Z2474 64),Z7239,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3570⟩,⟨⟨(R u68 Z583 68),(R (R Z5550 u29 29) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1796,(R Z6744 u46 46),Z1796,Z1796⟩,⟨Z2715,Z7528,Z2715,Z2715⟩,Z3874⟩,⟨⟨(R u87 Z956 87),(R (R Z5828 u45 45) u109 109),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1986,(R Z6897 u46 46),Z1986,Z1986⟩,⟨Z2878,(R Z7838 u46 46),Z2878,Z2878⟩,(R (R Z4482 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5092 u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u96 Z1223 96),Z6210,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2239,Z7115,Z2239,Z2239⟩,(R Z3208 u128 128)⟩,⟨⟨(R u4 Z352 4),(R Z5397 u90 90),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u15 Z1572 15),(R Z6556 u46 46),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R Z2505 u128 128),Z7280,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3675⟩,⟨⟨(R u14 Z669 14),(R Z5575 u29 29),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u4 Z1833 4),Z6787,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2744 117),Z7661,(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z4150 u106 106)⟩,⟨⟨(R u68 Z1008 68),Z5927,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2028,Z6937,Z2028,Z2028⟩,(R u121 Z2931 121),(R Z4553 u106 106)⟩⟩,⟨⟨⟨(R u4 Z151 4),Z5144,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1312,Z6322,Z1312,Z1312⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z7148 u46 46),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,Z3331⟩,⟨⟨(R u65 Z428 65),(R Z5430 u29 29),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1644 96),Z6622,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2602,Z7434,Z2602,Z2602⟩,Z3727⟩,⟨⟨(R u15 (R u13 Z721 13) 15),Z5696,(R u15 (R u13 Z721 13) 15),(R u15 (R u13 Z721 13) 15)⟩,⟨(R u117 Z1900 117),Z6827,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2761 53),(R Z7727 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4305 u90 90)⟩,⟨⟨Z1093,Z6000,Z1093,Z1093⟩,⟨Z2068,(R Z6997 u46 46),Z2068,Z2068⟩,(R u57 Z2952 57),Z4596⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5183,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1388,Z6382,Z1388,Z1388⟩,⟨Z2433,Z7194,Z2433,Z2433⟩,Z3488⟩,⟨⟨(R Z544 u79 79),Z5504,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1726,Z6719,Z1726,Z1726⟩,⟨Z2665,Z7459,Z2665,Z2665⟩,Z3791⟩,⟨⟨Z882,(R Z5770 u106 106),Z882,Z882⟩,⟨Z1963,Z6860,Z1963,Z1963⟩,⟨(R u53 Z2817 53),Z7773,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R (R Z4390 u29 29) u45 45) u109 109)⟩,⟨⟨Z1128,Z6070,Z1128,Z1128⟩,⟨Z2151,Z7040,Z2151,Z2151⟩,(R u124 (R u121 Z3027 121) 124),(R (R Z4636 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1182,Z6146,Z1182,Z1182⟩,⟨Z2220,Z7086,Z2220,Z2220⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨(R u87 Z317 87),(R Z5359 u90 90),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R Z1498 u77 77),Z6502,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2484,Z7250,Z2484,Z2484⟩,Z3585⟩,⟨⟨(R u68 Z590 68),(R Z5558 u29 29),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1805,Z6751,Z1805,Z1805⟩,⟨(R u53 Z2725 53),Z7546,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3878⟩,⟨⟨(R u4 Z973 4),(R (R Z5834 u45 45) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2007,Z6905,Z2007,Z2007⟩,Z2901,Z4507⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5105 u29 29) u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u57 Z1239 57),Z6222,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,Z7122,Z2243,Z2243⟩,Z3257⟩,⟨⟨(R u68 Z366 68),(R Z5406 u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 (R u87 Z1584 87) 96),Z6578,(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7401,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3694⟩,⟨⟨(R u15 (R u13 Z708 13) 15),(R Z5586 u29 29),(R u15 (R u13 Z708 13) 15),(R u15 (R u13 Z708 13) 15)⟩,⟨(R u4 Z1838 4),Z6796,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2749 117),(R Z7678 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z4162⟩,⟨⟨(R u68 Z1015 68),Z5962,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2044,Z6941,Z2044,Z2044⟩,(R u121 Z2935 121),(R (R (R Z4560 u45 45) u106 106) u109 109)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z5157 u45 45) u109 109),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1346,(R Z6336 u46 46),Z1346,Z1346⟩,⟨Z2401,(R Z7159 u46 46),Z2401,Z2401⟩,Z3352⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z5449,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R u96 Z1655 96) u128 128),Z6642,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2613,Z7445,Z2613,Z2613⟩,Z3756⟩,⟨⟨Z758,(R (R Z5717 u45 45) u109 109),Z758,Z758⟩,⟨Z1924,Z6839,Z1924,Z1924⟩,⟨(R u117 Z2781 117),Z7743,(R u117 Z2781 117),(R u117 Z2781 117)⟩,(R Z4314 u29 29)⟩,⟨⟨Z1105,(R Z6014 u46 46),Z1105,Z1105⟩,⟨Z2073,(R Z7005 u46 46),Z2073,Z2073⟩,(R u57 Z2956 57),Z4613⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5192,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1392,Z6394,Z1392,Z1392⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z7198 u46 46),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3503⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5524 u29 29) u45 45) u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1736,(R Z6727 u46 46),Z1736,Z1736⟩,⟨(R Z2690 u60 60),Z7474,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3830⟩,⟨⟨(R Z911 u90 90),(R (R Z5789 u45 45) u109 109),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1967,Z6872,Z1967,Z1967⟩,⟨(R u117 Z2834 117),Z7788,(R u117 Z2834 117),(R u117 Z2834 117)⟩,(R Z4398 u29 29)⟩,⟨⟨(R u87 Z1161 87),(R Z6086 u46 46),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R Z2161 u46 46),(R Z7049 u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z3037 121),(R (R Z4646 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4730,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 (R u87 Z1210 87) 96),Z6158,(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2224,Z7096,Z2224,Z2224⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z335 4),(R (R Z5378 u90 90) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1518,Z6534,Z1518,Z1518⟩,⟨Z2491,Z7254,Z2491,Z2491⟩,Z3633⟩,⟨⟨(R u14 (R u13 Z654 13) 14),(R (R (R Z5562 u29 29) u45 45) u109 109),(R u14 (R u13 Z654 13) 14),(R u14 (R u13 Z654 13) 14)⟩,⟨Z1815,Z6759,Z1815,Z1815⟩,⟨(R u53 Z2736 53),Z7578,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3883⟩,⟨⟨(R u4 Z982 4),Z5842,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2011,Z6910,Z2011,Z2011⟩,(R Z2909 u128 128),Z4520⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5109 u29 29),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 Z1280 121),Z6298,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2275,Z7131,Z2275,Z2275⟩,(R Z3261 u128 128)⟩,⟨⟨(R u68 Z373 68),(R Z5413 u90 90),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u87 Z1597 87),Z6592,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2560,Z7414,Z2560,Z2560⟩,Z3710⟩,⟨⟨(R u15 Z712 15),(R Z5671 u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u68 Z1854 68),Z6803,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2753,Z7694,Z2753,Z2753⟩,(R (R Z4258 u29 29) u90 90)⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),Z5978,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2058,Z6972,Z2058,Z2058⟩,(R u121 Z2939 121),(R Z4574 u106 106)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5168 u45 45) u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1355,Z6350,Z1355,Z1355⟩,⟨Z2409,Z7164,Z2409,Z2409⟩,Z3359⟩,⟨⟨Z493,(R Z5467 u106 106),Z493,Z493⟩,⟨Z1659,Z6666,Z1659,Z1659⟩,⟨Z2639,Z7450,Z2639,Z2639⟩,Z3778⟩,⟨⟨(R u96 Z804 96),(R (R Z5730 u45 45) u109 109),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1948 u46 46),(R Z6844 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2785 117),(R Z7750 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z4361⟩,⟨⟨Z1116,Z6034,Z1116,Z1116⟩,⟨Z2079,Z7019,Z2079,Z2079⟩,Z2999,(R (R Z4624 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5325 u90 90),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1415 u32 32),Z6426,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2453 u79 79) u109 109),Z7212,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,Z3546⟩,⟨⟨(R u4 Z561 4),(R Z5531 u29 29),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1763 u106 106),Z6735,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u124 Z2701 124),(R Z7479 u46 46),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3839⟩,⟨⟨(R Z916 u90 90),Z5796,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1972,(R Z6879 u46 46),Z1972,Z1972⟩,⟨(R u117 Z2844 117),(R Z7812 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z4414 u29 29)⟩,⟨⟨(R u87 Z1165 87),Z6094,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2193,Z7070,Z2193,Z2193⟩,(R u121 Z3041 121),Z4660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z4676,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,⟨(R u87 Z1175 87),Z6130,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2207,Z7076,Z2207,Z2207⟩,(R u124 Z3094 124)⟩,⟨⟨(R u14 Z248 14),(R (R Z5333 u29 29) u90 90),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u124 Z1429 124),Z6470,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u64 Z2464 64),(R Z7234 u46 46),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3566⟩,⟨⟨(R u68 Z577 68),(R (R Z5545 u29 29) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1788,Z6740,Z1788,Z1788⟩,⟨(R u124 Z2707 124),Z7512,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3866⟩,⟨⟨Z941,(R (R Z5824 u45 45) u109 109),Z941,Z941⟩,⟨Z1977,Z6891,Z1977,Z1977⟩,⟨Z2859,(R Z7833 u46 46),Z2859,Z2859⟩,(R Z4474 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5084 u90 90),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u96 (R u87 Z1217 87) 96),Z6200,(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2236,Z7109,Z2236,Z2236⟩,(R Z3205 u128 128)⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5393 u45 45) u90 90) u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1541 96),Z6548,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2502,Z7262,Z2502,Z2502⟩,Z3649⟩,⟨⟨(R u14 Z663 14),(R Z5570 u29 29),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u4 Z1827 4),Z6783,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2741 117),Z7649,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3970⟩,⟨⟨(R u68 Z1002 68),Z5862,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2025,Z6934,Z2025,Z2025⟩,(R u57 Z2928 57),Z4537⟩⟩,⟨⟨⟨(R u4 Z148 4),Z5136,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1305,Z6314,Z1305,Z1305⟩,⟨(R Z2290 u106 106),Z7140,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u64 Z3278 64)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5423 u29 29) u45 45) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1638 96),(R Z6614 u46 46),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2585,Z7428,Z2585,Z2585⟩,Z3721⟩,⟨⟨(R u15 (R u13 Z718 13) 15),(R (R Z5686 u45 45) u109 109),(R u15 (R u13 Z718 13) 15),(R u15 (R u13 Z718 13) 15)⟩,⟨(R u68 Z1863 68),Z6823,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2758 53),(R Z7714 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4286 u90 90)⟩,⟨⟨Z1076,Z5994,Z1076,Z1076⟩,⟨Z2065,Z6983,Z2065,Z2065⟩,(R u121 Z2944 121),(R (R Z4589 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5177,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1375,Z6372,Z1375,Z1375⟩,⟨(R u15 Z2420 15),Z7191,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3430⟩,⟨⟨(R Z540 u79 79),Z5492,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u65 Z1700 65),(R Z6692 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2660,Z7456,Z2660,Z2660⟩,Z3786⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5764 u45 45) u106 106) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1959,Z6853,Z1959,Z1959⟩,⟨Z2805,(R Z7759 u46 46),Z2805,Z2805⟩,(R (R Z4382 u29 29) u106 106)⟩,⟨⟨Z1125,Z6050,Z1125,Z1125⟩,⟨(R u57 Z2086 57),(R Z7031 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3014 57),(R (R Z4632 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4692,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1179 87),Z6138,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2215,Z7083,Z2215,Z2215⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨Z277,(R (R Z5339 u29 29) u90 90),Z277,Z277⟩,⟨Z1495,Z6484,Z1495,Z1495⟩,⟨(R Z2476 u46 46),(R Z7244 u46 46),(R Z2476 u46 46),(R Z2476 u46 46)⟩,Z3575⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5551 u29 29) u45 45) u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1797,Z6745,Z1797,Z1797⟩,⟨(R u53 Z2721 53),(R Z7535 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3875⟩,⟨⟨(R u87 Z961 87),(R (R Z5830 u45 45) u109 109),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1995,Z6898,Z1995,Z1995⟩,⟨(R u64 Z2879 64),(R Z7843 u46 46),(R u64 Z2879 64),(R u64 Z2879 64)⟩,(R (R Z4484 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5094 u45 45) u109 109),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u96 Z1226 96),Z6214,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2240,Z7116,Z2240,Z2240⟩,(R u64 Z3218 64)⟩,⟨⟨(R u4 Z353 4),(R Z5399 u90 90),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1580 96),Z6560,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2506 u128 128),(R Z7287 u46 46),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3677⟩,⟨⟨(R (R u14 Z678 14) u46 46),(R Z5576 u29 29),(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R u4 Z1834 4),Z6788,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2745 117),(R Z7663 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R (R Z4157 u45 45) u109 109)⟩,⟨⟨(R u68 Z1010 68),Z5954,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2029,Z6938,Z2029,Z2029⟩,(R u121 Z2932 121),(R Z4554 u106 106)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z5149 u45 45) u106 106) u109 109),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1313,Z6326,Z1313,Z1313⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z7149,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,Z3333⟩,⟨⟨(R Z436 u77 77),(R Z5444 u106 106),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u96 Z1646 96),Z6630,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2607,Z7435,Z2607,Z2607⟩,Z3729⟩,⟨⟨(R u15 Z722 15),Z5697,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u117 Z1903 117),Z6829,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2762 53),Z7733,(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z4306 u90 90)⟩,⟨⟨Z1097,Z6002,Z1097,Z1097⟩,⟨Z2070,Z6998,Z2070,Z2070⟩,(R u57 Z2953 57),Z4600⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5186,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1389,Z6384,Z1389,Z1389⟩,⟨Z2435,Z7195,Z2435,Z2435⟩,Z3489⟩,⟨⟨(R Z545 u79 79),Z5508,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1729,Z6721,Z1729,Z1729⟩,⟨Z2666,(R Z7464 u46 46),Z2666,Z2666⟩,Z3799⟩,⟨⟨Z885,(R Z5777 u106 106),Z885,Z885⟩,⟨Z1964,(R Z6865 u46 46),Z1964,Z1964⟩,⟨(R u53 Z2818 53),Z7782,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R (R Z4392 u29 29) u45 45) u109 109)⟩,⟨⟨(R u87 Z1156 87),Z6074,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R Z2157 u46 46),Z7042,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u124 (R u121 Z3028 121) 124),(R (R Z4641 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1203 u23 23) u32 32),(R Z6154 u46 46),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2221,Z7087,Z2221,Z2221⟩,Z3105⟩,⟨⟨(R u87 Z323 87),(R Z5361 u90 90),(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R Z1499 u77 77),Z6510,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2485,Z7251,Z2485,Z2485⟩,Z3586⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5559 u29 29) u45 45) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1808,Z6754,Z1808,Z1808⟩,⟨(R u53 Z2726 53),(R Z7553 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3880⟩,⟨⟨(R u4 Z976 4),(R (R Z5837 u45 45) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2008,Z6907,Z2008,Z2008⟩,Z2904,Z4512⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5106 u29 29),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u121 Z1274 121),Z6224,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2264,(R Z7124 u46 46),Z2264,Z2264⟩,(R Z3258 u128 128)⟩,⟨⟨(R u68 Z367 68),(R Z5407 u90 90),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1586 96),Z6582,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7402,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3696⟩,⟨⟨(R u15 (R u13 Z709 13) 15),Z5659,(R u15 (R u13 Z709 13) 15),(R u15 (R u13 Z709 13) 15)⟩,⟨(R u68 Z1848 68),Z6797,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2750 117),(R Z7682 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z4181⟩,⟨⟨(R u68 Z1016 68),Z5964,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2052,(R Z6942 u46 46),Z2052,Z2052⟩,(R u121 Z2936 121),(R Z4562 u106 106)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5165 u45 45) u109 109),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1347,Z6338,Z1347,Z1347⟩,⟨Z2406,Z7160,Z2406,Z2406⟩,Z3353⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z5452,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R u96 Z1656 96) u128 128),Z6654,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2623,Z7447,Z2623,Z2623⟩,Z3762⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z5721,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1937,Z6840,Z1937,Z1937⟩,⟨(R u117 Z2782 117),(R Z7744 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R Z4329 u106 106)⟩,⟨⟨Z1110,(R Z6016 u46 46),Z1110,Z1110⟩,⟨Z2076,Z7006,Z2076,Z2076⟩,(R u124 (R u121 Z2973 121) 124),Z4616⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5313 u29 29) u90 90),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1393,Z6410,Z1393,Z1393⟩,⟨(R (R Z2450 u79 79) u109 109),Z7199,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,Z3505⟩,⟨⟨(R u4 Z555 4),(R Z5525 u29 29),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1760 u106 106),Z6728,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u124 Z2694 124),(R Z7475 u46 46),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3833⟩,⟨⟨Z913,(R (R Z5792 u45 45) u109 109),Z913,Z913⟩,⟨Z1968,(R Z6874 u46 46),Z1968,Z1968⟩,⟨(R u117 Z2835 117),(R Z7791 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩,(R Z4400 u29 29)⟩,⟨⟨(R u87 Z1162 87),(R Z6088 u46 46),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R Z2162 u46 46),Z7050,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 Z3038 121),(R (R Z4648 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4732,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1211 87),Z6174,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2225,Z7097,Z2225,Z2225⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z339 4),(R (R Z5380 u90 90) u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u14 Z1519 14),Z6538,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2493,Z7255,Z2493,Z2493⟩,Z3639⟩,⟨⟨(R u14 (R u13 Z655 13) 14),(R (R (R Z5564 u29 29) u45 45) u109 109),(R u14 (R u13 Z655 13) 14),(R u14 (R u13 Z655 13) 14)⟩,⟨Z1816,(R Z6760 u46 46),Z1816,Z1816⟩,⟨(R u117 Z2737 117),Z7588,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3884⟩,⟨⟨(R u4 Z984 4),Z5848,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2012,Z6911,Z2012,Z2012⟩,(R Z2910 u128 128),(R (R Z4521 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5111 u29 29),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1282 u90 90),Z6302,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u124 Z2276 124),Z7132,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3263⟩,⟨⟨(R u68 Z377 68),(R Z5414 u90 90),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1633 96),Z6594,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2576,(R Z7419 u46 46),Z2576,Z2576⟩,Z3712⟩,⟨⟨(R u15 Z713 15),Z5675,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u68 Z1857 68),Z6809,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2754 53),(R Z7701 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R (R Z4273 u90 90) u106 106)⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),Z5982,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2059,Z6973,Z2059,Z2059⟩,(R u121 Z2940 121),(R Z4581 u106 106)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5170 u45 45) u109 109),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1358,Z6354,Z1358,Z1358⟩,⟨(R u15 Z2410 15),(R Z7167 u46 46),(R u15 Z2410 15),(R u15 Z2410 15)⟩,Z3422⟩,⟨⟨(R u15 Z512 15),(R Z5472 u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u1 Z1663 1),(R Z6674 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2645,Z7451,Z2645,Z2645⟩,Z3780⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5731 u45 45) u109 109),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1949 u46 46),Z6845,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2786 117),Z7751,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z4368⟩,⟨⟨Z1119,Z6036,Z1119,Z1119⟩,⟨Z2080,(R Z7023 u46 46),Z2080,Z2080⟩,(R u57 Z3010 57),(R (R Z4625 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5328 u29 29) u90 90),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1418 u60 60),(R Z6436 u46 46),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2454,Z7217,Z2454,Z2454⟩,Z3547⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5534 u29 29) u45 45) u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1764 u106 106),Z6736,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u124 Z2703 124),Z7480,(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3840⟩,⟨⟨Z917,Z5802,Z917,Z917⟩,⟨Z1973,Z6884,Z1973,Z1973⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7819 u46 46),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩,(R Z4416 u29 29)⟩,⟨⟨(R u87 Z1166 87),Z6110,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2194,Z7071,Z2194,Z2194⟩,(R u124 Z3086 124),Z4668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20436 ok20436)
