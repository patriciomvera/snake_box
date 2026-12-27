import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s33873 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3359083) (lf 127556100358206) (lf 90119)) (node (lf 3288670245) (lf 1008918473160097820) (lf 3288670245) (lf 3288670245)) (node (lf 981896882577490058) (lf 1144039658134208590) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1941733) (lf 7231979437793722482700) (lf 1941733) (lf 1941733))) (node (node (lf 1138699) (lf 126452763508764) (lf 1138699) (lf 1138699)) (node (lf 131403519221903) (lf 918829987132964910) (lf 131403519221903) (lf 131403519221903)) (node (lf 8855446076609772716176) (lf 9371972933313251541088) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1126034062429536434) (lf 6493974571253223391252) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 14161191059) (lf 117661435486284) (lf 14161191059) (lf 14161191059)) (node (lf 104465954128038) (lf 1008923976355545140) (lf 104465954128038) (lf 104465954128038)) (node (lf 138553499295962) (lf 124807187529760) (lf 138553499295962) (lf 138553499295962)) (node (lf 3514795) (lf 114359276273686) (lf 3514795) (lf 3514795))) (node (node (lf 1279039888305635348) (lf 1080987064797626464) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14161584323) (lf 9371981919621785370682) (lf 14161584323) (lf 14161584323)) (node (lf 1044962122311188646) (lf 13959454800) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3522875) (lf 7674737337554715590692) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597575) (lf 3449251) (lf 972886377472131142) (lf 1597575)) (node (lf 8560118009301034123428) (lf 125351037141020) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724033677) (lf 1035947767908483156) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114734831) (lf 81373390077966) (lf 17114734831) (lf 17114734831))) (node (node (lf 7453250302387237781643) (lf 117659422220334) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124826914795094032) (lf 1135002771931168814) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12544308434414017740820) (lf 1022407284762116108) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443580601) (lf 90169885884436) (lf 16443580601) (lf 16443580601))) (node (node (lf 98966248267908) (lf 138547391594574) (lf 98966248267908) (lf 98966248267908)) (node (lf 1531963) (lf 9372026952319524274228) (lf 1531963) (lf 1531963)) (node (lf 12986944728738332016672) (lf 124809335046180) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244303) (lf 118757591285786) (lf 3244303) (lf 3244303))) (node (node (lf 104464343318678) (lf 1135033558995271782) (lf 104464343318678) (lf 104464343318678)) (node (lf 1026930679425286276) (lf 1035940071327039564) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257833) (lf 6493893502061884063756) (lf 15638257833) (lf 15638257833)) (node (lf 3293511) (lf 12617908272) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1613957) (lf 3539327) (lf 15570108510) (lf 1613957)) (node (lf 12684976269) (lf 1144034160575987740) (lf 12684976269) (lf 12684976269)) (node (lf 52232104534031) (lf 1144052852273938516) (lf 52232104534031) (lf 52232104534031)) (node (lf 132507192074417) (lf 120958896685070) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11745222795) (lf 1008905281503756340) (lf 11745222795) (lf 11745222795)) (node (lf 1466531) (lf 9371972905825460846638) (lf 1466531) (lf 1466531)) (node (lf 1549287205720621080) (lf 1022431474152505358) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 2056379) (lf 104463537258516) (lf 2056379) (lf 2056379))) (node (node (lf 2214797333) (lf 138547391594580) (lf 2214797333) (lf 2214797333)) (node (lf 12685107381) (lf 1080966172667134010) (lf 12685107381) (lf 12685107381)) (node (lf 1876195) (lf 124809335144496) (lf 1876195) (lf 1876195)) (node (lf 3277083) (lf 882808891795603488) (lf 3277083) (lf 3277083))) (node (node (lf 2885984291) (lf 1026916379263352860) (lf 2885984291) (lf 2885984291)) (node (lf 5436416071) (lf 8486529206778466173004) (lf 5436416071) (lf 5436416071)) (node (lf 811083) (lf 8559955859918876213260) (lf 811083) (lf 811083)) (node (lf 3424597) (lf 7231979461982978293816) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1106053) (lf 9060335644) (lf 1106053) (lf 1106053)) (node (lf 34637904994347) (lf 6862999539014284247086) (lf 34637904994347) (lf 34637904994347)) (node (lf 101553310987325458780586000) (lf 1135033564296872038) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974931) (lf 14765113358) (lf 974931) (lf 974931))) (node (node (lf 14026940559) (lf 981886982274367546) (lf 14026940559) (lf 14026940559)) (node (lf 103916265447573) (lf 8855355988668131672116) (lf 103916265447573) (lf 103916265447573)) (node (lf 12765696388194831515674) (lf 1022408384944848918) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 69826975096895) (lf 7969714098252183502870) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 7969822190145161576596) (lf 138552827502716) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564847) (lf 1135024766324801594) (lf 1564847) (lf 1564847)) (node (lf 9003074085041039229092) (lf 15235268670) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309863) (lf 120957017243680) (lf 3309863) (lf 3309863))) (node (node (lf 56628003282983) (lf 1144013269854748700) (lf 56628003282983) (lf 56628003282983)) (node (lf 14564335817) (lf 126458199326798) (lf 14564335817) (lf 14564335817)) (node (lf 2056363) (lf 990879888347234316) (lf 2056363) (lf 2056363)) (node (lf 3375457) (lf 120960239239248) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548875) (lf 3285391) (lf 8560181070686570725444) (lf 548875)) (node (lf 7046832169) (lf 5637783580) (lf 7046832169) (lf 7046832169)) (node (lf 44535388872717) (lf 1135039055815114830) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 107761535320076) (lf 1957999) (lf 1957999))) (node (node (lf 1812062219) (lf 138547391594524) (lf 1812062219) (lf 1812062219)) (node (lf 131404458745999) (lf 95663149400110) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134467) (lf 9372026976508780085344) (lf 14430134467) (lf 14430134467)) (node (lf 8389566517) (lf 7231844334202947633172) (lf 8389566517) (lf 8389566517))) (node (node (lf 7748434236364146507923) (lf 1080976069681348684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 104465551376534) (lf 1144031965176905780) (lf 104465551376534) (lf 104465551376534)) (node (lf 53332690034767) (lf 1022431475360464928) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211529) (lf 6493974574551758274586) (lf 3211529) (lf 3211529))) (node (node (lf 10805797015) (lf 1144037459580928096) (lf 10805797015) (lf 10805797015)) (node (lf 8338874188302428700867) (lf 112155823816780) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273498697) (lf 124809066037336) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440961) (lf 8560081975002093977638) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 3391869) (lf 127556637229126) (lf 1335443)) (node (lf 1433771) (lf 139646433132572) (lf 1433771) (lf 1433771)) (node (lf 130306960629901) (lf 1026943867054456916) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718383) (lf 84671925010446) (lf 17114718383) (lf 17114718383))) (node (node (lf 9887797105876965343236) (lf 1026916381478387758) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16174686377) (lf 1026938374462406702) (lf 16174686377) (lf 16174686377)) (node (lf 119311441649815) (lf 1022421578413490188) (lf 119311441649815) (lf 119311441649815)) (node (lf 16376463544) (lf 96766955749396) (lf 16376463544) (lf 16376463544))) (node (node (lf 152833727062022) (lf 14362386516) (lf 152833727062022) (lf 152833727062022)) (node (lf 11585104749883086422042) (lf 963882482926190650) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709890961617) (lf 16845668388) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195157) (lf 127553684439066) (lf 3195157) (lf 3195157))) (node (node (lf 1318945) (lf 1144046255673950320) (lf 1318945) (lf 1318945)) (node (lf 12027628456416746422278) (lf 981902380201885772) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15638241481) (lf 639588119208902668) (lf 15638241481) (lf 15638241481)) (node (lf 3440973) (lf 7305793455477668479024) (lf 3440973) (lf 3440973)))) (node (node (node (lf 581639) (lf 95666571690012) (lf 581639) (lf 581639)) (node (lf 15906349233) (lf 1135030259721961500) (lf 15906349233) (lf 15906349233)) (node (lf 100949364644899552838074382) (lf 1080983771698561114) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132506789224625) (lf 7305793436785970806798) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214731791) (lf 1080962875541815348) (lf 2214731791) (lf 2214731791)) (node (lf 1482805) (lf 9372026949020989390894) (lf 1482805) (lf 1482805)) (node (lf 15101272279) (lf 1022413882368851988) (lf 15101272279) (lf 15101272279)) (node (lf 208915598884980) (lf 108861583835156) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 5972959257) (lf 119861129461765) (lf 5972959257) (lf 5972959257)) (node (lf 138551150198964) (lf 981886979388637242) (lf 138551150198964) (lf 138551150198964)) (node (lf 1876069) (lf 16845766704) (lf 1876069) (lf 1876069)) (node (lf 3178785) (lf 12617777184) (lf 3178785) (lf 3178785))) (node (node (lf 8338730055520019054755) (lf 1144009971319816220) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286981) (lf 9372081008709192351820) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 6493947545257412608012) (lf 1958125) (lf 1958125)) (node (lf 3227993) (lf 114361557975096) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1646727) (lf 9060384796) (lf 1646727) (lf 1646727)) (node (lf 34637770743823) (lf 9371756733043346669614) (lf 34637770743823) (lf 34637770743823)) (node (lf 123709085556937) (lf 8486511200076538052698) (lf 123709085556937) (lf 123709085556937)) (node (lf 679987) (lf 6789077440436839301140) (lf 679987) (lf 679987))) (node (node (lf 11879587985) (lf 1026922978548154426) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759956) (lf 1008905279020580916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510733373595) (lf 1044959918186889238) (lf 121510733373595) (lf 121510733373595)) (node (lf 14093884496544365527102) (lf 91269531746326) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10404368996933625331722) (lf 139652339130494) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 4228325409) (lf 8855419042361449857082) (lf 4228325409) (lf 4228325409)) (node (lf 1892455) (lf 124807723860036) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 127554087092256) (lf 3244337) (lf 3244337))) (node (node (lf 10847144904496058220550) (lf 117660226895900) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1663051) (lf 1008926169741606990) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 90169349013516) (lf 7584194661) (lf 7584194661)) (node (lf 3514795) (lf 14497054808) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 8560226106682844512324) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 125351037091868) (lf 12416524455) (lf 12416524455)) (node (lf 12249124497688531386380) (lf 123159664394324) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584210991) (lf 118756651761676) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403029131) (lf 139646432673799) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715651726) (lf 1035923578652573742) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 981902380672499858) (lf 9372081021903331885156) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2072821) (lf 720657310548230164) (lf 2072821) (lf 2072821))) (node (node (lf 46732801187861) (lf 14361935877) (lf 46732801187861) (lf 46732801187861)) (node (lf 1405154423310975000) (lf 9371927873127721943092) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1576312652513886286) (lf 124805307940896) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3326217) (lf 990879889286758426) (lf 3326217) (lf 3326217))) (node (node (lf 12819112087) (lf 1135032459349426276) (lf 12819112087) (lf 12819112087)) (node (lf 55531042086981) (lf 1026932871938031692) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282160193960348811304) (lf 1859804) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3547567) (lf 7231979452087373643814) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3506557) (lf 120960238469200) (lf 1089541)) (node (lf 11745452195) (lf 126458199326748) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132620) (lf 1144037459110920276) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454063665) (lf 90169483231246) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 918813498284261508) (lf 1144009971790233646) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959857203) (lf 1144031964774252590) (lf 3959857203) (lf 3959857203)) (node (lf 118761685827734) (lf 124803965763596) (lf 118761685827734) (lf 118761685827734)) (node (lf 2056315) (lf 120958896734228) (lf 2056315) (lf 2056315))) (node (node (lf 14429659287) (lf 119855693643860) (lf 14429659287) (lf 14429659287)) (node (lf 103916399648923) (lf 8855355991966666555450) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709823844560) (lf 15235072038) (lf 123709823844560) (lf 123709823844560)) (node (lf 3162391) (lf 90170691190816) (lf 3162391) (lf 3162391))) (node (node (lf 6509830169) (lf 810743593928343580) (lf 6509830169) (lf 6509830169)) (node (lf 127008023044291) (lf 1080981572004216908) (lf 127008023044291) (lf 127008023044291)) (node (lf 8855486620552901755048) (lf 6051198665889813790732) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3457359) (lf 108863462883376) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1630343) (lf 102263641554972) (lf 1630343) (lf 1630343)) (node (lf 15906349197) (lf 1135032458745249820) (lf 15906349197) (lf 15906349197)) (node (lf 62127843434573) (lf 1035951073959657568) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367919390896) (lf 107761669537806) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3288473613) (lf 918836587491065914) (lf 3288473613) (lf 3288473613)) (node (lf 11363716797751741530148) (lf 8264979113515059462196) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 15101272265) (lf 1022425976996937748) (lf 15101272265) (lf 15101272265)) (node (lf 139104664395965) (lf 118757188632596) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12416393367) (lf 123159664697440) (lf 12416393367) (lf 12416393367)) (node (lf 8523341871) (lf 1080966172667183162) (lf 8523341871) (lf 8523341871)) (node (lf 64328208785445) (lf 124808529936464) (lf 64328208785445) (lf 64328208785445)) (node (lf 3326241) (lf 990899680899006496) (lf 3326241) (lf 3326241))) (node (node (lf 10773348921001831055364) (lf 98961684070428) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047159881) (lf 125351037141070) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 990876589812301836) (lf 1941675) (lf 1941675)) (node (lf 3391835) (lf 120959031279678) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1646725) (lf 119855693643804) (lf 1646725) (lf 1646725)) (node (lf 91277957943850287122137102) (lf 963872586516086830) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132505178579089) (lf 9298185953719744233562) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007251) (lf 6493947549655459119124) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 1080966174076698682) (lf 1204243) (lf 1204243)) (node (lf 12416606375) (lf 117659824455732) (lf 12416606375) (lf 12416606375)) (node (lf 9224362949183415074970) (lf 1022413882771505178) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17114808510) (lf 120958896750614) (lf 17114808510) (lf 17114808510))) (node (node (lf 14698111115) (lf 1080983766262743130) (lf 14698111115) (lf 14698111115)) (node (lf 175926021652528) (lf 8855446063959214129210) (lf 175926021652528) (lf 175926021652528)) (node (lf 108203214782563847118798918) (lf 124807858077766) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522869) (lf 96768029491236) (lf 3522869) (lf 3522869))) (node (node (lf 15503515811) (lf 1035930175722176540) (lf 15503515811) (lf 15503515811)) (node (lf 5167996939) (lf 1135026961187029070) (lf 5167996939) (lf 5167996939)) (node (lf 7315693645) (lf 990888684440387596) (lf 7315693645) (lf 7315693645)) (node (lf 3457381) (lf 15570796648) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 13154107460) (lf 1597573)) (node (lf 15637749925) (lf 139646433083420) (lf 15637749925) (lf 15637749925)) (node (lf 114912724082829) (lf 138552827412564) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735119) (lf 127552744914956) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476787339) (lf 918829990421299246) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688745) (lf 117659421802542) (lf 62125695688745) (lf 62125695688745)) (node (lf 12544308436063486623812) (lf 1022395190134030348) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16980549813) (lf 7231862348601457147924) (lf 16980549813) (lf 16980549813))) (node (node (lf 810731505810817156) (lf 119855693643854) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515689) (lf 9371954894725486215220) (lf 1515689) (lf 1515689)) (node (lf 53332690018337) (lf 1022408385884373028) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260685) (lf 101165404979226) (lf 3260685) (lf 3260685))) (node (node (lf 12819062927) (lf 1080990363332509798) (lf 12819062927) (lf 12819062927)) (node (lf 125907840311491) (lf 117661435068492) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175145191) (lf 2056286) (lf 16175145191) (lf 16175145191)) (node (lf 3162439) (lf 114360350015526) (lf 3162439) (lf 3162439)))) (node (node (node (lf 565253) (lf 3408255) (lf 14765719640) (lf 565253)) (node (lf 12550758539) (lf 1008926169741606940) (lf 12550758539) (lf 12550758539)) (node (lf 52232238784583) (lf 1135033558256894036) (lf 52232238784583) (lf 52232238784583)) (node (lf 13577312605488510795824) (lf 990888684574605326) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9961593089371192508422) (lf 98964972617780) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12550840499) (lf 9371927869829187059758) (lf 12550840499) (lf 12550840499)) (node (lf 53332287332377) (lf 1022399588314824718) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007675) (lf 7231979442191768993812) (lf 1007675) (lf 1007675))) (node (node (lf 1677910037) (lf 125353251864660) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029082) (lf 981886979388588090) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1013430876934635680) (lf 1022425978875985968) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3293463) (lf 846773497706709024) (lf 3293463) (lf 3293463))) (node (node (lf 15100813457) (lf 95663149137948) (lf 15100813457) (lf 15100813457)) (node (lf 1035945575462789254) (lf 9371927886321861476428) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 892971) (lf 7231790286609372577804) (lf 892971) (lf 892971)) (node (lf 3244369) (lf 11811930160) (lf 3244369) (lf 3244369)))) (node (node (node (lf 598033) (lf 112159246352412) (lf 598033) (lf 598033)) (node (lf 1062952877965000844) (lf 1144040757645852700) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 62127843418185) (lf 1035953272982913124) (lf 62127843418185) (lf 62127843418185)) (node (lf 958563) (lf 114358739402766) (lf 958563) (lf 958563))) (node (node (lf 5436219409) (lf 102263507550266) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447603) (lf 918833285265195060) (lf 103916265447603) (lf 103916265447603)) (node (lf 52232909905947) (lf 1044959918052671508) (lf 52232909905947) (lf 52232909905947)) (node (lf 1139548161054572732) (lf 127553281785876) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14563877013) (lf 126458199580774) (lf 14563877013) (lf 14563877013)) (node (lf 17114325179) (lf 1008923976758198330) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076771388835266596) (lf 127558584074344) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162407) (lf 8560181050895361425440) (lf 3162407) (lf 3162407))) (node (node (lf 15369314469) (lf 1026919677798285340) (lf 15369314469) (lf 15369314469)) (node (lf 15638012103) (lf 139646433132622) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 6493974566855176880140) (lf 1958059) (lf 1958059)) (node (lf 3539291) (lf 120959433932868) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1384601) (lf 123154362794012) (lf 1384601) (lf 1384601)) (node (lf 105015240155303) (lf 8855274920576303972398) (lf 105015240155303) (lf 105015240155303)) (node (lf 1008921229187940496) (lf 9372026973210245202010) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056371) (lf 7674539170375017906196) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 1144016568860000314) (lf 1812127763) (lf 1812127763)) (node (lf 12416508055) (lf 1035926877187506228) (lf 12416508055) (lf 12416508055)) (node (lf 139103053766861) (lf 16845586458) (lf 139103053766861) (lf 139103053766861)) (node (lf 3195139) (lf 990899680227917846) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 1144034161180262490) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 9298185936127558189114) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 1022435876628267088) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391803) (lf 7674701308757696561188) (lf 3391803) (lf 3391803))) (node (node (lf 2751782949) (lf 112155421147164) (lf 2751782949) (lf 2751782949)) (node (lf 14698520779) (lf 1080987063388209230) (lf 14698520779) (lf 14698520779)) (node (lf 16175177933) (lf 936852085981970444) (lf 16175177933) (lf 16175177933)) (node (lf 3211625) (lf 107764890763326) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 155655) (lf 3457387) (lf 7674737355146901635140) (lf 155655)) (node (lf 3825541157) (lf 1035940071326973980) (lf 3825541157) (lf 3825541157)) (node (lf 1679437) (lf 1080990361923141710) (lf 1679437) (lf 1679437)) (node (lf 16980484301) (lf 855760901323079692) (lf 16980484301) (lf 16980484301))) (node (node (lf 1006739467) (lf 126452897726492) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 963882482120884270) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 8855473106447699329120) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 6789122476433113088020) (lf 2007157) (lf 2007157))) (node (node (lf 10403111059) (lf 1008918475643289676) (lf 10403111059) (lf 10403111059)) (node (lf 104465954128022) (lf 1035945574119817268) (lf 104465954128022) (lf 104465954128022)) (node (lf 1135030266232520908) (lf 1022421579755667488) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3547567) (lf 14765178902) (lf 3547567) (lf 3547567))) (node (node (lf 1279039888305635340) (lf 1080987064931844192) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13624729795) (lf 9298239979323086733370) (lf 13624729795) (lf 13624729795)) (node (lf 1071983720075411622) (lf 15235416144) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3350935) (lf 108862657576996) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3187075) (lf 120959567380550) (lf 1204363)) (node (lf 1400875) (lf 126450682986524) (lf 1400875) (lf 1400875)) (node (lf 130306960662733) (lf 1080983764853276756) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175194287) (lf 846759202847375374) (lf 16175194287) (lf 16175194287))) (node (node (lf 1155085) (lf 981880385204600878) (lf 1155085) (lf 1155085)) (node (lf 11879702697) (lf 1144009971320127534) (lf 11879702697) (lf 11879702697)) (node (lf 12544308436063486509076) (lf 1022408384273760268) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16443449529) (lf 846767999343181844) (lf 16443449529) (lf 16443449529))) (node (node (lf 1237015) (lf 138547525812302) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909034) (lf 9372080995515052818484) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1585320401457315872) (lf 124805576376356) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260687) (lf 120956614590490) (lf 3260687) (lf 3260687))) (node (node (lf 104464343318670) (lf 1144040758115811430) (lf 104464343318670) (lf 104464343318670)) (node (lf 1026932878448541828) (lf 1080976068271833164) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175145189) (lf 7010402336126691033100) (lf 16175145189) (lf 16175145189)) (node (lf 3342663) (lf 7231979457584931782704) (lf 3342663) (lf 3342663)))) (node (node (node (lf 122887) (lf 98964972404743) (lf 122887) (lf 122887)) (node (lf 12685025445) (lf 1026943867054456860) (lf 12685025445) (lf 12685025445)) (node (lf 52232104501263) (lf 1008926177660502106) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507191877809) (lf 12617629710) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 783705509597364358) (lf 1026919680013271092) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1466515) (lf 8855473078959908634670) (lf 1466515) (lf 1466515)) (node (lf 1549291054346862616) (lf 124809334865934) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 2072701) (lf 990899680093700116) (lf 2072701) (lf 2072701))) (node (node (lf 3825410069) (lf 138547525812308) (lf 3825410069) (lf 3825410069)) (node (lf 139100906021045) (lf 1135009369000886330) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892579) (lf 138003474677808) (lf 1892579) (lf 1892579)) (node (lf 3375389) (lf 972880884343177248) (lf 3375389) (lf 3375389))) (node (node (lf 11208532131) (lf 1035923578652311580) (lf 11208532131) (lf 11208532131)) (node (lf 5973286983) (lf 9371972922318135263308) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 81373255860236) (lf 811051) (lf 811051)) (node (lf 3490133) (lf 104465953177656) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1187975) (lf 5637373957) (lf 1187975) (lf 1187975)) (node (lf 26941189316623) (lf 810743596075876398) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553901283135817486237712) (lf 1135039061855010928) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974899) (lf 9530228750) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 981886982408585274) (lf 10805715085) (lf 10805715085)) (node (lf 134702591025301) (lf 9371864822732938641460) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825607806998102042) (lf 1022413882503069718) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902529118) (lf 87970996813846) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269787) (lf 139652339056645) (lf 1269787) (lf 1269787)) (node (lf 17114325167) (lf 1144031965579558970) (lf 17114325167) (lf 17114325167)) (node (lf 8707908163813707907236) (lf 16845881406) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3359023) (lf 1044956070567280672) (lf 3359023) (lf 3359023))) (node (node (lf 56628003266595) (lf 918836583665713180) (lf 56628003266595) (lf 56628003266595)) (node (lf 15638077641) (lf 131955757547598) (lf 15638077641) (lf 15638077641)) (node (lf 1663147) (lf 720652912501719052) (lf 1663147) (lf 1663147)) (node (lf 3408225) (lf 13960183888) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 286739) (lf 3375473) (lf 108864805060676) (lf 286739)) (node (lf 7046897705) (lf 14361935900) (lf 7046897705) (lf 7046897705)) (node (lf 12249124497688531386436) (lf 1144046255204073550) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584211047) (lf 108861046964236) (lf 7584211047) (lf 7584211047))) (node (node (lf 2885804043) (lf 138547525812252) (lf 2885804043) (lf 2885804043)) (node (lf 7010555477762724118670) (lf 117659421753390) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134419) (lf 9372081019704308629600) (lf 14430134419) (lf 14430134419)) (node (lf 7852564565) (lf 7674566191972782178324) (lf 7852564565) (lf 7852564565))) (node (node (lf 1220629) (lf 1135019265209892940) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 8265123228703135580212) (lf 1515577) (lf 1515577)) (node (lf 69825498701915) (lf 1022435873407041568) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227913) (lf 846764701210902554) (lf 3227913) (lf 3227913))) (node (node (lf 10805797007) (lf 1144037459110920199) (lf 10805797007) (lf 10805797007)) (node (lf 1613893) (lf 117661435019340) (lf 1613893) (lf 1613893)) (node (lf 57731273498665) (lf 15235481688) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473729) (lf 96768163708966) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597587) (lf 3416479) (lf 990910679236673616) (lf 1597587)) (node (lf 1400995) (lf 119861129461788) (lf 1400995) (lf 1400995)) (node (lf 8707854109071898132676) (lf 1035951066443415636) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144046262788341934) (lf 6493974567954688507918) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 9887797112474236461060) (lf 1035923580733145134) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16174686353) (lf 1035945573717164078) (lf 16174686353) (lf 16174686353)) (node (lf 118761685926086) (lf 1022425976460066828) (lf 118761685926086) (lf 118761685926086)) (node (lf 16376332472) (lf 101165002326036) (lf 16376332472) (lf 16376332472))) (node (node (lf 152833659912198) (lf 14361985031) (lf 152833659912198) (lf 152833659912198)) (node (lf 94905178124557991190806554) (lf 8265060181606887161914) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709890961569) (lf 1022424878693253158) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227925) (lf 7010501426313609642016) (lf 3227925) (lf 3227925))) (node (node (lf 2214830105) (lf 1144046255808168048) (lf 2214830105) (lf 2214830105)) (node (lf 98531217785703672605851654) (lf 1008923977966157900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241449) (lf 78074720927756) (lf 15638241449) (lf 15638241449)) (node (lf 3457357) (lf 7674728336952530599984) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1171591) (lf 98964972404764) (lf 1171591) (lf 1171591)) (node (lf 15906250893) (lf 1144037459110920220) (lf 15906250893) (lf 15906250893)) (node (lf 1712209) (lf 1135026967227105370) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587536) (lf 7674728318260832927758) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3288473615) (lf 1135006071070359604) (lf 3288473615) (lf 3288473615)) (node (lf 31339638579237) (lf 9372080992216517935150) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709622509721) (lf 124807187431444) (lf 123709622509721) (lf 123709622509721)) (node (lf 208915598884972) (lf 990906277163565076) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 5973155865) (lf 119861129814106) (lf 5973155865) (lf 5973155865)) (node (lf 1564735) (lf 1008908577555513402) (lf 1564735) (lf 1564735)) (node (lf 59930430971941) (lf 138003474743352) (lf 59930430971941) (lf 59930430971941)) (node (lf 3211553) (lf 7231979448788838760480) (lf 3211553) (lf 3211553))) (node (node (lf 1351717) (lf 837768490630152220) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 14361985102) (lf 7047028805) (lf 7047028805)) (node (lf 1941731) (lf 846761401736445964) (lf 1941731) (lf 1941731)) (node (lf 3277145) (lf 14765457464) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1187973) (lf 14361526277) (lf 1187973) (lf 1187973)) (node (lf 34637770711055) (lf 7527109347266800336942) (lf 34637770711055) (lf 34637770711055)) (node (lf 132505178579145) (lf 8855446081551400173658) (lf 132505178579145) (lf 132505178579145)) (node (lf 111830139851395718072385586) (lf 846759203250028564) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14027071633) (lf 1026922978682372154) (lf 14027071633) (lf 14027071633)) (node (lf 9002839869819446395028) (lf 1026919677798498356) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1126020867820241098) (lf 15234940950) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 115457101795695841518534718) (lf 990888685111476246) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12550627475) (lf 1008926172224684122) (lf 12550627475) (lf 12550627475)) (node (lf 4228259873) (lf 9371927876426256826426) (lf 4228259873) (lf 4228259873)) (node (lf 65427989127239) (lf 15235317828) (lf 65427989127239) (lf 65427989127239)) (node (lf 3375413) (lf 7010510435711887654948) (lf 3375413) (lf 3375413))) (node (node (lf 10847144907794660253702) (lf 981886979388424220) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5302231115) (lf 1026940568519524430) (lf 5302231115) (lf 5302231115)) (node (lf 8389533805) (lf 846767998806310924) (lf 8389533805) (lf 8389533805)) (node (lf 3375461) (lf 14765490270) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 114362363281476) (lf 1138821)) (node (lf 15637749927) (lf 126450682937372) (lf 15637749927) (lf 15637749927)) (node (lf 12249124496039062568972) (lf 125358687682644) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735143) (lf 120955675066380) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476770955) (lf 139647037456412) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715618958) (lf 1080959575597367342) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 46734814781461) (lf 9298240003512342544486) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007269) (lf 87970862596116) (lf 2007269) (lf 2007269))) (node (node (lf 83417800140907063963435012) (lf 14362386510) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416622761) (lf 8486511179185817124916) (lf 12416622761) (lf 12416622761)) (node (lf 1576329145255452750) (lf 1044959918857977888) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 3178765) (lf 720660609083113498) (lf 3178765) (lf 3178765))) (node (node (lf 12819112079) (lf 1144039658604183652) (lf 12819112079) (lf 12819112079)) (node (lf 97926090784102505085681668) (lf 1035940071326990412) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282160193960214593576) (lf 2056412) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3195205) (lf 107763280150566) (lf 3195205) (lf 3195205)))) (node (node (node (lf 106501) (lf 3539325) (lf 14765654096) (lf 106501)) (node (lf 12550791339) (lf 131955757547548) (lf 12550791339) (lf 12550791339)) (node (lf 8707854107422429315212) (lf 1035953265466703956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510992464) (lf 7674593210272011567118) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1171471) (lf 1144009971924451374) (lf 1171471) (lf 1171471)) (node (lf 3959840803) (lf 8265123225404600696878) (lf 3959840803) (lf 3959840803)) (node (lf 118211594469526) (lf 1044959917515800588) (lf 118211594469526) (lf 118211594469526)) (node (lf 1024123) (lf 103364025892884) (lf 1024123) (lf 1024123))) (node (node (lf 1237139) (lf 119852807913479) (lf 1237139) (lf 1237139)) (node (lf 103916399583387) (lf 9371864826031473524794) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709823844512) (lf 16845684774) (lf 123709823844512) (lf 123709823844512)) (node (lf 3211543) (lf 6789149504627947126816) (lf 3211543) (lf 3211543))) (node (node (lf 6509830161) (lf 837765192095219740) (lf 6509830161) (lf 6509830161)) (node (lf 963880284776317062) (lf 1135024767532761164) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 909421) (lf 6493920523659648335884) (lf 909421) (lf 909421)) (node (lf 3490127) (lf 114361021104176) (lf 3490127) (lf 3490127)))) (node (node (node (lf 139271) (lf 112155286536197) (lf 139271) (lf 139271)) (node (lf 846773498378748044) (lf 1144039658134208540) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 44535523155985) (lf 1080987070233444448) (lf 44535523155985) (lf 44535523155985)) (node (lf 1085498367650955440) (lf 990900779202691086) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5435957261) (lf 918836587625283642) (lf 5435957261) (lf 5435957261)) (node (lf 11363716797751741530132) (lf 8486340042399976734772) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15101272217) (lf 1022431474555158548) (lf 15101272217) (lf 15101272217)) (node (lf 139104127525053) (lf 120956211937300) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14563877015) (lf 123159664713824) (lf 14563877015) (lf 14563877015)) (node (lf 69823216705583) (lf 1135009369000935482) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280644) (lf 124809066807384) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178789) (lf 8560172043696106668064) (lf 3178789) (lf 3178789))) (node (node (lf 12148056227) (lf 117659824193564) (lf 12148056227) (lf 12148056227)) (node (lf 13490512069) (lf 126450682986574) (lf 13490512069) (lf 13490512069)) (node (lf 1958115) (lf 693631314737446924) (lf 1958115) (lf 1958115)) (node (lf 3440987) (lf 104466221875262) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1253521) (lf 119855827861532) (lf 1253521) (lf 1253521)) (node (lf 97318524510375) (lf 8043618181331607306286) (lf 97318524510375) (lf 97318524510375)) (node (lf 132506252353737) (lf 9371972930014716657754) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007219) (lf 846761402273316884) (lf 2007219) (lf 2007219))) (node (node (lf 1543675923) (lf 1080966174210916410) (lf 1543675923) (lf 1543675923)) (node (lf 12416606359) (lf 981883680853753908) (lf 12416606359) (lf 12416606359)) (node (lf 1126020317460381850) (lf 124807187480602) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 140204511707326) (lf 103364160110614) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 14698373275) (lf 1135026961791287386) (lf 14698373275) (lf 14698373275)) (node (lf 175926021652512) (lf 9298167921729048674362) (lf 175926021652512) (lf 175926021652512)) (node (lf 108203214782563847118798886) (lf 1044959921408114758) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178809) (lf 7231952429390097743908) (lf 3178809) (lf 3178809))) (node (node (lf 15503581351) (lf 1080966172666970140) (lf 15503581351) (lf 15503581351)) (node (lf 6107553867) (lf 1144034160575987790) (lf 6107553867) (lf 6107553867)) (node (lf 8389501005) (lf 96766418878476) (lf 8389501005) (lf 8389501005)) (node (lf 3506533) (lf 7674728344649111994430) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1138823) (lf 3424627) (lf 127556503011396) (lf 1138823)) (node (lf 12416589993) (lf 14361985052) (lf 12416589993) (lf 12416589993)) (node (lf 121509793849541) (lf 139652339056724) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523735087) (lf 6051198666989325418510) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624270987) (lf 95666437734446) (lf 13624270987) (lf 13624270987)) (node (lf 7583703087) (lf 981880382318870574) (lf 7583703087) (lf 7583703087)) (node (lf 12544182333624451366932) (lf 1022398488668962828) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16443547829) (lf 7305649324896429572116) (lf 16443547829) (lf 16443547829))) (node (node (lf 83572884127876) (lf 123154228576334) (lf 83572884127876) (lf 83572884127876)) (node (lf 1515673) (lf 9371972909123995729972) (lf 1515673) (lf 1515673)) (node (lf 53332689952801) (lf 1022413883442593828) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326221) (lf 120958896783386) (lf 3326221) (lf 3326221))) (node (node (lf 12819030159) (lf 1080990361923141639) (lf 12819030159) (lf 12819030159)) (node (lf 125907840344261) (lf 981896874993287244) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789404873) (lf 15571116136) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211591) (lf 11140841510) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1155205) (lf 3441023) (lf 14496284760) (lf 1155205)) (node (lf 12685025451) (lf 1035947767908483100) (lf 12685025451) (lf 12685025451)) (node (lf 44535523106831) (lf 1144040757645852756) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488242360368) (lf 8560081961807954444302) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 81605370723237347941498886) (lf 98964972666932) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12148170915) (lf 8855446057362144362542) (lf 12148170915) (lf 12148170915)) (node (lf 1549291054346960968) (lf 1022405085873045518) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 2072827) (lf 7674701299961603538964) (lf 2072827) (lf 2072827))) (node (node (lf 2214797335) (lf 125353386082388) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150619963546) (lf 1008908577555464250) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1859683) (lf 936845486160740400) (lf 1859683) (lf 1859683)) (node (lf 3326231) (lf 7674638256163890004000) (lf 3326231) (lf 3326231))) (node (node (lf 123156108083344) (lf 117659421491228) (lf 123156108083344) (lf 123156108083344)) (node (lf 1035945575395639430) (lf 8412724216084984234060) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 909411) (lf 7674512144379207122956) (lf 909411) (lf 909411)) (node (lf 3260753) (lf 127555160834096) (lf 3260753) (lf 3260753)))) (node (node (node (lf 598041) (lf 5234720773) (lf 598041) (lf 598041)) (node (lf 1062952877562298508) (lf 1135039055815114780) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 62128917192781) (lf 1135032464785244260) (lf 62128917192781) (lf 62128917192781)) (node (lf 958547) (lf 972855591146553358) (lf 958547) (lf 958547))) (node (node (lf 9731956877) (lf 102263641767994) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740197) (lf 918833285667848244) (lf 101716973740197) (lf 101716973740197)) (node (lf 12765696389844703002698) (lf 15234924564) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1139548160517701820) (lf 84672461881366) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12416458905) (lf 126458199597158) (lf 12416458905) (lf 12416458905)) (node (lf 12819325103) (lf 1026938375267713082) (lf 12819325103) (lf 12819325103)) (node (lf 134705812644005) (lf 1859772) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211559) (lf 108862389141536) (lf 3211559) (lf 3211559))) (node (node (lf 15369412773) (lf 1035926877187244060) (lf 15369412773) (lf 15369412773)) (node (lf 14027399365) (lf 119861129461838) (lf 14027399365) (lf 14027399365)) (node (lf 1859787) (lf 846764700271378444) (lf 1859787) (lf 1859787)) (node (lf 3162463) (lf 107764756758596) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1646745) (lf 125353251864604) (lf 1646745) (lf 1646745)) (node (lf 97318524477583) (lf 9297996778346138517550) (lf 97318524477583) (lf 97318524477583)) (node (lf 1080978823225868432) (lf 9372081016405773746266) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1859795) (lf 990876590349172756) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 1144016568994218042) (lf 10134659219) (lf 10134659219)) (node (lf 12819259543) (lf 1080962874132299828) (lf 12819259543) (lf 12819259543)) (node (lf 139103322218701) (lf 1022407286104293408) (lf 139103322218701) (lf 139103322218701)) (node (lf 3252619) (lf 107762206408726) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236557) (lf 1026943869269082208) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 9371972912422530613306) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 124809335406672) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440955) (lf 7969849213937586257956) (lf 3440955) (lf 3440955))) (node (node (lf 3288670247) (lf 112155823800348) (lf 3288670247) (lf 3288670247)) (node (lf 13758980235) (lf 1135030259721961550) (lf 13758980235) (lf 13758980235)) (node (lf 1974509) (lf 972880883000999948) (lf 1974509) (lf 1974509)) (node (lf 3228009) (lf 114361960628286) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 155659) (lf 3506539) (lf 990900782826569796) (lf 155659)) (node (lf 7046766629) (lf 1080976068271767580) (lf 7046766629) (lf 7046766629)) (node (lf 44535388921925) (lf 1135033558256894030) (lf 44535388921925) (lf 44535388921925)) (node (lf 2072813) (lf 104463000387596) (lf 2072813) (lf 2072813))) (node (node (lf 1812045835) (lf 131950321729564) (lf 1812045835) (lf 1812045835)) (node (lf 105015105872015) (lf 8265060175009817395246) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107603027) (lf 9371981940512506298464) (lf 6107603027) (lf 6107603027)) (node (lf 8389566565) (lf 846764700808249364) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013756563) (lf 1026932874152804428) (lf 12013756563) (lf 12013756563)) (node (lf 101167016493206) (lf 1080981570393604148) (lf 101167016493206) (lf 101167016493206)) (node (lf 138553297944780) (lf 882793496149786656) (lf 138553297944780) (lf 138553297944780)) (node (lf 3383707) (lf 10067099670) (lf 3383707) (lf 3383707))) (node (node (lf 1279038238836817932) (lf 1135030260326170720) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161600707) (lf 9372026955618059157562) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 16846028880) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 11006623780) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 3219847) (lf 14765572166) (lf 1335435)) (node (lf 3959808043) (lf 131948912214044) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301325) (lf 1135026961187029076) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718439) (lf 675618015739559950) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887580933094851559428) (lf 981880385338818606) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11879702673) (lf 981902378188619822) (lf 11879702673) (lf 11879702673)) (node (lf 119311441748167) (lf 1022413881831981068) (lf 119311441748167) (lf 119311441748167)) (node (lf 15638143161) (lf 846773496901402644) (lf 15638143161) (lf 15638143161))) (node (node (lf 1252013892092182534) (lf 139646903238734) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 11585104751532957909018) (lf 918836583800078394) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585320401457250336) (lf 1044959919126413348) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326223) (lf 14765211674) (lf 3326223) (lf 3326223))) (node (node (lf 104464343285902) (lf 1144040758250029158) (lf 104464343285902) (lf 104464343285902)) (node (lf 1026932878649892996) (lf 1135019264605585484) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 132506789388489) (lf 7305550241306580729868) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375437) (lf 8560145030894435418160) (lf 3375437) (lf 3375437)))) (node (node (node (lf 188423) (lf 138547391594503) (lf 188423) (lf 188423)) (node (lf 11879620749) (lf 1035951066443415580) (lf 11879620749) (lf 11879620749)) (node (lf 100949364644900102929465414) (lf 1026940576170016858) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057856721) (lf 7231979438893234110478) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1187857) (lf 1026919677798285319) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 9371981913024715604014) (lf 12550824099) (lf 12550824099)) (node (lf 12691792317210304249880) (lf 15234875406) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1711436586065756268) (lf 107762072190996) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5972893717) (lf 139646903238740) (lf 5972893717) (lf 5972893717)) (node (lf 16980091067) (lf 1144016568389845050) (lf 16980091067) (lf 16980091067)) (node (lf 1859779) (lf 124806381682736) (lf 1859779) (lf 1859779)) (node (lf 3490077) (lf 120958896832544) (lf 3490077) (lf 3490077))) (node (node (lf 11476967587) (lf 1080959575597105180) (lf 11476967587) (lf 11476967587)) (node (lf 7047028807) (lf 9371981929517390020684) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 675616916227932172) (lf 614443) (lf 614443)) (node (lf 3178841) (lf 107764488110136) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1253511) (lf 8926167068) (lf 1253511) (lf 1253511)) (node (lf 34637904994319) (lf 963869287981154350) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553901350691461298454544) (lf 1144046261109768304) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811091) (lf 127552879132686) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 1008908580038639674) (lf 11879456909) (lf 11879456909)) (node (lf 103915996881045) (lf 98961684283444) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510733439179) (lf 1022425977131155478) (lf 121510733439179) (lf 121510733439179)) (node (lf 14093884496544902529086) (lf 90170020102166) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 50031738724379) (lf 139652339114110) (lf 50031738724379) (lf 50031738724379)) (node (lf 2089151) (lf 8265123232001670463546) (lf 2089151) (lf 2089151)) (node (lf 9003056068993060733092) (lf 1022425980218163268) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408175) (lf 14765260832) (lf 3408175) (lf 3408175))) (node (node (lf 10846892702916925472774) (lf 102259816349724) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15638143177) (lf 138552827412558) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023323630321834) (lf 87970325725196) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3473761) (lf 120960776110168) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 548883) (lf 3408241) (lf 990906280384790596) (lf 548883)) (node (lf 11342766245) (lf 119852807864348) (lf 11342766245) (lf 11342766245)) (node (lf 12248998395249496195084) (lf 1144052852273938510) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523751535) (lf 114358605185036) (lf 8523751535) (lf 8523751535))) (node (node (lf 5033287691) (lf 139646432673797) (lf 5033287691) (lf 5033287691)) (node (lf 8781505959783715651750) (lf 981880382318821422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 9371981942711529554020) (lf 14698569923) (lf 14698569923)) (node (lf 7852564533) (lf 7969714097152671875092) (lf 7852564533) (lf 7852564533))) (node (node (lf 46732801122323) (lf 1144026464464650316) (lf 46732801122323) (lf 46732801122323)) (node (lf 3825639465) (lf 8855419039062914973748) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701903) (lf 124809335013408) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260681) (lf 7010483408616565243930) (lf 3260681) (lf 3260681))) (node (node (lf 12819112091) (lf 1035953267547095140) (lf 12819112091) (lf 12819112091)) (node (lf 46734412161093) (lf 981896874993238092) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454243913) (lf 16846094424) (lf 62129454243913) (lf 62129454243913)) (node (lf 3506497) (lf 101166210285606) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597603) (lf 3441021) (lf 972891875030270032) (lf 1597603)) (node (lf 1532075) (lf 123159664394268) (lf 1532075) (lf 1532075)) (node (lf 8117504253868195217548) (lf 1080987063388209236) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974385) (lf 7674566188674247294990) (lf 1974385) (lf 1974385))) (node (node (lf 13758472331) (lf 1080959577006932014) (lf 13758472331) (lf 13758472331)) (node (lf 1080961229026295952) (lf 1080981569990950958) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 118761685926038) (lf 1022431474018287628) (lf 118761685926038) (lf 118761685926038)) (node (lf 134155989614776) (lf 882808890990297108) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 118207768879251) (lf 14362402900) (lf 118207768879251) (lf 118207768879251)) (node (lf 105016045559987) (lf 8412634134196832010298) (lf 105016045559987) (lf 105016045559987)) (node (lf 123709890896033) (lf 124809335062566) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277077) (lf 7231862355198526914592) (lf 3277077) (lf 3277077))) (node (node (lf 2214830097) (lf 1144052852743716988) (lf 2214830097) (lf 2214830097)) (node (lf 12027736542807803314182) (lf 1026938376475672652) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175145161) (lf 5682263784414951669772) (lf 16175145161) (lf 16175145161)) (node (lf 3490125) (lf 107763951239216) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1237127) (lf 98965106622492) (lf 1237127) (lf 1237127)) (node (lf 12684927117) (lf 1035953265466703900) (lf 12684927117) (lf 12684927117)) (node (lf 44535523156041) (lf 1144034166481862746) (lf 44535523156041) (lf 44535523156041)) (node (lf 1085498367919587504) (lf 990899679691046926) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5435957263) (lf 1144013270325116980) (lf 5435957263) (lf 5435957263)) (node (lf 29140480991253) (lf 837768491972378676) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564384969) (lf 1022421578950361108) (lf 14564384969) (lf 14564384969)) (node (lf 1711436586065756268) (lf 936830092662407188) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10268893333) (lf 119861129461767) (lf 10268893333) (lf 10268893333)) (node (lf 4228341807) (lf 1026922976333430842) (lf 4228341807) (lf 4228341807)) (node (lf 57731139018789) (lf 15235219512) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244321) (lf 104464342564896) (lf 3244321) (lf 3244321))) (node (node (lf 55528894308389) (lf 918833285130780700) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973352521) (lf 119852807913550) (lf 5973352521) (lf 5973352521)) (node (lf 2056429) (lf 7010456379322219577356) (lf 2056429) (lf 2056429)) (node (lf 3342681) (lf 12348801080) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1253509) (lf 14361526279) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122169894) (lf 837765193437495342) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132506252353741) (lf 9298167939321234718810) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056437) (lf 7969669061156398088212) (lf 2056437) (lf 2056437))) (node (node (lf 14027202705) (lf 1035930177802911802) (lf 14027202705) (lf 14027202705)) (node (lf 9002857884217955877012) (lf 1080962874132250676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1126020867820241050) (lf 16845553686) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 17114808558) (lf 96767089967126) (lf 17114808558) (lf 17114808558))) (node (node (lf 14698111123) (lf 1008926172358901850) (lf 14698111123) (lf 14698111123)) (node (lf 3825606689) (lf 8412724206189379584058) (lf 3825606689) (lf 3825606689)) (node (lf 65427989127207) (lf 16845930564) (lf 65427989127207) (lf 65427989127207)) (node (lf 3424565) (lf 91270471270436) (lf 3424565) (lf 3424565))) (node (node (lf 15503532199) (lf 1008908577555300380) (lf 15503532199) (lf 15503532199)) (node (lf 5167996995) (lf 1035947767908483150) (lf 5167996995) (lf 5167996995)) (node (lf 7584194637) (lf 846773496364531724) (lf 7584194637) (lf 7584194637)) (node (lf 3391845) (lf 1802428) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 120959433162820) (lf 1204357)) (node (lf 11879653541) (lf 131948912164892) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531337228) (lf 126458199326804) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449927759) (lf 14765096972) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624254603) (lf 810743599364210734) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 1135002771931119662) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 9372026979807314968678) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007221) (lf 6125057704176870785044) (lf 2007221) (lf 2007221))) (node (node (lf 83418980732527781374738436) (lf 14361935879) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416622745) (lf 8855446060660679245876) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 15235022880) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 87971265249306) (lf 3195149) (lf 3195149))) (node (node (lf 10403111055) (lf 1144039658738401380) (lf 10403111055) (lf 10403111055)) (node (lf 97926681079912863791333380) (lf 1080976068271784012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789404901) (lf 811102) (lf 132506789404901) (lf 132506789404901)) (node (lf 3227973) (lf 891803991993270310) (lf 3227973) (lf 3227973)))) (node (node (node (lf 172037) (lf 3359103) (lf 13959413840) (lf 172037)) (node (lf 11745452171) (lf 138552827412508) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898083468) (lf 1144039658134208596) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312605488510992432) (lf 91268994875406) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 43433863553039) (lf 837768495663366196) (lf 43433863553039) (lf 43433863553039)) (node (lf 3959840787) (lf 8855419035764380090414) (lf 3959840787) (lf 3959840787)) (node (lf 1777753) (lf 15234859020) (lf 1777753) (lf 1777753)) (node (lf 1040507) (lf 1044938477575929876) (lf 1040507) (lf 1040507))) (node (node (lf 14429642899) (lf 119855827861588) (lf 14429642899) (lf 14429642899)) (node (lf 105015911211163) (lf 102260219166778) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709823778976) (lf 1022418282294476848) (lf 123709823778976) (lf 123709823778976)) (node (lf 3227927) (lf 846768000148488224) (lf 3227927) (lf 3227927))) (node (node (lf 10625756950164750401552) (lf 918829986595848220) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1035937878814244998) (lf 1144031966787518540) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 893027) (lf 846758103201513484) (lf 893027) (lf 893027)) (node (lf 3178833) (lf 118759067680816) (lf 3178833) (lf 3178833)))) (node (node (node (lf 204817) (lf 112159112134684) (lf 204817) (lf 204817)) (node (lf 1062952877965000868) (lf 1080990361923141660) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 53331750412361) (lf 1135030265761988704) (lf 53331750412361) (lf 53331750412361)) (node (lf 1085497268139327664) (lf 108861181181966) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3288604689) (lf 102263507501114) (lf 3288604689) (lf 3288604689)) (node (lf 11363716796102272647188) (lf 8855274923874838855732) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1008925627905540248) (lf 124809334915092) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1139548161054703836) (lf 14765162516) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10805780629) (lf 125358687952996) (lf 10805780629) (lf 10805780629)) (node (lf 12819325103) (lf 1144016568389894202) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280612) (lf 15235514556) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195173) (lf 107762877497376) (lf 3195173) (lf 3195173))) (node (node (lf 15369281699) (lf 981883680853491740) (lf 15369281699) (lf 15369281699)) (node (lf 14027399367) (lf 131948912214094) (lf 14027399367) (lf 14027399367)) (node (lf 2056431) (lf 84671790792716) (lf 2056431) (lf 2056431)) (node (lf 3473755) (lf 1044939579771912254) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1384593) (lf 123151744991237) (lf 1384593) (lf 1384593)) (node (lf 105015240155307) (lf 8264979110216524578862) (lf 105015240155307) (lf 105015240155307)) (node (lf 132506252353681) (lf 8855473103149164445786) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056419) (lf 7010456383720266088468) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 1135009369605242938) (lf 1812111379) (lf 1812111379)) (node (lf 12819308711) (lf 1008905279020630068) (lf 12819308711) (lf 12819308711)) (node (lf 123709890977997) (lf 124809334964250) (lf 123709890977997) (lf 123709890977997)) (node (lf 3162371) (lf 12617695254) (lf 3162371) (lf 3162371))) (node (node (lf 120409073868939) (lf 1135026961925505114) (lf 120409073868939) (lf 120409073868939)) (node (lf 175926021586976) (lf 9371954898024021098554) (lf 175926021586976) (lf 175926021586976)) (node (lf 131407277777095) (lf 15235334214) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309881) (lf 12617809956) (lf 3309881) (lf 3309881))) (node (node (lf 8486285992611741450374) (lf 1135009369000722460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107521035) (lf 1026943867054456910) (lf 6107521035) (lf 6107521035)) (node (lf 16175177957) (lf 101164465455116) (lf 16175177957) (lf 16175177957)) (node (lf 3424615) (lf 7969876249829001691198) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1204359) (lf 3539315) (lf 990906280519008326) (lf 1204359)) (node (lf 15637815465) (lf 119852807913500) (lf 15637815465) (lf 15637815465)) (node (lf 121509793849485) (lf 1008926169741606996) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449731119) (lf 7231790287708884205582) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 95666437783598) (lf 11476885643) (lf 11476885643)) (node (lf 7583703081) (lf 1008901980485746734) (lf 7583703081) (lf 7583703081)) (node (lf 12544308436063486623764) (lf 1022399588180606988) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523800679) (lf 990882087907393556) (lf 8523800679) (lf 8523800679))) (node (node (lf 810731505810817156) (lf 125353386082382) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622761) (lf 8855473082258443518004) (lf 12416622761) (lf 12416622761)) (node (lf 53332287299617) (lf 1022424878559035428) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162383) (lf 12617728026) (lf 3162383) (lf 3162383))) (node (node (lf 855771900466610318) (lf 1080990363466727526) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 918844288368394372) (lf 1008918473160163404) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 132506789404841) (lf 16846225512) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227975) (lf 127554489745446) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1220741) (lf 3473791) (lf 1802334) (lf 1220741)) (node (lf 11879669901) (lf 1080983764853276700) (lf 11879669901) (lf 11879669901)) (node (lf 61029271347279) (lf 1135039055815114836) (lf 61029271347279) (lf 61029271347279)) (node (lf 13577312604388730732592) (lf 96766553096206) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9961593105863934074886) (lf 98961684070407) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12148170899) (lf 9371954891426951331886) (lf 12148170899) (lf 12148170899)) (node (lf 12691792317210304249880) (lf 1022413881966198798) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2089211) (lf 990896381558767636) (lf 2089211) (lf 2089211))) (node (node (lf 3825410071) (lf 126452763508820) (lf 3825410071) (lf 3825410071)) (node (lf 9224218816401005428890) (lf 1026922976333381690) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 827491) (lf 1022431476434206768) (lf 827491) (lf 827491)) (node (lf 3162395) (lf 96767761055776) (lf 3162395) (lf 3162395))) (node (node (lf 1335331) (lf 981880382318559260) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 8486511192379956658252) (lf 1646665) (lf 1646665)) (node (lf 909387) (lf 990873291277369356) (lf 909387) (lf 909387)) (node (lf 3342673) (lf 120958897029176) (lf 3342673) (lf 3342673)))) (node (node (node (lf 598057) (lf 8926117916) (lf 598057) (lf 598057)) (node (lf 1062952877964951692) (lf 1144046255204073500) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 62127843418129) (lf 1144039664040001636) (lf 62127843418129) (lf 62127843418129)) (node (lf 958515) (lf 118756785979406) (lf 958515) (lf 958515))) (node (node (lf 10805715087) (lf 117660227510330) (lf 10805715087) (lf 10805715087)) (node (lf 103915996995749) (lf 963882482523537460) (lf 103915996995749) (lf 103915996995749)) (node (lf 12765696389844703002650) (lf 16845537300) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9335178535360133824700) (lf 6125039690877872898070) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14563942553) (lf 131955757719664) (lf 14563942553) (lf 14563942553)) (node (lf 140200551866543) (lf 1035945574522470458) (lf 140200551866543) (lf 140200551866543)) (node (lf 128108474179749) (lf 2056380) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227943) (lf 114359947362336) (lf 3227943) (lf 3227943))) (node (node (lf 8412526037914533249156) (lf 1080962874132037660) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270277) (lf 123159664394318) (lf 14564270277) (lf 14564270277)) (node (lf 1859755) (lf 7010483400919983849484) (lf 1859755) (lf 1859755)) (node (lf 3318163) (lf 13154877508) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1646761) (lf 125351036682247) (lf 1646761) (lf 1646761)) (node (lf 105015240155279) (lf 9371783754641110941742) (lf 105015240155279) (lf 105015240155279)) (node (lf 1080987069898653840) (lf 8486529217773582450784) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1859763) (lf 693635712783958036) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 112159112200268) (lf 10403094675) (lf 10403094675)) (node (lf 12013854871) (lf 1144013269855010868) (lf 12013854871) (lf 12013854871)) (node (lf 1135030266232520908) (lf 1022408385615937568) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3326211) (lf 891795195900248086) (lf 3326211) (lf 3326211))) (node (node (lf 15944730714125) (lf 1026943869403299936) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570650179) (lf 8855473085556978401338) (lf 5570650179) (lf 5570650179)) (node (lf 1071984270166999238) (lf 124808529166416) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3473723) (lf 104464611000356) (lf 3473723) (lf 3473723))) (node (node (lf 3825541159) (lf 117661435002908) (lf 3825541159) (lf 3825541159)) (node (lf 14698504387) (lf 1144037459110920270) (lf 14698504387) (lf 14698504387)) (node (lf 16980484325) (lf 120958896668684) (lf 16980484325) (lf 16980484325)) (node (lf 3309929) (lf 14765506622) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 286731) (lf 3539307) (lf 891820484667686980) (lf 286731)) (node (lf 3825606697) (lf 1144026463994478620) (lf 3825606697) (lf 3825606697)) (node (lf 42336231399437) (lf 1144040757645852750) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941709) (lf 990899679556829196) (lf 1941709) (lf 1941709))) (node (node (lf 2885787659) (lf 131950455947292) (lf 2885787659) (lf 2885787659)) (node (lf 131403384938639) (lf 9371864819434403758126) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698602707) (lf 9298240000213807661152) (lf 14698602707) (lf 14698602707)) (node (lf 8389566549) (lf 7010483405318030360596) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161240211) (lf 1035940073407561804) (lf 14161240211) (lf 14161240211)) (node (lf 104465954029718) (lf 1135024765922148404) (lf 104465954029718) (lf 104465954029718)) (node (lf 138553499295948) (lf 1022425977802244128) (lf 138553499295948) (lf 138553499295948)) (node (lf 3178761) (lf 127553416003606) (lf 3178761) (lf 3178761))) (node (node (lf 1279039888305586188) (lf 1135030260460388448) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161633475) (lf 9372080998813587701818) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243941) (lf 124809335472216) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408193) (lf 127554355527716) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 3375485) (lf 13288325190) (lf 1597579)) (node (lf 3959775243) (lf 138546787287068) (lf 3959775243) (lf 3959775243)) (node (lf 121509793800333) (lf 1144034160575987796) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 82472901722126) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000833945388945089052676) (lf 1008901982968873006) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174686383) (lf 1008923975952891950) (lf 16174686383) (lf 16174686383)) (node (lf 119311441748119) (lf 124807187365900) (lf 119311441748119) (lf 119311441748119)) (node (lf 16376463576) (lf 990888684977258516) (lf 16376463576) (lf 16376463576))) (node (node (lf 1252013892092182534) (lf 14361985029) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 11585104751532957843482) (lf 918836584202731578) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1585320401054597152) (lf 15235055652) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178773) (lf 10335535130) (lf 3178773) (lf 3178773))) (node (node (lf 104463940632718) (lf 1135039056419192944) (lf 104463940632718) (lf 104463940632718)) (node (lf 1630279) (lf 1144026463994544204) (lf 1630279) (lf 1630279)) (node (lf 132506789388457) (lf 7674485122781442850828) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391821) (lf 104465416306736) (lf 3391821) (lf 3391821)))) (node (node (node (lf 319495) (lf 95666437472284) (lf 319495) (lf 319495)) (node (lf 12685025421) (lf 1080987063388209180) (lf 12685025421) (lf 12685025421)) (node (lf 100949364644900102929465358) (lf 1035947775424774234) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057660081) (lf 7674701296663068655630) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1140973581) (lf 1035926879268028468) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 9298239972726016966702) (lf 12550824083) (lf 12550824083)) (node (lf 123709622509769) (lf 16845488142) (lf 123709622509769) (lf 123709622509769)) (node (lf 1711436586065756268) (lf 891794096388620308) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3825475609) (lf 139647037456468) (lf 3825475609) (lf 3825475609)) (node (lf 16980091061) (lf 117660227108922) (lf 16980091061) (lf 16980091061)) (node (lf 1859747) (lf 15235153968) (lf 1859747) (lf 1859747)) (node (lf 3522845) (lf 1044938478381236256) (lf 3522845) (lf 3522845))) (node (node (lf 12013838499) (lf 1135002771930857500) (lf 12013838499) (lf 12013838499)) (node (lf 5436416069) (lf 9372026965513663807564) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 82472767504396) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3211609) (lf 108863999754296) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1384583) (lf 5637373959) (lf 1384583) (lf 1384583)) (node (lf 25841409253391) (lf 8264952088618760306734) (lf 25841409253391) (lf 25841409253391)) (node (lf 101553901350691461164236816) (lf 1144052858179534972) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 811059) (lf 5903633724897170210836) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 1008908580172857402) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759972) (lf 117659824406580) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510733439131) (lf 124809334931478) (lf 121510733439131) (lf 121510733439131)) (node (lf 14093884496544902398014) (lf 7305658333195195957270) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10404224881745549475850) (lf 139652339056647) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 4228325425) (lf 8486484160886587736122) (lf 4228325425) (lf 4228325425)) (node (lf 9003074083391570215076) (lf 1022431477776384068) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457327) (lf 10738188320) (lf 3457327) (lf 3457327))) (node (node (lf 88859811084653856798556166) (lf 102260219002908) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560262142083443769540) (lf 139652339056718) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 7010501415318493364236) (lf 1941613) (lf 1941613)) (node (lf 3490145) (lf 118759873036376) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548899) (lf 3441009) (lf 936856480941473860) (lf 548899)) (node (lf 11879653543) (lf 123151745400860) (lf 11879653543) (lf 11879653543)) (node (lf 100344827885064449117683724) (lf 119861129461844) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584211023) (lf 972854491634925580) (lf 7584211023) (lf 7584211023))) (node (node (lf 9597722763) (lf 139646903238684) (lf 9597722763) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 1008901980485697582) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698569875) (lf 9372026978707803340900) (lf 14698569875) (lf 14698569875)) (node (lf 7852433461) (lf 990879888884105236) (lf 7852433461) (lf 7852433461))) (node (node (lf 46731190542357) (lf 8926167118) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639449) (lf 9298140896832749518900) (lf 3825639449) (lf 3825639449)) (node (lf 69825364451407) (lf 138003474546720) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293449) (lf 7674566195271317061658) (lf 3293449) (lf 3293449))) (node (node (lf 10805764239) (lf 1080989263820882020) (lf 10805764239) (lf 10805764239)) (node (lf 55531042054213) (lf 1008918473160114252) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454227529) (lf 15235514462) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522881) (lf 12617826342) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 3473789) (lf 118761215164496) (lf 7158066364012550996100)) (node (lf 1400971) (lf 125358687682588) (lf 1400971) (lf 1400971)) (node (lf 8707800064226900869260) (lf 1135030259721961556) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856913489) (lf 87970459942926) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13758505101) (lf 1135002772535476270) (lf 13758505101) (lf 13758505101)) (node (lf 1466419) (lf 1135024765519495214) (lf 1466419) (lf 1466419)) (node (lf 972895731106496662) (lf 124809334849548) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 15571026104) (lf 972880883537870868) (lf 15571026104) (lf 15571026104))) (node (node (lf 1253527) (lf 119852807913477) (lf 1253527) (lf 1253527)) (node (lf 105016045559963) (lf 8486421110491804434490) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709622460577) (lf 1044959919260631078) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326229) (lf 990882088712699936) (lf 3326229) (lf 3326229))) (node (node (lf 6509830173) (lf 1144052852877934716) (lf 6509830173) (lf 6509830173)) (node (lf 127008023060679) (lf 1035945575730430028) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175145129) (lf 5903624713299868942348) (lf 16175145129) (lf 16175145129)) (node (lf 3359055) (lf 8560181059691454447664) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1368199) (lf 102263507337244) (lf 1368199) (lf 1368199)) (node (lf 15906349221) (lf 1080989262411497500) (lf 15906349221) (lf 15906349221)) (node (lf 53331750412365) (lf 1026943874704900192) (lf 53331750412365) (lf 53331750412365)) (node (lf 8892402629997261095088) (lf 882783598598979598) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214731789) (lf 1144013270459334708) (lf 2214731789) (lf 2214731789)) (node (lf 31339638464533) (lf 963872586918740020) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384921) (lf 1022424877485293588) (lf 14564384921) (lf 14564384921)) (node (lf 208915598835820) (lf 114359142055956) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10805780631) (lf 119861129830490) (lf 10805780631) (lf 10805780631)) (node (lf 8523341883) (lf 1035930175722389562) (lf 8523341883) (lf 8523341883)) (node (lf 59930162274341) (lf 16845832248) (lf 59930162274341) (lf 59930162274341)) (node (lf 3277089) (lf 7305793446681575456800) (lf 3277089) (lf 3277089))) (node (node (lf 10773132748219717271556) (lf 98961281417244) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7047094345) (lf 123151745450062) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 7674539165976971395084) (lf 1941707) (lf 1941707)) (node (lf 3359067) (lf 936853188714823742) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1384581) (lf 14362402844) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122169870) (lf 837765193840148526) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 123709085556881) (lf 9371954915616207143002) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007267) (lf 82473304375316) (lf 2007267) (lf 2007267))) (node (node (lf 7674638256168252850316) (lf 1035930177937129530) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819308723) (lf 1144013269854961716) (lf 12819308723) (lf 12819308723)) (node (lf 1126020867820175514) (lf 1022405086678351898) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 140204511707326) (lf 101165136543766) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 12550627467) (lf 1035947770123173978) (lf 12550627467) (lf 12550627467)) (node (lf 1441185969377509408) (lf 8486511182484352008250) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 57731273252903) (lf 1022435875957178438) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473717) (lf 7231916400593078714404) (lf 3473717) (lf 3473717))) (node (node (lf 11745419427) (lf 1026922976333217820) (lf 11745419427) (lf 11745419427)) (node (lf 6107537483) (lf 1080983764853276750) (lf 6107537483) (lf 6107537483)) (node (lf 8389501029) (lf 7674638245168773726220) (lf 8389501029) (lf 8389501029)) (node (lf 3424613) (lf 1540190) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 14765555780) (lf 1335429)) (node (lf 12416524453) (lf 138546787237916) (lf 12416524453) (lf 12416524453)) (node (lf 121510062301387) (lf 131955757547604) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449927727) (lf 9396011020) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403045515) (lf 837765197128482862) (lf 10403045515) (lf 10403045515)) (node (lf 1450033) (lf 1144009971320078382) (lf 1450033) (lf 1450033)) (node (lf 64327135043605) (lf 9372081028500401651824) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549861) (lf 7010501419716539875348) (lf 16980549861) (lf 16980549861))) (node (node (lf 83418980840614172431630340) (lf 14362402894) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515701) (lf 9298167918430513791028) (lf 1515701) (lf 1515701)) (node (lf 53332690018385) (lf 16845635616) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244301) (lf 96767358402586) (lf 3244301) (lf 3244301))) (node (node (lf 12819062935) (lf 1080990361923141637) (lf 12819062935) (lf 12819062935)) (node (lf 112713432342723) (lf 1144026463994495052) (lf 112713432342723) (lf 112713432342723)) (node (lf 15638257893) (lf 1859678) (lf 15638257893) (lf 15638257893)) (node (lf 3342661) (lf 936839988267057190) (lf 3342661) (lf 3342661)))) (node (node (node (lf 303109) (lf 3383707) (lf 127557308317776) (lf 303109)) (node (lf 12550758563) (lf 139652339056668) (lf 12550758563) (lf 12550758563)) (node (lf 44535523139599) (lf 1080990361923141716) (lf 44535523139599) (lf 44535523139599)) (node (lf 111225344864161882050265136) (lf 7674638246268285353998) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 9961448974183116652550) (lf 918833288956182580) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1482931) (lf 9298140893534214635566) (lf 1482931) (lf 1482931)) (node (lf 53332287332425) (lf 16845471756) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007707) (lf 12617678868) (lf 1007707) (lf 1007707))) (node (node (lf 1761431) (lf 123154228576340) (lf 1761431) (lf 1761431)) (node (lf 9224227824150620029098) (lf 117660227059770) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709555343520) (lf 1022424879364341808) (lf 123709555343520) (lf 123709555343520)) (node (lf 3277079) (lf 91270202834976) (lf 3277079) (lf 3277079))) (node (node (lf 15100813465) (lf 95662746484764) (lf 15100813465) (lf 15100813465)) (node (lf 8486466154191170060422) (lf 8855419052257054507084) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 7010429357724455305228) (lf 893003) (lf 893003)) (node (lf 3211601) (lf 14765391920) (lf 3211601) (lf 3211601)))) (node (node (node (lf 335889) (lf 112155286536199) (lf 335889) (lf 335889)) (node (lf 1062946280492531852) (lf 1135033558256893980) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 62128917192783) (lf 1144037465016746080) (lf 62128917192783) (lf 62128917192783)) (node (lf 974965) (lf 990906276760911886) (lf 974965) (lf 974965))) (node (node (lf 5436088337) (lf 102263641718842) (lf 5436088337) (lf 5436088337)) (node (lf 11363716797751741415444) (lf 9371783757939645825076) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1794139) (lf 124804502634516) (lf 1794139) (lf 1794139)) (node (lf 1139548161054703804) (lf 9932881940) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12416393365) (lf 125358687969380) (lf 12416393365) (lf 12416393365)) (node (lf 1564859) (lf 981902378993926202) (lf 1564859) (lf 1564859)) (node (lf 107598678058756990325784612) (lf 16846127292) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3326245) (lf 990900780410650656) (lf 3326245) (lf 3326245))) (node (node (lf 12148088997) (lf 1008905279020367900) (lf 12148088997) (lf 12148088997)) (node (lf 14564270279) (lf 138546787287118) (lf 14564270279) (lf 14564270279)) (node (lf 1958091) (lf 6051252709085342334988) (lf 1958091) (lf 1958091)) (node (lf 3490139) (lf 12752224318) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1646737) (lf 123151744991239) (lf 1646737) (lf 1646737)) (node (lf 97318524510351) (lf 8486340039101441851438) (lf 97318524510351) (lf 97318524510351)) (node (lf 1080987069898653896) (lf 9298239996915272777818) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2056403) (lf 7231817312605183361044) (lf 2056403) (lf 2056403))) (node (node (lf 5570207763) (lf 1135009369739460666) (lf 5570207763) (lf 5570207763)) (node (lf 12819308695) (lf 1026919677798547508) (lf 12819308695) (lf 12819308695)) (node (lf 139103322218715) (lf 15234973722) (lf 139103322218715) (lf 139103322218715)) (node (lf 3187075) (lf 104463671476246) (lf 3187075) (lf 3187075))) (node (node (lf 981886983751221386) (lf 1144034161046044762) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 175925618933792) (lf 8486529196882861523002) (lf 175925618933792) (lf 175925618933792)) (node (lf 131407277777063) (lf 16845946950) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359035) (lf 7231979450987862016036) (lf 3359035) (lf 3359035))) (node (node (lf 1384489) (lf 1144016568389681180) (lf 1384489) (lf 1384489)) (node (lf 13758980291) (lf 1035951066443415630) (lf 13758980291) (lf 13758980291)) (node (lf 16980517101) (lf 882808890453426188) (lf 16980517101) (lf 16980517101)) (node (lf 3457383) (lf 882809986878046270) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 114362497499206) (lf 1335431)) (node (lf 15637881001) (lf 123151745450012) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301381) (lf 1026940568519524436) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194343) (lf 666610816484802574) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624369291) (lf 117659422203950) (lf 13624369291) (lf 13624369291)) (node (lf 7583703057) (lf 1080959575597416494) (lf 7583703057) (lf 7583703057)) (node (lf 102762974708232082422267924) (lf 1022401787203895308) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443580633) (lf 8560027921910960783380) (lf 16443580633) (lf 16443580633))) (node (node (lf 98966046916740) (lf 131950321729614) (lf 98966046916740) (lf 98966046916740)) (node (lf 12416622745) (lf 9298239976024551850036) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401457315920) (lf 1022425978070679588) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211535) (lf 114359544709146) (lf 3211535) (lf 3211535))) (node (node (lf 87971266216078) (lf 1135033558861054054) (lf 87971266216078) (lf 87971266216078)) (node (lf 8412634141899923931268) (lf 1026932871938080844) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 5903597691702104670220) (lf 15638257865) (lf 15638257865)) (node (lf 3260743) (lf 101166881374256) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1351813) (lf 3506559) (lf 15571058792) (lf 1351813)) (node (lf 12684976293) (lf 1135026961187029020) (lf 12684976293) (lf 12684976293)) (node (lf 52232238784527) (lf 1144046255204073556) (lf 52232238784527) (lf 52232238784527)) (node (lf 132507192074449) (lf 101164599672846) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11745239183) (lf 981883683739484212) (lf 11745239183) (lf 11745239183)) (node (lf 1532083) (lf 8486529190285791756334) (lf 1532083) (lf 1532083)) (node (lf 1549291054346960920) (lf 936826794463068174) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 2056411) (lf 8560145015501272629268) (lf 2056411) (lf 2056411))) (node (node (lf 5972893719) (lf 131950321729620) (lf 5972893719) (lf 5972893719)) (node (lf 9224227823600260169882) (lf 1035930175722340410) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843875) (lf 1022435874480783408) (lf 843875) (lf 843875)) (node (lf 3244315) (lf 101165807632416) (lf 3244315) (lf 3244315))) (node (node (lf 2617548835) (lf 1008901980485435420) (lf 2617548835) (lf 2617548835)) (node (lf 4899528773) (lf 9371954907919625748556) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 666609716973174796) (lf 909355) (lf 909355)) (node (lf 3375445) (lf 12617973816) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79791760605869320014184452) (lf 5234720775) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1433647) (lf 1144052852273938460) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 1080990368768327782) (lf 62128917192777) (lf 62128917192777)) (node (lf 974947) (lf 120955809284110) (lf 974947) (lf 974947))) (node (node (lf 11879456911) (lf 117660227526714) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447589) (lf 8265060178308352278580) (lf 103916265447589) (lf 103916265447589)) (node (lf 12765696389844702937114) (lf 1022405086409916438) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2089087) (lf 6789122477532624715798) (lf 2089087) (lf 2089087))) (node (node (lf 14564139161) (lf 138552827486332) (lf 14564139161) (lf 14564139161)) (node (lf 17114325179) (lf 1080981570796257338) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229124) (lf 1044959920871243838) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260711) (lf 118757993938976) (lf 3260711) (lf 3260711))) (node (node (lf 1368103) (lf 1135006070465789980) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 125358687682638) (lf 15638012101) (lf 15638012101)) (node (lf 2056395) (lf 7674566187574735667212) (lf 2056395) (lf 2056395)) (node (lf 3342687) (lf 13289095238) (lf 3342687) (lf 3342687)))) (node (node (node (lf 7379454317793767374980) (lf 125353386082332) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131404458762415) (lf 918829986730311726) (lf 131404458762415) (lf 131404458762415)) (node (lf 1080987069898621072) (lf 8855464099248444571744) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1728691) (lf 84672327663636) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 117661435469900) (lf 12013707411) (lf 12013707411)) (node (lf 12819161239) (lf 981902378591273012) (lf 12819161239) (lf 12819161239)) (node (lf 123160135155916) (lf 1022413883174158368) (lf 123160135155916) (lf 123160135155916)) (node (lf 3416479) (lf 936831192174034966) (lf 3416479) (lf 3416479))) (node (node (lf 18143888187405) (lf 1035951068523839584) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 9298194943326812946490) (lf 13356277955) (lf 13356277955)) (node (lf 1071984270166999206) (lf 114357464449104) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3506491) (lf 107763145932836) (lf 3506491) (lf 3506491))) (node (node (lf 7046766631) (lf 981896874993221660) (lf 7046766631) (lf 7046766631)) (node (lf 14698504331) (lf 1035953265466703950) (lf 14698504331) (lf 14698504331)) (node (lf 15906676941) (lf 12617613324) (lf 15906676941) (lf 15906676941)) (node (lf 3342697) (lf 12751454270) (lf 3342697) (lf 3342697)))))))
set_option maxRecDepth 524288 in
private def p33873 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x414c1b84c7182be01fa5bcc6bf18e21b045bc8a5102ca33e46c986bf1922065c62d8501229319dc8a44c919922358a8a4c4c9095932463608b790d7a0d3c64851478a1e2f928a2c2a70c460a42833d0570d0e419a8a1c327227a138a8a0c487070a0eca89fc1af1e890d7635e862906b944f63c087910fb144ee35e86250ddd44b635b850b225944e63f487b2a26f0f8489ac15f043644ce076807ea09f1ae40b2904ea2631e443c0512f90261fda896c34f0dd144ae41a87770dcb1ad43728663064544a63f18522a24f411441351258c6a0a5c14651238b9a17241b286f2a24320ac3f147af906e1eba88fc69d0c261b8a278c5db0cf613c258ec7e7163944762c38634a2370f7c03f473d90461cf288cc70d00bd1dd63ee8774a22f17e432551158c461942889c8030b8d444631086eca1cf1b0433f82c5058e439c279510d891a00ba37fc6ff1051430622886388fa30afc86547058d6e20d441c87050dfe209c3e890c10b6e1b2a86fc8370f9d2c7635b84df09ba16f486f41758d8205d41ff8b1d2219443e35a86e8a21b1b0411c81750679442e3f18524a21318643745071905220ac3c347e78d6620d441c87050dfe209c3e890708e031c043f350638d82418a883c23902de436e1ab90daa20b1b0415f83570671440e09b81a0a1eb1b0487a4763a16e1d8a880c6c106b21bca87fc6c102e6416287ec137061143ee09b84b08d8b1ad436290c921f31ad434e86130dc943de2f986cf8d0e1b3a87ac1730ed10d761ae86eea1e7150c2a381f490031c1440085c6a1e31b342e38827106e20023ebc7010fad43be2f990ed8a1e1ad487586c5104e1c143e7883520f943ae28783f30c321ad432b865b0dc611f426d50e990561f42873c3fd005d439611690c38d820afc86150e387f60fdc017447d88fa1f421c3c09f070e041c01750e1868a181412a47f58fea20ea86fc6610dc543762a28547005d436e36082bf067d436641787ab90261eaa86bc8291056203237bc6f70e3a02e286ad0511015434e30690d18d6a1b92867cf4d1d8205fc70250cd8a82180484e50cb826e0c0a864d0b71069431e33f84b28feb20843fa50c5844a09b2861c357066d430635b84db0cb61b2285fc487026e12ca371c6b50dc542f620887cf106e1e9285dc225053609b285cc7cf216f20dc41350b590261d9a386c8090e1942ce1bf83b4a16300fc10681c303b942be07481baa15b20943a550ab890e13b2080c10101fe1a02854c2b9066d429e15b8302a14b00f434a8120a1470f5423d50a1807a055c03f4f598a8615ec2f24f538d2a0ba27a7cf4f1eb20efc7a94f4f878a0f2c7a7509f87a60f54215509d8d8208b42f2509b809e084403f411981fa046284cc0fd02ae046284bc2290c0e42561fc85e4a12701441ec807ea1233da43188f5ca11f02c4846c60704a9422e41287548f33208c3cc50758e0a209c366507189ba137c32d90678b6e1b32827c3290cd2138264ac0e5016131d635d85fd0d2e1b5a40bc3e300fd16d62da86cd104e1c143bb88170646170c33545b58b6a16e4601c66b06462b0e40d88210ef5201607d811e8e8701cc26a46fb8f5a171c380880485430a8463a8c950df61d0a4cec4cd09551bee1ab836116fa2b0c62f8487026e12cc25683d7090e04dc259899d2092058c60186faa09b05b40b8802ea093121c35f84f307fa0ed2822c8370eed324e0ca830888fb1bfc41c447788ee01dc23e4c37826e069a58ec67f09e51da682284f28e870a8463a874316fa32541a787689337113c2924997906a20e438286ff104e1de4364865d20ed1da66018ffe8e8705cc3b442a194aa325461b8705104e0a840b181650e862df23b4c6c1057e08b419f47438d821ad415f822d067a0d148388c928543325452a8c370e0a1f843c28743163a0a845be46fb8d6a0d4c82442a18a161ad44cb899b035e0d3c29285230302060c1ba8373079a0514069820700be1c2c37d87690542412630d82250dd241b41934b1d992a295461b8705104e2c7483a8c92963b325452a8c370e0a1d0c0d782bf20920d0c0c090671639412628586b5209a412441c86ff0fa2413a825c111093930de28588350f9e1ad44ce8c37090a136c26e85bd02c605943748b7d06961b0415f8c5f067e04dc18482370466412a844c1370959421e3e7848507221c143df8498a10b068413e819ea10715042af50818e6a207c390507f8d7e0fe4278507d8d6a18641f986e30cc2136a601c50d18051e3e42083750e071c0c3c7507b87ba1a9a83cc2bf0d01418682887e0a0931ad48249060a0ef1b2c2dc8322a0eb1ad43648687186d41ce36082bf066d41c6364868906822c72837c6b520dd41a635a90690e0a209c82e87790dfe20e4837c6e70dd2195c2d986c6a0bb0c9432e905ca0db20e4835c82b0ef141a635a8777106a0c9433186e6a0cf044461b506585620c8a831c2bf04660cda830c3551585417e227851ea0bb0c9c2dc86c6a0b71ad43e787d10e0a1bfc41388390d8a16cc371504d8d82413419b5059890e13ca82bc6b7090a136a82ac37f07a61a4c1d050538f0a414641b8834a09b1b0419c81630d6e4134827c4dd090a30da826c2331586176436087d10dfe20e482486f31929412e181821103e9412630d83510dd1411e380883ea08b1234247802ea087150c31381f30b05) (ReplayFast.packedGroup 6 0x1792358c835106e1f842928377835e22220dec5e10ff206f401f803b06ee2f0401d80410bbe10bc3e4890a86ef06f401d80410ff216642c283770d7a1ac42ef86c10bde1a1464a842f130e1f2448388d1069e1b124c3c6850bde14f44868987128932560de803b007e1fe42f08bc18c92095a4cbc8130fe1261e1c891730aa51f266c28d6d081232da37bc0430ded1d4630985708e17207c385805e8cf31ef40da87830ea10a3e2328bc100bd06f664a866d132e1fe42d785d5051e19441bb8987211645bc2cc85850a921ac433c862d1b0a345c3e486a5055601fc267815302b233748ab8d77078245d401a8ced008a353c0a38d8501ae175432882a71b1a06f48bb8d2904060b3c3aac05f0eaa073a8bbc67921620c128bac6850bde14f417581cb0aaa45ce36391718fde20844165157876e00b41538d8d8cf207d418247c99b0a19b48b78d1701ae36341e681490a3a11943dc881f0f92130a64ac66d132e1fe42d785d5051e1944845916f0b3218b46c28d1701ae45c43558d8d0292147464a83b922ae037c8ac4c959b0a36341e6867709861f2440f87b908ce32548ab84af01be054403f4c9588060ed485980271ada102464a8cb6a2e336148b884cf00fe037c663843f1b3145c66c283b91aee10e46cc427984f207d28b7cb4d165a1aaa8b6c7c50e63208c39850ad89a601fa596c15b1659422e0258051215a1a948ab908a903320ac40c866aa2af36146bb843b198d422e33b804d00a212bc48b428f8ff2265c845866d22ae1aac32485af051e456618d807e9a6706d48ac8734851f352433b85e10baa0134025804f00a2331c699828f095e098c450516b898a04543e38729904a1ca2845c475211513161e484c4a2d3453c38451578c921a948ab80eb22ab353c8aa8d48a2af1a9432485af1a9e3524856807f02ba45561b68d16a15b013c02686790609049e0798126986730cc284850b17cd30ce62b850f17b92b2e2868bda930f1fe42cc85af132e19e42ea89870ca230cc4d08acb1b31422e23886bf21152b2e56586790cee455c09b84b3060a45541da4acb86c22b2a38ad0ad0e2941c62698d6388ea01fa565c66d0d56358c33c834b22d22b2c838807e95970d2c2f085d5159530ce2ea89870ca21fe42d789970bc230cc1a59169063601fc565c0e105221af43608acb170e0d4453d4acb869e0d345655169869619e48b1c04d009e0c22619c7f90d4a17544c386510b3216bc1bb8549132e178418d8c3301ce09648b1825698671a9433b8c32a2cf20848b2c81b0cd5458e33b82df03ba00b400f8d63076a0bdc25791571b314586390915f903e1f228aec7490e3b208c38e515b836a1f248acc81f0e99455e35f86bd228e319a4c3c7f9132e19b44c386ab063616bc33b82ab186701fc849804d095e25824c3c9871865455601681f4930f1af44c384c918cd261e35f89870992451c6cc51518f6e453e4128714a28f451c62549878ff216bc4cb9155130e133c62a4987930e0aac03f507182a60c0a829c13706092d360ae8b2d81d201fa4d2c15306092686026804f06091fe61bb89970cea1754336864d0c961aa43fc821b01da26945a6807f213601442bf8b2d134126964d28b4d807e01046ce8d290a9a35b24d2c0ed0cda1aa410d82970ff201fc84d85d50cea15fc02886850bde19b4354830b0d7a1ac43608b2d11de26941a7837120e21b1a596cd9d1a6615bc6bb49978baa19b42d6864b12af0f84353491d90fe01fa1bbc3771ab91fe633686a702be1aa21bbc66d06ee1aac4ab87f902ba345a3fcc9570cda0ddc35485ad0b5e1aac82986bf1a2e1fe42978b4c8ff317543288d850ff203a403f9093009635dc663843b1239255e33683770d5216b42d786ab20a61754596914f22a219444ab84c91865255e3fc899712ae01fa4cbcd850d7e037c6638d99087e265c5f551558a2a30ca8a9c715104a1cca8a8c6bf1b2614a4280514f8cda0ddc35584d31865422e27e8d929867364c5bcc6bf0a012cb633683770d561afc59684d3169b14046c94b2d8cda0ddc35490530d7a353c2d685af22960db41558d48932f143c5ef497d92f625f403f41d180be07443aad08b0e110dde3aa85ad20a60ddc4cb8d490c921fe415582431a5207e4699831b2135265e0fd82011a6634a416f90b086ef1d5435285990b5a414c5bc85d506ee19444cb8d1702b603ac6c9852d0375265e2ea86511b1a265c6c986c11276337424a8d6d0082107c1d249979a921af435886c1169a30d4619836b132e43e2386c4c500be1c343e5493b85c20d221bbc24720a61d5432487f90d4a36346c283cd052e16642d6821f06162de4358862d196e00cc0698b2d074a100c49d868707421b241bf88291aee20ac024878706ee052428e805f08ce2f065e0870a9277100c5e18d1701d2056c49d807e97870f340a4851d098a119c3e48bc1903e1ee2596ccb71b0a1af42ef86c1085e35b42048bc1165a2f0c1a78c9121f11fe66c285df008200ec2178d6d196e10244824755a0a61af42ea866d0c5a193432586a7043603b41f0815f229636741538247048632dc6948033040a453c2c987f9104a1d540e881bf1a660bd484d8d6306a222a28a7c3c5079635dc6b68051008201fa8a6c04b0529452e4c9899500fd414e33a85d50cda168c32682430ac133e6070807e9923)) (q (ReplayFast.packedGroup 6 0x1e1402086b113221a343748599133e185c16681a90b0a14f401d82970c82192474f836f061618fc75c854f0fed18fe46580410d622644346803d04e60d2475645519d2e3cac0bf8de6859b0b341b1c03b007e0a9c1148256859b154402086b1132222bc166868d037a363401f863f06c621147b8836d1e61211601d803f04ae3afc116877711ea20dc158876b05a10d8e02086b113221a3416486e90ce61a844a08363007e01047968f6f06da3dca31fc0410d62264434682c9037a22bc6c682cd00de01843748599002e07d44cf853d007600fc31682970c9245a44228ced1d3618fc2f8890b085e178c12d89731f220afc1a44973807a00fc3528ff51d2e3cac7bd8f79092a2f0a422c68d115e185c29e8845007a00ec018803f1e963e4435289731fea3dac74b8f2b1bce3dec7bc81e1028205fc06783c908123ad24b9c8af007e01047fa8f768aa3232c1bbc6951d290b364c280410d62264416685510a9e00ec01f827306ee18fc845481b8bb2194231fc27306ee06f44578d8d0dd216644cf861700de018400b81f500821ac44c8853d0076190431f8f91055e0afc47a86b9044a0c8c3be881310061fde2e383e9085e1794485823b080e10146fc463f933e1a9431f87f70cfe0bcc256895e8fef01bc030801703ea43f44af463f9d2a232c457853d1fe90dde74a88cb037a22bc6c686e90b32267c30b806f00c2005c0fa858500821ac44c8853d007600fc31f86491d7e095c3be877b044608b4409882111ea1fdc401881b0d72171c4b98f9118061bbc4d6869d06ee11044904c038cfe0bec60149739d2a232c11688f505621ae44578d8d0b32267c2c286a512e61bbc4d6869d0ea219ac1d384830956257a4b9cff5115d09ce0de88af1b1a01bc03086e90b32005c0fa899f00821ac44c8853d007619cc34a86a11282232c1808391121625cc139842e930b00ec01f8d4f2116353c02086b113220b346828551037a22bc6c686e90b32267c30b806f00c2005c0fa853d052e3d2c7c889851e9a22bc74a8ff511953e4674a88cb1fe60c027a5c2af057e23d4700c6b9044a0c8c13790b50ef926163528889035e14dc4c24d4f859a3414374803b007e192412b825d045a353a601c22306ca300c4d686610ea20e9c259895e9a9f3a541a44d0580821ac44c885510dd219cc34a86a112820d8e1c8890b119606f44578d8d00de01843748599002e07d44cf80410d62264429e803b06020d8c217897387f225cc2428fa286c71ba401d803f0c92095c12e822d06910b360de88af1b1a01bc03086e90b32005c0fa899f00821ac44c8801900e2353c8b48f91059a3e4c1318921076a3eac21d8fa8859b22bc14b8e95059a1a3446542cd8b0a14f401e80411d2a232c0e68eb91c023a246828f4b06c63a7c16682ef135a1e24340869d1042120c8b24eb99d2a232c01e804122e63ae41678fc0a2e7232c29e803b007e01047f982af057e23d435c822506461ddc41b87eb0aa617c4485842f0bc6455e1a4825a9c033a5446588450d4a38047fac2ef1fe71a042418fa29c03032401e803b006201047f98eb91c023fd40a0817f010602941e688349f470d5c601822511e9300e1ab836511ea26b435c82b10d3a300a561cac30cd53e468b480410d62264474a88cb0d1a0104457806f00c21ba42cc801703ea06f46c6864922ae3e8c1318f90a2d301bc03086e90b32005c0fa86730d420c1409b895ea2af06f46c686e90b0a010435889910a7a00ec01f864904ae088c11688f50d720ac41918777106e1fac2a985f1121609ce236827306ca26b274ac03d007e3a52845cd170ca13a5615b8e949d7f00f401d803f04ae088c11688f50d720c8c15782b111963a5618b82ea9a9f0104035801300c2030c72846e98dd200fc69386e900821ac44c88d6b1a5f15346cd4cb783f234ba41ad16900bd1ba66eb81bd00821ac44c888350d2a250465b8d4f119601bc030801703ea267c00c80711d2a0ed43744eb580be45a40554e9f859e0dba74dc03f00823dfa74ac111111133b601d803f19d9375e31182a70c99353e4658d29054e22bc44481111a9e36361a58351135a35b631086ee9a9f00f40208d6d0a9a3ae46a78eac9adb3afc75a8d4f86ae0d22694c03b007e193468bc5d904ad33b606480c71bad32de41a8c950c3e192c2be867100c2006403881bd076632dc8888273135932de26486af05f212b264ac61f0afd20d60de8835222226b21b1c34b06160d641b1831711ea22bc46586b9044a0ac41b78323130f41143c24835906a24823e7c7cf106e1f8428f4835906a14344c34bc189921a9a41ac835130f261435384c912bd20d628a88350c4609cc3254835915e145435a86a906160d448848835106e1e1413986550ff30a5c1b846e9807a00fc74f8e9b0ade3a52358c5410dd10dde35a8223045a23d41a986eb056220e4835832284e72614490850d0c32112c020827307d2178c2eb85db0d62267c88f8835107a20dc40987850f62111c059837713221ba634985a30abd0dde01d803f0dd222bc1a88257052e0ddc1ba47c9855e414a374c361007e010414886490dd240047fc854d1ef91ba61a882a7115d1ac630c86b50b3215f42bf83a7088a1ecc3f4883f0dd20d440f988ae84e7143430c86b5037a1ac488f86e9133e0d442a185990c3e15fc457864d04e6) (ReplayFast.packedGroup 6 0x1d9e2a181f30ecd3dce34985a30d4d0cd619a85e49edf0afc1ab90fc9bf337e47b5c05109613d462a385dd03ba095a7a5c3eb089e111a797cfcd06da3d9a796c69d18c13cae0c9853699db0c6c6764f0b98aa14345f249a586362694357455f8d2641ec2af4eb99d720db475fcf1702f637ca75cceab02f23c6274fc4ad1d3719c43554e958262133c74a4e979ea215347974df9896237e42564e95896212b41ea8df9870a0ed26f3c15d0375376e1eb83dd0711374626890ac9b1b05e40bf8dd09a0b054c0a886aa99db0c6403f4ccd9da605fc70949858b5e0c643544973863604bc181489f8f021e444b947f78d661fda414d1211051200e3598dda8ef319c425386aa8dd31a142f786c78d661b1a2a7c5430ecd01861b1806084e73dd475b82cf1f7d018613980410d6206f4030854f06ee33b4401454f84e61a24030854f0a86010435881bd0dd222a445585ef1a0a444445846e984e601842a780410d6206f43bc8d6d113e23e41a686e91325227e1a88d608ef3153c2ee803f007601841398257052e1a2435980410d6200f41a58cdb1a4e0b3c1b88787105620a43bc86c70eee17bc4744837807600fc12d47f187e6415a2a8c2cd120501862a7854304e606f403080410d620ddc2a888c3112a231c46685ef0d0a1fc2030c2730d12153c2a180410d6206f42a88061106e0d2c1a888a9115617bc44f483786ae3582030c06100de43cc33e83571309153e13980410d6206f42a78837199a0ddc676cd030d66230c44a88b50bde1a146f34ccd906e1acc02086b100c200640388377057e230c44a85ef0d0a0d4466688c70b32187c366857d052e0ecc363882910561e1c1b8830b06ae432a666c83706ee22541a880410d62230c601c6850bde1b12422cf091d0205f46ec483786ee200e88888cc8d931acc3644777844a41923b3c5991929153e13986b300821ac42a7884510061ddc45488e91a061d9a3bbc1a904e617bc34486b3007600fc6818d050d8e209c414883710561ddc3c38375052e095c366822320ca23b2401c54f037a200a422c1bd222201043588993037a444442249a384761792422c273037a153c6768803857e01b4035801300c2005c00c806f045a0d5c422833f03ea06ec2cc861f02e6192c84e846d0801153e13986b300821ac40de854f115244444c983510ece200c47447678c360104358822505620c8c3be878110261e443b3884121f226342cc8c950d9a077c14b826c900700f401d887b06ae433a3fdce931bca05f478a47f186a21b12366c5990c7f187c326455186b235b22a7c273037a153c2a8863f1a0617bc29e86890d6600f401d8031007e01043168d051e623dfc7508de90d8e0504067817f105e20a4409882b0fe21e1c2aa8585079634a414b8371061a16443fd87fd103e1f7438b870f014a000402f463f837a09cc2a785510c7e35b4676463f869606f4139854f18061546344822d06ae154401e803b007e3cc47be8ea11bd20d440bf88468aa30afc19f8d6d0bde14f4359806b0026018400b803f00de22c444785510d9a20bc40987f1100615542c2863f03ea187c2be8f5907d2030c4928e310c3a09a42e3463f86120654718826b1ed9154601e803b007e15422a7c273037a18fc6b685ef0d121acc6668d8d0a9e16644d188ab11da0d446f3c61b044a376e3638dcba16e44aa2a7c6b30082153c6818dca8a9f34a414b8d6d116223e41a6854e9b1b35b401e803b1b1a16644d188ab11020d448674d8d845a0afc19f85ef008236346e5835102e6228c876889a9b9740042a68ff89b1b35b4035801300c2006403889a30c3e15f406183b31a9f04dc0d247b190261ec2666cd6d0bde1a246668ced1a0b1b14681c351069e225a676c8b111f20d343744ccd80de018400b856903ea17bc666889f857e01bc03080170ad207d4362835121fa227a666c2bf130b43f44b2463f84e617bc34486b3069618fc2cc8ccd11560d5c4c288ec999b0d2c13985ef0d121b141ab8c0386ca1ba25e1cbc31bb605f47854bc382f205fc6e546e98bde1a2435988f9130a22c231fc2730dd215346948297069617bc01e86890d6618fc76c4985844a0ac419187f7a0ea1dda374cd29052e0d2c2f7803d00821a243598ec50c7f1b1c167855790661c0c1b8454f91f2268c458822505620c8c64a877d03be204c49287670c3a09b2203c49522d51016252868084e70d8c13986e90b32267c02086b11322018400b806f037a22bc0fa8d8d06ee232c45786170bb617742c2803b007e010412b8649085e242c16688f5080a0d5c422440591120d5c01e803b199a32a40bf8d02859b17c4346853d0d72089415883230eee1df441b88130fd6200c2a985c7080e1014656427386c622bc166803f037a36342a78f7d00821ac44c886e90b0a22bc29e81bd1b1a0ddc465868d007600fc1ab88f50d72089415883230eee20dc3f5876b0aae155416885f10616242c31f80410d622644374837711961a34036803b0c9210d413986ab0ddf14ac857454f8dd216644cf81bd115e36341bb88cb0fee01bc030801703ea0b3401d803f108a23d42a786b9044a0ac412b83230bb21e043778791135a25ce42090f8908b0afc116830903120cfa3fbc03b007e0d5c2a7863f869209722a7c1bd115e363447a86b9044a232c15883230efa204c4018777106e))) (q (q (ReplayFast.packedGroup 6 0x44628ebc5f123ad48661aa8233067d485e1f78412a42b04442505211a2324842909c61b157548463e584c0a41f1a44353520d9f460cda905c605068a1b5a904c1f30611119e0698467240f454405452058cc216f426d4b1f862e2c7a901c31723e9480641f883120dd47fe32b86c696632d042278b30a3fb181436b519d896a46728fdc69523c947e60888a5c86571b9c2df8663065547de30d910ea3eb0adc7a951f3a13a2d028f8c7d723df20c48f6c6870d9147ae34c86d6a3d31a4435551e7858207d28f2c3170d55478e2dc86c6a3c30adc18b82e6a3bf08a412c51dd84520a428edc2290bc9476624284dca3af0e442ac51d583b60bb28b9c69b22e5474e7d1833ca3a3023c01751cf8d121b1a8e6c1db0ac10ce615c8338a39716142bf51c98d121b228e3c70b0e414716071842ea387093c2f251c183b646fe3008566a37b17fc1d051bb85620ca28dcd0610a4546de15c8680a36b1a1436351b3845a40028d8c485233d46be0ad807ea11f0fe484751ad89ea14d28d5c381073946a631286eca0b7416c26d85b70b7a469e36390c90dc546963479166a33f1a1c408905b09b620e48cf51a38f221ee28d0d05109b6467e2de86e2a33b1614353519b8fae13728ccd0c90d8d465e313857ca32b044425086c70f8620c28c9c0e1052146461bf83b2a15b43cc22790ad1061463e363918da24e0c928c5c4fb2285462624a8ed6a30f0e4c3cb805ea30b17f434b86d4a3070f5c1ec86a68abf16a42af439b8bfe0e6c8415181903220e28a2c5fd228945fe1c8905ca2fb1a4483b83e50d5541f61f5907ca2f7087c2d85129902244a28bcc1ff0e1545de0ab811ca2eb0ac41924f518be23d4282ed05d165945ce0ed82e6a2d70e4480b4811a1d21bfc4085169824a459639886fca28b1a5c84151438c061b528a0c5cf0da944ae31486eca243154c889c49922231f0c3f9510989fe1b52879c5f30d8d43c630184f90da9438685c86c8a19f42e436350b7a24e0c9a859c6030dad42b6380851ea1570fbc26d508f89ea13aa83ec6b3044a43c283bc6910d5141c610e85b0a0cf0fcc26d505d8932413e3e087d2a09316142a94f7b890e13aa7a8c3910aa53ad6112832a9d2b0dfc1db4b2d87de415a415c0331d69209635c91428b6b1acc2da48238d6641da410c5411ea1207e0328e94903b11cc838481387de413a408c6b320cd1da635f8768901300ec84748078d6641722afc5410abd1ffe02890488ffb143c83e47ed8a7e3dea3bbc6b90eed049e02281268ea314fc3a84279809e09e23f4c21b16590c9e35c83268aa714f42a94113806a044a2b8c53f0ae1073e01b81ce872b00e41ca439380720e4a054c0330151029601980a4814f00cc05340ab806602aa095c045025504a60228128824b01140924117806a045a05bc043016d02ee02180ba8173010c05c40bd808602f20f3c04703cd07a602381e883cb011c0f241eb808e07aa08ac03502290eae02483aa875b01241d643a980920ea2373c6b50dcd15ce29f85728f4f20ac3d347bb90561fb23afc8090ebd1c6640487188e472024391479f90121eea3cec8090f3d1e5640f87948ebb207c3ae4735903e1cd2395c81f0e551e4640f879c8ee31e443b847478f221d1a3e1c7e90f851eb63f487ac8e8b1fa43a247ef9026444a3efc81310211db6410876c8f8320843e047dd90421fba3c1c7830fbd1e5e3c187968fb71e0c3ff47cd8f061f323dec7830f791e8e3c187a28f271f743fe47618fba1d8237cc8250df11d6641287928deb208c37a471190461f6a387c8230eb119ae40e866a8b8f201c2e3405f8e22017a384c70f00bd1c1e384805e8dfb1c1c02f40118dfa004237cc6f9002142a61c885f10d16104c051825b039615623c0c7810f222104375509d8d6a4422191c6b906450cae35c832a864b1ae419243298d720ca2365c6b30d951bae35a86ea89bf1adc26f44e38d6e138a26dc6b709b5137635b84dc89c31adc27045558a7a15522acc53d0ab13de60288f789bb715146ed4d6d8d7a35b264ac543192906f635d81bca13301448a0508b8452451283ac6bd2221419602890b2a0b308b487050558d7e4162823c6bf2155400636090a89feb00f484c4119807a04620fac04f03e90ede02883b6877701441dd43b580a20ed21d9c05107650ee602883b88de31af437846ed8d7a1bb2379c6bd0de513be35f84ee89db1afc276433f8d820cfa279c6bf09e513ae35f84ea8db31aec36c40b1807602c20e4c54703910e262a28388823f00f408f411b807a046a061c04b0185160e2a18582900b00f4402411d807a0472090c03d024115862a085608acb15042b245818a8616022bfc5430afd15f62a1857c83bb00fc0ee439f80820e7a1cec04107390e8e02083a2874301041d043a580820e9219bc6c1066d0ce6360833886771b0419d433d8d820cf22b1c5410ac5159e2a085668dbb1aec36e46db8d761b6a36bc6bb0dad1b5635d86d48d6317d435843638bf60d8a278c6bf09e13fce02790f29f83010482a46f58dea00427cecf9d0c623e627d5c3b70a8a0e143404fa98d0204247c84fa38bba08e411b86811f271224245802e9f2317747c84407828a00e42034f918bb6028486e4f7f9e923df67df836d1f413dee30985728f671ad430c84470dd6411c3d94f7987060ed27bbc66f0d4d) (ReplayFast.packedGroup 6 0x5d44e29331090e26f487790ed136a179c2f7846d0aa62702998c5431ada272490589c7108e212436093310d02195441390df20a21ff44de817321cd4cc66b689c92416271c3398655104e437c82887fd137a0d5c8e9532da65a26e2997c67323a54cb690589c723da35b44e49303104e414486f89b70fe242744de834b26570afc8e94d6d82ea35b44e253298c3e166432547418e461d02993c5f7264b0d0c8f54d6d86be35b2991c5f726431a4436b4655a3da26e2329c6550b92194a98fc5f908da192a98ed0b909c14c6e8749066a6331b1c98bd0b920cd4c563e79066a4171a44905417582ea2724989c3590de14c4625a84aaa61f1a44878530d905e1f7c31950e789e60ffc873530b89924c2624384aaa33312342478173067e08dc11c802ea1eb4664868417582ea26fc20989c70bd626dc87a930921da26f2984c48713754c1e1f58444a603161431952cb908e2124360850f137626f424390ff02e6176c1ff90e70d01474e87f81730bc60cfa87ac175137e26ec2e0c4c9211105d60ba869d138626ec28a930082eb183498186e310721bfc96f89c7107a1f7c3d5884710920d142e089b508b617b431c82970c0a08b412c80a308220fa41f789bd02e605d496590f48b83183498186e3107243a437f92df138e1a441a2883b0d6a4b8c42388490d82180c36e89b909f226f424284db09ba17040b19167055e474c4dd53058d2241e2981c50d136d4c062a189bf057e1b0442388492352272498090791f46120c243848b091226f428593030fae20fc4db909d06960cfc0b78f6f03e200ba981d067136d4c068d489c9057e26dc28693012605462680c918920754c0e1ab8ffea60319c41a590cb026e4bfe35184aca5fb44c442090d0a5f70fe482a52f78dca209c364507b861641da82ec9c708271a442095049a1a216fc19145538b2a187c32544cb836e132c29b4413a5c6462c4da89b925da13dc4de848507de41ec36b841307160e444e092f70ace136c0e587d30eda482c4d9834713620ac4168830b137613243554413a31626d497684f7137a26e424292e3082617b42f889c513824bdc82e84b51ee5104e97684f7137a26e48c589b5082627142a9907525f5154e1f7848525c6136c82e87d5096a265c9718f730d4e41244e04413a31626d497684f7137a0fbc4dc84850826154c4e092f709b61f543d5840b08a226da97bc9bb09924bdc97dc9c90a1e26da97cd1ab073a0dfc25552f78d4e165c2d486ab0de20bdc6fc4553a5c6154c2c286a7099226ea209c3ef090a145497187eb0fe6437c3d687c309c2102c20984a10932116422e8085028a130c3e392f5a29e0292979c9970fa941ee4dc918b136a17f44e0839125da1b4c83d8fdca5e3154c20592ef8f5a1fca83dc3a507be41ea976c6050da94bae1ef83a4a5d3419c3eb88310d954b9e18584b50d554b964c38370a5c74b8c4e0868b13714b8e97292e313614b9697289c718eb0d1c63a52e58d0e26e2971c68f13714b860ed860104a91eee3dd880ca5bf17ac36552dd862e429a8e6c15909a9320e30091cc85430a8464152db8b5e018403f52d98d3e1a02096c029004604b491d52d782024b2296ac7a30e494b4e313828ca5a303cc08b52cf8b92175c21744358b0616c2216c4350b9e10b2966c429083a179233cc0d70cf21182965c2c5046e0cf2964c15502350a1e14392a2a58f1cc409252c58aea0ed2961c5d10bc610c2960c17f01554afe0bf8114a57b03d40bc8114a57714a432852b98f461cea95bc49506f60e4a95ac51d20751c6e1c987970e354ace7d884431c794ac62128480a55f039c23f52ad80fa01e426a52ab824a002c0f252678112499c92052a982b606ea953c07703754a962e485d708614a8e30391daa54311fc03d81ba8b1b18c482041d1806e16342c381d0a53f020c05487130e3a02da94ec07d00ea11fa94dc58707291bde04486f6a53303ec08d529781d20ab403c81baa52b0d94378529381c6379a948d22f02361a54080528f878a1c2a946c5eb239d4a2e15b8300a18f04dc86390fca513189c0f9857ea50f1f7c3c552858c0a1a6436e5283840600dc022813d22314a060a28126a4ff243c2878930820b0414048833102ed49f60828680a4f703cc08a5279856e1a0293bc1c703b949d629484d4a4e71c5c0545271800a0292937c0fd023549b61798680a4d715741d05269883e0e72933c71f0151499604880b0a4c71cc4093526186fe3a542cb83a0a4bf020c05c80a70e3f453c38f525d82264894092525b858600ba92cc37f0965495e07c8169024a1cd439f46e5a0a2411437247878f0e1e1483590510dc9495633e8304a4a71ae492887ef0efa20f437252518cbe199c927d0d1249b41b4191524b842a0772924c7930e41446e020911aa48f121c2564ac395861dda922c6630645490e06580c91e75490604480b8a47f035c0668e2a8f271cd40924709806a00e401b8e988b271c243c98592a47b06bc529523b9f2612b28cac689232948e634e90f90fea1d4291bc67f095948d6112826e9d2b0f4c74a5233837e073a918c041007610ba830d10f20c21492916c22d245a482a83cc6c120f148be0ac8120a45b19cc19e522ba1921b2a914c2bf2431489e86486c8a44b1ca439952238c361baa910c76d05a5487e08882d2a43b113c5d8521b840a)) (q (ReplayFast.packedGroup 6 0x3584427834f111d16262ee854300ce01bc108821b12f64ac46cd8d311b06351c2b7863114a90236337808d035e1624354899d1a2916262e985af0b1201ac155882101ce19422c4c2cd0a7706bc68a42cda69225fa046c08d0b5a16bc2c4858b052e091c15582a70c9214ec2a3854303ea19bc42a8953059a220444187850ad9254e337884b109a1e141be48558cde211c42481e30f0b33b468289530d550b361588585044a0d3430b8323059a41143c2885524aa2476185837090ab176c337804d1a0a446c03f842f10a914ee2a3854303ea19bc428884f0a7601fa2c5c5410a8e16bc0ee85ad0ba6177432882570076109407380b112fe006c2c545898b5e16b42e9854110f621fc2c486511042039c4bf858b99da4d1a2c4c54110fe150c43d85470cde0aac153807f03ea14ee682831b24a902362e985dd0a7615042a1866f0d521a9c325864d061626749a8815f02420f8414b824705560a9c0f1837d0ada185c2c4834d0eee1df485a92350b16023443d891c8b17357c6598d1319b20bdc0d981b119d203cc092808325ea1cca2c4c851109e25ea046c34d011915b6440888300fd0df6425884d00fd078e423884900fd023634682b10b16162435c82250c2e1ddc3be877b208a42d43b6878504da48d416982d106de011c0f1856d006a05042a581b322ce1fbc38380f706fa023437c53559b16360c28e8d14a6a7161c6cd53518552087c326534f8cde4bb24d0c67d13414d360dd8079029e4d2e33e85430a8e0c0c182836103e94d26035806d03754d060ab8120a67f0ac41914fab907241ac19244d989b23eaa918ccaf02fe33528c1c5410a8a26961ee83a0933b4cfc0ad806b037513664ce84d9134944de07392b092f7057c03f821b12f526961a78d6092ff19bc99f8de70d5525ee10b825692a719f42a1854700f2057c0fa830489b3227c26c807122fa0bdc4bd895292af19bc1f1895692fb19bc8c1497b8cf6133425649539b2e227c2ed867b114e13cc481c17102da437244fc67b009a0144259895289b30d1c2a08547120613642a8c21703b913662a88903069619bc30283470ba617742a0854304ae227c328917b0d4e057c26c88c18242336a26cc605068e177412b803b267e365c26c8d14913f00ec0738cec89b300ec4ce83470a86136458989d702f243e467b8839012243a483590dd064a0c9c0b686690b8a138458544d9933a150415888c109b2290c0bc889e89b3136441d90f89183150c52281111855136634682b10d6a14ec34e916709b2227e44f832489b3176c33d816302f213642798a388aa3240c4ce866f0c0a0d1c33d867d0a86151c2a28247043609e417b85510d4e26941da84b309a9229e36f8c331885154610d834b0bb615042a1858522f6192415382ab063633b448d897d118248c445386190aa1240e1a5899d0cde181436a83470bb617742a085430a8e41dc2c2934103ba16c489b803b12fe25ec460836304ae184c4538649059a48c448153418cde1aac9a49076933b19bc30286d5068a0d1c47288e72682267483b917d0d5644dc9a4c075043a379c9a3cd151a9a0db46a351378ba615042a185b1226e20843289345884a4d0e0738478a26f150c2a3866f04f20aac03f8d0524a926761a588e711ca174c337899d26861a9c32591370c994d0e33d86a505ee12b45ac499d8a822db42a18b6f0cf62dc42c38d9b247245ec1d3899d16b14d061a28605068e239c2a08b6d11ca150c5b785db0cfa35841a88a7512e64d0499f934316e2161c68a8d9b06d645ec6a383e307be091c6c1842f1ad632d42048b2aa687174c2ee908b054e02fc14686510c9a0f8c84d53418cfa15042a1907722fa0c0c1808133042643742d880c121154cfe99d92a89f570d142e98fab0dda2dd27d5c5d31f561bb45254fab9f56058c0b285db0cf64cfc2798c6ea67f174c3764fab8ba61bb47d5533d8a82150c03d80790b614cee03a80e901c6208299bc07503753eae67b834716320ac499b8fab22ea0dac1b48d471a9a091c7fa8cb502fe336a7d5c54119022c64346866f0ef61db47d582d306161aac9178cdaa66f34540c6818b1ac2174c33e834d157a25cc85791dc9f5704446184e5d8fb244c41924e5187e6137a71ac16522e938c6076847e99071a6c64148c58a162d6217ec04505fa389a45ec60121050bf617e8695008e38d417c8e3f05fa012472a88051c4222f472e8fc10d261a7c72890b1118a399245ec8051c42011c71a82f91c7e0bf445e84951f56394245ec0471c6a22f41678e310d2642c27d5c2fd00923f0472a4cc786fe0e82462ce31059e153446242fd808e38d40248e55198e4cdc25483d7009a0bf417c86a90af23eaa99bc047266e38d299cce3d06da38fa99bc2f90d550cde1628237066d4cd60aa811ca667116c22b8a7ea663181c12d532f81ca03b421751c581d64712323c6470c861792996c04d0096069a8cfc17321ce467a965c3f909ea13ba0bac1751375467e0b98239067d439e33f90e68473178c11b82390ed135b60748de693830e449784175936e35b44e4817513861a7490589c7138226f42a989b89383482c4e38d6d139205d44e1869d13824cb44df92e3211e26d42f986c70d8a209c1a59051223e4cbc9654553890a154a4e0c483090e26f44dc85538a1e467a0bad32d137e35b44e4920b138e) (q (ReplayFast.packedGroup 6 0x1b048db53d787d6102a9ead0d70c714f4e14d8634a7a31a448c553cf8a8a150c33d84ab279b0f541da42938e3a1cc405c800502490a2e14985d905154f2e308826ea793165c94446dd8ba21b729e3c841221d4f16303842aa37b46f421851998cfe4662816c0ad045e0282785cf0b1915408672d902d08764082093c0f3024d4f0e0c684eea7830f1c1bd8439075149ee09c927a8f6f4ddc21c87b68ee70c449638772a77f020c9df533780f24cda9dfc0c7014d4ef62ff8560a7270dec9c953bb88724e4a9dcc3cb22314ede0df81e4a76b00e41e39118a7670f5c03f536b81124daa9d8c03301ae04ec8b453af8d46040238ac715014d4eb688c93ab8f96130a9d4c40308c113062608114a2d301148b44cad81ce32b293ec179036920d60be808501a620d49ca425d820e49f2129c2530ba209729d3d2b907594e960bc8d32a7470eb43d1873b02491cbe0ae920689831cbc3e684c0a74305f49c0539f87be0e829cec8bd03b94e6e21380b0a733038c058539786fe0f4c1ce4421884211e29cac0d30812029a9c0c085014d1ede3dc87b70f22453c9c0939387820ea29abc21f00fd049e09c9357024d4e460638409271f10fc92f538d8106031c05c538b8b4617d4326538987ae0eca9c3c08f01b602c29c2c2ef0d014e0e1ad8452a7030024053537f81fa4d62947c049251d4df600a801d00fd4dee009801b00fd4dce9b9811aa6f3040408d5377878210e42305375800a029a08ec11d26e742940805371884e0e7295ec04906f6461a16dc2db03b93fd60a092bc812b0b847fa4093812602542f2479381e61e4a9b7c55d073d4db621f80b8a4d70f7c935536b887602e29b4c37b0ade0eaa9b3c083081202a2046c5fb0119481e01d80e300fd118e1e380cd0812020c9038462a6cb0efc1bd83a907261d643cd5363869a1dda942c347250909de13b82810bc91d8607a82cf0225156e2ad90b083d31d840f45361805a00a41d0807b02394d7e03b8075074200b40ee4d33827603e46998124a6bb0ee41dd807726b7009c061535982b2046a3a1c0770e854d5e91281148c8b108c322847aa6a317e4219481781da205a99dc27b03ea0094061531580720f2488c526987b649a297ac089016d0b8e1719340a583095412d80e501614a9e06792c0a5330c5c9a05271812e4372931c4852629003e302866f001e1b5a925c317199d349609c8126996f19f40c9818f0611304e6098cb71a4933ce679817b194d42f693186fc9afb033c6b8c085014935a62a085472495359e03d92a69a4703640658cc09a3b0ba4181814d829a4a62669c1550375334609990dc995b10940584c13840a07fc68c4bd1807200dc68e4755837e1d52578cccb02f233ca575c15724dd2b9606780d719591e16653817f19951c2600d80630161114e04780c283a344643a781b481ef1cdc092400f8f0a03dc1a3800f0cde181436a918b0a5248bc66785410a8a0e8c2a184d109921a941db8cdb0a82349c6b58d9b1aea365c6c1854d08722baa07bc1d1068e1e1400785150cde181436a918b09ee4d043538d1519b6362c0a085410a8a0e8c667845301ee34746508495098a033c3e3817f229e49c420344d982f203d420340f781ee114e2a085450746050422992651ad6125426287c70e524af467b40f78a8215141d184d901ed15b63f7877d065103de66793410a8215141d1870915ca288443389d113f628740e685f11ad60fbc0a083c9098a101c3e580f501ee446427080cf01ae42f2229c5d300ee15b4046858a83a31814337800f26760d1c3c292f5199e14542e985410a8a1b548c584f707464d043768d8b08a62bc40e88d7d1ace334c24a8c0f1836143c5e54af18a8615144be83b688a719ec84441d18a8215141d1867b095607442298d7508722f2a229c5410a8a0e8c3848cd71ae2348c0a28049079a2e645788c1317960734229870c83a32f440e88d69092a335a0e8c43903a12f4666884951ac907462a08ae71716282c0e88bde95d72bac5e8811114214cee29586d4a5eb14b436a52b180d64cea890c18d03120c0a827c1550241358619281810e8a1dfa6a6c12522da12f23c2cd4d0f0a357e33786a895cb05fc65a485581fa047a38ac71503691e168be8347001e19bc30286d523161e1442a85410a86151433786ab0a52132491783b71ad6349c6ba8d8319b6365c167843915b22bac1c88ae4999f15042a38550933b41143b5497f804602c24bdc13b0249254e33d84ac90fb0ca42e284e090ab15042a3821903b91e5e10c82568b13413c24e453b8be20e4489044d9892a35aa166cd6b092a362a0e8c1110722333a046c2ab0ca1003e9a784d9068a0d1c2a085470cde181404682cd00ee01d403580c52676162c0ee86a7245e15b429d87850e1234540d88d271b3635ac2a08543079615341028a4f149a21f402f81d10f2e360c00785888f0b15042a283a08a7701ac99d853a8adb01ac03a80e701da2082166c605068e0d1426c934f011a0b342b6858b12ae0f949aa458b8a82150c8bd9071268d15b616685410a8e19bc353922f0a7634540d981b10ada01f41de897d12ae0f740ee87090a82366c6ba8d6b1b06349c024837b040a15343838a4f0eb2162622d83948adb150c2a2856d076a35d22b6c66f0d521a9c0af85430b1215b42e98d9b0ade34c417a909b0de6) (ReplayFast.packedGroup 6 0xe52a5cc3cf0e1537860be8de0a96f0e449eb54b582222332a59c23329610cee0b9833aa96305cc86d54af8b0a0e2c84154ad82c6436aa55c3c927591bde06684610dee1ed2138c047008609c2a54c3eb0fdd41f62f9861d20f9529e30e87eea91f49040a3948ea94b0594a2a54a3a08a437c242816528d9528602780510b05527e2f182568ebf07943af8736a93b01f40fa44a1872212828a8d15108c1526e2f586cea933070c1825497838607d22b1c6010ac545768ae81b48e2b0214067817b0e29525607a8112a9272ddc6418ad2a92300d401c84a08e23144c38887b4a91f0f3c8e3548d8c1e18d2a45c36903015226080811ea8570b04a15511188a24f5a2acd1110ab11eee34585ed0f763d428f0c69523c1521e0b29480a90b0d84904548386c2432aa40c34d044a0c9aa3fd2ef242d51f61a6822528f151ee3e084a0a8f30594a309477a27a0c9aa3ac4870d0151ce30a8800a8e30d84969546fa1d241aca36c4e10b8a0c9aa27c60f289d51ae3ef876ea8d302440bb5467874210b2a32c1f306013d061b083069d5b3d040bf8eac90fb437c822887ca8c71ee49bb546182ca5122a2fc25d02ed513e22886329f7b3ef49a08eb0a77b4ef4a2452c183b6513c01392c0a8bb05f425051cba16a1f7c136863503be472aa2dc58519054436965908f02e205b4886545984461fbaa2bc3dd0739515624283f309c1514e2e785e304b5514601f803b04a547561c091d4a89f470464191d587be0e7234dc69b23a942562fc9094a89b0d041aa544b86ae439a8d9ceb11bfa05fc7a2433d845a0ae41a0833ca1cf0d048d950c18c1e430211cc23921ce0cf2a1fc68b072250fca24c4852885511e11690daa88b265c3d590a8a8870fbc2705441812602c23ddc7bb0c6950fe9798558a87b17242eb842a8dbb1b7419e50638c2218d21aac35520c550ee02f87bd08c150e602883b1005d50de10881f4a5a707cc9695435890a1382a19c04d009606928fcd1f91641206621684310082438a409c6b7090a20622e3c3ef0b8e1fbc89887d5102550c63eb84dea85f17ec328542d856e074ca15c23103de0722a14c6e9104e411482886850bde463c19386630b7e4342a13c5ef0d0a1552a12c3f909dd4ec630893b0a84713b4277848f07fe00baa10c1f10391507e24683fd09d515b611286170d7215b2a0ecb51144a059461151258c4e4a240f985852249506e3118229054e17ec14690b104a9501e41385bf280d50662649417890e4222839c22d20e5505611485fb0bc9504e821928928230f641d9511d85364472a07c487211d4fce2f885e91745358e2398d62a24f473c89387768f2704e43c952db8b5a4b6a906c6c124191ede06987b68983051426052bd877e4af23b9c13d0ee54ba628492e89f471b047d152fd8d364bf29e9c3cd27e54e3e067938ea76317ac9e9527d81f24ec2933c13b24f923164628b56a4a3031c933412d80da04b22ddc5bb24a145fe345917e9043172c410476182861d829b5c0cd26d54db6066936ca6d30f2c9b4540d827e04929b3c0cd26cd19161f18644a677037c99d52bf82824afa92fc0c724bd4ade1e192b6a4c30f7c93053f987b24fe20eec21903b940b61fd902ca707036c9c142db842e0b6a9b7c3df26dd4dc61ee9370a46707e491952b18b964ac26bec17b1af94b161ec92c4a5170c5c945522d868a48b2921c0cd248548fe06c923e8fdb1a743f647518d3a1d4213cc20f04f126ce0ba89b2a817055493742fd80860bf2663c3d3198d114e06d8452a3831a6c8e0519187a646420dec5cd037941961e99064a5cb0a6c97253dd8536155c9465331857a4f7297ec1db2382109c99847058e0a30b42f58c2f25fa482c5a552fd8e0a30b42f58c2f0bda2e74a0584f9183a287c2db85b30b72059494a8c31069e4bf419386610efe1f5c270540b8e0a30b42f48c290bd6461461752e5869a4b949b15409a26220cc3645407a08a0c8aa02c16509bd1c163829401a0ea30c28f5c34723d54bde6148c758b46320a382ca1f0b6616e43828b4b18ea500433182b125fa2bd460e92f7185e500e27c9284a5ef0d3c2dc85b32802197497b5401869e16cc2f385b906464de43be869d216a30ac2a7876703be2a7413682970d9931d63828b4b069e2e742f88c2918ea2bd415893790d3a30ac9ffc5a30d62187c866d3970af931d65ce85f3185e17c463a8c288e0b1c145ce85f3241630ba382c5b3241630bc2f78c29179e168c6418af50d121c1460e83f9219a188c30f8a9d18560d4434e9227a44e4342382c50f23921c1441390df0ff94ff628784dea5fb0d3c0b292fd064d4ef689e8328a6f316cc2dc924e98e3186c1a882250dca209c63886570d9131c61a8861b044a1b9441390d1107241ac191865d0d9112fe10d8c7085c7055c17144bb873a4ef41d0405b8976016c25f42e385c64de29fdc07d00ee0ab22b0c6930ac102ee21d80cd0e2e1c4c3c8871d0752002405d53f98af20ed29fbc43f01794fd626484b083bb15740ee53f38a2e10fc23053f182961c2a9f7c5fb0c9d4fb608d812103ae4df29f5c0eb03754fa6073842524c94f9e01083a0a7cb03ac6f353e381c2030a40bc21d102d027604f809d0bc94f862019396a7bf03ac24053dd857600ba9edc5750bc949a61bf9268a7b3038423c499d85624d8c4ce82d2a36f))))) (q (q (q (ReplayFast.packedGroup 6 0x1626a6a8111090a1622224d04b16fe2cfcac992951702143422484b514ee2d9ca8e8b2f07d6113c82f87e50f6211141d390be94ef112425a8b4f167e4a545c0850d29aa121487587d30fae1f0441f849d213a0d2c09b92dd15a604444f84449969e2cfc94a8b810a1a564c224867f090e2d9ca6a90eb0fa61f5c3b6883f213a1b8c1a58663026e4b748658ad30616487c4f84449a82e2d9c5a78b3f252a2e04286959307e653543ea87d70f6220fc84e834b026e12bc1d38351088a112453b84570166422c5be504b967e564c94a8b810a1a524c41688270f82437c828909d0dc61ff41a586610cae2d9c09b941725ba27c425a8ad320962d3aa49cb4f0d9e1ba42f58b7716fa168c8e49492ab3714941ba844b052e19428d8c50b23615666285910f102220e2acad59516f9565e2648536ab2b2dfc2f59594ab0716147a8511ba82e1412477cb7d0bda0b8eaca86bb252a2e045be959311da23bc34884c927a2565c5a786a70d562cbc27b821f13e22d9c1718537099606e488d909327ea05348c4850f167d0b8e1f78485043e1614225852d07c618cc97c85b1101a150487487a705c61384208817b2b05565e34884c9230a14c435386ab07c645eaacacb7f09924a545c0941716ce43b459f55938c12564c53b861b0dda2e02ac9d12b1702186459f5591804a00a40bb475583f21d52955c7350eba4aaaac7c083016d5636340825d09ce05daac5c6910da956261ee80410096037c25f55878d46129c34055859f6a3aa424a8facab073d547af84951d253f0e1b58fc2ab033d441c8947eaaff0594728c5091ca155de2fc9576872b0f2c1ca50978d7e425a84ac6bf212902ee1e080baa7a703349e953f7819a4fda096c065025954d635f9534a3af1a2c8eb51db8d76476aa65c5dd29953d463458f50a8430b04a1042db838e0b6aabec5f90c9955eea7f80df034954c62f8956e999b33347b0512389ee448ca9885d70dd955e61f08478a63f11b4218842d254a0fdc9cf931eaaef11b432855758bfa535aab7c3912add55ce41787ab2add55c603984788df70fac37d556f889e4f5aab6c60f08ae18caab5c60b0c6555a61c585852289559e1128322a18317b4860518da31a1b22ab2cc230a1630b2ab1cbcd0a162f3aab0cc870a1631da1cfc37f073d557e2c28dd78bf6375aaaec44b0c9d556e22b8638aab3116c2f68638aaaf183431954af8d7e150c3139096933714344cd5307889e4c1a6a6c13f1a99103e31994af081d52a62f994a8aaab14f42f895538d72186c11287ee85a30b443bd4b9188ae116c5c84ad988b62b62aa8c50d21395526aa4883ea637550c287931a826301340988d62a3d718148f5554f8452188c153828caa9b142c855554b88961942a21c16528855526380905f8a1a417aaa3c50d08ae147aaa2c61915d9550e30c850f0dd555061c8844b27ad450627684ef0ce2450254ac61b152914d627a8534aa7f189c2bf4a958c322a52a9ec46d0ca554ee21286528a6b11b429a55398a0e13aaa9bd37921e954be112952eaa6b150ca3a553387164f5aa98d5270da9165630f85950af954be3fb832285a31db4168552b8b9254aaa96c5eb0d8d54ae952843307b611fa10dc21b214154a60888ec0a443488441655278ce213aaa92c4851885548e24384f32a46411a8f1d06b0dfe478c191552387f2141aa90c3e308f1547e1129514a5c308a49705001868640042e89324aa3b0fe427c8f7aaa3702740bb551981224e62927c3530c3608949275517890e41e2a8ac61d07d62002a53c3f3294d544e15885c2aa2319fc92d83fd09e551ce29f9472aa1f0d5419b81f4a16f42dc36451d9a1724762a86c5e90fdd4cee107933a8adb14fc2b6550baa162b7a92dc2c124b541a61a79068aa172c542288ae8aa1305cc8235459a10202e216ec2dd0d01506e30c83eb24a543362838feca1530d44a7e42b58c3e0ad261bc7ab132e14f42f8945921511bd61b08c36856b1654866908285670ad415986f50ea6073a884c36128351a6634c9108a8bb0e44a2e550781c64aa2a82c50f0fe1170e35a85c2a9fb186c86851678c3653f2824c361214d20ee35f8623212d19ae15783228b8716ec3359167226220ec82445bb8b8616eaa81c1111da95406a778b7506a229d298dd31b107153fe0d281a1012e030aa7ec619151d5026a048776a44f186c1a89226a9f73fa47ee84951d6d53e604180c7015150563119414a9ef0f6425854f58ce212caa79cf651f960db47db54f188a6067aa77c34f069a2af235ec6bd0c52425aa76c1111f964d0476a54eb9eca3b540bf8e14a9d3059441243a587b60e92a73c39116d9539620d85e4a0e70d14839525d81e604e492e54e385ce0b8c176545f813a517aa70c3652195476e302800f23b5418e14d9062a9bf0f741d246fb8df64f5aa6ec7df0fc9536e34b85fd0acd536614d94d88f9f113c28487cf165953663088638a9af010401f8566a9ab14243f8517f890a45faa69c3f908610b5e08882d6a9a308b4a5854cf8b2a4a223b8c771106553360e98256a95b52b4a2a54cb857e0d5c86d816f22c605ac86e54c9a95a5122a2ec82721be5124242882d0f8220bc3d5945d242d531e2ed8680a98b0d5c8cf54c382e60cf2a60c361224952fe242816509c152f69988680a977170c3338322a48f132492343958a9a) (ReplayFast.packedGroup 6 0x3e8c83c90db091212940b78f930a0207bc0e184bb0a0655ec0d2845301c210b43298f311366297414d8fb68a0714040c5920701d61fa421685031f6e409473090171c2a40cc132936690e304dc7b784ad091219c443884b0910304dc9fa84c9211219c42448871a7f21a9a42ec2bf06ae474c42e934910e12176905813706ae0afc910920922564d244408889111e1a74895888f10ca154c42e536781764d9a9a4d221241604dc1ab82bf241208cc03580711ede1f448e99349255213246fc534980da00ec01f8f310c0e095c13d81a49e631414475c8eb1c2937a601e803b007e3a846f4817f1e6145961e59164a4430d5c09b87d11ede084400b81f524421a942bc84b0a5ff1a2c7a886c7121548861ab81370fa2488433892fea44301ac03882bf06ae04dc3e88f6f04223fcc00b81f5045a41cc91086070bf611ec2e4857d23a6141483c84a50a624d22910c06b007600fc12b8061055940c630085970ac1408e2648e5fa11219c435348fba4421b1a47bd25b0d0123ce2d685af00fd23ae7b2817f02f63b549378f2491cf55ac59748e3a062397c21d902291af3964221901e91a740d4813843b1cc516562ca88e70992237a2cac51500c601a42ca88fb20ea23ac47988e311ae11fc22b85092069165628a806500d213542ca88f711a65744a8e88e2aba3165447b86bb0a2a018c00d804b009a142cae886710cfe19ec81e958d1bce067a469c8d3096a236c471850b2bc2577c46b55e1a0be235a2cac051009a165447195e1090e12caaf0c5152bb523ae46f88db890e57422cac5950a12235a2cac8d700a212d4aef851f08ae23cc83a88fb21da17bc475859503821a748d888daabbf014402687e321d2419c24184b311bd577688f81c0abb701a403284d4abb3383478f817d1d9d450e3489142abaf189c0f995c123b5508ea0f904d28454a1e14d928729b157562cc857c8ee347243b882d48a07140c7fe55d398a6142c62455d1809a014425955cf8d0e489aae5c689243e1dc4364519fab9605ccae7932d233e4cac4ae55cf86ae572e94a8b852b9650645af55cd85821a02ae5cb710a1a2d02ae4c43f24bd4ece1b58fd69fcb01449d94fd99fb23ac424a8fe4ab8f186c40155c58d1e487aa86c301032e0c12375c5bf0dd5531e3ff953520aa0ffca8847f5a1f21fd43f654bd87aa0eda8ddc6950d7e176c1ff94bca34b1afca6384f28fef1a743754667890a4692332c1652375196629e950c8b6b1fdc19444158cca196432f86670b69103620a85b7081949361a788039006571432e924cab8b434432b8802a36b17c48da55c38fae20fc3ec91312b4157062c1857f07065042168c2b10eee1a2416855bf87fa0e229fec3f327f956f6347811105a956ee2f991ce8d370d0419e82b90d362bac8b955b9812200baa3ac61b06a21baa75ac6bf28e91e06334866106a61e0475a55378cd2198432d834f280f4de4a9b94070d8d56de1fc84f927854d26035934929fd56d60d08097034956ce34a803f007a0baaad8cc331899538e34a94e2a50f4a1c1ba559382c60c9a88bc53d2b254236116834121191d5602387548c43188488b44e38cd2138a977c5f125de3d42a8fc6b92a3d45c62fc846d07f213d4215458fa2e23d42137c6110b1e010c13755af8c9619340768478ab5b088c86d55ab9f5a15347b84ead990a06bc52c4df79d5a37daaa0c5f12a811ffea0b90bf07ae1ffa8b8d17121ed56a61fc904d20a9468686f91a088fb535423e8b2eab4f186430d8a6cab4b0facaaa55a3a5122aba8fbc35123ed56861a79244ab3f4324887556f8bde1b3a977d2ef2add415e82b87d72401491688786e70b7e4912acec3910df5529e11294a6ab270e442f895928943121425055958a1e4272ac9c44f0df551fe1c8947f23ad468e9c991a326ed50a61a79428a8cb17a41c8946521ed55ae41c90e92a09524e306910e8ec7121498c426f844a0a6c374876304dd40462c39010889b1134879547ba7f603b423d5465a1b244428ecd1d90d9d43162c3956a8b1f0a6c30886b30bd214f41a682250dd220bc4138833216a1f7c3f790450e06431491a94d920c652041b8837503fe033421b858f2482051c8e35357890a17bc98c5135890a142498c504b87f213ca61bc42f0a0d2e06a2490b921ed2dfe339946496fb186c112835316ef372c8f64b6f806a00e42514b67869e2d768688b4fa19247b259fd0a920da5202597c6190a1e1b8a569c60f0c222a5a53bc82f0fbe4ec2477c69311dd27c62d1865291df18842c84829965a4bcc8eb47db87ae0eda3abc29b218116462fa85a327163dcc2af864b226a1aa2226d0d729b111261f1935685c706bc29141c183822d720e7c4570bd6147c41486c68383073c5b38b4f167e4a545c095050fae20c40e091ed16fd07062248b6f099207045bb93d1165e3dcc47741cf889250645b741c185c647ac2248b6f2b2a18b45a78b7f0bde0b8c164853d252a2e0435a8b3f2b2643b43748b67105e503c4cb87ab165e3d448eb83eb29520e4410281c1081611340e787570fb61642171cb4f05c611245b78b7f0bde565494a8b810d6a2cfcac990ed0dd22d9c417940f165e0fac2fd8349186d0b8e5698b4f0d2211245b7929517022cfc4f885e70bee0b8a4f8c68b23161b5459784f7072227c45b381110a1e2cb4242947b0fa5)) (q (ReplayFast.packedGroup 6 0x150c95852b787864fc2958c64920e149c66cd93f91b05495603281baa1034204692524b86a60f7a91ec52f27c92b2e56588a69ad301340818d688e3f1c7c05247418e8205a21dbc3d7076d47e61e684c2a3a719ec0268051095d474602591d0a38f07f41885159884a141a8abc0fb21b91b5e2e5866f19ee1b5a8a6c15527d542be03c926e81fb012c07e4f918a861514a5e4f31a29e35c26b4c5470a8a00ecadc427b841e09ec7f94d658be24bc26afc08301490ba633e866f04860ba46b4478f8f1e43e26acc0c901aa32f269fc04b009e0a5269bc5db0b96091c2174d058a82150c33791d30d513396672804f0ba617741ad914d19c933a68e392f499cb19f468240fd807a151c2a2809701fa00ba377c15d0ddd33866708ce90ade3392695cd2b1a0d34c60ad90ae9a5733f42b78d129a3334646cd4d1f9aca153468f4d199a6215bc6ba4d0597a2486267bc2e1268132166cd8d6b0a9a349a5e8c16b02de43724d0cc851a7d136666d84d919ed155e10f85410a8619bc8bd916f0aad0f7e00783de8c174aa49a645578ba6172c32843df93420f7c2e985cb0c16155c123864c8aaf155c6ac460b934200eca658bd10c160c5c1a44bd1934234140728bd09a0b47e430542cd859a336a5e8c60b07be19ec2e586a517a2013402884af12d126864d0860b062e172c2ee924b22ad2f4618d92da95fb0b7c12c49a187be172c03094ca8c172bf430593469183084c0fa460b9ab626841ef867d048e182c18083570cfa0f7c4d088c12b660d2257ec3df0a86151c57e8bd1041e0a9c0fa4bd195fa23ec33e94b495fb0f7c2a185471e622f441098afc97a3174c2e5864c95fb4d240fa49a195fa0f7c33786a9007e26842e985cb0cde16b42d7808d0ca201fc68288fa95fb301c57e8bd0980f19bc3554bd187be19bc3548649268d155e33785850aae1aa257ec03f07c2268433e80eb02ba01fc1069270876f150c2a284a9076d262e68c854d1a5523064d0867d054e0aa41238ff311820c022abc5850b960f7c2e9864d052e0c2c4c583df0b96155c0308afc8aaf19f42a0899522c60d2c2ab86e895fb0f7c2c285d30b96192c4ab80ed19d9262e2c283df0ba6172c33789af135a192c32689850d52255c076915891f719f42a18547060609e492a48c18bba19f42e582570c160a9c154830526ce04cc7c8460b8bba172c12b82a705523fca262c60b0c1e301a1efc8fb0a82150c6af898b0a2a34dc99e917b0d4a0c5c92583bd07c60f641ef8bd11182349c6c58d831aea35ac024812119b6051424a84c515fa1f1c3e581cd0eb2446422e92b6918334dc6af85410a8645ec1ef83170d4a4cf42a08c351b1635ac24a88c09a6f357c4c5866f1a6e1a9cae88d9a9a6f15047bb84c918b9321666484951a6d262e6af85410a8648f48bd86a52ac60f8cabd8d5f0a86150491e924b22f60f7c5e883bd062e558c352858511f632044c58c85163217a43058d8b1a4e07340078c8b251a20bc3ef8635053e4ac49548d14a56305249d6523d91f615042a1923d19024d4c642523d9abe366c7bb85412ba20c5c4ca8993247a33b42668c5ca47b1504958923d1a2957469258d270a9a460c6b5557ba5524d526afc67d0cde357aab5c67b0cfa19d43378191031a3ea2ab1c5410a86543e03b80750b6153b62a08545273d52d60c88300a7f318c46a34f9183363e429b3c67d0a86151c0fa950ca693174c2ee83612696063c1484f318cfa49c247dc9a911f6532c5c248fb8cfa19bc47d8d5f9abe3cc43558301060a0f940c8858aa4e30c040c88304991f080c3b948fb91f60c5c59048fb8a82323c0078c970bde0b24158868d061623ac47d520f800a4afa900c00f069147e618b85dd0b96333c12a51d38d560f948384f6f820649c2798c5410a8619bc10986ab19f30f942d84b1d87c211fa57cd4b5111d23ae8fc8c3e9113132490748818ba2176432647d187c233e2281c5eb21d908de7b7888111120d5c7b782bf23a61f4410889730a0641cc11690db046e140457c802d03de070c475818b255203a407180eb00ee095c2fd86010b620e8479848eb86423ff44388351048e23ac4d94af986ae0afc3e8885d299604dc11690db02de458c7c990790d4648ea444c22d21b605ac0b7885d29960afc1ab91630fa23dbc09b81f128723e4c44490788fcf0afc1ab91d30a0641cc7b788810a021f9c6178c2514c7142c81e47e79ede0d5c15f91d3026e4b74281822d21b622040b1934915ea2bcc28587e7163a447c3eb8af9240252141a88a62a6930afc1ab91d3026e4b742819073045a436c0b18f6f0fa222049a4830b2392209c41990df20a21c0c9b38c1d035e0dcc1a88a9b24122f34610850d223d4d9e1ab82bf23a63dbc281822d21b622040b18b1d27fa558a9a4ca1f143a289c4e8850b0d12438458e520d8d3a4c6a7d1c35105363e9a798d033207e3edc80b8e151cc240f4231c43f0c62118a591cf652066146c81e487190e23eda11bc85d057e0d5c8b187d1026e4414861920d046e19c4444c6a3095d140e1ab90730a064c4c1ab87d1026e4b7415f8f6f0616474c4408c4116461404a768a5e90e33ff41b58f64846f05ac0b7885d1ede0d5c3e88211066608dca1c950e8a074c4c361885d29960d5c3e88137057e25cc7b7821122c6474c1908871099a1a9426486a319da) (q (ReplayFast.packedGroup 6 0x1a4ca6b47538a1e244a37cc3d300fe1be44aa839106c625644aa89130806010423d85b112ba114480846f98032504a2b2c6930fbe4c042b246bd85621a3c2f9918e8cdb1a5415b8eb48c171a5caba45c18452181441b43d380a244ac1e9804f06c2431c4b4457b809e013433f8308897b013c02585e30bae0a521e9c0512086013c025804d07a60d8414581a5265a0a5c48b81a90a1e256c4a7817311be0d3c3c743d380a2013c02684b30cfe0d84184439fa77e10ec8a842c786f6017c3d183a88137084c1ec85790b6102661e9839e804b030c01380250132026c7ac949d0769079e0b582c72431073e0e780c30af60fec04c85e4839f03841ea935b076903f606693b4816b27944f480b513da03f44fb850d0d0619bc33681e7097a0704348869313ea279c4f790ad26ae073cab789e313d627cc41883f90c3e1664aea85f90e0217947e0851f0896193c11e842e897b02d44f680fd13ee143407e89f70d221a4c4fa89e713de447c864956e83cf12d405a89ed01fa27dc28686830d221a4c4fa89e713de4d5ca0b89ea81fb03f483a89f281fb02d44f6866f0d221a4c4fa89e713de17acab7882f0fbe279422b80fd28ca53644f589e30d7a26ca07ec0b513da142434186910d2627d49ab89ee81e3143c9ab40b593d219c42e040558be22702029c50720961402008c011201e10ec8034011888610fc801400b99d600440058c9d018a182c00840238a5a4aa2005c011001602d4011805500b2031433d85430a8a4aa428a852b21120eec0298128816b35ac1c585db0b9610ac9c38d7b019a330a02bcd6b07160b32011c8fb00460044005803b269202d2011c011001603146b5838b0bb6172c337815500ae4b2401180b1085606ec29586aa80af004402b92c8816b348c65e80cd1a79015e008800b00aa01640628d6b0716176c33d85cb0a86151401180f1016210ac95485150a5612b41dd812500a71cdc39d879d0f9a130c6b58d6f1af24f046c4401180162afc33d867d0f4233bc07c84bd157e1e8467780f90ea62afc677800b0076031407e8cbb0196022467f82451a8233ec029801100a23e441ea8d5912a5014e2a380fd0a8609e40ce40119ad62afc683837b1a26014c02b803919fa34ac0df80110df21e8c3ad9369016a079a3d0cabf00161f143d08d088f8b2afc06680d91976347c67f47a1a7d234323a9cabf0016008c6568d0c897b342406680d9197633fc07e8245021212f455f8cfb04f633f402a82c924664b1c3a944bda68223ea07ec03b0a8e15148e8400b996a034425e87c51936254c7c8800b1a72338c0688d6b06f6031c65e8abf19fe174c33d867d0cde1e8407e8cf101f2064c69a88a71a891e8606880c7197a2afc67f8d6b071633244d08a1b02fa062c678400b91f612f465a80c7157e0314005827b255232ea0f4c495024d002e64d8d410f8a254c7c88cb5018e2afc02a805900ae35ac5728c9919fa34ac683837b075a4e8c3d0800b03d1326665b8cc495cb32d40638abf0cfa337c65c819306111f1625e80c51bce2afc68a44bd996a2afc25e8ae50a5e14a468644bd8cf612b465a8abf1932326c3e284bd1a1614b46c347c59ad60e2c2ed85cb086614b468a44bd8a2a03440638abf00aa01646b585410a86327465d8cff1a0e350413d837b1a560eb45d78c590f320e443e284bc993b14b46c84c9b996a2b9606880c701a62afc5724c99996a034406380d3157e3e44572cd0919824fac69e48a78de6469445383de957f01646b580cf019232946738ae51932350413d8cb319463484655837b0ade2afc64e8c9b193e03e41d692b912f5326e6b58d2119560dec07e8c9b274e349255fc0cf19ce32945728d411966032464c827b19463484655856f1942012c7b78abe994335ac2a08543007e32844c64abf99ce033c55f8ca6994315346504abf99a200f48ab8ce7019e32940648c9904f6328c5728d4119663484655856f1ad6090c650854d0336174c2ee867d0a82150c654833f03820304379924b157d33460678ce7193e32940648c9904f6328c5728d4119663484655856f009635ac2a08543194e090c650854d2562263466852b199ce033c65280c9193209ec6518ca1037e35ac5728d411966326c07a8d21195615bc1bd805300b200e404080110f460eb2673cca501ae339c1238d509a6b015402c8d3499cf03246738cc49ab312fc47d4ce799ce35a46528d1f8cfa09ec9a9498b9ad60e2c68f856f131534862a185452799339e0478d2119ce066c6ac4ce7995a339a6acc08f009600ec86e81a9026606826a0c3e325613486652808f009600ec86e824501e232b46904d359a6a0492696c37b07513486652827b00aa015c0628d211a5a06fc061825f0ebf1d7c0924d358e6e1e741d44ca581aa035c6ac8ca51a7a023c6568d4095fb0824105820515fa34d2907d14f0e52483c0534d1b87824462667c3c522312bf62ee85cb1a362bf466754bd82f634caa5ac707229e4e060bd9380a32711c4ab1509b8ba617742a18547042207d484d82f501da464a9fcccf502f233528abc04d22ad329606a80cf19494fc633786aca7d709ec65b4d4d81f235329b3c34f03814d4e0cc8308a69b1c643e553498a8e1514025808f269935ae6b5918326914d36017867b0cfa063c0c58108a69335aca768f76914f143445352b18a82) (ReplayFast.packedGroup 6 0x3c11d829703c608941a985f70c161aec30d85e10bfe494c1f485e50c82197e0f183530c3608943c3891d20ed17fe00b806f01e207d40f185ff0562493c34e87e70be2241a2ffc8b70be2230a2f0c1e306a6186c4f7875b221e20e4874906b0eee22ec45c9505117d153e30f85990d9a153caea932904761a9c7ac8529082e56ba0f1c37703c515f6078806b00de0d1c156945083c703c444a803d03c622742be8eb683c703c40e788af068a2274078806b00e201bc03681e3112e22540e788af0c1622a401e8015002601040888ec5072222644f789511145127e2c2854d0d5a12d424f41cf91ea18b432f88d1039d15f60888846839f1a0c32f88f50bd6244c46c81cf07f2238448c88d4839f23d432f85ff0c1a54b441787df0df217ac341885d122623a446c860701e201ac01d803f008210bc22586330c7216142c382970382095c2a185e10bb2213c2bf857d0222073c47f826521ea198433191950a9a1dc247fc03d007e010470d854d1c39094e30385eb007600fc020825328a60a5c217844b27aa54b242ec68306ee22d45be88ba8df31be432f468381e21a0c1bb88948d0703c444b88f5251a209c82282b10cbe181c316806b007600fc03786830646088c42e468381e2340a2ffc6830d0e1a142ff893891a303c4035803b007e01bc303822d10bb0ab412b465f92420d4446880f10cbe488447f465f86ee197c41c86ff21ee56ec45d465f91a223d42f5860d0d6a434c32f885d125253444a590f7105e0fbc5c087ef02c656b242ec85d11a12486078892091a303c44688921913223d4078889d121e22a4a32889a91a323d42f5891311a223d446c90f7105e1f7c14d90c111a9234647a85eb11a2244e1a9892091eb244c47a49378c3e5752490c2252b8d23d647a893e92331a1c287876291eb23d4489c6c300c317ec03048fd8d3a42a247ac0f1115a47b4413904512ba0ddc46488dd244223c246ec3530eed1f9e02086b10a9e26323e2c4a909a903c61bb80f08bff00fc02085ff0acd17062f7868728b90d8e0d78e8881e303c43e28937122600f41b185c11192269c4e08885069e04441b08ec08b8301bc036806b00e20f4c1148913007600fc30687e7061623d430285c111ba095c45a8297069e23b247ac91300de01b4035807107a623d44af949291eb20f441c89970fbe1bfc48c48dd8bd2244c306806f00da01ac03883d304521f14345803d007600fc02086050b82095c14b88ed069e237442786e3022220f47508ec50fbe15344cf48ed9922443a46ec9130d3a198c30687c506960d3c42788ed243e51ac89247e7922601bc036806b00e20f4c3f3880b20a2447ca49834b069e23d434885c111ba23b464f86aa8fcf17a44898229007600fc3f388fd133e555c14b82570c0e242c2288920923317a411487c5122600ec01f88fd133e246497f47e78452244c01d803f0c0a095c83b82970b0a267a078c9370dd20d8c114882720a220bc3ef85ef0f8a244c036806b00de01c41e987e7223e26844cc92890b0a03c42c794af12112686489806f00da01ac03883d3223e1834a49834b069e449442e81c081e31f14345891312e203c44d04ae591920444442499f8c1a18d24afc34f11eb257c11b88f492d71814ac549598bee562a49bc937121e230a49bc7c5122601b4035803d007600fc0378071121e25ac114860d126e26442e0860510f623a412b8111069e0a5c1e9910f10722104835870322ea0dd44a0c17b1b7d24de489860d00da01ac0378071251a17ac41788270fbe41441e9911f221e2b944c649318a16570caa6491b9f5a10246f9490f807e010448d48fd8b0a161c4cf47e780de01b4035807107a6244c41788270fbe414488f89590fce1834a49834b10cb08a489247e78ece25723e2c7c512820ddc45d868900de01b4035807107a6244c1148363127e18342f586c7234e20bc413869d0fbe414449e8ae5221d1f16037806d00d601c41e98913007600fc64e87e711fa17c411483630c0a170412b893f11b20a5c306834f221e20f43ef86350b0a161c3e247e793de24a43f388d927a224dc498806f00da01ac03883d31226219448795c32afd327e09b87a0993b182c49c4c9b83be153a64cc5990d4d2b961a5912493df180c01d804107f213e421949c18b8223c24d0c363123d267e944899e92d70d8c4c74919852e2462489d12b1225259672e84dc92b71a1c2f5876292ab3a3c6f08f1091f323e4447803d002a004c26b895182ca05dc73f49139226223a48dc693237d2466303825692270ddc4a288cd022201b4035803d00de01c41e98ed691f73a5c7b148a79b6a3a140bd8e72906f23a430588f48f8b4a2449e45c1868a17022b2c083018e1c7cac743d38aca0f4c03f87c524fe0f4c03f801906c220dc09b8753217e1e841da48378aca0f4c494807e8f8b15941e9807f225625122b2c36107a601fc00c912b0aca04dc3a987c50f420ed485f875b124a262428489768eb71d6c4b5850d12311f1626487528a771a2c29d47a1a51207cc35283068eb7142c287891a8ea704dc2568df90cfe52122b2c3d300fe159489588ff12ca00ec02087531226252c28683f912a213d430384328df317fc3ad456587a601fc37c80412256259448985650d6225722b2c60b12be17cc30c803f0082114487b8565105d1d4e3a989648eb7)))) (q (q (ReplayFast.packedGroup 6 0x95a129c0372435078622d8451167503c6251865b093501c63bf91310fae20cc270806f8b6e1b2a035c01100fe12fc10e86a880c300440768817097e1aa2020c5f50b46158201fc145098645b4692403b860609e4182403182fa1d8200cc687219e50d200bc5f90c3e11ac2cd864a802b00e420483c7230d00461bb80150b0a004401f80410062005c2b18904802f00440188061121203c444c829b002a01ac03782ad05a900560308011002a00c44844015802e004416580150032242c018c0f100d601bc03082ad002a23440f0401994ee4a3200bc0f100c200441658015115e22b444d88990d12183c468834904a5004e71d8fa504d63e22008c06101e201ac01d804100de004c00882ad123500460088061123e03c414d889a80270044030891f01e2226c14d806b00c203c403782ad00c201ac038840308f63eca008c031235203c40308261115a11443078015115e17cc165868900d601c4201847b0026030c00b8019008201bc0fa83b5115600441328359088609a47cb435981e2018413088ad08a2183c00a88af0be60b2c344806b00e2100c23d8013018638cc134c6c70ade4c32132c01501e222bc2f98689007e3e04363882f0fbe243c319854d115109861308265069609a4035807100c2100c23d8031002603c4061803b0032010489d83b5002210246d484391b4909a61a5803101e2005c00c806f00e210fc21d826b227607d41da8f9484cb0d8c0308261002a269c2f98031059600ec020912711e2099421f835f1c0610247fb4265802601ac07880c304ca0d7c01842658076010472284091b450986030801506c6269c2f982cb0d121acc30e806b00e2100c23d8031002603c4061806f04ca32fc879882f104e52a4a8f82ad11e238dc1ac82611c8d09961b18061002a269c2f982cb0d121acc0358071080611ec200826504d2127ca8a88270d8d127e03080f100d601bc1568d3a8803018400a89a70be601ac038840308f600c4165912711e20d7c7fd436380d601c4030840308f6114403080f100d601bc156829b1f6500c60188061135200544d680f111620b2c946882f0fbe4ec42c2806b00de0ab401f804106c6158c4c94363806203c44588015135a4a3441787df27620a6c16ac03f008256aa165c8b9002601ac07880c300c2232444a829b00de0ab401888cd003201c471e91a91f72110c1da8fb083c30d24a284061802a0182036d2cf09fd00f60bf81791b91005600a80f100d600ec01f806f06ca41d437982ad0b92345a00ac031128a00c43058993059625dc4f781e106ee00544c4806d00d600f4020888f03762be41b142cb86ee00c416a40158d7600c4078801300324f44165853d002a17dcac584f70ae60f7c458890d03c225dc2f886b7093e2494200861d0afa112c37d82230c8e34a22bed3290af9127e16593d1006215cc48680150bee562c27b8977093e1a2c2c28f510fe61f0c8f58af9094115f601880f100d6004c00c804100e2030c49283b5002300447258e4f087239222b9d0750029127e00a803120ea251200ac60b006201bc0388015128a46a42d8888912510056018801512d613dc4bb857d05ab482c57c88f8802b182c00a801900de01c489191a90b62222424890770d221aec37686f10ba64e12165c60b006201b4035806f00e24a548a541e38d6e171a0f0c031121a0e444a241cf86a60894a74403181e201ac0378031055a15cc30581e30c360d4416a829b039e08942be878706ea0dc40f082cb118507860f182d5053603c4035806f00620ab401f8041039e08941a8861b0dca202c2f495ab20c5073e1bb81e305aa0a6c1a880f100d601bc01882ad0ae6186c0e7803b007e1814a28905904ae127c41b82230bb2213c2f085e90382472c3c5837503c20dc224fc1e305aa0a6c078806b00de00c4156803d007622d44258ea91be63e8c0be832f1e2d0b56078806b00de00c41568573007e0b5482c88f085ab15cc3058031131e1a440f1861b06ee2324346936305621df43bd913107da265c3e0876d10821984442893f15ca487c16a830b093e3d4448489ef27a225c489689808bc317a41a8861b223a435487c45738ae600c4078806b007e01bc2f082ad1ee117860e78031134e0a6c0f14573839e00c44d381e30536073c01889a703c603c4035803d007e010403782ad06a23aa41bb88cb059e0dc4487878b13221f7c2f495ab133d0fc60be8f1687db0ac492742cb83c221ea018c03126460182018c03100c10ace274817683c300f40d4836d1bd20b3c7544031868a0ddc2fb86bb03c600ec01f80710d22562c2a78031038222d4427869d06a242a441c883f108243a4380870303c20a5c12b85d905660dcc0d788e509ee2364470950511a90ace14b865108960c2c1b686ab096a4aec29388e483c3078c34e90a910821c0c41c81cf106e1a341a8853f0f1e0dc40d481af1bd2239416584f711b2204c470403180e21aec2fb86912b16153c1bb860b03c24f4401885851a520a5c32f41e180e21aec2fb86912b16153c1bb860b007600fc3418257110216142f0803183c60d4c30d82250dca1fac00b806f01e207d42ff80310d3a1f9c4838f51127900c60f183530c36089492986e50fd600c4a7e924f107a1974158912f116e210c46188c707e20fb42aa857303c20aca341c0710d7617dc348958b0a9e) (ReplayFast.packedGroup 6 0x42fc09b809b060d162634785888ccf199c3e94c958d2a0c5c3544c918fbe1ec422b956d053a111c22283c519d130e61fe893c91db0a5c4764c05856e0c5c1754bd1890a0fbc1c891d710522e043f985170f5a102a5c0c3912226475a5a6cdc308123b3a57cc219043e0baa572c61310452b4e1a790d120da45d254ac13f098645b4a064a778b9e175c20e809327311c6e9ca84090e350cfe34e823706ae0cfc8398c608c53005c285919a867f1a7411b8357057e08b4a58833f188e058c314850f17c127beae28111291518a632b86610c511b9e28580170dce443c3eb9204935b18748ce917e8ac318042b0475f856e0b9a003c1fb25561c8405b8005000e1d7a3fbc3532445005e285883f002e443a3c6c5970a9f1a4c35440178a9e005c1b08ffc8a9f142c41f94930f1a153c30c861b15251e3641f88310a1641ba375c3d527b1153e285883f213a1bac285883f0fee30143b3854e8dd7005c4ac432b82ca1baa00bc9ef065629dc36980170a1620fc3fb878d0dce443c33085bd0c12136c86f87e1135a288c548c6910b321b3499494a120ee1a9c1f0815f00c127be285883f002e27ba53bc32b002e142c41f932313df524c84e8bd48dd720fc3bf83250cd21baa4e0c669064926b60d7959a8657142c41f9493106226b484e86e7221e195c2d986c7065630224d6c50b107e443c41f88310a1616cc4d691ff0dcd26b6285883f0fee30e400bc51509ae005c280432b8ece2a5200bc32b002e4c8a195c83f002e20c419589ad0a16524c242909d221e16f426d89c12b8627ba4d6c50b29264274604432bab3216cc36740178a1620fca49877f002e29dc92291f2802f0cac0b1850b107e1fdc3bf84d7248a4274887861b135a2b4c00b92291521005e26b8515002e13fa569c1c10ece569a4d6c5150a010cae28a84d7065614022a7ca95221d0cae4d6850b06560d142a74a778a2a135c1a285008a9f20fc3fb81c12926427488795a70ece2d0200bc0170a9d26b6195883f0a16524c84e910f0b6626b44e08b4313df4c8c5a049c18c36145426b850106aa4c8c11b8aac935b142c8ec47f78c261fda195c50b107e1dfc195850b107e443a375c965064e198c37549a98f7e1dac347811110864b9c24e49a7a8ee51524d0c165216d26661f7931d21e5264e32e952c8d670d343594987841a525a2a7c5f70d761a44991854f12b12546a40913100e220cc4a8459d83da167464a47ef86ea261c3bb46b3882a089435985eb0c220a6c365882f104e20cc85a87df0fde411438193cb04da5364831948106ea0dc4066843703fe523a4c8c033006e00e401a8e9d1b62109c74c498f9f0e3e0c2b78f6c930301042d18f73130207644724823869e434441c906b0dfe1b2432e8822931b12d429b49898fe61f0c078498188ea0aac3294977862e0adc0ed8305029a0baa4b8c1b7037201fa4afc1371bf12576334832892a3196c36440118022426a3e8c0110fa1252e0088ce4928b00445e8493f802255aa2abc0110aad23ce00888f2927b00448dd493980223f9247bc01111ed24a600894c6924b0044a114921802256a2477c01111dd16460088590826300440984239802208e248fc01124b52476008904c92370044a88490f80225312486c0112995242e00894389213004488649078022358a482c011266112fe00884be920700448cc48178022205a47fc011120523e6008923a91eb00447c9482180222082478c0111f510e1e008838691d3004467648e580223742470c01122dd23660088b4c8fd300443f4481d8022207246ac01121c5234600890dc8ed300443b448cd8022424a017c011005d01fe008807e91970efc16348c9865e0d22314d0e109b916fe2dc85bf2b3e1b1a312c6290c4a07d2463c01107c244ca461c13d024922fe04180c724e509be1a6826e889b17cc226485d8d2a21723adc0490eb51bee1e686fa8ccf1adc33348bb819e483a45cc049256d1d5601b8754916f17c4a5b48b58a2a56c2458c6b7294d1d8e3438762915f1a1c89a48ad8cee0d8a1acc45106b103f602180fc9157175cae048a98a8e57323c0c61b0f01128634584a0914717c4ac0489d8be251fa421c68f1085226e2f8943e91330efc69641f983f24eda44bc0c925e922563068ad2911f031cac748858d2a46da173c69505cd0bb634a82ec90f7055c0ac86ae90bb0adc68e484f8bf24c7a425c5d72a55211e30092c090870ac490f45f58d12502215ac5f5056920de01c92bc9027142c82d47e78bda44423c7c01107ca08745a64771a6da146c8ae476187024e7a2adc6950ab51d6e06b8d1a8afb102423540f7827203cc2be80f68df7145c01f46f99e920da47df46838dfe41ac15891cf0b720c8a32fc34306a918fe84783f92132181c84f461d965a4bcc7a842eb8d2a0baa305d15b098517fe89c88148bc3167431f4449802211222e3c2ad04be4a7a2cdc033296915f6391879d017200241d44573878e00e406b81470e0d158e03a807d27d9138601980c70df912be20183790739128e09b84ae893f00443538e9b043e46ba181c30723ce0c0a24dd2cb270d11ae067938088030f1c1e7900886ef00d40198dae86c70564948435987d6183c22242d58992222409b94f70ea50b2e75b817f1bfd09e6013802b02ed09a61328f4d06ce3cfa132c36d1f850986303822f015a)) (q (ReplayFast.packedGroup 6 0x395a41ace371d7220d47494dcf9e4a3b540be8e149b7736ec73c8dcf1e1d36ee6ef8dcf02f636ea6efcddf1d151e5e3cb807ea07f3f2c1b48f64a05f3e4c0bf8250a02f057c26a5013a4ca09348df950ea02305fc6f94f379e7a38bc77180071e6d0b160b782c5005d403e6ed84d4a013003c12e50079eba38340bf8ece9dc33d9470a90331dc23b52801c6312025180e2168603230a10c41fb83a09fef47ac2804ff38c6239927f2c1791e39211630382410bc900f601e88449f333e647dd4f638a023e3279dcf29196e3cec0bc8f6291a33cf41b48f9e906b3d546f28f3d1e2a234441a4e89885a4b0c3038e8904ae0fdc9358f8c91e319bc33e867b11e1391e06a8e469f9305f46ff4fc38c0e09627e0c17f1ba93c1e7838eed0c623c027cccf8b0ade3ec2724c6070456095a31ec63d1c9139c67d98f991f923c0472c80cb1ce13ebe34891fc9f5313f47c64fa5a70a1aa27d1c6910db13e56072806a9f2737cc70c86311c1909467548ed90c623b3a049c0b104a2024a7c8c69505c21aa27c6d0331f6e18c481f4f899b220d8a7c1c3e109013e0614d93ca9edf18b42a1854119f249c2009ca85177656ac0094f6d81be01aa7b1cea90c623b627acce451f653636749836d1d5525566c689549e9b3b547b281791e493cee65b8f2902f23b3a79cc5a100fd3cce75481791e2d3ca68488f3c9e23076c6024ea58af20c126f6cf391bda3a92738c13d000d37b60bf8dec9b6710b401383fb237902861fd80a0850b339c14280ee807b39c401e817b1b65373e0bc817f1b9d3c362e585db08553b9e0268171123d042633e867b02112bc65788d009dc305fc5984edf9d424f1476ec4e70a013a861ee8381097539ee1e083cf1f5d18960e18624934709244d14dbd85ba39a26c6cd8d1cf605ec6de4e71807a39c26e0c17902f637022e4c5c90bb2174c16e8256843b087467e4e9d99e6343272ec25d065e546a125c23d049617925ddcb9117ea2e442288bba9c6f38dc72e4b318c5a2cc465d845713f13a6e1eb83b89d3308fc8e14ddf82fa377a74bc2cf0ea93a2630384309d0f14f429f8c8c898b18342624e858b9e527a3c8c3c50f211fbe14d87ee9d07537431c4e758e2e4efa736c035007200cc6dc4e69a73a49dc734429185e21a042ee82909b4f369c7364e5d9cba399c09e8e8295b318b4a85845715b139ce02380451db9369e06a8da69cdb369c06c80d11bbd0a461488ff288030f0420048d1840e07ec79941098212234269ac0f91a6932fe0228cbe8c7b035431e4e499c9218f271bc1411c6d392606c8e489cd3151c3404cbf8092011c7734ca9995232fa72ec143028204e476f4e5581ae3eca67ec04b19f915f678b8df30afa3eb2727c04f00fd38b607c87729c5738ac81b83c5203d38ae1e783c1205137be71e925f1be5369e6d380cf01ae37ba6d3cdd901a63cea31dc63b1c56031c6ec4d9f9b4e38b406980cd1b3d38b66ef80c71c59369e06780d70192369a71bc147027639a26d0c04b01b601fa31ed243247e38da31dc0cf019236821c4c63d0b6618ea15ec2bb057a241448583889c9717342ef84309c8b3f241b68f5c997b05047224a858c5a4ccc65e8a849c93032c7164e47819603446cf471f8e3e4e32722c14502723b8271dc13b029239b2667c049199d38ce1bf802e9c3b180470dc6932105380e302939904ad33166628b089bd3011401a90bc9bc31cc46924dd181fa1cda6e6c6bf0d76140241ac3c71069372621d936b25aa22626d7c0d30dfa1c2c38e8717271a113c0534da99f1a07ec7cf4bc382a624e2453c20b29711036051840c84c72f0c453400784c6001a6d2c17b02f2370a38dc44301ed101e3a18de6801b101c24a8005001a1c6a6d1c3c1087203da6c4d1d50d011e4622187909adf40cc70a8409202d358e1c4891e9ab338f421d8fb09a8b234c21f84391ca934fe0e488f49a7b080c1038f709a77342c82a84fe87e30fc46f94d398a1628aa648c1772b7e00ba2c8c6930b210a7e14f8c909a5b17b43ef87ab081655a43194d298d1e4852691c6950a8649e2690c5330a62347e0ad80eb08910b7634a82dc8fa3012c3e84791818e03da1d5c37b0f221e5494d83aa9a3b03e454ac3cd1529346e105803502864a3a68bc42724c9108607383db084115762ae82db0ec21a02689c0f312f5130607984c09a17057426a47ef869a1fba684c4f72281341e522918b1405340e73a8f0d02fe373267fc17d02f63a1a67ec0df00fd33ee306954499e3384c791817d1da533be026804f060d33b699681a70342037403f4ce989ee14ca673c04f042601fa672ced702f23d9a43ec2b1090a059443e89a899c7142c4ae8839223d0cae0b294310655337e34590872891334634886d9199342cc27f4cc59602142c57f4cc38d161a3c58d4cc18a1e282a65fd2b5206932f655d8451151d32ee22d844f14292cc65238a0108a2283a0f0c1e116622dc20f0c1e11656115c5924cb98a1a40d265bcf171e3e18c47944cb39eaa37949c88e2e995739644478e0c9953146c28c902e994b53dc3534ca38ba2172469f4c3382ca4ff2565cc331595328634682b10be23d441c887eb25e241142e283228c5305943144acb959622d463745938a9a0f2c2c9495da0d643a40b2940509ba17144ae46dd8d2a0ae41a186dc993f16dc32d84da993b) (q (ReplayFast.packedGroup 6 0x5fc1e58737215a094c6f482c91ee207fc8588f8a800b133444780d5080618b489b80051c323b64692817f0e66453c055400581aa04ec022862d226e107c7368403041238a47238dc31d8a0f2c38386fd229e1cc409280050151391e09d80451a4a05fc39b93b91c1137567c184ff0a0e038435f8dd49c53082406a813b008a18b489b8403083e38a46e18ec5079620aa714c20901aa04ec6928de90e660f2c8a780ab1c1136766e38eed111e391c14d836b0aca3bdc0cc8e26871b223c1288f07027601146928737071a36747d98fbb01ae0f3c1298dd9849a3dc26cec38d1e0e223c1288d250e621d2409d8da71f8206d47d9851b0b190e367838103111e094469287330e52453c39b8035027603541c68f07008a1c4c6ce903704024e1c27f85071bab121c3488b1d9f4a0692100c42720364ed4100824d1f0d1c4e1048631199e446480f83cb2006109c9cb438d81aa0944079813b1f264afc14e838d1bd1117e081888f099a117c771862d1e5244dc58e8dd91e123a046928733229e1c4c9d0840308ed2c7678a8de501a20ddc6f28e931ed2349409c82090e661cdc6f48ccf229e0f2c7ad93a127c23d52389c0c51639117e081888f0c5a1334267845f226e1c4a6d5c7490e961cc48a79375024936967c180e1033d117e79d825108be035472a445f9e0e349439b87230276011465b810321ba34cc7c9845f270e368421381f7200637a49da83cb206d117e22f8fb31c7a115c920445f82760a7414d8de9112e117c72c488f9f2248ba389cda50c5a36ac23b84030e2643544478f168e271c4c76d4dab9b8e37cc6ea862d01f225ec39b87230536225c8498daa911f18b414d8565212638a2389c46b0e261c743168eed0536223c8498e26871b4a9c715838d08064e5c80150dd9e5232dc78390d5827603e40928733229e35f2867cd2522a64e8285bc0f912f53f362c0862a9f5337843934f89819206d23b8c0d70ee10e7e1e0839e927f064c49f42c582d60b126e6c52b1b990ace06794bc813f027c1594a918bee2a4231fc4f50c7d3e162f5956c89c3010c27048bb82fe22ea7bdc13925a125fe071897e9c77050471d4a778bbe29da0ecc5ab03b118961068624881f17b4207406187c2018200ac0d30029166e067859a873f034c1cf4f6397fa11445df42f385e6561a7b0cf2f1f7132be0bd8cae9eb32cc47ac4e399eb64d947aa410382061a9471c8f8d1e0718b48494e39820638e491e8f029c7338e40818f038d4a3e3271cc62d07c24abc316810307c23d8435186a51e0604dc31681a5065e232416f8e851ef609e425d8e3908ed3d868a184769e07068c7818d931b22067cac382d9065a0d22781c1a30d764d3c1779587033d3a2609b8f028207040c94994f284433684229824d050e08826e7c347245d040e0818d931f1132ce35d8362820732cc0818dcf19663a226e7d0331b9e2cc2659c62d196653ca7a2c0dd1bcd3a9e09c8de89be326946638489096534fe8d59397096532ce1f0894581d611fa438c22b11e9040e081818b033221c249ecce705191de6a75909120790b7616e82eb0cfe496448243339dae3e147e6416f84f20ed2081c1031ef6173ca0f9509090e236cac5893d0691041e360816f06660cc44a28d3f25b1040e26784cd216e041c026818902061de42548cb3020a024486a81771ec61a7c7534cb3a6fe03bc03f8f450c0653ac6598d6f1be13d16a758f651be2100c6b78fa90b564baa6f8c8d320b2433a083c107031a3d82083d37f034a0cbc6f881050122412c0bb810721a937c685b937f29d637c47b28f452066398481e8e15272e35bc9c74df1880637c286ac6bb20ee562c2e592d8a19f3ecc6ac8deea16f13349bf862d163a11dc95780eb080653ac85b8197095209a4864cfb9256637ba85bc62d08ee100c58e80eb099a4abc9bf8df19be20a6ca758df1216e4ce41b685651be937c6a758df0a16f38bc2b28de491a309a44688fa6a15b3bb492e8ea8a127038458e50098d760d1480481769d4f1b047534eeba51e1c82753c331128a1a0271cc6071d0a10ca6f8cdf11dd638e47539093277d427e84f850d0a162a3284fcab90a122a5a84dcd250e66453ca7c5091a122426c50c850b1419426e284850d1481424e3c98716a123292c507850f14712a1614d8a84a10f3cf471780cb1e6d41be1348f3ca007406c8018faca0b70f1438d5059a6720db492f8df49cf739ec33c5025a4ca53aa80ec6bb04ba02441a281769f973ecc21c8fb09f0b0b3c7c2458da06a16347dc4603a30a0f7430194de9e8b3d148194f619ffa3f2c1b38fb69e8b3b5473090251f6e3c0c81e80cb1b4529ae1a8834f14d53c8e51b8cc114553c6e86990d5133d1e5e07787969da70a94151807e85f7068c17d819e9a7328dc69c8a2c9d633ac47a281791e35384e7918ed302f23d826efcf0d06c617342ef842a8ac3384c791817b1ec107660ec856092ff25fc9644d459bbe407246bcf331e79234e6a288d711a541363398304a0970d2412682eaa05f033406c8e3ca01703440698fb285970b2c7a44fc1a05e3ca2792c7fb1b4b36947e08e7e87034bb41a442dd85ba0e042a74e479b8e05fc7374835906a36ea2a7c9a524d6153a31dce470c753c3e3a18b1c99673d746598f669d1714a423b4e7987960f148054e578282051c7554ddf8886) (ReplayFast.packedGroup 6 0x1c002815d0376043c03a83e5026e33b2087c103000e02ec002815d020e18b40dd950f01ba018c94986d30322070c08784b283870f948328f792389043e81688f503aa3922083c005000e057434f86a502060f943c685a1020e06ec031810f09fe34ec24395350bc630e41ff92771c05043e09b8107000a001c0ae81030376018c949923d0d761684352878d07ca18b408785d707ee0fec12084a511ea10d40e18e8484831a7c47b422187e23aa2083c0bb020503be72e85750aee09a2068c5cd0bbe10ba003c137000d02f68488f60807b02243b84007800a1a7c1f281030c5a00f400380bd09fe141c69f86bf090e13a4369824120264f6c25940bd800e040c2148427007a0014352937f1c6e1a7c31680bd01a206941978107090e12cc12685670136421a068c03d000a1a940cc906e817b040c0038427007a4fa400286a526fe1a7c26783e501a20694197810721e2232412680af0592339c31e8e371ce203bc110829b017908867d68f711f160f1c3aa40bd9ec24ce46c6843f210202f2083c0910a02041435d958c81df39bc7778efb1dca3ba41e38e9681a3001c01e80050d4a4dfc34f84cf07ca012c6d0819903ee0864109810701a20d2416482651dda3aa47cf80f30ee50346a8e901c800f18b406884770c5a00f4068909308064dfc003810301a2107c20b80050d4a00f49bf8e370d3e0f9431680ef21264a7423f81a500c6088424390f102e23ad446491c1057a16c2110c32f0c5a424c9bf825101aa107c73684230a0209e435d8e5d258a0b1c7979339053a0db422182211f8909a6259867f2a1903be20180d1000a1a9401e937f1c6e058c34f862d212618ec0d282991ec203bc1a5832f036a4a542869091145227dc8788eb514be0abc343918c81df41646f740d1800a1a9401e937f099e0f940688da71c6e09a40cc80ef19ce3cdc1288d8d06da0a160bf8df484d341bc134825081ef040c280817111b603da128d0111d5103de081937f000a1a9428086bf07f205cc1a4860705ba10ba068c03d000a1a947ac84030d4a4dfc0688f3d1d26379477182692136066471740d19b4e38dc07b8eed1f6637cc7dc8dab01a103de6d38e3704d2066414c8f611c8a034628d81b4807b00f40689387033d00f61288103000a080435284cf07ca18b401e80f71b4a36ec54281a11a7e0a147368eb91ce620d207bc103000a0804128862d01ee424c0cf40f788061a946d38eb901ed094631680d11b4a067c598938704a10346081800504021a9497d850101a2107435d81a1033e2114144845281a3100c1778f3d1bca034407b42ef85de3bb46f990d51e2d0bbe177836d1bea435478c42ef86da3bba14cc7490e961cc48a78299277e36ac71342999b8634946e342519c1a3c047ae90d51e3d08061b18cb316f1043e05d8df10da610ba07bce931bca3c548678ee28177548c28040ab9d721fea009c50924c5001e7498de51dc6426c7174005800a48f40818005111e133c2668251017613fc28386bf090e1a4483b868103760b641778075018a037412995cd1e0e34fc178939d117a04e4145800700263eca003c0ab000e3e7205dc005252602ec25480051e8a234c201888f04a23e4c07b8fbb1c7a12a47d88d492016234c9c687211a360bcc7cf40f78156497c0be8189196d02ee00280bb25263e4a05dc005021e38ac7838f45111e094480580bb1f6635647d880f71c7902ee8058005021e38ac44782511e0e04e40228f45080600d40558201206e40a445f870b053202eca7c4201a016223c1288139006a18c4104901f199e1cdc692410f9e0e040c0028f45111e094426784cd00a2163409c8045006a043c7d98fbb1c7a10fc81783cf1a4a1cdc3919119271a07dc9038f92821f04e40228403006a02ac065909b1a4a3e4c39b8713040240da055cff31cb1001626681030c5a001425480ab1e5211dc447862d1e5244dc201841f071a18ec7a783771bca3a4c7b48f3d1ece3d6c7aa8e2f0412110c02f8e390756043c73a438d9e063ca2129c69124da41da02fc0490e0e017c3ac87a30719088602488ca815718b411084770c5a13340818221226e223c2018005095202ac7548df302fe424c86440ab911e107c20184a9099e02ac70c8ed92052406c0a0817f00920efc12981f705321f442b28e6484a7035441540ab81aa107c4478e6d080612a473c820904a602ac16380490dfa1c1c3cc8759071a0eb6704817f1d890e361bd929b07590b1e764817f1c15094e25381411cae337416340ab841203542018253251e1c5c1b6836b015637d417b8e0484a712a42538d7704a60b1e351926c84a70db47e34221800a12a4081888f099e133411084ff0a0e1afc1799076844338ac1288141006a16342018253084e107480182211f663f2c7dd8fb101ae146c1d594628443100c2c680d5044240dc814851b0872468a110c4031c5608243188d85203e0124163837b0dfa1c1c46987990eb208846d083ad072a085c108898e84a738ac12881411f26369c7e0838d04a63ecc7e5851b1cf50e3681b90290a361eda129c2090c62407c024882a800b040c44784cd0c5a00147948ee3226e375420f8377008a37947498f691e7a3d5409c8d25041203448b24005871a040c316845f1baa108c20f8e1b099a44dc4478d9d000a04ec0228ea91be63eec7d68d25019e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x60e1a48c750bf6140425a83230662060c63d8a4118e606bc8f688310e02148c293844b0872070c94980af049a3d5c4798cc711f5060e28494d50fb21f5c86f874710621f840c191ed14bd060e0d781650a42060c22580a30385159e2428bfb0d0e47b441687c109320e2c35884b3971e0e445fa44a7a9ce2caa21ac5f917f62cec8f6834f104e414487c843517ed12965c6839117d5117e27e8a6317e110d649b861f0b32167449c84710c9d106e20d8c6d16ca1a1c1a788230d92198c34e882718d241143b395671565106e287950505f6570c5b943f1876e004c30f955c876f1434a6a847d2b861a740e043aba9aa1f3c3eb91ef179103be63d8c73177203bc8f6438d869a559a1bcd2cf0ca10dde37485ef116220ba18ec31d00fd0cc64d7899512f217bc457432396d62e1c8f894d4848317dc2d188f308e202bc120808c86071ac409b8d3e85f743ac364882721be0bce82887fc85e30d2c16ec13725b90a168dc909c84cb099434882dd2a2e099434882dd1d6a0abc14286bb06c600141788a4716e20bcc8f58b1485e70014616834f02220bcc0b191751ac21dec3bf876d0e8a57140c2836d01460942179c8db12510bc616e8265050a1aec1b1866d05df236c34890f1000a12d417782f116a22bec5d1834f1252058c8ba877f0e02417c5ea42f1835e1a44878800505e20d3c179811115c22bb467d850d089e4182179c4cd000a3b5c7608e930a1a064491e92931a7e3b3c6e18b9508123b12178cad5233e0a22177ca0508ee285465d8cb885bb0a141328237020f1aec1b1869123d6041a15ed1a10fc1041e0028381020e291c151cb71185a31ac43e8b14820f00140839565144a2d44611829992ba0d3c13e410789fe100c0028107069e0a640d78253161a04447498ec125263d140c68dc31dae388473f850d24a10a6651e850b2b86535450a410793e6041c56a828982223b5a142c00504ca0a1463c951d178e322452e81af0d760d8c266866d11d63a4c9ef9293026e2d3469f8ec4850b08dc0028c3f14ba09943488b8510fa47ac590426584ca09e6a918173038d099625a8005046e099413ac06d187e2f54ab28b5118460fcca9b95c309b501b613c806d04ea0d3c5b4427584d20d3c2428275168101b613c8687050a2da45f7806d23da18642df8dca850b09a4144828516e109e613c8c78851312141348279050a2fe4ae19066850b204413ec8390dcd09e61348485181609d698b91ec84d309a4285850f17f109a66448509181501b663c806d18d5041e5b881071709099664b8c87187a2e0c63b9561069e1214ae186e7002e136c41c87010b8a41ac291832303520ac458f8f6084bb55f4328847111e5094e2428628849341b43fb4241a59e17649af8256820f142c5b440efa1b254c206fc5a327ce23ca036c50d17dd0016083806d1ad60e2c00282431a6e360c6b5838b0a82150c31684cd20e232145dd40c3850a3aaa036c0c30d760d8c03680051ada041c07782470c06037a077d143018501b606186d10d76041c00280ef048e090437686f104863e942438ea100d9090600280c301de133c26686d1021e1aec6b6824109fe121c1298b1c8483030c368862d000a35b426784cd021e03bc36890f120ee1b4c35d8d4f05ee3e9417a8361033e12947e68e5c81df133406186d30da2001431680ef09fe09048d4824320e2159c9cb90be848303bc27f88db000a133c26680c30da2043c35d8d6d0c5a080675a84871da60bec274825d02e222a485f89a3121618aa077d29501861b4400284cf099a043c6b68d4f01861b4487886a5000a133c266810f0da635b435d862d01de41c410080f70836090c8df4201848618ac2b3823b29c903be09b80ef033d070e0e18430821f012c7b640df9ade2c8ca758a008187043c0618507000a091c08382a51bce037a087c0050c5a4a5c0618507048e041c06fcee11b260d8a003c0071ec6115c5cb40c3820e0014316810f01be379c061827d0502091c84b8501085a562481f8ffc8187037c9fd84530186025c05d8db2821f00140838201080618b4087824705460a946f38e151cc2367c2e3410f800a041c100862d04924a5c12394d3254a392c3768363021d080628083f921fe071e336834883870fdca33410f8a021de2083c0050c5a0f847184103896619fca86819e81ef09d413f85e4813f1aec267869104ba01ac00d817680bf17ac9ea92de800b040c002809f24e20f84447862d226e35ac01c923d00be002c6cd8ceb19b6345457e83cb008a04ec85e405f800a027c9388103247a18b41f091371ad600e48c183b7029a11dc2018d471b36345466d8d7501aa2bf473c814100bd027e002862d07ca4cf4ab181bb0b15005684f8a8e800f116c7b140058206001c0ae800507ca18b4352869f0402041c91e9293037601d403180dd1b9a06240c6825d013e141c27f8d3f0da6121c75a8171096647ac07b81c7123a242c181837904be0bf408781c316622b6414e801506ce3bbc7558fc51bea38fc204909a802b3bdc7608e051ff204e4088801483873b3c65590811e01043e7cf8fb31dda3aa471e8fad15b204e4692830d1ba103de2b38c9c813f041c002800702ba1a7c08181bb1b9a09740c68189252648f435280f72a3a432c198817704f2027c303826124d64712083c1070206043c3ff84fe821f) (ReplayFast.packedGroup 6 0x41a0e3c269017a133c266800513563b4c5c289ab0d222b241a3834d14ba23ac59081af056221f46b081c718f109a60028269187e30f45a8806f04f2308a134c279000a09a413a8c7684d3001413a8269192e2e0c6048493ab86541222fd12b0de22aec1a58225134e059452344358d0e1b24413904522562aec9b183031629097612e84fe817b4a5405e441ba83a2542181c36505b90b8e9b1913d29a90996243953884832fdc34e8b5c8387550432940bd846e02f20c1c6cb193e1b22078c68915e903be0d2832f033d02f613284cd096a03bc35d85f712b21a441b186cd017a547475a8303055e03c40c181c317a62cd434e924f068e106c54485af282a49dc17141c38d223ad415786bb2a3a0c0c2fb86cd12b2070c5a5870518562e741f58347083616bc93b82e320aa50540b1856d1539070e28681c3069e427441f870120be148c0d789fa8307547426684b5048210d450784b3171e2fd41a3841b03062ba221ac2412a3a537c15784870bee1b344ac86bb099a12d421a834f08be0d1c20d85850b5e49dc171905502c60c943be9131132e21047a890f917fd117e1a78b9313f21a7487c81af249e20fc53f87010c46552c293443593ca2c9459e81af07223b147aa8111247a4a4c56685c90ca10906a8e94df055e17dc3668959099a12d41208435069e117c1a3841b0b0a16bc93b82e320aa058c192877d2262265c4208f5121f231f222fc4b5099a5474a6f89590bee1b341578241086a18645de869d068e106c56f85af24ee0b8c82a816315a510d64f68b2b094e2db41a3841b03062b42120c50d1b2a3b5c80c8493092e09040e0834f213a20fc380905f0a4606bc50142418d6a1a748c0911e81e303bc34880bd1d6a0abc26682650d76547418185f70d9a25640788b5518762e9c5ec8c3507d617c41a3841b0b5e49dc1719055282a058c2b68aa281e3133413280ef017a54743488eb5060612d412080f114962efc6408391068e106c0c18b18848328645cb8c0107220d1c20d8aef0307161408889891ea103c6266826501de02f4a8e86911d6a0c0c2fb86cd099e236c4ac84b501e2060c30a834708361614479824106960d341f88a8725de2b021f8c623050b02fc8ee4241855e090414281af07e1106e2fb90770ca6220416d934304ad0fc615785850b5e4bbc93b8b1b022235840b1905505c7175c1ff8e85195a1942142c6b914a64bbc88b8585044a375c4e4424191b6281c57181af022235840e3c1631251060e7438bc5191a54c42f892ef0f4a1614a8f95af0c462b12078c9f716662deca98839125de1ea42c287c120ee03c416c811115ad02f613280ef0bee1b340c180bd038e2d2c60e8c2b069e2f3c34e9543107243a46198a1e838f17dc36684b5038e2f345e98b3519c628220e3c5f70d9a14340e3834f2b86427441f87010a46147c0d7844b143a288c32890670d3a188c334924f1371071e20d89e6838714340e081c7164d02f60c1826501de1a4426780bd0386283c5f48b3b10fa0d1c57441c38bee1b344ac869109fe100c0e1834f04a628e44b6825d0c462acc1a38241050a2c2a15ec30b133909762fb825c84a71214a82931b0fb2198c34e9131064a059468341c38bee1b344ac8b650382121434e931b06a20fc453a40bd8306099407785f70d9a12d40e182bd069e02f45f68a0d0d3a43e40d7883d107e210489787010e06149c1b9844b0616194c32885850c461fb454681df0f92493a05ec34f096a142c12980170e02148c28f81a90896194c35280bc857b2ce44f281c1090a142c34e82bd05c5070e2fb86cd096a14340e18435069e427441f87010a46147c0d4844b0ca61a947b0443593d6106e0e081af2372447a0e3d549223d060e13280ef0bee12d40c18b551862309c5148bd902ca06bc284957f12ba1f643f191310a42520422591151545060e077818316ea31bc3488a4b10fa0d1c58c418384ca03bc34884cf096a060c50c8bf3168a21f41a38aee8307256434884ff03060d1c1f881c712f22c445208ab904820a16088868f20f626720e3d4d5050a1f6489881c687e317dc31191db0757105c328428594d221f44e441c7a9024d8c0b289e083072dac4fb8589068e2b5a077c26501de071c0c1834918ea0a146148a1f169630bc60e816528510a161428bd7166a01bc5e643318be6244a037d537069e142c37395c31072136c37f806e864713f481e42858a1a186414282fb16920d3c411909d0cae198c8f18838850b143425a8b53184a0d3cae1801720ce1c04330866920be147c9278ba508962a842fc911483072d546208c31184e0d245148c75186a1ba441390df2afe2f62077c1c704ca12d41a4850118ea03bc14281830646159c5f44323896a298c22f868723da20b43e08b392a6e129424c418384ca0d2463a80ef03050a1626784b5030610d41428bf116722fac5be834f151a300c3b38bec850b142c1428811225220e40d786e705e30d3c4f24285942e0bc41298b42830730045f98b45181a2864374882705e2528a077c34918ea17ec26784cd096a0a140c180ef14962dd46378c81177e059466f40ef875603ba142c619083614340e1828523da209c41890510e024274291834f035e27aa142c50d147e0bc40d7828483870edc2cc83f083070d2463a81831916292c5ba8c6f190205941f985ef0031)) (q (ReplayFast.packedGroup 6 0x8163bc937f09ce02ac28385f909d24ab43a195db0c5a001c20384d511e6231c49c83bd07ba192c21785d70c46091422989911e923fc417e88d31fc63dd40d681ab040a0a3a15dc3490576074c17540ab945a001c20380ab2bb61d0c95682ad210a054c0a68bc309aa231c27783e507ba387419686910eaa47f412384a51b761fec16383ad087212cc5e7432da10a1afc02985070cf61b44272860705ee090613b81a28157001c20381730ef21d0c95682ad04821a4430280ab2b1509063a192ad055a4dfc3fe94af212e3a6c30482811e1e234c5e78bfd17f6090459d40ab82e205cc35f84e709d2563407b8277034a054c8078ee6800f101c003832d015609e426a815f0e2634e47b0471384f213540ac871f09fe2b2c3fb8772815728b42038007065a09e426a8153033e0684055875502b2057c38940ab945a09e426a81590e8602ac277c4f109dd02ae13c84d502b2057c029867f1efe02ac9c1904a865b28b41968007080e1edc348877f21661edc2038dcf15963394793477f89fe1dfc6e78fa28f6f1404565903c8eff13fc38fcacb1c250cb6aed832d0d221c2c38f8a2c8eab13e4a12471f8d7e0d8c1968007080e1d0c9878f830e261a9438f4713a2fa13540a9819f270e02aa277c9550c7a13ba385c67b0e150cb651680072bb6101c19680530cfe19ec456890f0a0e101c3898f7f04c61a94212871f9e76314a389c349062e412c055432d9e9a364445684ec800f101c003832d04f213540af87ce865b28b43bc81710d7e001c19689590bee4c3c27384e90d9a1d0caed95791d36194c4f892d929be358a196c007080e576c3a1937f065a1de40b9827909aa057c7bf83490bae31d433f84e7091a269482587548baf05cc35f85d6865b05cc2839265124a46cc1a485fb04565332003ca2d065a001c38f937f080e1d0c348877f21661c4c238477f89fe4994666471f800e2b2a389c69101224022157c6910d764ab43a195db02be135449c958d07ba0b046484007865a4dfc3a18407261e4994a75930f0ef205cc0b184e70e863e0c35d8c530efe2d6435292d9055e1a4480388d1000e0d2c306871f064a44c442090d123d6198456c89a918210cb6516832d1b323fbc6cb903d0a02139c3db432d9596101c3a1937f0ffa576c0b983f9065a3fb4a7584eb06920934338867f20961a9418e83e11dbd0cb620381730e864dfc3fe877902e24ab4aed832d033223440af86a309aa1f44389432d89ce05cc3bc86bf02c64ab43a184071e1e314c7858b5925be209c8229481065a24e40af85d71efd0cb64698bcf17fa2a3c196904304830d3c12047fd8a0e40923fbc6a50f9d1fb61b68d4a8f9f2b2c7b047c995963fba3dbc1730bad1ea69c281a48eff11dc7e08c528ef3227c47f4773aa7612923aac3f926a11c7e822832516b11c4e1ee86bf07f24f14ac684e71bb6247a385c67d11fe46922ebc5bd0691173e2e785d70c9516fe2df8c108da319c435446b58bd648aa049c845012518f635f85cf0bae0fe4a2046299c7632f474641fd83fa081c7c545e3806a00cc6da407380f601cc23f45a78b4e32a42f145a799523d7a2d2c5a70b4a01fa050c2350141180e2cc88c08beb413435545e39ece145c7ae45df828a044a2e6d3b31f411726041871e8b8f0f0c26145bf82222c0227ecb3109f9129e00384a6860f07cc18345bd8d2a49e22d8c6870d0a1a2457b45a19bc21d222cac78706ea06bc4fe4593800e32222c6d1fb1631162e0ea804088bf1c1422f431d863e0c722c4c07b2ae115d610285928adf08ac017456da072146481e456784124462291c1d329c514860e5804081bf16b406f44719dae385c0bf8f6681a30344967945e817b3c9c70b817d1dad02be0578471017913f665d8a04894b12947488de302fa3c4a253cbc7089e302a252c4a5128239f2252c17f02f2374a24bc1371e81117e4898a9c886b2dc41a78c88876f409c820856f1f350de61148dd70c4624f2196c6130c32459c8218bf685df0f941f0864e84f30f941f08652840335ac1e583bf1ae502f62fc8378813f176c47f905480db01b4007806d0bb6151c2a2809f0a023644036409f84ca236c490406d899e133405e806d05de01b413c86911d6a027c196932a813f09e404f8005130601b434880bd099e13345b883471da635b455d9295162a4d8c3be90b5069a260c14b8c890c3648d405984870d7e22a4100892484f309e40364275a0ae20442de8839221d01b611b806c820f44c49e3406d80da02f426784cd1ada0aa4155826919fa4df49bd804d02ee067a036c09f000a2dc46168c6b00da117c5fc406d813e00140368107191101b604f8005185a2dc4643843500d9027e11b809e838f05944d3409fa52a071c05e84cf099a09a446d84cd099e02f40e38269009a09d44ac869105561bbc087809f033d09d60e380bd099e13341778275076e09a42ca893500de250a1dbc4cd099e02f40e382ef04ea0aa415382ab04d224e42ca8937076e47b40378827114a25bc82888fc876f25d41db892285df236c1344275838e02f426784cd04ea251c1344275838e02f426784cd04ea0a9c63a8269132a16544598979135e224c345834d044a268213ac2a704d2165445989af119e0d342fa426985520aac03f41c7800a09a40e38275187d071e0e3826904eb1aec1b1834705de) (q (ReplayFast.packedGroup 6 0x1b14416834b0eda12cc594908f12124b2c33f868703821a74ae78a7103de50aca86928b03960c2c16b8ace89671a1ca96882f0fbe1eac2f584b2894b129434e8ae489bb2d9c5e544a598be2f8426285eb182a47b441788270f561f7c822834f1046198c192816325962ebc22894650fce555c2528c58886b1afc18b85bd192a47ec15b848d115a301457c854f238233e21c1c34f086907c600381f107062d8c626816517ce0fcc6338c650bd6113600c8c1a87070e0c62591470899124e41c90e9294a3062226cb6117ca124c60c43838706312417d8be2870717ac1c18b5721da2cda1c1c5eb12260e0c30685eb06c207cc9e4928b0b621b1c41787df2982088c92643838bd62a2c8768aa483e30e0c6328c1b17ce25a44b3896316c6319c35981f115622ed49e4946518b90e0e1c1844d18c5119e5d985ed08a21f9c45b95570716119c62d444d98322d844b08be5069e11340f88bb2889b18642f6941b04460894ad18aaf0b0a165c1b092d318b60a5c3dd4383889a305c3438be30c322d7c1a7882316fa198c556918d2512410ca0981630b3e42641c184f2897b088ca60444d89ba237c0f88b4723da20bc3ef87ab0d0e2cdc594845128ca11345ad93c90979137630685eb12260d3c40184350446195c331952d231e20bc0b187ab0fbe4b2ca6084bd8bd62a2c54c8a8308a251943f39557094a2aa2259c45128ca1f9caab8b5b094b0e2c2334471a08a0d34a5d951e88cf161470e41f1a11e13d4965863f121219fc0f885812a1a1a94690445f86c2219221bc34f0fbe42d4112829b29b2554c21b93ca83b7076c81844358d6a434a142c6270509001e94a8006880343842004415938251b2200c165080216dc26f440786ca0adc94592dd062e1bb40a6862505d51006363882721be059426f84dd0b8a19a42da4007800e28b21ffc34526450fc627f8958817f162c3588399005d001e003920b017d09061ff83fd0481094e1ab890d260a15ec4814241897a00ba003c00723f616fc05f822d29a2140476a885521b502fe05f8b58840b1abc326830b0ff102fe1208205017e001c8fd8c3118de1a4443e8b188483081405f80070d2209044ac84ff1932100c1a78c111886094c5ee4241840a314c6088c43069e54940b2946f10722b2ca49420598ae02fc1028241057b13e44ac4241840a02fc60891eb160216fc34791eb16021a4400383790d560af45534205817e08146298c110c1a0fc427c834f295e4a141208b0115a60ac434781630b86120c83f43f18d22314c1a786bb1756003c5ee847708a20fc41a383611f9d0fc61a785bf06c2522475d43ad862e0d1c42e4205817e001c10295010d22314c553829b044a1e1c372837110160c2c35685850c6a17b42f48bab189e13e42cb928504820fb458043798c460d8415383f1285e54846eb430186c20a9c1f8837881e30e047d140bf96b2315462b800723f602fc180876704820d3c07883ad0b7216cc5bb8704875b501c87a82b10c262c4a180c45f16fa2a9a05fc007017e0c045ba83611912322c2f5834b157a449c2c6430196b2315462980bf0bd6244c1b08aa6817f02fc00391fb06923f5c21a8c57000e47ec1a48fd71aba356c180831b023a3adc1a78ad102222d2a180c00723f61abc35585850ce60c044b983ad0242156c1398b16875b0eb4078c68701e10eb630682410bd654b48d3882f225e1f7caab8c5117ba10e43a840bf875a0c5c18d831906923f5c7f795012512410c0f98627119a22aca099191159602fca0f828b052a141c2e8932e875b001c355869506923f5c5bf950086df014c276432da852290a163c41520f90abe9fc8d0c850334346578cf484ff188c153942e84933adc7f28f4884831a74628423d86a609243bb423b9d7e3cf2102c60d242506b615889ef22e9068e1a286d881ef0d3c7d5910e81571a9464a4007a52a28b40558007080e06b43a192ad01ee068c99191eb048e48bc56584a483471aec156800f210a08a40a682051596129470992cd04fe0a040d1420589fe08144aa41c99a22335c0bf8cb0835b02ac00384070392140456581ac840b091c75841ad835a15820e4c0ab000e101c280937f159633340d6c2471fd503de0558007080e2b2c07b82471fdd03de9bf8470815728b43a195db0156001c2038205055e08f491680ab080e001caed8743040a0abc11e85f70eaa55e49948e9b2646091c348870b0d7e0b1c33f88ad091a13946dd945716b206b407b8240835b4c8c348870b0c5a1afc14b823b068e268c12186090c821aa4200830b29de0cb417a82f7197e07240cf8769016602041d681ad06de1e2c3c490b50eda48d454e884314cd06b673681ad035605ec0bc8dc11b6215d46dc43ad8b7e36b473b840908cd0cb66818cff1bba05e46db42c78d7e13cc1ff85cf12364b62157c4ed09e222b4277423d8a0e014c2fc83f90cf622b411e86430c46190436884bf07ba10bc229828f83460bdc0cf423d87f21afc84a823b0496098a102c0ab0d7e001c0b9816d02e21de4102895909ce13a415793230d22268c32086a8840b4dfc3bc87432bb602ac35f8007080e0814a0f8925051e46cc11e92650c7a162c32389a527890a3e492817306920aec16f8c04840b1de49bf84e7040a057c0a98007080e175c7a48eb71dea3efc0bf80f31bfe09147ba8273191d) (ReplayFast.packedGroup 6 0x10d45f3822d12d20a24374898118b910d60e1811d02c22c245f38c65045a0c369468289904e437ca568c1a82c30474003828905f62b9c48b8a8b0d12489c34e8be10bf60582144c11d05f6070c08e8ae7122a24445458be3061a079e0b19446823b070c0f3944b29a231ec8a38435057e0d6c4a58b0f0d8225cc08e8289184910d6a6886c106ae243415f8c7b156e0d445878973023a54a4612443188da17e421841e78386512c0f381c329a231320f3c1c3000e0d5c21a94d108e22bfc8e4822d21b605ac57f8c0f023e04447608351154a0e8c0f34471845a534457f90db0a0a2154a818c0e886b08b4a588bda87470a9c31195768733186411690db02c63064a8287d30fb21f5c3b68747107e2cbc887866313dd0c362f591c910661c0c41787df0d120bec1a892270536536483193dd06ea19841e780d7028e0c344cc943a86ab1a1c579423982e608e20f3c35b03ce1864116882f0fbe253c62485eb057e441c892835521b607bc623802f094a16142c38c450732387202fc36b00bd07bea1581ef0486324c145432ba6fe3c5a0e3c22507da1b9433089a883874a540e38b630656071c0e180070d224f441d18b5f166e237c5a38b290bee143ca8287d7107e05844d681c116b61a742c894750c4629c21d1cb5f16ae0cc627b89588657071c0e1800716c62cdc30693d10d220cac1f9850f168e2ca4a8287d503c626b45ad432ba7a22d1c5948b5709ee507c8c283a322d62d6a0e3d2950386001c8f581c7066210d434893d108e20cac2718b0515ce2bfc3118a91069e12149068b0289c71a4443e8c4917520d3c31182a71bae50bc9c5858508963284622432b9796303c28783f3069e0caa198c331086a1a44238cc1b189a21f45844331886a18349e88471069e0cc457f8ba908a20fac0078c0f0d22183435d811109c6078c3b7883d108643e4185878d188d138e5d48c0f188a52241c88ecf074a3b12238c34f17962b9c5ed8b8b1c6a44f4a30443589ee03c634880f0866305941f9850f0661078e2288d2c838f139c0e381e3152e2ae455194a502ca1f4c3ec876d0e8e44c40d691eb14d1078e54c8aa51516541428795c2838f139c0e393d118362ed4a3e8c4c838f4f440f184e706a608942718471038e31245d4843523d62bfa21ac2b126c61df43bd95a50eda10d4622447189c60d4c112847089c70d4c1128bcb1732303c1f581650a1e1e04412447197b651e45c541e3a7a2139c44a81e315622ed42f6829b09da1144238880b0c6e161423887a5044a4f5c1c5914509c651f445b8c7289c7309c2718c3489db2fcca3e8bd883c7078c1a78a8b15060fac552850f0655078e44a822506a60a6c372880b03c643045d481c71731078e2dd8b8b0bda078c5ed44e98a7a5672273c4f709cb1a4494280f089c714f40f144dd844a0d4c92944c583ae0baa0f8c69503e112ce7f48fd71fc60f34795818d1c861bdc78e449391ca14da233c225069a3e020f8c31d0d55073e57c8cf8838707c483a81f1039e070a198d5c309c603da0e7c1cf069244242d18dd686030594a9b834f00e2201c85c8414839f0adc1b08c9512e616b418041c386622d84198800703e2070c0e78c66886f1f648989486839f312c0b2914717ca2abc1f98781039d0cc600381f106622d8c19881c316ae0bec59b433183860cc45588be7189a08940b2834d134e306a198c1c306620bec5528b7d181d0cc621b8a8a85af0e4423341c385ae070c19844678c4617ec1538dd70ca21614226c44b1ac90cc619886230d7e25845d98c190b22316c1c88d6b089a32548fd85bd0b0a12d4233444d8692442216bc1c316c2070c63386bf05ae2f945d983eb12c22abc60c844d160e1a5464a82b723f61c2c2c285a3096a1a0462d8467890614ea226c35305621ddc3be877b2aaa1db462d84358a4256f2102c6b905621a3c56141618b3a16649948907103a0c6c09781b710f605820e1c205086a0cc43118b3711be2d1c594859116b60a9c34385f30d8e163c41785850f56070a21ac20516c6237c5388b472b4e0d445ae86610d3a070416b861f0b322ca42c88c950be62d6c21a8ace840b08141988467176a306c4b486230b22113462e44678c460d841a78fd71ffa0d242fd82a7257647ea226d55f0b1d0cc635f908f07f219eca0a42c78b0a3252102c2d7058e2a0c55888a1153217cc34386c710661c0c1a786c51556187c2cc859d0bf6081440e864a858f0b5c1988c1b17ce0b1c5da433186622df45cc443796fa2f2a21ac39123290b1e34382c685af423c1fc84f508da14d4338867f0a6206e49e1898522c62392163c34d058d07c694a81f105ae31946338b6317ce17ac21a8c4d02ca0fcc226443598ce2d8c60d896712c631941ef86b3086a2ac4584834906c20ac4ae581111fae0c2c75b904f0df10b5e0f8800705ae2f946308437228e2d8488f8493189510de6318b611e5a0d3c869883920d610dc2dc85ed1766564c965443796c23064630853f1e5a25845f2834f21a620f43d587df086e2abc1b0846709ea24247e8942d06910b5e0f882d7000d12964139051223e20bc3ef912f0d3a15c421c955685af0b5c2528b5f166e140c5ab44a585ae12945f18c5f0c321a7441144a5898a129434e84dd05f62d9c60744a5988e0bec5f042d7894a2d7c59b88df038217ac5a386872a5a)))) (q (q (ReplayFast.packedGroup 6 0x3f7439b819381ae4ed208fc11f005d02ee25280ba8187030c1238fbe814700bc187802f026e3fb429a802f06ce14ac2968193209e178c051818b1f7e3e8477a8fe91d6e3f8c817820701e60f3427741938a56129429584b100a214b40dc8515086a1414201829f0696064c7f78e431fc610fc25940c381863cfa098c5af02610d9e1cd85351f7e3e8405d818d06cd047e276811e8a6b0e6c7bf40bb805e02ec7f6436786ce3f5a293d3e90595148605d8eb0826b50cc09a44f19fde146c7f1417dabb2145c7908e1102fa3b42277c13d22d1139e2738fb289db19c433b867b2911139e7d88e3d1f5a372478b44e38ba2206a253cedd095912960c6829e893b0444017448f8af2230200ac015213e2acc2878abc88e3150c30f8470886b415404f863c8287050c21a448d80a20dfc48e447f9bd63a8c0bf8f3488e308dca2f413f9c7604fa21ac13d1cd5100675286ac87eb12c402888f887e319c425643ab91aa4f121d1d02b1d96125480641ed80a20ebc0f6897087370c3c01743999a8a10e421f8e52871f038407b4353a8660d4a09fccbd0c5204fc73342619d0a181c1308e491c6610ba1bcc50504c2392447a4135ab6a04d21bac137005d0d4e09a81372b6905ae0b58f42826b564447c813502ed0cce2cb8e1a864701140218e2284c7098c187c23706910bce2cf8f38835b04dc0d681a0853f04dc91b90ca835b04dc1b094f0830f33cc680416b9d5e05fc6fd412d894e164a08fd22f09590446090811f245e04b207bc3d508fd00be94a802e81473c747e48eb681432edc2278bee805f05ac584816b01ee00640178c4d18ce4724050868908022d8c41390df17ce079c72840a181ee00640b588b5005f05ac4b4890f01ee00640b58c67239220c43a28827208a20b43b681af0a2a2d8c9b18ab1056225a460d8111035a56f40c381630396028c1b7942b091a123c492802f0a0e0304050416b82d603dc14f8b0715fe0bec573429f82d603dc00c839b29a203dc1a48fee82d703dc00c851505e62b2c07b801905e605ac28a832282d70bcc07b80190a2a2b2c07b8019035e100c179829f045a14543e48f6721b605ac0c58189266a398c7828ed71a4a1ccc8a794f91c2e0934a83833285e7534414f42998a160a6214fc0f7069200640d78f49209e3adc08883991fdd03de07b8118838f018c92a40f7a41603da020c04104864e2a07bc1c716120a7c0e380f70a2a1a441bc8b63176a2ac460d82b126c61a3c088877d0ef626744cb876d061656f40e580410d52560c62e429f838e2c2418781c7189a2d8c348887d183508f631191db054e0a7a0e3d20b038e08f41a982f3035e2b3c56e8a65044a186c37287e113362b9a1a9c23d06a50c3e15e80f685e70d441a78a60847b071c07b8515057a331407b81c7057a2b3c14c8afe838f03dc0e382f30a2a094c1f841c785e603dc11e850d061e1a4459b834f17962a2c30d81c686a70c3c07b423d81ee0bcc18781af0d220a2411e861906a6113c8308351069e29c21a9cb29173229ac0e38a82847b2cdc5f08a8b0d3a08f2187c51506f10bce90582f301ee145415e8aca85e706bc07b8959051213e47b3904f1dae04446078c1519c62d1a14fc5f7075625620f1c45b071d03de90581af03c603dc6328b63189a22d45f3895d08ae442a07bc1e301ee14545af8c492ba60a6207bc1e30a2a183407b8acf198a2bfc4ae8839225903de0f181af0a2a03dc5ab88c5166e08ce22b85250fc61f8487482f281ef078c0d787ef069e0ac43068515159603dc8878165107a20e4420894d12922f6c8358703267e0dcc14f837483c708cc1878b6318ca2f9c58481af176a116c60d81e30ede1f944218527061612d48f441e38c1e0fac3d581e32a623172187c233035e0c3c5828acf15ba18341a7845b07364182187c233035e0c3c5af8b290bda116c1a98a71166e14344cd87e120a2575caee435386a24a1a187c233035e0d3c187830d17c6143430c9060861f18340d7834f061a4184286851508ee2f2c7ae8111209e3b3a119c1af0a2a13e41878b0918ca2f9c22b8233183604447478ecb01d64a82187c1af061e2c14567834f06a60e6e2868ae686a71834830845715cd0c3e28a84f907f206bc1878b5f168e08cc08883531d1e0d2c275867f12e62cdc0dd845701d63b2a187c1af069e0d4c1878c1686a713e4088823306a50c3e18783998a1a2f2a187c7ef0c1a0d3c158949301ee20f441c884120d61c0c99f837306ea2f2c4958927053f16e42e2830f053d0e3e741852486a73a3cadb8ebc861b0c345c5845b17c50c3622b921c8513187c548423390aa047c247907e8357199c3f8410786a6041cab341858b0a1aa20c0c6930b520e6a0b0c3e509a90476624850f17c504660e1920b003102a62fd93288033070c98981c3289600646338019023a070c5f28b0709ae451c1cc401983860584a268007038604740b0801917ce2c241ad894b0d8202a463283a32a9e375c153908b282a168c9c390b11d0902a6119830c8033058408e82fb038648a40b182bf15ce47244188745122e0d6c4b9801902322f2c5ef81110c02157c760818503023b4c051836b04a100662f788310e8a20b43e086892452058c5e58485022246542e08019093a06140c0838f07ea033c05481ab269a130a0b0c1c3289604740e1800702c2) (ReplayFast.packedGroup 6 0x2b2c33795db0e15055e073811d00ed02469bf818680ef039c00a8c9500ee015c35280e71ad60e2c2ed85cb012210bc0ab80bb00da141c0be8e9c82af015c03b815907ca039c26a409180ae05641f286a501ce174c33e85410b96150c337809102d613547ca806d0ca20b9c074c21919f10246917805680ef015c35280e70ba619f42a085cb0a86005457c82eb19f20ba4328405781ce015c048914d01ce19bc03b80e90d5901de33786ab0122086c03b80630aad04fe07380e9862e0052048cc0700ae2bac04893f100ae053409f409180ae024467b8186811b19bc353821f05c245dc00e81570b96208449d8d412452023496d81ac80af19f402b81fd2242015c0738d6b0716174c2ed867b0b96150c2a2866f043601dc03180eb01d247142ab864f076a12ac003870b09fe0c346bd41fd980e19f4337867b234a07f402b80e71ad60e2c2e985db0b96150c2a2821b00ee018c8e284ff076a33c42558acb127e1bca10dc0e7255107f602b80e70cde541c355405781ce35ac33d81fd00ae028c6c38d69095a33546c78d0d092a1464608405784c2086c0e485d30cde1bb435386ab12ae015c9e785410a8645ec6a083df01ce0054003831f0a1a245c07385d30cde1c2c12e40578cde1a9c13089571a82086c07385072326015a130c21b01ce35ac1c585db0b9610bc0078506843707f4073867b023a35a49aa84ad000d07f6073867b0cfa19bc8d282af001e140208bc495022d024618b8090811b174c33786a7011a558a08ec00f22b1039e2e5851504361324073852b03f9039e33e866f0cf6047410d937f234a48bc26480e70a2a35ac1c585db0b960a04294842f0a0a4c940e1421b843604742a085430cde1a9c3558957043e055c8bd816b120d086e08e866f0a6e1aac0a186d70425050e33786ab0d4e19ec8e98261095504766c880e70ba6172c10d84c90a5614a437680bd07be072414f84f70286192c131811c8287086c073852b017a1a940a19346853f086c264821284c7050c938421b8cf614542e5866f04361a9c355821f02b6098c01781b9264a233425581c284c735ac1c580e70bb6172c296842f0cde1aac35385050426474c985826192fa155a10dc53701ce15042a1866f0d4e1aac4ab8d4122f611d402bd3cf0cde1a9c355821f10420c7402b892c8427145400c41fdab160062073c0e7099207f2073c67b01ce35a425681fd8a2a003c00c40e78a2a19ec33786a70d56087c07380e302b6003c46684ab0031039e337867d0cf6469429b80e7084a003c28241adaac60ab20bfd1fb2681039e2e985410a8619bc35385390d560f8c10f8d4101ce45ecabb870921420aba0bec66f26fe2bac355416b803a019408d41439a2a336c0bf8247196904fe33e934b04260c1209ac66d09fd047e9128f7a81a307f46d440bd8f0a3402051d2311a19026e1ea9344805f00bc04d80ed002b028c04d92a901ba00bc07180eb023e1a4411b8135001e01b4a0b80f109fe1b4c35386bb026e12b424581c71a6212c4130855d01a21bd405792950222088405e817d002904d67d7811f805e026c08f80ed899206e4076411f826a00bc051809b06164aa469880eb01ba04dc11b8349023e1afc2439417217e548c35286a3115212347f78fa11c863f8c6ff8ff108c63f7208fc5011de23f846fe8feb1f7a047c7204135805e028c04d80e325521324076c137013f12c41f884ad00a2329424f409b813600bc264809b013e028c017806d0d4647f204fc09b005e13240368fed005e026c26680a30d4613240af85010d7e121c46d809f01da043c09b87a881db00bc088809b099201b4165802f0222026c264806d0a42140446d809f01461a8c75a85070d4a4fa4214842721060b6c3298f491fc63e847ba8ff11fba13c4318854d18fd026e017809b026e0fc425881430a6e14cc076813509f61a9c32490a2826b028c017809b026e12c402881430a6e03b41ea821b012208dc14f409b814600bc0a185370a66026c02580e1026a13ec44483e30892207c23d86450d9904d604d81430a6614dc017809102d6066404b819507ea45249238953026a04fc19b416b805e04440488262827f012c1f884b1248e12b45e0850509120de420b92c51d31026e0a185330a6e145401780a3022202440d6869119d213ec44483e3026e0a3c97c84b1095a254c24492c5046e39b409f86bb0c76517c2fb86d30bfa37b404d816b064611fc6fb81fb295506b60a1802f093a04dc299853707e212c48a49247095a06944a98bc10a0a12249628423082e0cd4a2f4143805e0dd40d680910285005600a829b05450dd601781110122127425286bb0d221a9c09b84b1095a069433d848709120dd41978605258a517a252c02f026e127401781110122129c0d288c92365127614780a2835b025c1cd4091805e06b4048839b826e08dca0b839a835b06b4017439bab220fd21baccc923650a7e1a482ca81470a7c01780c301450d9e0fa9052853f00bc05186050175050e01781111e49047e692843f01060334a2c40c3899247a205dc691264201b435540a386ea00bc187849d0186028c7df8ef51d6e050c692873b0f9a3fb428a852b0a5a3fa48fc8fe28147028c061802f1ada02ea061c02f061e047c71b80a301860b2c12280e51fda0b2c1248f491dea3adc7ba93e91a2e011469282031fc6)) (q (ReplayFast.packedGroup 6 0x7f422591fb027e20bc3ef95570b0a1abc35393410d260e944878a1b069253ea09ac213146d016e14f813514be14dc28a8a35050a100c20f846f08d2109450b850f054a016a09ac4d70a6e04d412ec46d0a0904d614f85370896145409a82850806107c2378469084a09740f8811100b6143c504830f29f5016e7b3903b1c2e3b5c8c4805b11761f1a12eca2914ba1a1c2f5825d105e1f7ca6c8753139104d614f84d71e46098c5148a5d12b62862005c00b0269100600584048127002c04943fd8016148a125c00b04950fd600585bc87cb002c4d143e3801636f21efc00b1b110ed6005951a86f3002c53b4375801649b21b1c00b11590d56005866c86a7002c1b14337801623da19ac00b1d690c8e005958c863f002ca444319801620ea04ec00b01390c36005888484ef002c13b42ed80164e12174c00b275d0b86005937285bf002c96b428780160a1a16dc00b25450b3600592d88203002c08042af80161792155c00b0d010a960f88110854717acaab429f8a6e0a14148c46908de07c4017428589ae1412140c237145509ee11b8f22838f0c5c0e34263946609862818a0a84bb54b452e4259862e10049fa425786c20d4c881421b8bf24ca210bd52d251a0d52108d11f146108061a8834f136507f62f585f3140906b60d68a04839f1c44232417f8a2a05fc28241c9804e00b41fe8768838f0adc1824029805200ea0d6c85310ae278c35989b4830f059420a417fa82e00620bed44f13f905ee86b944e82af077c3fa4143801641e209fd52d251a1a1c4e8411d8d662792087c61b09b9041e30d81068177030c05d410982f6497a073c2a5050902be06385c8814704dc8244091855602ba046c13d238d008e3088022802b133400a4077808636ba036c1490c15018603c856280af1a2c5e84023869a42ea00ac3f1194900463458b80801b2e7c6018ba08017015c005800d0a5e008a006c0611ad60e2c786801100ae0054006887910c221642278d7a80c30184005923d00ad018602b801100ce002c00a85d30b961bbc3288f6f110d015e00891d3002a21ba011c011038e002a008c0610016008c91e80108047301c005801101d6008a008c01100c10036264800c8023015c008800b0cde14ac03b806d0f1e1aa2036c01100ae002c29585dd0b9601b203bc00b1a62172c00585dd00db4a4c12c40618022355202bc00b0286174c376866f002a1c2c05140118016015c91e801080af19bc02b86a900ae0044007800d011a002c29586ef2526043a02bc0110016174c2a085cb0a861e3c3288cf900ae3642006c0150ba61bb40064057801614ac99b4011a3f60242005c00b1ab500362ed867b09d601da005cd91001a003c005937f0ba6176c33d86ed09e60182007c4c900d9002e337800b001e00446a086a8801f003c337800b0d51003e006800b07ca00446b5838b0bb6172c123842f00ae003c6b5838b0bb6172c1238c3680af341400680151ad61504269805704d1018600a80a280234d1c005c00d002a15042a185450cde057c352808d01ce042429483e1002201b460987db04020474030804d110621fc43c800b1a5633844c581b11bd2336208ed3e90d4a0234087c5dd0b96095a084c00d0d4a023400a8d6b0716174c2ed85410b96192c0878109023a293c9388247085e2e446c1411d9ad634bc693410f801a1a942e985cb0c9602340af80151ad60e2c2a085430a8a19bc26484d10fb628cc938810f11a6321450840e7801a039c294806d07c2405a084c6a5011a005409f40e7823a150c2a2800d00da1f6c352808d002a35ac1c585410212091c0738d19190a293209fcd6b071615046428a428213003435285d30b96192c00a867b0cea150c2a3866f24e229544438d1905f20844a1b81570182042208ec00d0ba600542ed867b09921bb427980a39e46365a006cc0725320032046cd6b071619ec33a85410cde085c16f8e68801b364400680a3023a19bc3538d410119028e9aa800d002a35ac1c582cd143d00360068c0680ef3c8c6c7400d801a00546b585410a8619bc353895700ee45ec0a8846d12a627f45178391143501de00a85410a8619bc3538957043e45ec48391d310dd015e43f886907222162006c66f0d5605fc02b851500ee04fc00a8d6b1aa63544653800d1995015e7bb85d30a82172c2a1817d1ad2028c122865100ae45ea051c0770a2a19f417680a282fb145468a8d6b09b2362a0abc2f5052104fe6b583c7079235e2073c675009e09ec17c88f0811b0c6418b882080ef19bc355807701ce025436b82470119039e8fd80770a2a090c051c0151ad600e41c585411b160b3468a8d2719b60f240a289d110ce288455f81cd0e1901de8fd866f0d564d0403b4091921a480203bc015001e35ac1c585d30a82150c1a4910107be0b3468a8d4714462884513836b1805015e1de80151ad60e2c6c582cd19b61304675401580ee039c00a914d0b96015c07380771ada174c3378651027e1aa4ab18de6802b005403b923d00ad005603b805701ce35b42e9867d0a82172c2a1866f0ca2005409f81cf0d5101de02b80a302ae02440ab807701ce04746aa415780ae028c0ac807707c2039c05ec06d09a9028e03b80a3017a2bc49f48d548147015c073807707c201b40ab9017014619f412682eb005d055e02b80e700da174c0ab81c90dda) (q (ReplayFast.packedGroup 6 0xb1418442d19e460b447438a191482294c1bb89f685a30d447ff425b82ea1abc1858c9521b60d24353825b016a072c1a682d113a50b86027805105c10b1e295846d0436132474d84f50c424f4428a82c700be013c00c82e191063c8c1db42c789924f4415dc515056b006451a40778106010c067803300ee0742152c4c90a650a4602d8532823f047c6924263809a3daa130c34d1c01028e051826d1695028e051858504c2325457a40a384c22bd415b83170146538400340a384c22bd418b8263185a1c14618834f05220a944cf8f1b101a198c835838d1822028c54e42a584c630b41308af505362a741a380a30032287a148cc3104c22bd418b8263185a0a4414d8a9d053f0d8442e429184c22bd415b82e70396098c616834f0e0a267c78d880f0cae1f742aa917318510a3e1a98f528503325490191fb0b5a4732131d40104c6098457a870512262a741a787671856300c97b426384c22bd461785f72642098c003427f86aa001a130c2c904c109b611b800684c7003c8fd4261805e287a12ec62703e615fc2c18307043e0f643f4815b119a03741454257890e30e482a4131826200620fec2c9005d061612e89fd005e0614a258b28830b27f401781fd030a0d8494581df03e62ebc16387f483fb0d2c1a781fc830b0c8412b8a83030a2ec49918289252a2ebc5da869d068e0fb456e418584ba0a6c3488261175606142f393210daa13dc5cc834713fa2ea443e8adc84c3184414d834d044a16520c2c6910c220d3411287870dca0dc4405830b030a418a12bcb2915062ecc12b8bad0bde244c12ed2951769095e5d98b2915062404349825d04ae0a6c5d88c8311de2b745da83ed0d3a0ad45d7425784ba0d3412b425d8b0a168c5d893b1101a096683586ff13260e3212bc225252a2ed448985eb19062ec412b88dd15b9095e30d877d226242d442090f904da326c5d741fda1ce2ca20b0c2b723f632544b9816082eb05d44e381fd104e19520fec9b3252a272408889bf20a2411498195a082eb05d44de81fd06aa26ea0fec9b102ea26f435f9295139226cc3488111137e0d3c15889bb090e0aac16188a90c0a07f40b183252262210412b9303221d095e35f929513921824309809d1386242c85f41fd82ea26f4424892882eb26cc94a89c9069e04444df80170fae04444df89b929aa26da088c515137605d44de8355022105d64dd81fd02ea272482e851513664b8ca9b834f0222170c34a869d056e04dc4e184c904b105d682e9075138a17ac0ba41fd8cc607f44dc905d0aa626da0fed295139105d682e89b9252a272448c89b6822326fc08894191379044620981750692135c08889c90de20d2c0fe85051fd904464dc84d71366104c1a781fd026e044426493f50a0a4e5c7ec41fda0ba26cc4d886831072503c4de9295139256544db40a18142116c22b8b8c835b0fd4017417d805e070c15b9052826300bc36e81c2815308bc2b7405f8d8602a402d84c904264a5402f890f146628dc130828080bf1b0c054805b0992084c94a84d309a2017c519817d035a286c1318687026227aa0bec3611e4609fa02fc6c30152016c2648213252a14a425a85150d7e13d41a98a3300be05f40d6c88d04ad05f696f88330e0620b43e0882f0fbe42d40d681fd143605f43438b6e82fb18340be8eb71fc63d244dd845d08b205041a8829b04e24ec40e8820b06e105f636183491e2232542c2817d04b9017e1b0805e84ff3d9c7ff836b1da63ee202fc27f140e286430784511ff6017c7ae427f93d20d3c7fd89fd08a2282a12bc9c913ee224435940a984ae016c29480a884af016c26884d304d21b0c02d84c9042641d429486530d4a095c13f890f0a09095e27a825684ff016c29484d109a6194c13f86a50ca6138c0de86c305c217ec1478f7f06920aec460928a851f3dfc1a482bb056e2304825830503361e5a12bcf231ec105fe359804308cd04c6a96882d0f820e0c3309491129a1acc552405b82fe016c27b828f04ae04c4515425780b60a3c2fb84f70d7614540178695264e070c29b847508e60adc09b8257096237e4238859d033e241c012831520a50a3e0bf805b09ee085c51e920b13d61a4435591fb06162754972841305aa28aa0bfd295042e016c27d84f7053e0a3c0bf8691051204c46608a1b090a27a47b9834f052227e49068a02852326b4517417f940e28a434881311e4605fa147c291053e085c02d84fb09ee1aec34891fb0d4e1aac185831b054a0c3cacb9089026e1124245848927ea0384962828f0c0a0ed2187c9d314661a3c24289e925ca0d3c158841305b3170caeb869d14610a9651289fb13ce0fbc2f6810f08260b5450d429180b613ec10b8a070d2247ec14886a70b2e16a44af8a3682630a24acb888908e604c46fc429fa416016a148c3ef0d4e16145148cc314a60e442268536842f47ec01741f18d2e0ad20bfcf73135a294a09ac5270491016e94a805b026a05fc51f9419146905fe29b802f02fe11bc23481f0826b14dc09a847308ea085c8fd88e9121e1abc1a486491efd097650489f90b1e284210bc53704ba04d602d8537026a13d4234846f089607c41488a3d148217ac10b882f0fbe555c2c288e90d5d04d688d8134850b0d54017413f8d2a1aac16c8334826b016c28a813509ea006451541358a6e084c09a85051466) (ReplayFast.packedGroup 6 0xb840cc8e3d08864e3439087351172344c1098fb485c306a416fc26906162342168c2690616038c0cb88d0858f066c468403980723eda0f2d2ad1f6900e67d8804904d207dc01c8df30066079479e80e31dda04f41638fb320160f0488c82930e6e3c5c07c88c2858f09a40f28f3d01c63bb401c8df308063ec418581f700f201f4004841f1f5a0efc1bd82931e2e03e446187330eb225141c982c72b0a04841648e2c858f4ab4a7a85af0d510a4e13480e31dda04f40fb818b1c7a3ee406384e108860a4a0f2c0391be6100c7d8804904d20c2c0fb8079001206a40a380cf03ca3ecc20f8fad077e20dc2cd8f1724de561495681eb801e3dfa0f2c0cf00663ec402483c103ca50ec0dfc51b1f7100e62018fb1009209a40fb8425084e3ecc7d683c700720b4479e814701ae06fc16386fd1ee235643878219041a114c7c58f9904be07aa168cfb106f609a40718eed027a0794163902f031634d478b41e59f6210e47dc41bf9f620dec01c83c7009209a40fb807900ea01f40a380d70ae61bf43ac870f072a3eec6738f8b037e0b1c6ac845304be0792163c049078e00e40fb86fd0f324e4a0f2c1f703c909a67cf807500ce01f447442478012108204acf3d04a208ec04a8fa084433bb47538ea883d305241e8851903a1072600790168303002499b414f86a63aa208bc00903020882077cea9077a0f841ed83d51f6a3eb4ac28fb1028a0dec22183a90f361ca408a81fd022d038e004818f1c7a053c0dd80fb1d52062478b80f51f72002407180eb1be608847d980ef2b92135c7db840309fd03ee07d92c881df063c71e902f011210fc3a080b88127053475440099f6e002477680931f6a14ac294814d1f663aa40e488d7032a38f426480ee8393024c7da852b1e7a0024776814d1d5205042948fb301ae3ee428a81b50e921d3c3cc879f0392131c2548fb108724e4c9dd9377095e3eb20e4c0091dda024c7da852b0a523ecc0a68ea901de38f40cd819511ae145479e80d7028206d43a5914f03923ee43788f22839314a47d9852b1e7a0024776804d0392126c27a94570af903be79e8fb900123bb428a803d1e2e065c077810183860064800802e81df00247768197048e234201ec14102f200f2049c0091dda013425a805b03123c5c0048eed009a12d402d852d1f663ee428a818f1c7a40bc21f808901721c848af80931d5205148fc409383d2002628a812300123edc0498fb30a52040402d804b04c603ba080c0091f6e024c7d9852900b6098c43740938202024c0048fb702d6016a080c101012505be49c8fb0820348bc34a8d4902024d62049c0091e7a035c09d85151d52024c12881058b4206d2049cea900123cf406b851504d23ed49d280931e2d03be7d080ef0385024e0048fb71f723cf406b844b0276048c28a8d491a4a1cdc39d87310f3e1c8c3c18749036a3e8415d8fb107ae024c71e843f27ee144c288835109ae3e9c082832f005e070c34a840081274e1c06d824d235a0664017841d01264234a7f862702dd0aee6d182bb26ed09a6004844b131900267db852b1f6a002478b80f90a2a09a454a8fb2858b0554090869505bd0aee71e8403270d0ad67d882a9a72e3eb212dd40b1d5100267db940b1d5200247d682691f6614ac7dc8fb5079a062c71e902f0e3634947d88737272e1e7c20193d280130e2ca0580092b0a14ac7db4009831609a47d982a904b60f1c28a8e3d205e11843dc87b50f2a1c741c9800901710aa60c58e3d087e3ee212dc4030812096a134c52d1f6d096ea8c8df28497035c0648fb30fa238f2123c2f705f206547d38f8b1c7a0a2c13581748437003c2e64213a6fe3aa20f4c14d1dd9069e0ff82f51f1501ee03d8181a68a3eda06fc21f119900ee811803b0b5a16bc2cc84c912e214dc40f890680771324131401f830216b42d785a308da4f4400f803b12e2565c109884f00be28d201dc051009a4f449fa80de803f007c236853700764f4426480df842621ba01dc18108da007c2d784930a6e1a7c07295770b4606f4352803b287a1d841fa814307023dfa01dd3d108da007c29b84c900be0aea00fc1810b5a16bc4b8803b2aee06042d1846d0042007c295939f2879007e028801d0036007c010804d08da00ec27180e30302168c9e891fb034e154435080df09ea20249fa83490922050a06fc18100ca00ecabb80e308da037ca1e403b830216b42d785a308da086c2fc93d10a2a07a4470804d0042007c027824709921a94295939f19de00ec83a917108560d2c15f83e902fa222c44988731e46415c43442478302190423681bd04960de429841e9830216b42d7869f0d4225c40d3c04d009e17d20c0c46d0bf254f42e78181086210ac0d3806900420e8412286930975069ea9e846d0b9e060421880e5055223942984181858e1abc0c0806502b6016a0c0c2c71cbe4f4428a82b52a7a0b1c23686af09ea17e432586230bb2173c310821b27a2100c0de85150a6e084c79182e104d20ef40c081a707ce096c21394372676325417c936103d2091c01f8e5b1c1e408405742479c4a371477e839f1dfd07a67638dbf1d9a0e7c70f41a79e463a541dd935d085e00ac1c282470236430c0ba86af28d2069c0c88fdb1d663bcc0f48fe6834f069c1ba80b5069a3f4a12dc18105c205d41f38427072e096c0c4818d05a2))))) (q (q (q (ReplayFast.packedGroup 6 0x234428c851b02a23ed43e88fb2808700c479e8141021600f471e8fb9032a3c5c3a5874d0e52457c7fa80431f6a561428c8fb70b8e3ec49cb8403084e1c546f94043807a38f40188f3d1f72066c013800902a61f447d9851b0436001a01ec0311e7a00f478b80ab00863bb40cb85cc80873ee405580311e7a00f478b807f1f6e4dfc7548141008603240598123034a026c2d086a5036a3eec28d8fb320b63ec49348fad0796069c75340ab80fe003c7dc8009000e00f478b807f00623cf47db80430a363ecc9f48df3015e110c2868fb1146e46a474d409b80623dfa03fc07f1f71026620f84fe80ff00c479e8fb50292010c28c8f890e9a457c8fc80311e7a010c7da81490a323e243a5914f007a3c5c7db80c91f664fa46af8df2808700f478b80431dda3ee40188f3d1f6e00240a6825127d23ecc28d8075826e001a021c0431f3e01d47da80ab005d01d601e8f1700623cf47db80431f3e02549f4807b1f65010e0188f3d027600bc7db803d1e2e0324021807526fe3ed403d8fb31f420b947b88d3d00fe1cdc094407fa5064c541e18fad24d23ec203dc13b0a3a0f3403bc12922da130a03ac03d1e2e00c479e813b1f6e3aa412880351a4a4fa47d087371f6601d41268d3c80eb010c3ad80f701fa0ad201ec031007a058c059819e807b053403d8eed1d5203d40188f3d0282058c46b80750192002403b924100fe1c7417b87491f723dfc0da803d0a323ecc7da80ef02a602f203bc0311e7a3aa40a0816311ae01ec77680c9001201dc0da8fb9007a110c28c8fb31f623ed41ea81530f8901fe0188fa711a209ac17c8f8a80ef00c4754874b229e3cf40048fb9007a110c7d98fb11f6e026c03b407b80623cf403d87490e6242da03dcea901ea00c479e814102c6235c03a8089019206d403d87210e7e02e40b3816900fe1ccc3948ff505c65252041d13d26c501fe01890b71e7901ee0188f3d0e6a42da03ac0311e7a225c390873500ea026203cc24d00ef35f46f9407580ea00c403b82f911a101de17f8075816601d41b0828a80eb3e2c0188f3d112e1c843ae81f91ee205d40b180311e7a00bc79982e51f4100c60188fb8809300bc0ba4039805e2972018c0e31dda009c0188fb502ba012478b80f9007238f402580dd0fa224e403f8fb31f620f747d693c10f461cec0954039816601240188fb500720f841ee83d709cd00e60718eed00923c5c07c80311f6a05740138d49007201fc91e80c51f6610fc92087210e6a0494692813d1d523e7c17492c8807301240718eed1e2e03e4004805100c63ec422180750e6e00e49548f9e80eb1c8c3ce938d26d622646f98fb3048e3eb2024c25b031638f40248fb3087e40bc0188fb501c63bb4013813901e6368c7d8805107ae1cbc6f99249271901260c68fa7031638f40188fb502ba009c07583e11272393c03f8f8b051609ac86388a08063038c776800900923c5c0c5818d1c7a00c40aa815b1d52349437d87331f66453c03a807b1be501d60048083018e162420180a7214e00ba018c0491e2e502c018404981c63bb40248fb301c63bb407c940d0e661ca40758163096a00240dd8d67229a045c754927b1f6e561420f85888093145c68e4031831a3e9c0c58e3d01c63bb425a80271d5203cc37d8fb301d603bc03f8e4f04c63e2c145826b1141009e004807500f206ec16f80491d5209a40188fb50296009c78b818d032e066479e8eed1f723edc71e851901921bec6898fb30e624fa43a482510369012601390af1e2d00c603c8075001206ec134830b03d600249564027809201dc0138031084a3eda018cfb3006201f60df8fb2806300c471e8269028e009c0b18009000e4bec03e8fb71fee00ba03ec0890ee23ee2018c077004e01f4018845280fb10747db4031806209a4185807d1a920b6c1438627092e0ee207bc425084e3ecc0c98fac80ef009c2018269061637cc03b81811e7a11ac38b873511a2066c04cd0b71dd901de0248e3d05fa37cc013840302c600c413481f700ea01f400481471d7e042438a859b08aa3ecc07b85f90bc20ee497d907521223ee2013c03104d201d403e8009013238f40c084791e7a051c0b181f700ea01f47d9814f004e3cf46f9823b00ed009e7d98f3d028e022405880270766079477684a91f723ed42d3936d22c2130a0f2c0c901f225ec39b92831bb23e820a7c3c70551026603c8075001202640dd8f3c813300c400486eb1f6609a40fb807900ea019c0df938702c63afc0a380090dd637cc80580331f661c540da887708121d340e888a71f5a11647dd80990b4a291a018c0310093060479e403981c6230c776403184263c5c01c8fb104d20c2c0fb807500fa06a40f28df31d7e0a4c71e80311f660f0493e82c71dd900c603e806700ea01e40fb82691f6200e41098f1703ca37cc75f82931c7a033c0198049001212047dc81e91f7608642d28f7100620f0c1df8fb529be3eb2018c0cf0066051c6a481d1223214643968fb50062053a0f4c2690352012418581f71a920f140f48fb511a20d4c0cd82208527051c004829308f23eca149c3c100ed07967db8293042601d4033807d00124d1421a8fb3000e14740f242938072002427f421385a200e47d8807524ca37cc1098f3d05260f0c1df83c51f6a3eb47dd85ab29bd084e6f98fb9019e00cc776826903ee) (ReplayFast.packedGroup 6 0x30820abc151184a0064611816b16924a343748af3183e0d3c0ab40198076145400c815182be05420bbc347005d057e1a3815e82a305dc0b58b490d860604613815b15e6064c2f78151183d060683a8180832706040b58b49069e244c54d82a704524b8460f8c0328e230820c0c16b1692308c2f5816f184e244c54d815b15e60c5c14f41779f5e30920b7c16b169224bc4998c230d6644ac54d416ba1ca28741a0802e8033006450e41698d1217cc87a415b8592057a0abcc8303b625dc2c28157184105460a88515029d05460a88a9b02b60c840e18a1c82b70d8415b813721fa48240ef834f1842516c3fa4151984a244c2f585f302a2308c00f8b9a82a330942f7815b183d053e0518501143a053c5a4833d0682439c0c6913e829f05444139051208a053a0adc15b02bf00bc50e415b82a2209c82290510d362d240a7c14f2b41054661286e9183e472496f8af318ea308a0a7c0a30a1a2f320a5c585251205d20a1c6e9144104f61588106826b1434371883f0e02115c2929547029220e4835883d0fbe1ec4158933f03664de42e28227013655b43d98445016e0a7477540938292484200dc01b012501f600d807c8257006c12e41298036095a08bc01b052102a600d80a880bf006c02f405b8036016a085c01b1a3d042600d82f28207006c1d540fd803608e205fc01b017d03e600d831c81ef006c40c40ef80363e52071c01b0e5d038600d878e80d7006c03540db803630e2068c01b066d02f600d89248163006c48f40958036247203cc01b120901a600d84be80cf006c90340658036205a031c01b11e9014600d8386809f006c474404d80362392025c01b11b100c600d87e8804304d47f6401b803600c4017401d8d3a239a00dc0bd11160194031804f037600740c68d0910e6019c8c2887f00a2006c010804b009a01a4434816b07421a2c03c844b012a02c442c83ef0722015480a8ef91d86381c726879120090256027806300ca02f444593d1037501e60338051009602544304067809e018c03281bb00a2013429584b110dd013e00e836102ea0d9444980d110a202f44458051009e221c2fb8937110614fc34e886f017a222c348801d06961aec032806300ce01a405d831705da21a403c837c809f0344428801d06c205d411283651126186c1a58051009e012c026829b0f0e0dc4185810310dd03461ab801c8063013c02681c6803b034405e888b00ca018c00e801b286606ec996817709ee036c443958b0062328c42440db817a222c0328063286606ec00e80d100364cb4198817681a302f444586910af6050a05ec0db02c60384428817310e6034444385eb017a224c430850f0ec621a2070c0d1110e17ac05e889300ca018c0338069122641a41e9884881b702f444980d1110e18342f5806500c6013c025804d00ce01a4a238851069e244c42483611e820f4c145830b11d9034606d81a910c2013c02680d1110603844288357057e0c22070c0bd11261a7430c804f069e434441c88410d061c0c4268373056e0c2c829886e81b702f4449804b009a067ca19816301a20d5c1b0888310a205d434e8b3e81a30144027861f0b0502f605e9075110d02f6018912b109100c6316806300ce097c14d80308173244c0ba40af8be655cc36740ab9f0a17fc1ac409b8c1e556a04bc50920cd02561cc88e281271a5448282aa80ff181c11582ae80fb181c157822f10e101e6241820480db183c1f58451088d011e2f686110536078a021c7df29b205d201ec007252a292c0218a47008e3344002803d137e04dc00a8752808f3ebc002941680871a449918289001e1a9c2d6895e807b1a441a8803d148e4c8c144800f148a1a9c2c29239074e43ea01ec605241647ac05d89ed13ae0c2c9724033a64617dc2d18f730abe072483b4031855a0022013c04722f100260048d4900623cf401e8e3d00863bb4022813b004e3ed403c8df30066033c03e8fb300fe3c5c04b8fb71f72146404986eb071e4f8c2118417083e188c7d682af07920a0c03684c3012a1f2c06891188127009c7da80431f7200c479e8519001212c4003407f80623cf403c8df3004e3ed40218eed056614647dc407d804e3ed40188f3d008601ec7764079807a38f49c380790e761f3439b80271f6a00c479e80431dda04ec0228fb71f7203dc28c805d098501e60188f3d00863bb409d8128804f00c479e807f00fa00c401e8e3d004e1f440ac815f1f3e2344754803d1c7a00c40cc8f1711ae010c77680311e7a349492e8733059e453c7d080791ee101fe0218eed007a38f4013807f1f661f440ac815f1d52024c692402581c21bac1c785f90049024e7548f9f007a38f40188f3d0e621d2404980cf1be6023c6568fb68127010c776803d1c7a00c479e836924ce3e9c0cc8f1680ff00c479e80431dda04ec01e8e3d004e035c03f8ea91f72024c0cc8fa706d23e7c0af8d250e6e1cc43cf8749036a094406d82bb02dd024e0218eed00fe00c479e80d71e2e235c699407f9f720cac0ac80311e7a010c776807f056637ca03fc0431dda00f471e80311e7a009c06d8da112720f747d88fad27824ae485b404381263ee40188f3d0012042c02180d7019e3ecc6f9824700fe3ed4ac28519014501fe0188f3d004e054c1254043808600f471e81951e2e00c479e817902823ee40cd8027036a)) (q (ReplayFast.packedGroup 6 0xdc2a581cd0a9a015c86f8b2d28c202f424283ef0d1a224452f90f7105e20b43d587c10816485c04a8499079e145c06993ac817b02a402a805721be5184596858509ae28dc444909080af411486f8ba7140e19942e294be802300442e280bd21be015c5d394bf140d015e05e80110b8a16e4054868d00e6437c242839100ae226c8eb889d28c2053c3f987ad0f86102c04a80d3027e47e205ec0a90fd602f48eb80728023004424280728023004405487eb017a475c5149443227a199205ec76b05622e9cade8a06802302a48228665140e02a4822866500aa14f435b83ef0be22004514839100ae475c44e882900221fcc1e887ad0816034c317843d039d01560398055016700bc5034055890a02a434683ef0722228c30e8f510a7601543f587f3079a145c86f87c32892025469480852756034c38c80a4815300bc4f04095890a0e442508145093101fe0178a2480e700bc514404994de01cc53d8049104e47b2024c04914e201fc1aa8a7280ff437c537929514fa54145364073809201cc53c8a710bee0c5c05d4073809201cc539835514e101ce0398a75252a29f42858175035e08cc53640738a2a01cc264821702e901ce0e18174802b00546fc4023a7a20016009862d004641cc0ab803d00fe42447d780051ace25147ff903508ae0bc2002c1570026008c839809506a205d401e862d00fe42448f5896b00e60014aeb8211107243a41a780b280e73d9c6548073083e04848c4834f13cd025601181570c5a01fc8488ffe80ff47ac30286bb09f20fe40ad8755283e01fc0b88095016207ba011d1eb005e18b48f586050d76008c27c86db06c201fe1fc9425283e02f40b680a900fe18aca10824d03aa10cc9af884a8047004c8f5920b069600f48489493107243a483580b30046057c1b0817480471834086886313a2282401181350cc2419a086c4850fe2136c4e785c5267d02ce4f589e50fe2279a009c157146e28a49e8803d0d2228640b58a5900264a140d189e113ee54740598a4105c62722059c2b10a7e286401e84570c1e547409b83611482424424283f329aa06ac3ea90df0f621f7c3f08447088a1494059856b035206741c4816306d62592009c16b145228649e8803d08ae1a44307888d0c0a13e4520909107e6535400987d50fa61f6486f84b5097212dc3d887df0eda44c43f08447088a149406483a70352128c09b82370cfe122c4fb816f068e278405d86a70d1e0ac49b1830b0b0a05d4169838906c204341b5829d22d23bda0b7c23713ee04dc059816f13c24d8c0ba856506c20674a348dfe82df1aec09483ad062e0ff41b0836682d728a450c93d1007a115c307896b09f2290484886b707e6535400987d50fb212d43d89131088a0e9c82184a3046e2724244848b13ee08949b180a90cb22784529834725f9008e01189d082bf27543bb89ea82b7549c36c4157a3d600ba0a7c68b0ab2126209fcf310f8d04a618981d70ebd043e2b28f4a80471ddc4f3400d827e4a545d3812915020d44006829b029e2e94306862d00460604112863527e6043c5cf8597174243e43fa883903be25dc835933f15b504a60a78ba5001a4a545d3862d02be04a42dc93f3173e08a40ab8b27069e043c2cb8ba121f220e4835933f02b62b6a0afc14f174a003494a8ba7030205aa094c15f1072053c5d2800d252a2e9c0ab8b27069e008caab81290146115c5c44157829e055c5d2415f829e2e940af816b964e055e32f815682bf003494a8ba70c1a0d3c87c845f1741053e94a8ba702be04fe59382371731036e24380db04c900365d1907502d604fc5408ba7029e2e8430b869d06a22e9486888390dfe061c56d815f164e1a6c006414f82de2e8a09fcb991746055c01d813f174a063400c8193164e053c8958ba683272e8c01d813f174a028c186848303260d745d3419382d62e8434e881321d62e220c6c03b027e2e9434a9075066a2e9c15c815f164d04fe2fb9323001e04fc34c4187a3922e920b5cba302d641d45d3416b830a05ac11b8b2682d70a245d2815f869e061c41c90f9174206345d1815f02d62e7a0c6c34f030e20e487c8ba1101a008c30685eb2762200c25e8a80830f0d3c37f86830dd22b6c5cf8c7525be2e8a0c0c60d069e203440586ff20a24344a498657030204a4a968ba4825318140944181814614345c44129a0d643a4ac584f713f6061c00c410f8d22043c5e08b98821f2e640518023069e27ec0d7802f250a0d1c27f8fd51e8e063409440238b0a008c5d0810f1746161c5cf8c8302ad043e011815f021e2e940b7d323068e055a087c34f0019008e0118b9f021e2e8c144816b1749043e0118b9f0bd216140b7810f192a2b6a087c29b0c1a0ac40878261020e11045c440238b0a057c5d18181174a45149cb92890b022a040ef80230eca41ac9b18c8315b506060af8ba30bd6244c0b7d289150105ae2f789130ece2a020afc15f10720d3c87c93ff1741057e1a7815f174a1a0c63a8ada82bf055c0f88ba1069e43e441c906b069e1aec34a83471906470442383df044619aa0adc347108d055e01789fa82a304dca42414f80320c0417d8a088033054400c8157184e056c0a78af282af41d40a8816f1849006600c9295184d00660a88c250032308c2f5816b169218344898a9b02ae20bc41387df20a20d3c87c82292982) (q (ReplayFast.packedGroup 6 0x20f405bc7ab0f62043c208408b82ea1b0c05283eb0c1e17b444680b90f4a1eac3d690df208a1ebc3f288151e964c1c2928633013603240d8820906d64a3c1148721112e02dc26f808b14820c9c4fb835b068a0cea05cc5ed27ae030405c8a52818317b49eb838b07d6104436180a50c1e45142c2956d10161ebc0874047a52a1b0c052862d080600dc302808707d6183c05585ed04be1d5c023880d10161e9c82887af27ae01b47a5838b0172294ca6d8333130e3ab47cb8d7f04ce51ca05cc391145100de23b8e8b006d021e04380b3a52a2862043c0ab0bda1834036883d0fbe021c0598a12810f02ac2f6860d010e285c036883d0fbe18cc2c28639052e53640ba87ab0c0a1a448628a1121060e2c05c834513ca0d3c0438a17015601b441e87ab0bda1f7ca6c81750c1a18e414b86330b0a1a4430290c51422420c1c580b9068a279464189cf107241ac99f85c51a5902e6302840d23bd021e94a8087143102ae22880b9143202ac42f885b22564c4c08e8174817b01cc94640b988a2021c055c451142e4a5450c80ab23d6273a055c40308a2285c598806d1072482c83589e526c605d416a8054810f01cc87b8a0880e7209c37f9051009d01b60368073069e08dc043407380e605d409b80ab06c204ac9448307034256d4352839a80e7013c83590a90cc60e34039806d06a202e44f24073846e01b602786ff00aa01b490589d3251a28d2027c0730c1a0154043834f221e013c40686df015602cc2f685eb017a143405294192b2a27fc0118a3e817b27e40118a16816718cca6c814a815743e4306910f1426565428680b2810f279405c834b06a205d411480b1010e143c05540b18c4e07cc8218151052a0ec406080b0817318348879595015714344f5941913d9013e3b2807300aa013c04380ab21f2284caca8457016728eca0c8a4481570d3c37089e5165e115c22889eb13da503c4f14087a926447c9b3404f889615a405580b323ee524c0ba834b010e167c0738137009e0c1a059c4d70dbe424409b84c92b2e4fd484481b903da0ebc33f804f20a502ae225860d015627ac506834f08ae443c51c843f026e565c2648467096206dc0dc81ed02ea0424a9f40ab815647dca498175069604dc3d09416815702ac22b8451087e50644f68a0108ce52bc0ba40ab93ca0d544e79419141e2cc428d94af0fde05d2039c80d0c1a1b7ca688357046e08b48398073146a0cfc2f5912502ea3c8c8fb40a9911200f2052c03d1491021e94493668107348c944904302a20e14a08401194a600445204057844a05d202ac0950083015451989e90082015c51a8055146627a41a7801f145a01bc515831902ea186c11286e5104e47b450d4057946a0614041817500ae28bc34285f300aa28cc4f4834f0d8a1d9c51840838be6244c4f440578be627a405c8055146627a402b834f299e28c434e816918ea274a02bc0551466184ca678a3080ab015c0ba8055146a18b40438a0a80af015c4e989e9069e001451682b1010628d407884f71456286c242868f05b1020e1a7860d0bd61a243628683100628c440684bc808347ac50586df13a6020c0ba86232646010411e91db145e06141f4868d05ae286a043c087012b4a5451b40878dbe0d4412f8a3305360024011818528f617b486084511b02202c7fd951f06ae27a2041ca37027a14347918331145901ce36f86e3215205d4a598f2280db512c02bd1eb146a01562f589e9122605d4114834f0c1a286c343949b0d8a20bc51887df2981001602b88390dfe20f40368175000a28d42f5805480db01b44f4835720e601b44f4835700ae20e437f8a35251a439c4e9406d90d621b403686b3146901b602b883d0fbe183436f829b2ab2008c0c2405780da080403680570422575c9449043146a282c2c283a70bd643b40558a2b295e061202bc6df0a2a015a036d4930a1a282a02bcd3929a20d3c4f440058dbe145402b80050309015e3ef860d0bda08a4a6086050fbe116c2f687b10f56097c3068a31218a28bc34b8a0b0a1a0fac0368565081d01563678a1a8073116c2f6860d0fc2202c413851f0a4a18e431990f707a2052406a8209242100de296805a802300bc03980110072015c02a8037104e020c3748a5e810727dc4f0823d143205d404187f0806f01cc0088039003e00da02bc0110072135c00f909080ab135c017827b005e015452f85ef00e615246618a5f090a4c6450c405587fe00e60398057015200e404380a500a9021e04a8086814b00bc946882721be28640f39454812b00449e880050071021e0178a5e80af00bc03985491986004452e85e90046297c363882f132e1f7c02b8087284e072c3038a5f0bd22234190826f06920444114825514320a5ca4640878a920c8452e8a5f111a16142c38a59069209bc7f6811100be465c295904f198e53ea02bc01114ba008c52f854900e6330c2f486c7104e00de86f8a4b29aa2862008c073002200dc02ac02f13ed00de059839107de02a411680550faa1f4c3eb87c11062021c8da803714bd015611694c9016500de1a286052889004602a80a90022153402b87bf006e2e9c5038087890a34a201bc0570f7e1e9402a80110a9a02a40e6854b006e0ac434683ef00e6121490b8d29012a126420580d307a22244383914f1ae2029404393bc80af01cc05480550022) (ReplayFast.packedGroup 6 0x32428a80011dea3adc07981390872368c0928e430e6e4e1c3cf93a88013000c01882cb006a0f5c004824501ca01a40708f74801300d40188f49001217347bf81fb05ea3e3a01ac027006a01147f185291fd9011601380311e92032428a80011dea000c75b813907820f1c7ef8fdd06fe0414018800305964dc47f6403580623d2406480011dea000c7538eb680630434013c02700023bd40018eb700620f741eb8fdf1a4a3f747f187370f3a4f047f74031804e3f8c0008ef500063adc0798139006a011403281250e721cdc3ba80311f7e012c0468f8f014a002406c820722320f047ef933700cd00c60008ef500063adc09c8035008a00c435280091fe203641e7856680970b240008ef500063adc09c8035008a3efc139804b001203641039119276a0f3c7ee808b1fe1019603a8f1d004e3f8c7a480d700023bd40018eb701e604e403282cb1fde036c003802f024a1a54267873701de1e7c0048f7f0b9a1a940cc8ff11c860f3c318843f08c901960138fe300ca3d2203acf4900063adc0bc80271fc6019601e851b1fdd009e013923d1e91009e1f0806500ea3c740008ef51fda4d140138dfe80eb3c740018eb701123fb2032c00300ca48f40104065a7ca3d24032807700ea37fa03bc40300023bd40018eb701e604e40928733229e357406793bf014e390c0408fed082e108c9f1819904ee1732032c065219901d69f48fec80cb1a447d1932321663a2a001c0031aba0b12013d0b70e66453c09d808508d6495c20184d709fd000e7a48d5d1fde000c28c83531fd1000e071811700023fa477a8f490276001c2588fed00063f8c9348fdd079201da001c0011dea01ec7f44001826e021c7a48fef0002146c28c8fe31fda3fa40a980a8800304dc00380751fd203740a9813701aa021c7a480c307ae000435292610d3e01947df8fdd1fc6051c1b683c70cf23e8420480ef1bfd000603a8fe9010e3d2406480c307ae03740a98ff1192a02e44028eb7006a05040da874b0e9a453c39480f106fe3f741e58fed03a2009c294800100060bf47c78fe3272a044c17c8dff04e608346d040f1826e4e22061c0751fd23f7c07a8fe31fbe0f0406140b9841607fc05c40c3810e3d2406480dd02a6134407886a50d3e3efc0a3836d036a3e843a4821d01de1c740618dfe81e3021c7a48c95100a3adc0a081b501e21d3207ac0871e92032403a8fe900ca3fc41e280f502823adc64a880480cb054c04380651e9103d603a8fe901ba021c7a481b50e9a054c0438f4901e2019635280651ef903c67f88c95100a3adc01a8d1b004e02e206ec137010e03740cb810080eb021c25a811700e9030e06a80c28193033c0648dfe81ab04dc078808701ea03547f640f5810e03c47f78d5d1fc614dc21c843f1fbe390c9c4819b070a3f5c08486f881e304dc0038137029a021c7a48fef0a3614347f18021012902e605c8fbe810f04dc0434089a68a3f22043c1891e3a03c47f48fef031e064472180fb1d6e3fb4043810f1fc603ac08880891f9200bc212869523fa141a044ceb701ea3fa40a28089022a1c9c39e816706420152088d4fb07b6107c23c410f8a2e001a043cfed0a5a145478e8eb701ea3fa47218fe3079a033421f92410dee1c84392872b0f7a1194087802f010d043e16483390386177a078c0f1021b14ac7f641098d460dd2078c1370266062407892c91d6d03c69498f1d220a3f2402a40e787ae1352071cd5d06a5027e7f6805b013d03861018fbe81bb053412440d58a52016a064cd5d01ae03540648fe31f42390c9c38607083209dc22940db8a363fb49f48fe280cf0f5c68584a91dea05747f78d5d00ce24e46ff80eb01ba3f8c721843f271a1c8439a8d2506a63ada061d38d1c85030621d80bf8316390a05cc2f91f1d02de1e183c91fbe0dfc7ee40ab8a5a3fb2025c215009502a61f09274814b083c025408b87ba03840ee8219005a07140718fc326dd00f643b8875014a00f4523826d13da022c3598174811744ac0548a4b04da022c4f640a984fe027e13689ed013e05d44eb82b1014a1a2401e8a470bd60d34a97409fa25602944eb803d148e02f4525403d800e08dc4f69075149600f4045ca39014a0d3c8488275014500f683a8a4b000e121c01e836f02e627b41a78007007a121c1b7817313da05c40b68163014a022c05f832c8117001c01e848706de05cc4f681630146029450080db0d7a275a01cd295011601b401c8047010e02ac41e8839107e1eac89790e90dfe1c0487b80a9013e17b445b93d714a20e2c05b93091c3a0e9c2c285970ea2295a05bc4b50992551c05240a9aa0a28fa04fc8390dfe00e402390f7146900e602380870156289c0368a1b107a1f7c151858510721bfc8778a1d10ce218c20180390a1a028c98593971c3a050a01cc3eb0c1e20f482887b10072111405183a72615022e02380ab010e17b452f8a2928ca43dc0458a53105e16143d595331c39022e2f6817b21ed011e4b580870156100c3169295006e011c28a84f7206a3c8c26480a90186565c265821f0372233404f818f11a5011e361808707d6183c05585ed014a022c25a80b9008e147c05b87e48173022c36180a5252a1814043850d146e003c990408ba52a1b0c0528087011614348489417146d022e36180a5252a021c1f5860f015617b4023808b00da)))) (q (q (ReplayFast.packedGroup 6 0xc1463a85fb0d2a075c00689870c06187c49b86ad002247d411f824327de48f4663801307c60abc0128051033d004e00286bf0a02350c3f68d0e80230f5c8e6400d85825262005c059000b3ebc1a28347005e015494a800500b60034008800f264613fc011800a80234a54008867f0ce6181425180170046002c7b980bb0d4e331c18d809101bd002e94a80130016012c01780050029005e02d800509fe003694a80130016012c017800500b6256400684770046005651e8a5d00420052006c0110cfe4a5433986d9001e128c16182c10026002c01786050d76003407b8103015a0dfc068400d92b2016c01e86bb004e0c7c9cb83a30019005600b8a2480270afc008c0111f5e003c8d481370029004600580050d7600bc025801b0022290400c86910d1e0aac2418023147a482c11e807713d601e434e95128023002c017801d00260014008805b00650076005804b005e00749058021002e008c5124021869e008200bc48500b600f428580170dce1f5c41c84db20d6171499f8021804627ca00ec00b005e012c01082370039008602d803d0a160ac4083823d02e900764f38289038200744f2401b80b6001427f895900b6001427f800b005e181435d86db068a1a4415584830042006c52e8039140d006e02d803d0a16006c4f195c3012e27e2010c00500d1006e28590ab12621f5c87489f3107e013a005c347250a001402d86bb0016008400d83f709fd0086942800500b60fec27f400b868e4a1434a805b0d760fd418b82b7001604a41d6920306c2414c01083630d5a0ff42bb81f4804f016c0f0800500b60284096829900e900160ab803700ce00fc0028067007e00dc013805b2a3a11dc5988cb9008100de01b802f06aa00fc023834f006e00bc03381af004e2f8c286909d107e1c044cd94030309011e01b802f004e011ca618b5e808f0a1401bc02700b6011c1908173233e28cc823951d006e01d481a4047808e009c4f94047804e019c01f834f00ae143430c909d107a20fc3d887011466121ca8e8047260e0e9c988905e80af009c50a4047804e2812020c027008e27e2013c6912646009c19a800f026e48da013d323004e00fc19081770081009e1298027007e4c8c020848700ad009e15e802f00f6020403d8027107e1c040178067035e00fc4cd83550309009e35d803f005e019c040850d223e47dc013408186aa2cda03dc07b005d019e02d8066807f016c01f806780ce00f202bc00f211100fe0ab9295007e0d5451b403f82ae4a5412989f70d720204503803914ba28a450c83eb089e016c01f868f051200cc52c8a530c2a17c427482d700ad02060ab9295057a004e0098a5c80fb342c8fd407b868603f2006ca250072003202dd20b00f6139426480ed00b501ee0ab920b00a901e61a78351009101de1448a3a80cb535403240718d921b2c32d865d0b7201c4194405386c6014a013c049004e0702023c047142901d627e803c80d327fc01c8a3c806300c40a89043046208d4161890a80cf0a1400340658bd60fcc30785091f0a115c04d8447088a147c292820901960f14049404b805e00d2022d457073a0f6c298403580ca01144ef93d1007e273c4ea929513c2274401a950513ba1f5c41f806c808b00fc4ea804513ba4a544f089cf0a1e012a032c9cd007201144ee4063a45601b2022c0450076274a01fc03f13be018c4e6803913ba256427b803480c700fc4ef84f9252a256401189dc807f274c031803b007d018e4ee8039139a0fe402e90ff13a50176361805986920002025c5eb0ec62742022c9d3007f00d44e89075139e00f44ef803f139a02bc1c583910d62276201fc9e113be00fc4ea83f9007a278402290ff13950116286834f169e427201fc2fb13bd00d683a869113a64c8c00786a70b0a3dcc4ec828913b6274401e89e10d3a273c23e92ef13aa43c44e6403186c202c2013c2b70105008633b807c803701e400d83fd00c5002600786aa800733242804001804200040648f48800300840138e4301963e840638dff019a3f8c062800900023bd40018eb71fda14b41228d31022209cc08f40278042016406280091fd2000477a8003004e062c04793871e3a3fbc7f6842527363f8ca7d85171a99009e010800900023bd40018eb7027237fc0698fe30156062c78e8fc9010a3fb4093925729f6135c04c4021804200247f480271fc6145c7f74027804214540048fe900023bd40018eb71fde14647a48fed01d6044409381fd023d0086013802100123fa40008ef5000600fc75b402180123fa40008ef500063adc079813900ba0f341e483d1016e3f8c7ee8ff10042042c7df81250e721dd40188273062100c69b7841f1fd9009e0048fe900023bd40018eb7004e1cd4940402780063adc0008ef502721d343dc8027036a3d22013cfed004e3f8c296803c804f00c40138f1c806300247f480011a3a3bd2013c0091fd2009c7ef83c30182118401c8464804f00247f480031d6e009c7f694fb00023bd407993970806109c6ff80310bbe0b2401a80451e3a012c38b93bf017d012e0008ef500061e4c75b404581e64e848a9940c806b002404f403180063adc0008fa91de9009e0008ef50006049c75b400980023bd40018eb70272009c28a80311e920324082803500123f7a01ac0270062000c7f780211fc60b2c01a805d1e92) (ReplayFast.packedGroup 5 0x1c28a868722561b24413905129662e1488f82a100622d7a00ac013000e1a1c00b8485003a121400986870d92209c86f94350b6e001c28a823700290076364882721be006e04b8b40802f2da411b8c48800f001c08c8a32800f001c00b82370071005e0228007807a001c001c003005d00560098be318a64ba46244013809e00cc02680130042009400d8017053208dc00a401b80360104012401b804a013c019804d00260054895801d003610dcabf404f804213248fd802f0049013601084870d7e06b40124043809609f201fc515005e0d5408c403b846e0462007d0b900e1002e005803900aa000e34a91fb062e0adc1aa800f051e000c6c940398016015426491fa804f009c0598a1500da20e437f949b1411009e006803b00790036013800d007d009e01385eb007205d41a6829b0c2209643b2880d04e2026c42d86b2807300e402e83550a2a01741b081608073010c2f5806325be22344488039105e209c41887b10fbe437c38080651431010e2f5802725be20bc85a87df225605d414d817f0136216a01fca2523da209c86f8a1529aa013c51e40238046355a006c03b001600260de8695001a47ec15b831700120a3a01dc03b00a9009e02a8027008600f401f805f054900fe021803d0372002c15b91fb0992134401f804d01f21312021c9e500a627dc013805713e617ac22b89e7293620bc895804280af014c83a89f680a7015402989e7004e015c4f980732935015e34e81c1004e1d9c4f281750a1a2d3c8fb4053816a279c01391b113d60cd415b805c80a308dc014404f809e5344005404f86aa28ca025d0e90dfe060a023cb6905622c32020c35f21ce00ba01cca41007231bc02080458992085a020c1190073145462680230002003c01c9038807f00fc0dc8742807f334c297852b009a00fc4bf92c903b200ac4d28dde807f334c0268155214a2614669852b259200ac29784d1009a055485280ff008e01141b1803f00d601047c68d930599011e1b1842d1c96018416684ba808335bc5024005a6fe001201fcde7281614542958130807315b401c8f65007e042c8198517207900fe74481231d3d00e6744812307e21a9a002c00500a500de002904a806700146434029800a28d2013c00513e900960028a5a804700142804021800a318a00ec0051811006e0028ac6802f001464b4015800a2e0a009c00518ed004635f822904820f94146400d8022004c15b812f12e60d840064013a3f6004418b801323ea090c13c84d4802700441728280802347ec18b82b705d6056407389370022046c0a6802880230c5c15b82eb02b20d4c2ea85fb05de1352006c2b7062e)) (q (ReplayFast.packedGroup 4 0x4e31680e88023007c000400f8ece0002006c50b0085001e01d817c8003001c0068515000200ec5124007800e00045a8400780024a5461f800f000e004c1808026801f004498986df000e135c0008013001e106c5a84011800e000400982fb187d003e0008a9f225630fa006c0110002028c0008013000e2f540068b51001e2892008c001187e001c000801305f62f52007c3f30a1205940079404801b01040008a24800f001c006800106aa01fa006c0010031001e60b80018002004c0038687001a004400a8c79069e1b2441390512aa22fba00ac485000e004400080130d0e01bc364882721be025c6054011801a004400a912b15690056008801323da209c822800d00020c841c6804706063122008c013000e47b4413904521be0d940008485012e44ac549936315da0b745f1400d80020c8400980070022101c017800c802300040088c6500260004190835500b9004600980070d0e1b2441390510a2a1b7c1a78c712aa243e41508be300622a4a000d295002a058c00986870d92209c86f8001288e001c5b484850035000600980070d0e1454364882720a200048cf94d1170a007488f82a106c207cc0188627282600ac0168010802b004c3438015233e005c94a86c9104e414400e81731e4d007602491f71709005e00a919f0026) (q (ReplayFast.packedGroup 3 0x601780011ace000c03e4001800a0004003802f056e1a5418b91fb192a301478880370016090c127801329d654342bb9155013a0c8a002c02f23f600141a94001800200ba003c02f2406003428a8119026e00bc15b8695062e478435493f5000e520c0e9848e801b003435f8022800b00146c9400d805e0d4c8fd400b806e3c92004c00b00a2002400594d1003200f400a86df002e34e4515800d00960d4441c8175223e003c5184009802e00240088015003228ac0c290ef1415005e0058357002d006600a8094802f005c00a800b2626439c01a80bd146d005e0148015846e002a004d4d1007e002a000c0090001) (ReplayFast.packedGroup 0 0x9005e1a540008515023213248f24001800208dc1ab8161005d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33873 : (runProg 6 (evenMask 217) (s33873,get4 s33873 0) p33873).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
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
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6663 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h43 h46 h64 h78 h79 h86 h91 h96 h103 h106 h111 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33873 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3801,(R (R Z7796 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u4 Z982 4),(R Z4842 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1919 u103 103),(R Z5742 u103 103),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6848,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨Z175,(R Z4030 u78 78),Z175,Z175⟩,⟨Z1165,(R Z5248 u106 106),Z1165,Z1165⟩,⟨Z2082,Z5842,Z2082,Z2082⟩,⟨(R (R u121 Z2945 121) u123 123),Z7070,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4480 u43 43),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5383 u43 43),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z6310 u30 30),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3337,(R (R Z7282 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4658,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z5580,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2663 u123 123),(R (R Z6669 u64 64) u128 128),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3596,Z7546,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3861,(R Z7824 u111 111),(R u65 Z27 65)⟩,⟨Z1018,(R (R Z4862 u78 78) u106 106),Z1018,Z1018⟩,⟨Z1963,(R Z5763 u106 106),Z1963,Z1963⟩,⟨(R u117 Z2834 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z225,(R Z4220 u43 43),Z225,Z225⟩,⟨(R Z1205 u22 22),(R Z5275 u106 106),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2161 u46 46),Z5974,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3093 124),(R (R Z7094 u64 64) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4546 u103 103),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1447,Z5414,Z1447,Z1447⟩,⟨(R Z2476 u46 46),(R Z6386 u46 46),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3385,(R (R Z7391 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),Z4704,(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R Z1762 u106 106),(R Z5667 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u124 Z2701 124),Z6719,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3649,(R (R (R Z7651 u30 30) u64 64) u128 128),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3886,(R (R (R Z7852 u64 64) u111 111) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1110 86),(R Z4882 u78 78),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1992,(R Z5788 u106 106),Z1992,Z1992⟩,⟨Z2892,(R (R Z6997 u30 30) u46 46),Z2892,Z2892⟩⟩,⟨⟨(R u79 Z321 79),Z4286,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5302,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2266 u43 43) u60 60),Z6078,(R (R Z2266 u43 43) u60 60),(R (R Z2266 u43 43) u60 60)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7144 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4582 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u86 Z1531 86),(R Z5538 u103 103),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6478 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3446,(R Z7445 u30 30),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z817 1),(R Z4778 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1825 4),Z5693,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2731 53),Z6746,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3710,Z7697,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4008 u78 78) u103 103),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1131,Z5194,Z1131,Z1131⟩,⟨Z2052,(R Z5809 u43 43),Z2052,Z2052⟩,⟨(R u57 Z2921 57),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4390,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1326,Z5359,Z1326,Z1326⟩,⟨(R Z2320 u46 46),Z6182,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3230,Z7197,Z3230,Z3230⟩⟩,⟨⟨Z595,(R Z4616 u43 43),Z595,Z595⟩,⟨(R u91 (R u79 Z1596 79) 91),(R Z5557 u43 43),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2608,(R (R Z6598 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3505,(R (R Z7483 u46 46) u111 111),Z3505,Z3505⟩⟩,⟨⟨Z924,(R Z4798 u78 78),Z924,Z924⟩,⟨(R u68 Z1862 68),(R (R Z5720 u43 43) u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2750 117),(R Z6789 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3758,(R (R Z7755 u30 30) u46 46),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,Z7801,(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R (R (R Z4849 u78 78) u103 103) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1937,(R Z5748 u103 103),Z1937,Z1937⟩,⟨Z2806,(R (R Z6862 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z186 1),(R Z4042 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1175,(R (R Z5258 u103 103) u106 106),Z1175,Z1175⟩,⟨(R u121 Z2123 121),Z5849,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2953 57),Z7074,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z436,Z4498,Z436,Z436⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5389 u43 43),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2403,Z6326,Z2403,Z2403⟩,⟨Z3352,Z7295,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z732 79),Z4670,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1706,(R (R Z5653 u103 103) u106 106),Z1706,Z1706⟩,⟨Z2669,(R Z6678 u111 111),Z2669,Z2669⟩,⟨Z3616,Z7576,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,(R (R Z7832 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z4867 u78 78) u106 106),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1970,(R Z5768 u106 106),Z1970,Z1970⟩,⟨(R u117 Z2847 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z251 u22 22),Z4230,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u86 Z1221 86),(R Z5279 u43 43),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2224,Z5994,Z2224,Z2224⟩,⟨(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R Z7117 u64 64) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩⟩,⟨⟨(R (R (R Z518 u15 15) u27 27) u43 43),(R (R Z4554 u43 43) u106 106),(R (R (R Z518 u15 15) u27 27) u43 43),(R (R (R Z518 u15 15) u27 27) u43 43)⟩,⟨(R Z1472 u30 30),(R Z5523 u43 43),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2491,(R (R Z6400 u64 64) u128 128),Z2491,Z2491⟩,⟨Z3413,(R (R Z7397 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z758,Z4718,Z758,Z758⟩,⟨(R Z1787 u43 43),(R Z5672 u43 43),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u124 Z2706 124),(R Z6728 u111 111),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3674,Z7660,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3984 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1117 86),(R Z4887 u78 78),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2003,(R Z5792 u43 43),Z2003,Z2003⟩,⟨Z2904,Z7009,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z339 4),Z4298,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1288,Z5309,Z1288,Z1288⟩,⟨(R u124 Z2274 124),Z6122,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7157 u64 64) u128 128),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4589 u43 43),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5543 u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2560,(R (R Z6492 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3469,(R (R (R Z7452 u30 30) u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨Z859,(R Z4783 u78 78),Z859,Z859⟩,⟨(R u4 Z1833 4),Z5707,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),Z6767,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3727,(R (R Z7722 u64 64) u128 128),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4012 u78 78) u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1143,Z5207,Z1143,Z1143⟩,⟨Z2067,Z5818,Z2067,Z2067⟩,⟨(R u57 Z2928 57),Z7042,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4398,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1337,(R Z5366 u103 103),Z1337,Z1337⟩,⟨Z2330,Z6226,Z2330,Z2330⟩,⟨(R Z3235 u64 64),(R (R Z7226 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4620 u43 43),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u32 Z1612 32),Z5562,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2613,(R Z6618 u111 111),Z2613,Z2613⟩,⟨Z3547,(R (R Z7488 u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4817 u43 43) u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1871,(R Z5725 u103 103),Z1871,Z1871⟩,⟨(R u53 Z2754 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3763,(R (R (R Z7762 u30 30) u64 64) u128 128),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,Z7806,(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),(R (R Z4853 u78 78) u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1948 u46 46),(R (R Z5754 u43 43) u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2810 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4047 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1179,(R Z5263 u103 103),Z1179,Z1179⟩,⟨(R Z2131 u106 106),Z5862,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7079 u111 111),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z459,(R (R Z4517 u43 43) u103 103),Z459,Z459⟩,⟨(R (R Z1418 u27 27) u60 60),Z5396,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R (R Z2423 u15 15) u43 43),(R Z6338 u111 111),(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,⟨Z3359,(R Z7303 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z737 79),Z4686,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1729,(R Z5657 u103 103),Z1729,Z1729⟩,⟨(R Z2691 u60 60),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3620,Z7597,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3878,(R (R Z7837 u46 46) u111 111),Z35⟩,⟨(R u117 Z1062 117),(R (R Z4871 u43 43) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1974,(R Z5773 u106 106),Z1974,Z1974⟩,⟨Z2878,(R (R Z6958 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R Z276 u78 78),Z4250,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1242 57),(R Z5284 u43 43),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z6018 u111 111),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3105,(R (R Z7133 u30 30) u46 46),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z526 79),(R Z4558 u106 106),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1479,Z5528,Z1479,Z1479⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z6446 u64 64) u128 128),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3422,(R (R Z7410 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u32 Z777 32),(R Z4768 u78 78),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1805,(R Z5676 u43 43),Z1805,Z1805⟩,⟨Z2715,Z6734,Z2715,Z2715⟩,⟨Z3684,(R (R Z7672 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3996 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1122 86),(R Z4892 u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2033,(R Z5797 u43 43),Z2033,Z2033⟩,⟨(R Z2909 u128 128),(R (R Z7015 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z346 4),Z4374,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1310 u30 30),Z5333,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u124 Z2285 124),Z6142,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3203,(R (R Z7166 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u68 Z580 68),(R Z4594 u43 43),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1562 32),(R Z5547 u106 106),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2580,(R Z6546 u30 30),Z2580,Z2580⟩,⟨Z3475,(R Z7464 u46 46),Z3475,Z3475⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4789 u78 78) u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1838 4),(R (R Z5711 u103 103) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),(R Z6775 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3735,(R (R Z7737 u30 30) u46 46),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4018 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1154,(R Z5226 u43 43),Z1154,Z1154⟩,⟨Z2072,Z5826,Z2072,Z2072⟩,⟨(R u121 Z2933 121),Z7056,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z387,Z4406,Z387,Z387⟩,⟨(R u91 Z1369 91),(R (R Z5373 u43 43) u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2346,Z6246,Z2346,Z2346⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R Z7253 u30 30) u46 46),(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩,⟨⟨(R u79 Z640 79),Z4634,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5568,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2634,(R Z6642 u111 111),Z2634,Z2634⟩,⟨Z3570,(R (R Z7511 u64 64) u128 128),Z3570,Z3570⟩⟩,⟨⟨(R u91 Z958 91),(R Z4821 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u53 Z1881 53),(R Z5730 u103 103),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2759 53),(R Z6825 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3780,(R (R (R Z7768 u30 30) u64 64) u128 128),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,(R (R (R Z7816 u64 64) u111 111) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),(R (R Z4858 u78 78) u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1954,(R (R Z5759 u43 43) u106 106),Z1954,Z1954⟩,⟨(R u53 Z2820 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4206,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1189,(R (R Z5268 u43 43) u106 106),Z1189,Z1189⟩,⟨(R Z2157 u46 46),Z5954,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2979 121),Z7087,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4522 u103 103),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u124 (R u91 Z1429 91) 124),Z5402,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨Z2461,Z6350,Z2461,Z2461⟩,⟨Z3376,(R (R Z7352 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z745 79),Z4694,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1744,(R (R Z5663 u43 43) u106 106),Z1744,Z1744⟩,⟨(R u124 Z2697 124),(R (R (R Z6708 u64 64) u111 111) u128 128),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3642,(R (R Z7622 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3882,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4876 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1982,(R Z5781 u106 106),Z1982,Z1982⟩,⟨(R Z2883 u64 64),(R Z6978 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4270 u103 103),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1268 121),Z5291,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2255,Z6034,Z2255,Z2255⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7137,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4566 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1496,(R Z5534 u103 103),Z1496,Z1496⟩,⟨(R Z2506 u128 128),Z6466,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3428,(R Z7424 u30 30),Z3428,Z3428⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4774 u78 78) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1816 u103 103),Z5686,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2725 53),Z6740,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3691,(R (R (R Z7686 u64 64) u111 111) u128 128),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4004 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1126 86),(R Z4897 u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2042,(R Z5802 u43 43),Z2042,Z2042⟩,⟨(R u57 Z2916 57),(R (R Z7026 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4382 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1315,(R Z5352 u103 103),Z1315,Z1315⟩,⟨Z2308,Z6162,Z2308,Z2308⟩,⟨(R Z3207 u128 128),(R (R Z7172 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4602 u43 43),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1592 91),(R Z5552 u43 43),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2585,(R Z6562 u30 30),Z2585,Z2585⟩,⟨Z3498,Z7472,Z3498,Z3498⟩⟩,⟨⟨(R u86 Z903 86),(R Z4793 u78 78),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u68 Z1854 68),(R (R Z5716 u103 103) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),Z6781,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3741,(R (R Z7744 u30 30) u46 46),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4024 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1160,Z5231,Z1160,Z1160⟩,⟨(R Z2078 u103 103),Z5834,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2941 121),Z7062,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4418,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1375 91),(R Z5377 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2382,(R (R Z6292 u64 64) u128 128),Z2382,Z2382⟩,⟨Z3319,(R Z7268 u46 46),Z3319,Z3319⟩⟩,⟨⟨Z653,Z4648,Z653,Z653⟩,⟨Z1659,Z5575,Z1659,Z1659⟩,⟨Z2649,Z6654,Z2649,Z2649⟩,⟨Z3591,Z7533,Z3591,Z3591⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4838 u78 78) u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1905 117),(R Z5734 u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2782 117),(R Z6842 u30 30),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3794,(R (R Z7775 u64 64) u128 128),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3806,Z7797,(R u1 Z9 1)⟩,⟨(R u4 Z984 4),(R Z4844 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1924,(R Z5743 u103 103),Z1924,Z1924⟩,⟨(R u117 Z2787 117),(R Z6853 u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4032 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1167,(R Z5249 u43 43),Z1167,Z1167⟩,⟨Z2083,Z5843,Z2083,Z2083⟩,⟨Z2946,Z7071,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z424 65),Z4486,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5385 u43 43),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R Z2398 u78 78),Z6314,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3339,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4660,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),Z5582,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2665 u123 123),(R (R Z6670 u64 64) u128 128),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3613,(R (R Z7551 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,(R (R Z7827 u46 46) u111 111),(R u65 Z28 65)⟩,⟨Z1023,(R (R Z4863 u78 78) u106 106),Z1023,Z1023⟩,⟨Z1964,(R Z5764 u106 106),Z1964,Z1964⟩,⟨(R u117 Z2836 117),(R Z6907 u30 30),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z228,Z4222,Z228,Z228⟩,⟨(R u86 Z1209 86),(R Z5276 u106 106),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R Z2162 u46 46),Z5978,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 Z3094 124),(R Z7097 u30 30),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z493,(R Z4548 u103 103),Z493,Z493⟩,⟨(R Z1469 u30 30),Z5417,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6390 u111 111),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3386,(R (R Z7392 u46 46) u111 111),Z3386,Z3386⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),Z4706,(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨(R Z1763 u106 106),(R Z5668 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u124 Z2703 124),Z6722,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3651,Z7652,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3911,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1113 86),(R Z4883 u78 78),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1995,(R Z5789 u43 43),Z1995,Z1995⟩,⟨Z2895,(R (R (R Z7000 u30 30) u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R Z330 u103 103),Z4290,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5303,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2267 u43 43) u60 60),(R Z6086 u46 46),(R (R Z2267 u43 43) u60 60),(R (R Z2267 u43 43) u60 60)⟩,⟨Z3158,(R Z7148 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z560 4),(R Z4584 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1533,(R Z5540 u103 103),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6480 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3451,(R Z7448 u30 30),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z840 65),(R Z4779 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1827 4),Z5697,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3713,(R (R Z7704 u64 64) u128 128),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4009 u78 78) u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1135,(R Z5198 u106 106),Z1135,Z1135⟩,⟨Z2053,(R Z5812 u43 43),Z2053,Z2053⟩,⟨(R u57 Z2922 57),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4392,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1330,Z5362,Z1330,Z1330⟩,⟨Z2321,Z6186,Z2321,Z2321⟩,⟨(R Z3232 u64 64),(R (R Z7201 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z599,(R Z4617 u43 43),Z599,Z599⟩,⟨(R u91 Z1597 91),(R Z5558 u43 43),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2609,(R (R Z6600 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3536,(R Z7484 u46 46),Z3536,Z3536⟩⟩,⟨⟨Z930,(R Z4814 u78 78),Z930,Z930⟩,⟨(R u68 Z1863 68),(R (R Z5721 u43 43) u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2751 117),(R Z6790 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3759,(R (R (R Z7758 u30 30) u64 64) u128 128),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R (R Z7802 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R (R (R Z4850 u43 43) u78 78) u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1945 u46 46),(R Z5749 u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2807 53),(R (R Z6868 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z187 1),(R Z4044 u78 78),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1176,(R (R Z5259 u43 43) u103 103),Z1176,Z1176⟩,⟨(R u121 Z2125 121),Z5852,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2954 57),Z7076,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z440,Z4506,Z440,Z440⟩,⟨Z1394,Z5390,Z1394,Z1394⟩,⟨Z2404,Z6330,Z2404,Z2404⟩,⟨Z3353,(R Z7297 u30 30),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z733 79),Z4671,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1712,(R (R Z5654 u43 43) u103 103),Z1712,Z1712⟩,⟨Z2670,(R (R Z6686 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3617,(R (R Z7577 u64 64) u128 128),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R Z7833 u46 46),(R u65 Z32 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z4868 u43 43) u78 78),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1971,(R Z5769 u106 106),Z1971,Z1971⟩,⟨(R Z2857 u103 103),Z6934,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R Z254 u22 22),Z4234,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u86 Z1224 86),(R Z5280 u43 43),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R (R Z2236 u111 111) u123 123),Z6002,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R Z7127 u64 64) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩⟩,⟨⟨(R (R (R Z519 u15 15) u27 27) u43 43),(R (R Z4555 u43 43) u106 106),(R (R (R Z519 u15 15) u27 27) u43 43),(R (R (R Z519 u15 15) u27 27) u43 43)⟩,⟨Z1473,Z5525,Z1473,Z1473⟩,⟨Z2493,Z6418,Z2493,Z2493⟩,⟨Z3415,Z7402,Z3415,Z3415⟩⟩,⟨⟨(R u32 Z770 32),Z4720,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1788,(R Z5673 u43 43),Z1788,Z1788⟩,⟨(R u124 Z2707 124),(R (R Z6730 u64 64) u128 128),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3675,Z7661,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3986 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1118 86),(R Z4888 u78 78),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2030,(R Z5794 u43 43),Z2030,Z2030⟩,⟨(R Z2906 u128 128),Z7010,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z340 4),Z4306,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1290,Z5312,Z1290,Z1290⟩,⟨Z2275,(R Z6130 u30 30),Z2275,Z2275⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7159 u46 46),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4590 u43 43),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1553,(R Z5544 u106 106),Z1553,Z1553⟩,⟨Z2573,(R Z6520 u46 46),Z2573,Z2573⟩,⟨Z3470,Z7453,Z3470,Z3470⟩⟩,⟨⟨Z864,(R Z4785 u78 78),Z864,Z864⟩,⟨(R u4 Z1834 4),(R (R (R Z5708 u43 43) u103 103) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2738 117),(R Z6769 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3729,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4013 u43 43) u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1146,Z5223,Z1146,Z1146⟩,⟨Z2068,Z5819,Z2068,Z2068⟩,⟨(R u57 Z2929 57),(R Z7043 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4400,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1338,(R Z5367 u103 103),Z1338,Z1338⟩,⟨(R Z2342 u111 111),(R (R Z6230 u64 64) u128 128),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3237,(R Z7234 u46 46),Z3237,Z3237⟩⟩,⟨⟨(R u79 Z637 79),Z4622,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 Z1614 32),Z5565,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2621,(R (R Z6626 u64 64) u128 128),Z2621,Z2621⟩,⟨Z3563,Z7492,Z3563,Z3563⟩⟩,⟨⟨(R Z942 u27 27),(R Z4818 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u53 Z1874 53),(R Z5726 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2755 53),(R Z6808 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3775,(R (R (R Z7763 u30 30) u46 46) u111 111),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R (R Z7807 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),(R (R Z4854 u78 78) u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1949 u46 46),(R (R Z5755 u43 43) u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2817 53),(R (R Z6878 u46 46) u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4048 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1180,(R Z5264 u103 103),Z1180,Z1180⟩,⟨Z2145,Z5864,Z2145,Z2145⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7081 u64 64) u128 128),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z461,(R (R Z4518 u43 43) u103 103),Z461,Z461⟩,⟨(R u91 Z1422 91),Z5398,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2426 u15 15) u43 43),Z6342,(R (R Z2426 u15 15) u43 43),(R (R Z2426 u15 15) u43 43)⟩,⟨Z3372,(R Z7304 u111 111),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z739 79),Z4690,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1734,(R Z5658 u103 103),Z1734,Z1734⟩,⟨(R Z2692 u60 60),(R (R (R Z6700 u46 46) u64 64) u128 128),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3633,(R (R Z7611 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3879,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z4872 u43 43) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1975,(R Z5774 u106 106),Z1975,Z1975⟩,⟨(R Z2880 u64 64),Z6965,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z281,Z4252,Z281,Z281⟩,⟨(R u57 Z1253 57),Z5285,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2241 u111 111) u123 123),Z6022,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7134 u30 30) u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4559 u106 106),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1481,Z5531,Z1481,Z1481⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z6448 u64 64) u128 128),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3424,Z7412,Z3424,Z3424⟩⟩,⟨⟨(R u32 Z778 32),(R Z4770 u78 78),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1813 u103 103),(R Z5678 u43 43),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2721 53),Z6736,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3686,(R (R Z7677 u64 64) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4001 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u86 Z1123 86),(R Z4893 u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2034,(R Z5798 u43 43),Z2034,Z2034⟩,⟨(R Z2910 u128 128),(R Z7018 u46 46),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z347 4),Z4376,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1311 u30 30),Z5335,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u124 Z2287 124),Z6146,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3204,(R (R Z7167 u46 46) u111 111),Z3204,Z3204⟩⟩,⟨⟨(R u68 Z581 68),(R Z4596 u43 43),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1568,(R Z5549 u106 106),Z1568,Z1568⟩,⟨Z2581,(R Z6550 u30 30),Z2581,Z2581⟩,⟨Z3488,Z7466,Z3488,Z3488⟩⟩,⟨⟨(R u86 Z895 86),(R (R Z4790 u43 43) u78 78),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u68 Z1848 68),(R (R Z5712 u103 103) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2742 117),(R Z6776 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3737,(R (R Z7738 u30 30) u111 111),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4020 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1156,Z5227,Z1156,Z1156⟩,⟨Z2073,Z5827,Z2073,Z2073⟩,⟨(R u121 Z2934 121),(R Z7058 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4408,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1370 91),(R Z5374 u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2347 u111 111),(R Z6254 u30 30),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R (R Z3263 u111 111) u123 123),(R (R Z7254 u30 30) u111 111),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨(R u79 Z641 79),Z4642,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5570,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2635,Z6646,Z2635,Z2635⟩,⟨Z3581,Z7514,Z3581,Z3581⟩⟩,⟨⟨(R u91 Z961 91),(R Z4822 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u53 Z1885 53),(R Z5731 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2761 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3782,Z7770,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3837,(R (R Z7817 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z4859 u43 43) u78 78) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1955,(R (R Z5760 u43 43) u106 106),Z1955,Z1955⟩,⟨(R u53 Z2821 53),Z6887,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4210 u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1191 32),(R Z5269 u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2158 u46 46),Z5958,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2981 121),Z7088,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4526 u103 103),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u124 (R u91 Z1430 91) 124),Z5407,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨Z2463,Z6354,Z2463,Z2463⟩,⟨Z3380,(R (R Z7358 u30 30) u46 46),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z748 79),Z4695,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1750,(R Z5664 u106 106),Z1750,Z1750⟩,⟨Z2698,(R (R Z6710 u64 64) u128 128),Z2698,Z2698⟩,⟨Z3644,(R (R (R Z7631 u64 64) u111 111) u128 128),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3883,(R (R (R Z7847 u64 64) u111 111) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1104 86),(R Z4878 u78 78),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1984,(R Z5782 u106 106),Z1984,Z1984⟩,⟨(R Z2884 u64 64),Z6980,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z304,(R Z4274 u106 106),Z304,Z304⟩,⟨(R u121 Z1270 121),Z5294,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2263 u43 43) u60 60),Z6042,(R (R Z2263 u43 43) u60 60),(R (R Z2263 u43 43) u60 60)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7139,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4568 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1497,(R Z5535 u103 103),Z1497,Z1497⟩,⟨Z2507,Z6469,Z2507,Z2507⟩,⟨Z3430,Z7428,Z3430,Z3430⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4775 u43 43) u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R Z1817 u103 103),Z5687,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2726 53),Z6742,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3692,(R (R Z7687 u64 64) u128 128),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4005 u78 78) u103 103),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u86 Z1127 86),(R Z4899 u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2044,(R Z5805 u43 43),Z2044,Z2044⟩,⟨(R u57 Z2917 57),(R Z7028 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4384 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1316,(R Z5353 u106 106),Z1316,Z1316⟩,⟨(R Z2316 u46 46),(R (R Z6166 u64 64) u128 128),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3208 u128 128),(R (R Z7187 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4604 u43 43),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u79 Z1593 79),(R Z5553 u43 43),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2601,(R (R (R Z6566 u30 30) u64 64) u128 128),Z2601,Z2601⟩,⟨Z3500,(R (R Z7473 u64 64) u128 128),Z3500,Z3500⟩⟩,⟨⟨(R u86 Z908 86),(R Z4794 u78 78),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1857 68),(R (R Z5717 u43 43) u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2747 117),(R Z6783 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3750,(R (R Z7745 u30 30) u111 111),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4026 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1161,Z5233,Z1161,Z1161⟩,⟨(R Z2079 u103 103),Z5837,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2942 121),(R Z7064 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4420,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1379 91),(R Z5378 u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2388,Z6294,Z2388,Z2388⟩,⟨Z3322,(R (R Z7271 u64 64) u128 128),Z3322,Z3322⟩⟩,⟨⟨Z654,Z4650,Z654,Z654⟩,⟨(R u1 Z1663 1),Z5576,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,(R Z6658 u46 46),Z2658,Z2658⟩,⟨Z3593,Z7534,Z3593,Z3593⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4839 u78 78) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1907 117),(R Z5736 u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6843 u30 30),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,⟨Z3795,(R (R Z7786 u64 64) u128 128),Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3808,(R Z7799 u46 46),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R Z4845 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1925,(R Z5745 u103 103),Z1925,Z1925⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z6855 u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4034 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1172,Z5251,Z1172,Z1172⟩,⟨(R u57 Z2089 57),Z5846,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2951 57),(R Z7072 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4490,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5386 u43 43),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6319,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3341,(R (R (R Z7291 u64 64) u111 111) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4666,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),Z5583,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,(R (R Z6672 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3614,(R (R (R Z7565 u64 64) u111 111) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),(R (R Z4864 u78 78) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1965,(R Z5766 u106 106),Z1965,Z1965⟩,⟨(R u117 Z2843 117),(R Z6914 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z249 u22 22),Z4224,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u86 Z1211 86),(R Z5277 u43 43),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2217,Z5982,Z2217,Z2217⟩,⟨(R u124 Z3098 124),(R Z7108 u30 30),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4550 u103 103),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R Z1470 u30 30),(R Z5521 u103 103),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6394,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3390,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),Z4708,(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R Z1764 u106 106),(R Z5670 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2704,Z6724,Z2704,Z2704⟩,⟨Z3671,Z7658,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3967,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1114 86),(R Z4884 u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1998,(R Z5790 u43 43),Z1998,Z1998⟩,⟨Z2897,Z7001,Z2897,Z2897⟩⟩,⟨⟨Z334,Z4291,Z334,Z334⟩,⟨(R u121 Z1279 121),Z5306,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2268 u60 60),(R (R Z6098 u64 64) u128 128),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7151 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4586 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u86 Z1535 86),(R Z5541 u103 103),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6482 u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3456,(R (R Z7449 u30 30) u46 46),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z843 65),(R Z4780 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1828 4),Z5701,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),(R Z6761 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3725,(R (R Z7711 u64 64) u128 128),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4010 u78 78) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1137,(R Z5199 u43 43),Z1137,Z1137⟩,⟨Z2055,(R Z5813 u43 43),Z2055,Z2055⟩,⟨(R u57 Z2926 57),(R (R Z7036 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4394,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1331,(R (R Z5363 u103 103) u106 106),Z1331,Z1331⟩,⟨Z2326,Z6206,Z2326,Z2326⟩,⟨(R Z3233 u64 64),(R (R Z7214 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z609,(R Z4618 u43 43),Z609,Z609⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5559,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2610,Z6602,Z2610,Z2610⟩,⟨Z3538,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4815 u78 78) u103 103),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1864 68),(R (R Z5723 u43 43) u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2752 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3761,(R (R Z7759 u30 30) u46 46),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3827,(R Z7804 u46 46),(R u1 Z16 1)⟩,⟨(R u68 Z999 68),(R (R Z4851 u78 78) u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1946 u46 46),(R Z5752 u103 103),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2808 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z188 1),(R Z4045 u78 78),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1177,(R Z5260 u103 103),Z1177,Z1177⟩,⟨(R u121 Z2126 121),Z5856,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2955 57),Z7077,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z450,Z4510,Z450,Z450⟩,⟨(R u32 Z1405 32),Z5393,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2409,(R Z6334 u46 46),Z2409,Z2409⟩,⟨Z3355,Z7298,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z734 79),Z4674,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1723,(R Z5655 u103 103),Z1723,Z1723⟩,⟨Z2672,(R (R Z6688 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3618,(R (R Z7587 u64 64) u128 128),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3876,(R Z7834 u111 111),(R u65 Z33 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z4869 u43 43) u78 78),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1972,(R Z5770 u106 106),Z1972,Z1972⟩,⟨Z2859,Z6940,Z2859,Z2859⟩⟩,⟨⟨(R u86 Z264 86),Z4238,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R Z1233 u96 96),(R Z5281 u43 43),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2238 u111 111) u123 123),Z6006,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u124 (R Z3102 u123 123) 124),(R Z7129 u30 30),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨Z523,(R (R Z4556 u43 43) u106 106),Z523,Z523⟩,⟨Z1474,Z5526,Z1474,Z1474⟩,⟨Z2495,(R Z6434 u46 46),Z2495,Z2495⟩,⟨Z3417,Z7403,Z3417,Z3417⟩⟩,⟨⟨(R u32 Z772 32),Z4730,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R Z1789 u43 43),(R Z5674 u43 43),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u124 Z2709 124),Z6732,(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3677,(R (R Z7666 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3988 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1119 86),(R Z4889 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2031,(R Z5795 u43 43),Z2031,Z2031⟩,⟨(R Z2907 u128 128),(R Z7012 u46 46),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z341 4),Z4310,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1296,(R Z5329 u103 103),Z1296,Z1296⟩,⟨(R u124 Z2276 124),Z6134,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7160 u111 111),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4591 u43 43),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1555 32),(R Z5545 u106 106),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2576,(R (R Z6530 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3471,(R (R Z7460 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨Z879,(R Z4787 u78 78),Z879,Z879⟩,⟨(R u4 Z1836 4),(R (R Z5709 u103 103) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2739 117),Z6770,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3732,(R (R (R Z7731 u64 64) u111 111) u128 128),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4015 u43 43) u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1151,(R Z5224 u103 103),Z1151,Z1151⟩,⟨Z2070,Z5821,Z2070,Z2070⟩,⟨(R u121 Z2931 121),Z7048,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4402,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1339,(R Z5369 u103 103),Z1339,Z1339⟩,⟨(R Z2344 u111 111),(R (R Z6232 u64 64) u128 128),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R Z7237 u64 64) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩,⟨⟨(R u79 Z638 79),Z4624,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 Z1623 32),Z5566,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2622,(R (R Z6628 u64 64) u128 128),Z2622,Z2622⟩,⟨Z3566,(R (R Z7500 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨(R u91 Z952 91),(R Z4819 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u53 Z1877 53),(R Z5727 u103 103),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2756 53),(R Z6819 u30 30),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3776,(R (R (R (R Z7765 u30 30) u46 46) u64 64) u128 128),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R (R Z7812 u46 46) u111 111),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),(R (R Z4855 u78 78) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1950 u46 46),(R (R Z5756 u43 43) u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2818 53),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4190,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1181,(R Z5266 u103 103),Z1181,Z1181⟩,⟨Z2151,Z5865,Z2151,Z2151⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7082,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z462,(R (R Z4519 u43 43) u103 103),Z462,Z462⟩,⟨(R u91 Z1423 91),Z5399,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2454,(R (R Z6346 u64 64) u128 128),Z2454,Z2454⟩,⟨Z3373,(R (R Z7306 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z742 79),Z4692,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1735,(R Z5659 u103 103),Z1735,Z1735⟩,⟨Z2693,(R (R (R Z6705 u64 64) u111 111) u128 128),Z2693,Z2693⟩,⟨Z3635,(R Z7615 u111 111),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3880,(R (R (R Z7841 u64 64) u111 111) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z4874 u43 43) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1976,(R Z5778 u106 106),Z1976,Z1976⟩,⟨(R Z2881 u64 64),(R (R Z6970 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z291,Z4258,Z291,Z291⟩,⟨(R u57 Z1254 57),Z5288,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2242,(R (R Z6026 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7135 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4560 u106 106),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1487,(R (R Z5532 u103 103) u106 106),Z1487,Z1487⟩,⟨(R (R Z2504 u111 111) u128 128),Z6450,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3425,(R Z7413 u30 30),Z3425,Z3425⟩⟩,⟨⟨(R Z780 u15 15),(R Z4772 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R Z1814 u103 103),(R Z5679 u43 43),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2722 53),(R Z6738 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3689,(R (R Z7681 u64 64) u128 128),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4002 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1124 86),(R Z4894 u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2035,(R Z5800 u43 43),Z2035,Z2035⟩,⟨(R Z2911 u128 128),(R (R Z7021 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4378 u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1313 u30 30),Z5336,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2290 u106 106),(R Z6154 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3205 u128 128),(R (R (R Z7169 u46 46) u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4598 u43 43),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1590 91),(R Z5550 u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2582,(R (R Z6554 u30 30) u46 46),Z2582,Z2582⟩,⟨Z3489,(R (R Z7467 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u86 Z897 86),(R Z4791 u78 78),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1851 68),(R (R Z5713 u103 103) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2743 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3738,(R Z7739 u30 30),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4021 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1157,Z5228,Z1157,Z1157⟩,⟨Z2076,Z5828,Z2076,Z2076⟩,⟨(R u121 Z2939 121),Z7059,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4414,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1372 91),(R Z5375 u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2376,(R Z6278 u46 46),Z2376,Z2376⟩,⟨Z3317,(R (R (R Z7256 u30 30) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z645,Z4644,Z645,Z645⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5571,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2645,(R (R Z6650 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3586,(R (R (R Z7530 u30 30) u64 64) u128 128),Z3586,Z3586⟩⟩,⟨⟨Z966,(R Z4824 u78 78),Z966,Z966⟩,⟨(R u53 Z1891 53),(R Z5732 u103 103),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2780 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3787,Z7771,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3841,(R Z7819 u46 46),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),(R (R Z4860 u78 78) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1959,(R Z5761 u106 106),Z1959,Z1959⟩,⟨(R u53 Z2822 53),Z6893,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4214 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1200 32),(R Z5270 u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2159 u46 46),Z5962,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3010 57),(R Z7091 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4532 u103 103),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u124 Z1435 124),Z5408,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2472,Z6370,Z2472,Z2472⟩,⟨Z3382,(R (R (R Z7361 u30 30) u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u79 Z752 79),Z4696,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1760 u106 106),(R Z5665 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2699,(R (R Z6712 u64 64) u128 128),Z2699,Z2699⟩,⟨Z3645,(R (R Z7632 u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3884,(R (R (R (R Z7850 u46 46) u64 64) u111 111) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1105 86),(R Z4879 u78 78),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1985,(R Z5784 u106 106),Z1985,Z1985⟩,⟨(R Z2885 u64 64),(R (R Z6981 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4275 u106 106),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u121 Z1271 121),Z5297,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2264 u43 43),Z6054,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7141 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4570 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1498,(R Z5536 u103 103),Z1498,Z1498⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6470,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3441,(R (R Z7433 u64 64) u128 128),Z3441,Z3441⟩⟩,⟨⟨Z811,(R Z4776 u78 78),Z811,Z811⟩,⟨Z1818,Z5688,Z1818,Z1818⟩,⟨(R u53 Z2728 53),(R Z6744 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3696,(R (R Z7693 u30 30) u46 46),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4006 u78 78) u103 103),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1128 86),(R Z4900 u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2046,(R Z5806 u43 43),Z2046,Z2046⟩,⟨(R u57 Z2918 57),(R (R Z7030 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4386 u43 43),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1319,(R Z5354 u43 43),Z1319,Z1319⟩,⟨(R Z2318 u46 46),(R (R Z6168 u64 64) u128 128),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3209,Z7189,Z3209,Z3209⟩⟩,⟨⟨(R u68 Z590 68),(R Z4606 u43 43),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1594,(R Z5554 u43 43),Z1594,Z1594⟩,⟨Z2602,(R (R (R Z6568 u30 30) u64 64) u128 128),Z2602,Z2602⟩,⟨Z3501,(R (R Z7478 u64 64) u128 128),Z3501,Z3501⟩⟩,⟨⟨Z914,(R Z4795 u78 78),Z914,Z914⟩,⟨(R u68 Z1859 68),(R (R Z5718 u43 43) u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2748 117),Z6784,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3756,(R (R (R Z7747 u30 30) u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4027 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1163,Z5234,Z1163,Z1163⟩,⟨(R Z2080 u103 103),Z5838,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u121 Z2943 121),(R Z7065 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4474 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1381 91),(R Z5381 u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2395 u106 106),Z6298,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3327,(R Z7275 u111 111),Z3327,Z3327⟩⟩,⟨⟨Z657,Z4652,Z657,Z657⟩,⟨(R u1 Z1677 1),Z5577,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2660 u123 123),(R Z6662 u111 111),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3594,(R (R Z7538 u64 64) u128 128),Z3594,Z3594⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4840 u43 43) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1914 117),(R Z5737 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2784 117),(R (R Z6844 u30 30) u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3799,(R (R (R Z7793 u46 46) u64 64) u128 128),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3809,(R Z7800 u111 111),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R Z4848 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1931,(R Z5746 u103 103),Z1931,Z1931⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6859 u46 46),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4036 u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1174,Z5257,Z1174,Z1174⟩,⟨(R u121 Z2121 121),Z5848,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2952 57),Z7073,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4494,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5388 u43 43),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6322,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3351,(R (R Z7292 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4668,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z5586,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2667,(R Z6674 u46 46),Z2667,Z2667⟩,⟨Z3615,(R (R Z7566 u64 64) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3873,(R (R (R Z7831 u64 64) u111 111) u128 128),(R u65 Z30 65)⟩,⟨(R u53 Z1043 53),(R (R Z4866 u78 78) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1968,(R Z5767 u106 106),Z1968,Z1968⟩,⟨(R u117 Z2845 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z250,Z4226,Z250,Z250⟩,⟨(R u86 Z1212 86),(R Z5278 u43 43),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2219,(R Z5990 u30 30),Z2219,Z2219⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),(R Z7114 u46 46),(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),(R (R Z4553 u43 43) u106 106),(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨(R Z1471 u30 30),(R Z5522 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6398 u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3412,(R (R (R Z7396 u64 64) u111 111) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4714,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1765,(R Z5671 u106 106),Z1765,Z1765⟩,⟨Z2705,Z6725,Z2705,Z2705⟩,⟨Z3672,(R (R Z7659 u64 64) u128 128),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3982 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1116 86),(R Z4885 u78 78),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2001,(R Z5791 u43 43),Z2001,Z2001⟩,⟨Z2901,Z7003,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z335 4),Z4294,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),Z5308,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2273,(R (R Z6100 u64 64) u128 128),Z2273,Z2273⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7155 u111 111),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4588 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u86 Z1544 86),(R (R Z5542 u43 43) u106 106),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6490 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3458,(R Z7451 u30 30),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z845 65),(R Z4782 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1831 4),Z5704,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3726,(R (R Z7717 u64 64) u128 128),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4011 u78 78) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1141,Z5201,Z1141,Z1141⟩,⟨Z2056,(R Z5816 u43 43),Z2056,Z2056⟩,⟨(R u57 Z2927 57),Z7038,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4396,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1336,(R (R Z5364 u43 43) u103 103),Z1336,Z1336⟩,⟨Z2328,(R Z6218 u46 46),Z2328,Z2328⟩,⟨(R Z3234 u64 64),Z7220,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4619 u43 43),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u32 Z1611 32),Z5561,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2611,Z6606,Z2611,Z2611⟩,⟨Z3540,(R (R (R Z7487 u64 64) u111 111) u128 128),Z3540,Z3540⟩⟩,⟨⟨Z940,(R (R Z4816 u78 78) u106 106),Z940,Z940⟩,⟨Z1865,(R (R Z5724 u43 43) u103 103),Z1865,Z1865⟩,⟨Z2753,Z6797,Z2753,Z2753⟩,⟨Z3762,(R (R Z7760 u30 30) u111 111),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3828,(R Z7805 u111 111),(R u1 Z17 1)⟩,⟨(R u68 Z1002 68),(R (R Z4852 u78 78) u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1947,(R (R Z5753 u43 43) u106 106),Z1947,Z1947⟩,⟨(R u53 Z2809 53),(R Z6875 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4046 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1178,(R Z5261 u103 103),Z1178,Z1178⟩,⟨(R u121 Z2128 121),Z5859,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2956 57),(R Z7078 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z453,(R (R Z4514 u103 103) u106 106),Z453,Z453⟩,⟨(R u32 Z1406 32),Z5395,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2415,(R Z6336 u46 46),Z2415,Z2415⟩,⟨Z3357,Z7301,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z736 79),Z4678,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1726,(R Z5656 u103 103),Z1726,Z1726⟩,⟨Z2678,(R (R Z6690 u46 46) u111 111),Z2678,Z2678⟩,⟨Z3619,(R (R (R Z7596 u30 30) u64 64) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3877,(R (R Z7836 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4870 u43 43) u78 78),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1973,(R Z5772 u106 106),Z1973,Z1973⟩,⟨Z2865,(R (R Z6945 u64 64) u128 128),Z2865,Z2865⟩⟩,⟨⟨(R u86 Z270 86),Z4246,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1235,(R Z5283 u43 43),Z1235,Z1235⟩,⟨(R Z2239 u123 123),(R Z6014 u46 46),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),(R Z7132 u30 30),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4557 u106 106),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1476,Z5527,Z1476,Z1476⟩,⟨Z2498,Z6442,Z2498,Z2498⟩,⟨Z3420,(R Z7407 u46 46),Z3420,Z3420⟩⟩,⟨⟨(R u32 Z774 32),Z4732,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1799,(R Z5675 u43 43),Z1799,Z1799⟩,⟨(R u124 Z2710 124),Z6733,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3680,Z7671,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3994 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1120 86),(R Z4890 u78 78),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2032,(R Z5796 u43 43),Z2032,Z2032⟩,⟨Z2908,(R Z7013 u111 111),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z345 4),Z4312,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1302,(R Z5331 u43 43),Z1302,Z1302⟩,⟨(R u124 Z2278 124),Z6138,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z7162 u64 64) u128 128),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4592 u43 43),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1557 32),(R Z5546 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2579,(R (R Z6532 u64 64) u128 128),Z2579,Z2579⟩,⟨Z3472,Z7461,Z3472,Z3472⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z4788 u78 78) u103 103),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1837 4),(R (R Z5710 u103 103) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),Z6773,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3733,(R Z7735 u30 30),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4016 u43 43) u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1153,(R Z5225 u106 106),Z1153,Z1153⟩,⟨Z2071,Z5822,Z2071,Z2071⟩,⟨(R u121 Z2932 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z384,Z4404,Z384,Z384⟩,⟨(R u91 Z1368 91),(R Z5372 u103 103),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2345 u111 111),Z6234,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R (R Z3259 u123 123) u128 128),(R (R Z7247 u64 64) u128 128),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R u79 Z639 79),Z4632,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u32 (R Z1627 u30 30) 32),Z5567,(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨Z2623,Z6634,Z2623,Z2623⟩,⟨Z3568,Z7504,Z3568,Z3568⟩⟩,⟨⟨(R u91 Z954 91),(R Z4820 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u53 Z1879 53),(R Z5728 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2758 53),Z6823,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3778,(R (R (R (R Z7767 u30 30) u64 64) u111 111) u128 128),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),(R (R Z4857 u78 78) u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1952,(R (R Z5757 u43 43) u106 106),Z1952,Z1952⟩,⟨(R u53 Z2819 53),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4198,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1182,(R Z5267 u103 103),Z1182,Z1182⟩,⟨Z2156,Z5871,Z2156,Z2156⟩,⟨(R u121 Z2977 121),Z7086,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z464,(R (R Z4520 u43 43) u103 103),Z464,Z464⟩,⟨(R u124 (R u91 Z1424 91) 124),Z5401,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨Z2459,(R (R Z6348 u64 64) u128 128),Z2459,Z2459⟩,⟨Z3375,(R (R Z7342 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z743 79),Z4693,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1739,(R Z5662 u103 103),Z1739,Z1739⟩,⟨(R u124 Z2694 124),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3641,(R Z7620 u111 111),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3881,(R (R Z7842 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z4875 u43 43) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1981,(R Z5779 u106 106),Z1981,Z1981⟩,⟨Z2882,Z6976,Z2882,Z2882⟩⟩,⟨⟨(R Z302 u15 15),Z4266,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5290,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2253,(R (R Z6028 u64 64) u128 128),Z2253,Z2253⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R Z7136 u30 30) u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4562 u106 106),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1495,(R (R Z5533 u43 43) u103 103),Z1495,Z1495⟩,⟨(R (R Z2505 u111 111) u128 128),Z6462,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3427,(R (R Z7422 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4773 u78 78) u103 103),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1815,Z5683,Z1815,Z1815⟩,⟨(R u53 Z2724 53),Z6739,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3690,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4003 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1125 86),(R Z4896 u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2038,(R Z5801 u43 43),Z2038,Z2038⟩,⟨(R u57 Z2914 57),(R Z7023 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4380 u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1314 u30 30),Z5339,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2295,(R Z6158 u111 111),Z2295,Z2295⟩,⟨(R Z3206 u128 128),(R (R (R Z7171 u64 64) u111 111) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4600 u43 43),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5551 u43 43),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2584,(R (R Z6556 u30 30) u46 46),Z2584,Z2584⟩,⟨Z3496,(R Z7470 u46 46),Z3496,Z3496⟩⟩,⟨⟨(R u86 Z901 86),(R Z4792 u78 78),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u68 Z1853 68),(R (R Z5715 u103 103) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2744 117),Z6779,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3739,(R (R (R Z7740 u30 30) u64 64) u128 128),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4023 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1158,Z5230,Z1158,Z1158⟩,⟨(R Z2077 u103 103),Z5833,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u121 Z2940 121),Z7060,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4416,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u91 Z1373 91),(R Z5376 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2377,(R (R Z6290 u64 64) u128 128),Z2377,Z2377⟩,⟨Z3318,(R (R Z7264 u64 64) u128 128),Z3318,Z3318⟩⟩,⟨⟨(R Z650 u78 78),Z4646,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5572,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2646,(R (R Z6652 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3589,Z7531,Z3589,Z3589⟩⟩,⟨⟨Z970,(R Z4825 u78 78),Z970,Z970⟩,⟨(R u117 Z1903 117),(R Z5733 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2781 117),(R Z6840 u30 30),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3789,(R Z7773 u111 111),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R (R Z7822 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u68 Z1016 68),(R (R Z4861 u78 78) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1961,(R Z5762 u106 106),Z1961,Z1961⟩,⟨(R u117 Z2833 117),(R Z6898 u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4218 u43 43),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1202 32),(R Z5273 u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2160,Z5966,Z2160,Z2160⟩,⟨(R u124 Z3092 124),Z7093,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4538 u103 103),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u124 Z1436 124),Z5413,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6374,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3384,(R (R Z7387 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4702,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1761,(R Z5666 u106 106),Z1761,Z1761⟩,⟨(R u124 Z2700 124),Z6716,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3647,(R (R Z7642 u64 64) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3885,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1107 86),(R Z4881 u78 78),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1986,(R Z5785 u106 106),Z1986,Z1986⟩,⟨Z2891,(R (R Z6991 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u79 Z315 79),Z4282,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5298,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2265 u43 43) u60 60),Z6077,(R (R Z2265 u43 43) u60 60),(R (R Z2265 u43 43) u60 60)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7143,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4574 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1499,(R Z5537 u103 103),Z1499,Z1499⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6474,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3445,(R (R Z7443 u64 64) u128 128),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z814 1),(R Z4777 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1822 4),Z5692,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),(R Z6745 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3707,(R (R (R Z7696 u30 30) u64 64) u128 128),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4007 u78 78) u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1129,(R Z4903 u78 78),Z1129,Z1129⟩,⟨Z2047,(R Z5807 u43 43),Z2047,Z2047⟩,⟨(R u57 Z2920 57),(R (R Z7031 u46 46) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4388 u43 43),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1325,Z5356,Z1325,Z1325⟩,⟨(R Z2319 u46 46),Z6174,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3211,Z7191,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z592 68),(R Z4614 u43 43),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u79 Z1595 79),(R Z5555 u43 43),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2607,Z6594,Z2607,Z2607⟩,⟨Z3503,(R (R Z7482 u64 64) u128 128),Z3503,Z3503⟩⟩,⟨⟨Z917,(R Z4797 u78 78),Z917,Z917⟩,⟨(R u68 Z1860 68),(R (R Z5719 u43 43) u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2749 117),Z6787,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3757,(R (R (R Z7753 u30 30) u64 64) u128 128),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4028 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1164,(R Z5247 u103 103),Z1164,Z1164⟩,⟨(R Z2081 u103 103),Z5839,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2944 121),(R (R Z7067 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4478 u43 43),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1384 91),(R Z5382 u43 43),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6302,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3331,(R Z7280 u111 111),Z3331,Z3331⟩⟩,⟨⟨Z663,Z4654,Z663,Z663⟩,⟨(R u65 Z1689 65),Z5579,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2661 u123 123),(R Z6663 u111 111),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3595,(R (R Z7545 u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨(R u4 Z980 4),(R Z4841 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1917 117),(R Z5738 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2785 117),(R (R (R Z6847 u30 30) u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3800,(R (R (R Z7795 u64 64) u111 111) u128 128),Z3800,Z3800⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33873 ok33873)
