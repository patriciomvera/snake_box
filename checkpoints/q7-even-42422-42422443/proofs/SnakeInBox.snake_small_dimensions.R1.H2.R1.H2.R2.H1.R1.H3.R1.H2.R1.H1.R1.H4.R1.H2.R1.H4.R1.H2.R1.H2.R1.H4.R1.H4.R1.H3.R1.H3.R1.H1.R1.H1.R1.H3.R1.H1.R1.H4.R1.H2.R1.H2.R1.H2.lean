import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s23706 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144052855360946220) (lf 90117) (lf 90117)) (node (lf 2751782949) (lf 140747555454998) (lf 2751782949) (lf 2751782949)) (lf 14430134419) (lf 3547567)) (node (node (lf 1138699) (lf 124807187431444) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 140750106165284) (lf 1450033) (lf 1450033)) (lf 138553297895628) (lf 3260741)) (node (node (lf 1812111379) (lf 7969660049559096819724) (lf 1812111379) (lf 1812111379)) (node (lf 139100906021045) (lf 140751985410136) (lf 139100906021045) (lf 139100906021045)) (lf 109412288176133264657432618) (lf 3187075)) (node (node (lf 86871821664394) (lf 120958628249614) (lf 86871821664394) (lf 86871821664394)) (lf 13490512069) (lf 2023635) (lf 139652338728967))) (node (node (node (lf 1204363) (lf 1144030865664933940) (lf 1204363) (lf 1204363)) (node (lf 8560118009301034123428) (lf 140749837647898) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8117540287063797563540) (lf 3195157)) (node (node (lf 42333143965709) (lf 124806919143462) (lf 42333143965709) (lf 42333143965709)) (node (lf 12550840499) (lf 882808892869345328) (lf 12550840499) (lf 12550840499)) (lf 1876195) (lf 3244369)) (node (node (lf 29139004497941) (lf 1153009474932572172) (lf 29139004497941) (lf 29139004497941)) (node (lf 8338874188302428700867) (lf 17181671518) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7315693645) (lf 138549069406332)) (node (node (lf 720663361889681550) (lf 828750302298767380) (lf 720663361889681550) (lf 720663361889681550)) (lf 13893197963) (lf 7852564565) (lf 139654889267324))) (node (node (node (lf 188423) (lf 9298113888429124780108) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 792721500716531744) (lf 26941055082509) (lf 26941055082509)) (lf 135804250415303) (lf 3178785)) (node (node (lf 1216014781417381894) (lf 17181376635) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 103916265447573) (lf 1153049059767681072) (lf 103916265447573) (lf 103916265447573)) (lf 9003074083391570215076) (lf 3391835)) (node (node (lf 118207768879251) (lf 103363488907276) (lf 118207768879251) (lf 118207768879251)) (lf 8412634141899923931268) (lf 1958119) (lf 138550143131772)) (node (node (lf 11476983971) (lf 101165002522644) (lf 11476983971) (lf 11476983971)) (lf 1062970472097464460) (lf 25233883224) (lf 139653278367772))) (node (node (node (lf 79791760605869320014184452) (lf 1144039663905570900) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130303739076749) (lf 7969885240535582031904) (lf 130303739076749) (lf 130303739076749)) (lf 12691760790363645214744) (lf 3244337)) (node (node (lf 5435957263) (lf 140751984681048) (lf 5435957263) (lf 5435957263)) (node (lf 101716906541208) (lf 118759604551760) (lf 101716906541208) (lf 101716906541208)) (lf 7047274537) (lf 3457387)) (node (node (lf 10805780631) (lf 1153003977508569102) (lf 10805780631) (lf 10805780631)) (lf 127008023109831) (lf 140753462198504) (lf 1026932874152804428)) (node (node (lf 6641602578041397330052) (lf 6493974572352735019030) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 44535523156041) (lf 1153061709118619886) (lf 17046945882)))) (node (node (node (node (lf 548871) (lf 139651668361292) (lf 548871) (lf 548871)) (node (lf 7046766629) (lf 720660608143589402) (lf 7046766629) (lf 7046766629)) (lf 64327403610133) (lf 3260681)) (node (node (lf 9597722763) (lf 1044959918052671508) (lf 9597722763) (lf 9597722763)) (node (lf 97318524526737) (lf 120958628446246) (lf 97318524526737) (lf 97318524526737)) (lf 14832836769) (lf 3211591)) (node (node (lf 10403094675) (lf 828744804203675660) (lf 10403094675) (lf 10403094675)) (node (lf 138551150198964) (lf 140753059151976) (lf 138551150198964) (lf 138551150198964)) (lf 1941675) (lf 3416479)) (node (node (lf 18143888236565) (lf 1153030365788028942) (lf 18143888236565) (lf 18143888236565)) (lf 15638012101) (lf 1859795) (lf 17046741082))) (node (node (node (lf 1597587) (lf 1144040761269731380) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 990899680496353306) (lf 11745468587) (lf 11745468587)) (lf 9003002018649834291348) (lf 3162391)) (node (node (lf 81000834017446539126980612) (lf 138001327194160) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824083) (lf 120958896963632) (lf 12550824083) (lf 12550824083)) (lf 1876069) (lf 3424597)) (node (node (lf 83418980732527781374738436) (lf 990883186882166796) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 55531042086981) (lf 7315497005) (lf 17046945927)) (node (node (lf 87421510402190) (lf 990879888884105236) (lf 87421510402190) (lf 87421510402190)) (lf 12249124497688531386436) (lf 16980549845) (lf 17047076892))) (node (node (node (lf 1237127) (lf 1144040762880344140) (lf 1237127) (lf 1237127)) (node (lf 11068532859376786243596) (lf 972878685319921696) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 135804116066455) (lf 3326241)) (node (node (lf 113810124972175) (lf 118759873077336) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702591025301) (lf 118759873773656) (lf 134702591025301) (lf 134702591025301)) (lf 13208364209916567371814) (lf 3539291)) (node (node (lf 7895918115861830975622) (lf 140750105968652) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1630279) (lf 17114718439) (lf 17047076999)) (node (node (lf 55528357437477) (lf 103364025778196) (lf 55528357437477) (lf 55528357437477)) (lf 44535523106831) (lf 2089211) (lf 113261375897678))) (node (node (node (lf 1646727) (lf 1144039664039788630) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488486540) (lf 87967239110688) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14564384921) (lf 3473717)) (node (node (lf 3288604689) (lf 5903597691702104670220) (lf 3288604689) (lf 3288604689)) (node (lf 12416516248) (lf 118759604600920) (lf 12416516248) (lf 12416516248)) (lf 128108608659625) (lf 3391859)) (node (node (lf 12416393365) (lf 7305631307199385174030) (lf 12416393365) (lf 12416393365)) (lf 8486466157489772093574) (lf 140753462165680) (lf 1035941170838618117)) (node (node (lf 8412526040113757855876) (lf 846773497035620374) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1513254010252492816) (lf 140204511772910) (lf 1026916384095633452)))) (node (node (node (node (lf 548883) (lf 139652339449942) (lf 548883) (lf 548883)) (node (lf 12416524455) (lf 990883187821690906) (lf 12416524455) (lf 12416524455)) (lf 121510330785989) (lf 3244301)) (node (node (lf 10403045515) (lf 103364428587034) (lf 10403045515) (lf 10403045515)) (node (lf 11879686313) (lf 140750106181670) (lf 11879686313) (lf 11879686313)) (lf 14765719712) (lf 3375437)) (node (node (lf 12013723795) (lf 846761401736445964) (lf 12013723795) (lf 12013723795)) (node (lf 21475229728) (lf 140752253911108) (lf 21475229728) (lf 21475229728)) (lf 1958059) (lf 3539325)) (node (node (lf 1279039888305635348) (lf 5903633724897170210836) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 5302231115) (lf 2007157) (lf 139653278638180))) (node (node (node (lf 172037) (lf 139651802677326) (lf 172037) (lf 172037)) (node (lf 11745452195) (lf 140752253567002) (lf 11745452195) (lf 11745452195)) (lf 52232775720983) (lf 3326231)) (node (node (lf 774698310208405636) (lf 140754334122032) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1387172460461703188) (lf 990899681972748336) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 107598678076771388835266596) (lf 3424599)) (node (node (lf 117110136316053) (lf 990888684440387596) (lf 117110136316053) (lf 117110136316053)) (lf 97926681115943860034904068) (lf 1941677) (lf 139649520541740)) (node (node (lf 1297054836503805968) (lf 828753600833699860) (lf 1297054836503805968) (lf 1297054836503805968)) (lf 112713566560397) (lf 16443416757) (lf 17047175196))) (node (node (node (lf 204805) (lf 139651801890894) (lf 204805) (lf 204805)) (node (lf 95119232770189) (lf 103364831084576) (lf 95119232770189) (lf 95119232770189)) (lf 1108004270018969750) (lf 3326245)) (node (node (lf 6420178585566483398790) (lf 127555966140515) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857885867424759956) (lf 107764488208452) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 128108608413863) (lf 3424613)) (node (node (lf 1253401) (lf 140746884251660) (lf 1253401) (lf 1253401)) (lf 98531217821732469624815622) (lf 17114718383) (lf 1135006071070359604)) (node (node (lf 88255274414891845003001860) (lf 140750106034196) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 100949364644899552838074382) (lf 208915598884980) (lf 963882481047224396))) (node (node (node (lf 1646725) (lf 139654889177178) (lf 1646725) (lf 1646725)) (node (lf 131403519221903) (lf 140748226543648) (lf 131403519221903) (lf 131403519221903)) (lf 12765696389844703002698) (lf 3350935)) (node (node (lf 10805715087) (lf 990869992742436876) (lf 10805715087) (lf 10805715087)) (node (lf 103916399583387) (lf 17181671608) (lf 103916399583387) (lf 103916399583387)) (lf 15638241449) (lf 3252619)) (node (node (lf 14564139161) (lf 828753600431046670) (lf 14564139161) (lf 14564139161)) (lf 5973286983) (lf 13651140117477859147826) (lf 963886877416013908)) (node (node (lf 127005338443943) (lf 891813891356016662) (lf 127005338443943) (lf 127005338443943)) (lf 6107603027) (lf 2105597) (lf 139650460385324)))) (node (node (node (node (lf 1335429) (lf 139654889586812) (lf 1335429) (lf 1335429)) (node (lf 15637749925) (lf 103366442303514) (lf 15637749925) (lf 15637749925)) (lf 119311307415701) (lf 3244303)) (node (node (lf 13624369291) (lf 103364831240224) (lf 13624369291) (lf 13624369291)) (node (lf 434227) (lf 120958628528176) (lf 434227) (lf 434227)) (lf 827491) (lf 3539277)) (node (node (lf 7748434236364146507923) (lf 828750301761896460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13356277955) (lf 127558113624144) (lf 13356277955) (lf 13356277955)) (lf 1663147) (lf 126450682527749)) (node (node (lf 88521357615255) (lf 828747003763834900) (lf 88521357615255) (lf 88521357615255)) (lf 13893214411) (lf 958517) (lf 139653412601863))) (node (node (node (lf 1220741) (lf 139653279072356) (lf 1220741) (lf 1220741)) (node (lf 12550758539) (lf 846766900636844064) (lf 12550758539) (lf 12550758539)) (lf 12617996333166656897094) (lf 3440925)) (node (node (lf 918828891648401540) (lf 15235514552) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716973740197) (lf 140749300170800) (lf 101716973740197) (lf 101716973740197)) (lf 9003074085041039229124) (lf 3277145)) (node (node (lf 954862087049461892) (lf 972878683977744396) (lf 954862087049461892) (lf 954862087049461892)) (lf 117111747322053) (lf 16980484301) (lf 117659422203990)) (node (node (lf 2617548835) (lf 846773496901402644) (lf 2617548835) (lf 2617548835)) (lf 130306960629901) (lf 16577781975) (lf 139651801792540))) (node (node (node (lf 598033) (lf 8412679184486756958292) (lf 598033) (lf 598033)) (node (lf 103915728511117) (lf 140750106132512) (lf 103915728511117) (lf 103915728511117)) (lf 5973401673) (lf 3440941)) (node (node (lf 1187857) (lf 1044959921273897028) (lf 1187857) (lf 1187857)) (node (lf 417831) (lf 972886383511928902) (lf 417831) (lf 417831)) (lf 8781695141208057757862) (lf 3359079)) (node (node (lf 2214797333) (lf 140746884366348) (lf 2214797333) (lf 2214797333)) (lf 127008023060679) (lf 17248936113) (lf 125356808904804)) (node (node (lf 125906229436579) (lf 120956211937300) (lf 125906229436579) (lf 125906229436579)) (lf 1071970524325265550) (lf 9445872513900345131228) (lf 139651802447950))) (node (node (node (lf 1384601) (lf 103363489062924) (lf 1384601) (lf 1384601)) (node (lf 8781442908838841073806) (lf 120958628429860) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 14832804045) (lf 3457347)) (node (node (lf 11879587985) (lf 828743704692031500) (lf 11879587985) (lf 11879587985)) (node (lf 1126003273486385306) (lf 140750643232836) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 893003) (lf 3449251)) (node (node (lf 50029725442059) (lf 1153018271159943182) (lf 50029725442059) (lf 50029725442059)) (lf 7047028805) (lf 2007251) (lf 139652204896340)) (node (node (lf 1035920284480454790) (lf 101165136855062) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 14430150867) (lf 3293443) (lf 1144031964639707180))))) (node (node (node (node (node (lf 155653) (lf 139650057748532) (lf 155653) (lf 155653)) (node (lf 3288670247) (lf 828750302701420570) (lf 3288670247) (lf 3288670247)) (lf 1744981) (lf 3178761)) (node (node (lf 1006739467) (lf 1022424877485293588) (lf 1006739467) (lf 1006739467)) (node (lf 3288703017) (lf 828759099599880230) (lf 3288703017) (lf 3288703017)) (lf 52232909938767) (lf 3293509)) (node (node (lf 1812127763) (lf 990873291277369356) (lf 1812127763) (lf 1812127763)) (node (lf 139100906021037) (lf 14765490270) (lf 139100906021037) (lf 139100906021037)) (lf 1958125) (lf 3219847)) (node (node (lf 102265185853586) (lf 140749837549582) (lf 102265185853586) (lf 102265185853586)) (lf 14564270279) (lf 2023603) (lf 139652339130454))) (node (node (node (lf 1335435) (lf 1144031965176578100) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 972880883940524058) (lf 1400875) (lf 1400875)) (lf 9003002018649834406036) (lf 3227925)) (node (node (lf 42334217805837) (lf 103365233893414) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170915) (lf 891816092124102704) (lf 12148170915) (lf 12148170915)) (lf 1892579) (lf 3260753)) (node (node (lf 46731190542357) (lf 828752500785184780) (lf 46731190542357) (lf 46731190542357)) (lf 1613893) (lf 7315693613) (lf 17046945797)) (node (node (lf 87971601793174) (lf 846764700808249364) (lf 87971601793174) (lf 87971601793174)) (lf 927853687049044106) (lf 7852564533) (lf 12483543068))) (node (node (node (lf 319495) (lf 1144030867275546700) (lf 319495) (lf 319495)) (node (lf 11068262641749675245580) (lf 1153018272367902752) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 119311441649815) (lf 3211553)) (node (node (lf 87420906365067) (lf 107764756799556) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702859493557) (lf 107764757495876) (lf 134702859493557) (lf 134702859493557)) (lf 1892455) (lf 3440987)) (node (node (lf 118208171548823) (lf 972880883000999948) (lf 118208171548823) (lf 118208171548823)) (lf 8412670170696942895236) (lf 2089199) (lf 17047076869)) (node (node (lf 8338730055520019054755) (lf 972878684514615316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1062970472097415308) (lf 1024123) (lf 139653412601884))) (node (node (node (lf 1187975) (lf 1144040763417215060) (lf 1187975) (lf 1187975)) (node (lf 130304812884109) (lf 891800693458386976) (lf 130304812884109) (lf 130304812884109)) (lf 14564384981) (lf 3375413)) (node (node (lf 2214731789) (lf 140752723837016) (lf 2214731789) (lf 2214731789)) (node (lf 12416614568) (lf 14765457488) (lf 12416614568) (lf 12416614568)) (lf 7047258185) (lf 3285391)) (node (node (lf 12416393367) (lf 990876589946519566) (lf 12416393367) (lf 12416393367)) (lf 7896134315035445444742) (lf 1153052362330144944) (lf 1035940071326973957)) (node (node (lf 8412490009117514285188) (lf 846764700942467094) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 44535523155985) (lf 1153061709118619886) (lf 139653278842980)))) (node (node (node (node (lf 155659) (lf 139651802579022) (lf 155659) (lf 155659)) (node (lf 7046832169) (lf 990879889286758426) (lf 7046832169) (lf 7046832169)) (lf 12544308436063486623812) (lf 3326217)) (node (node (lf 10403029131) (lf 140752723279892) (lf 10403029131) (lf 10403029131)) (node (lf 11879702701) (lf 1044936279760633894) (lf 11879702701) (lf 11879702701)) (lf 17248788641) (lf 3227975)) (node (node (lf 12013707411) (lf 846759202713157644) (lf 12013707411) (lf 12013707411)) (node (lf 138551150198956) (lf 972885277557784644) (lf 138551150198956) (lf 138551150198956)) (lf 1958115) (lf 3441021)) (node (node (lf 18143888236557) (lf 140747018469390) (lf 18143888236557) (lf 18143888236557)) (lf 15638143177) (lf 1859763) (lf 17046388743))) (node (node (node (lf 1597603) (lf 1144052855897817140) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 120956614475802) (lf 11611234467) (lf 11611234467)) (lf 1761367) (lf 3211543)) (node (node (lf 95117487743115) (lf 138003474677808) (lf 95117487743115) (lf 95117487743115)) (node (lf 1482805) (lf 103365904941104) (lf 1482805) (lf 1482805)) (lf 57731139018789) (lf 3473749)) (node (node (lf 83418980840614172431630340) (lf 828759097855049740) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 97926090784102505085681668) (lf 1941733) (lf 1026915281966759980)) (node (node (lf 1318945) (lf 1153009475469443092) (lf 1318945) (lf 1318945)) (lf 12249124497688531386380) (lf 16980549813) (lf 139650056749084))) (node (node (node (lf 1368199) (lf 1144052857508429900) (lf 1368199) (lf 1368199)) (node (lf 103915728511147) (lf 120958628397088) (lf 103915728511147) (lf 103915728511147)) (lf 1108004270019068102) (lf 3195173)) (node (node (lf 96217938911371) (lf 14765490275) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915996881045) (lf 14765490360) (lf 103915996881045) (lf 103915996881045)) (lf 13208364209366475784230) (lf 3277151)) (node (node (lf 963853893275631750) (lf 990899679556829196) (lf 963853893275631750) (lf 963853893275631750)) (lf 56630687948871) (lf 16040911055) (lf 1026919680013271092)) (node (node (lf 55528894341157) (lf 972880883537870868) (lf 55528894341157) (lf 55528894341157)) (lf 61029271347279) (lf 2056379) (lf 17047077022))) (node (node (node (lf 1187973) (lf 1144052858179518550) (lf 1187973) (lf 1187973)) (node (lf 8707709974640019669132) (lf 140748226428960) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14564368585) (lf 3522869)) (node (node (lf 5436088337) (lf 6493893502061884063756) (lf 5436088337) (lf 5436088337)) (node (lf 101716906541208) (lf 140751985377368) (lf 101716906541208) (lf 101716906541208)) (lf 15638257865) (lf 3424627)) (node (node (lf 14563877013) (lf 720654011073822734) (lf 14563877013) (lf 14563877013)) (lf 1646665) (lf 140753327947952) (lf 1135020364855738446)) (node (node (lf 1368103) (lf 1153018271696814102) (lf 1368103) (lf 1368103)) (lf 1513254010118275088) (lf 17249067261) (lf 139649655078956)))) (node (node (node (node (lf 77978150488493595035746308) (lf 17047076954) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 846773497304055834) (lf 15637749927) (lf 15637749927)) (lf 121510599237829) (lf 3260685)) (node (node (lf 11476787339) (lf 124807187480602) (lf 11476787339) (lf 11476787339)) (node (lf 11879686289) (lf 103366442483760) (lf 11879686289) (lf 11879686289)) (lf 140752254075040) (lf 3440973)) (node (node (lf 14161207443) (lf 990876589812301836) (lf 14161207443) (lf 14161207443)) (node (lf 1597507) (lf 140750776565830) (lf 1597507) (lf 1597507)) (lf 1859755) (lf 3383707)) (node (node (lf 1279039888305635340) (lf 846759203250028564) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 5167996995) (lf 1024117) (lf 139653278654564))) (node (node (node (lf 303109) (lf 139652205330516) (lf 303109) (lf 303109)) (node (lf 12550791339) (lf 140747823890458) (lf 12550791339) (lf 12550791339)) (lf 48934106488855) (lf 3162395)) (node (node (lf 918813498284261508) (lf 12617973859) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11363716796102272647188) (lf 1153029268558086192) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 134705812644037) (lf 3178841)) (node (node (lf 810731505810817156) (lf 1153018271025725452) (lf 810731505810817156) (lf 810731505810817156)) (lf 117111747289283) (lf 16980484325) (lf 12483674245)) (node (node (lf 10805829785) (lf 846767999343181844) (lf 10805829785) (lf 10805829785)) (lf 121509793849485) (lf 1135041811574325428) (lf 963882476215304220))) (node (node (node (lf 335877) (lf 1144039663502917710) (lf 335877) (lf 335877)) (node (lf 103915460059277) (lf 972880884343177248) (lf 103915460059277) (lf 103915460059277)) (lf 1108003719927611542) (lf 3309863)) (node (node (lf 7600770206283894702214) (lf 17181409379) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9002839869819446395028) (lf 972885284000301124) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 135805189808295) (lf 3457381)) (node (node (lf 1677910037) (lf 1153040261258608652) (lf 1677910037) (lf 1677910037)) (lf 98531217821735768226848774) (lf 16040714415) (lf 139650056749061)) (node (node (lf 88255274414894044026257412) (lf 990899680093700116) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 113813078204559) (lf 208915598884972) (lf 112160789971020))) (node (node (node (lf 1253521) (lf 1144052859119042660) (lf 1253521) (lf 1253521)) (node (lf 131403384938639) (lf 828759099465662500) (lf 131403384938639) (lf 131403384938639)) (lf 12765696389844702937114) (lf 3408193)) (node (node (lf 11879456911) (lf 1152999579327774732) (lf 11879456911) (lf 11879456911)) (node (lf 102816351084699) (lf 17181376606) (lf 102816351084699) (lf 102816351084699)) (lf 1049465172316979368) (lf 3375481)) (node (node (lf 7969822190145161576596) (lf 1153012773601722382) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 7047028807) (lf 2023669) (lf 1026937272199315540)) (node (node (lf 127005338427555) (lf 101165136740374) (lf 127005338427555) (lf 127005338427555)) (lf 6107619411) (lf 3162371) (lf 1144026467081486380)))) (node (node (node (node (lf 1597573) (lf 139650460450868) (lf 1597573) (lf 1597573)) (node (lf 12416589993) (lf 101165405175834) (lf 12416589993) (lf 12416589993)) (lf 121510330671253) (lf 3260687)) (node (node (lf 1155085) (lf 124807187529760) (lf 1155085) (lf 1155085)) (node (lf 3557187603) (lf 101166881685552) (lf 3557187603) (lf 3557187603)) (lf 843875) (lf 3457359)) (node (node (lf 1220629) (lf 846764700271378444) (lf 1220629) (lf 1220629)) (node (lf 13624713411) (lf 17181671504) (lf 13624713411) (lf 13624713411)) (lf 9224444023323630321834) (lf 17046741020)) (node (node (lf 88521357615247) (lf 846761402273316884) (lf 88521357615247) (lf 88521357615247)) (lf 13758980291) (lf 8389566565) (lf 139654889177093))) (node (node (node (lf 1351813) (lf 139653413290086) (lf 1351813) (lf 1351813)) (node (lf 6862972516324592599178) (lf 6494001599448057430048) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 12617996332616565440534) (lf 3473693)) (node (node (lf 1171471) (lf 14765457531) (lf 1171471) (lf 1171471)) (node (lf 101716973740181) (lf 1153040263674527792) (lf 101716973740181) (lf 101716973740181)) (lf 9003074085041039229092) (lf 3293529)) (node (node (lf 954862087250813060) (lf 120958628233228) (lf 954862087250813060) (lf 954862087250813060)) (lf 125908377215173) (lf 16980484269) (lf 11678031962)) (node (node (lf 3422855203) (lf 990888684977258516) (lf 3422855203) (lf 3422855203)) (lf 1062970472097464516) (lf 139654554501334) (lf 139652204494876))) (node (node (node (lf 335897) (lf 1144031967324061780) (lf 335897) (lf 335897)) (node (lf 130304812916909) (lf 882793493264105504) (lf 130304812916909) (lf 130304812916909)) (lf 5973401625) (lf 3457325)) (node (node (lf 1140973581) (lf 140752723673156) (lf 1140973581) (lf 1140973581)) (node (lf 417815) (lf 120959568117830) (lf 417815) (lf 417815)) (lf 9076870067985174806694) (lf 3408231)) (node (node (lf 5972893717) (lf 828743704826249230) (lf 5972893717) (lf 5972893717)) (lf 118211393151171) (lf 15906709681) (lf 17047175173)) (node (node (lf 99517413531813) (lf 140747421237268) (lf 99517413531813) (lf 99517413531813)) (lf 130855776895118) (lf 9445872513900345131196) (lf 1026937273877037140))) (node (node (node (lf 1646745) (lf 138003474382860) (lf 1646745) (lf 1646745)) (node (lf 1071953480082866318) (lf 1044936279626416164) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 16980353237) (lf 3178821)) (node (node (lf 792721505079378060) (lf 846758103201513484) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 9224218816401005428890) (lf 140750777450566) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 892971) (lf 3473785)) (node (node (lf 1270030489893355530) (lf 103366442205198) (lf 1270030489893355530) (lf 1270030489893355530)) (lf 5973352521) (lf 2007219) (lf 139652204494855)) (node (node (lf 1035923583082487942) (lf 140749837615126) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 14295916739) (lf 3416479) (lf 139649520189484))))) (node (node (node (node (node (lf 548869) (lf 126456320868454) (lf 548869) (lf 548869)) (node (lf 7046766631) (lf 846764701210902554) (lf 7046766631) (lf 7046766631)) (lf 48933972369429) (lf 3211529)) (node (node (lf 1812045835) (lf 1130511268542185492) (lf 1812045835) (lf 1812045835)) (node (lf 1369121227708629008) (lf 846773498109362214) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 192420910907470) (lf 3342661)) (node (node (lf 3422773267) (lf 1153002877862707212) (lf 3422773267) (lf 3422773267)) (node (lf 139100905971885) (lf 17181671612) (lf 139100905971885) (lf 139100905971885)) (lf 1941731) (lf 3375485)) (node (node (lf 102265185853578) (lf 120958896685070) (lf 102265185853578) (lf 102265185853578)) (lf 15638012103) (lf 2056403) (lf 126450683035653))) (node (node (node (lf 1597579) (lf 139650057060404) (lf 1597579) (lf 1597579)) (node (lf 3020251171) (lf 120958896783386) (lf 3020251171) (lf 3020251171)) (lf 9002984002601856041108) (lf 3277077)) (node (node (lf 80999653353768227677749252) (lf 103365904982064) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170899) (lf 103365904826416) (lf 12148170899) (lf 12148170899)) (lf 1859779) (lf 3342673)) (node (node (lf 46732801187861) (lf 7231862344203410636812) (lf 46732801187861) (lf 46732801187861)) (lf 46734412128323) (lf 8389501005) (lf 17046945925)) (node (node (lf 87971601793166) (lf 720657309608706068) (lf 87971601793166) (lf 87971601793166)) (lf 1679437) (lf 7852433461) (lf 17046945820))) (node (node (node (lf 581639) (lf 1144031966787190860) (lf 581639) (lf 581639)) (node (lf 11068532859376786292748) (lf 103366442352672) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 135804250415255) (lf 3244321)) (node (node (lf 96216999387275) (lf 108864268427334) (lf 96216999387275) (lf 96216999387275)) (node (lf 101716973625493) (lf 108864269123654) (lf 101716973625493) (lf 101716973625493)) (lf 57731273252903) (lf 3473755)) (node (node (lf 118208171532435) (lf 120958896668684) (lf 118208171532435) (lf 118208171532435)) (lf 8412670172895966150788) (lf 1958095) (lf 17047076997)) (node (node (lf 1351717) (lf 120958628298772) (lf 1351717) (lf 1351717)) (lf 1695823) (lf 1007707) (lf 139654889177116))) (node (node (node (lf 1253511) (lf 1144052858045300820) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488486564) (lf 1153030366995988512) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119311441764553) (lf 3391797)) (node (node (lf 3288473613) (lf 127558584336488) (lf 3288473613) (lf 3288473613)) (node (lf 12416614552) (lf 17181376592) (lf 12416614552) (lf 12416614552)) (lf 7047258153) (lf 3482023)) (node (node (lf 14563877015) (lf 6493974567954688507918) (lf 14563877015) (lf 14563877015)) (lf 8486430125394151096454) (lf 130857723297968) (lf 139651668025420)) (node (node (lf 8412526037914533249156) (lf 7969714098252183502870) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12396576851988690042896) (lf 140754603163894) (lf 139653413060710)))) (node (node (node (node (lf 286731) (lf 1026937274950778964) (lf 286731) (lf 286731)) (node (lf 11342766245) (lf 1153009475872096282) (lf 11342766245) (lf 11342766245)) (lf 12544308436063486623764) (lf 3178765)) (node (node (lf 11476770955) (lf 124806919012374) (lf 11476770955) (lf 11476770955)) (node (lf 11879702697) (lf 140749837746214) (lf 11879702697) (lf 11879702697)) (lf 17248755873) (lf 3260743)) (node (node (lf 14161191059) (lf 990874390789013516) (lf 14161191059) (lf 14161191059)) (node (lf 138551150149804) (lf 1044942872669454404) (lf 138551150149804) (lf 138551150149804)) (lf 2056431) (lf 3473789)) (node (node (lf 15944730714125) (lf 140752253468686) (lf 15944730714125) (lf 15944730714125)) (lf 1044953874296258756) (lf 1728691) (lf 17046757466))) (node (node (node (lf 7158066364012550996100) (lf 954875283671515212) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 140747823775770) (lf 12550774955) (lf 12550774955)) (lf 52232775721043) (lf 3227927)) (node (node (lf 112711552835723) (lf 140749300326448) (lf 112711552835723) (lf 112711552835723)) (node (lf 29140480991253) (lf 1044938479454978096) (lf 29140480991253) (lf 29140480991253)) (lf 107598678076773038304280644) (lf 3490133)) (node (node (lf 83418980840616371656237060) (lf 846773496364531724) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 97926681079912863791333380) (lf 2072813) (lf 1035922479140667397)) (node (node (lf 2214830105) (lf 7231862348601457147924) (lf 2214830105) (lf 2214830105)) (lf 12249124496039062568972) (lf 16443547861) (lf 113262180548636))) (node (node (node (lf 1630343) (lf 1144030867409764430) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 101165807943712) (lf 97318390292621) (lf 97318390292621)) (lf 972895731106496662) (lf 3227941)) (node (node (lf 113810124955787) (lf 16846127292) (lf 113810124955787) (lf 113810124955787)) (node (lf 6936804533563976614036) (lf 12617973854) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 135805324288199) (lf 3318163)) (node (node (lf 963857191877664902) (lf 1153030365653811212) (lf 963857191877664902) (lf 963857191877664902)) (lf 98530627489893313900199942) (lf 16040911023) (lf 1035926877187244037)) (node (node (lf 88253503491431971867082756) (lf 120958896734228) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 52232238784527) (lf 2072701) (lf 139650057617460))) (node (node (node (lf 1253509) (lf 139653278367834) (lf 1253509) (lf 1253509)) (node (lf 97318524510351) (lf 120957017243680) (lf 97318524510351) (lf 97318524510351)) (lf 14564368537) (lf 3424567)) (node (node (lf 5436219409) (lf 828740406157099020) (lf 5436219409) (lf 5436219409)) (node (lf 103916399648939) (lf 14765457502) (lf 103916399648939) (lf 103916399648939)) (lf 15638257833) (lf 3506547)) (node (node (lf 12416458905) (lf 720654012013346830) (lf 12416458905) (lf 12416458905)) (lf 4899528773) (lf 958547) (lf 139651801792519)) (node (node (lf 10847144904496058220550) (lf 103366442270742) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1728595) (lf 17249067261) (lf 1144013272941756460)))) (node (node (node (node (lf 1138821) (lf 139653278974052) (lf 1138821) (lf 1138821)) (node (lf 11879653541) (lf 990888685379911706) (lf 11879653541) (lf 11879653541)) (lf 121510599237781) (lf 3162383)) (node (node (lf 13624270987) (lf 138003474497562) (lf 13624270987) (lf 13624270987)) (node (lf 797232803100295312) (lf 101166881570864) (lf 797232803100295312) (lf 797232803100295312)) (lf 17181671584) (lf 3457357)) (node (node (lf 12013756563) (lf 1153006176397639692) (lf 12013756563) (lf 12013756563)) (node (lf 4765294659) (lf 140750776680518) (lf 4765294659) (lf 4765294659)) (lf 2056395) (lf 10603429895)) (node (node (lf 1279038238836817932) (lf 7969669061156398088212) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 6107537483) (lf 958565) (lf 1135033558256893957))) (node (node (node (lf 565253) (lf 139652339548246) (lf 565253) (lf 565253)) (node (lf 11745452171) (lf 6125057710773940551712) (lf 11745452171) (lf 11745452171)) (lf 52232641470487) (lf 3195163)) (node (node (lf 7527046280383705464964) (lf 15235252408) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1387172460461588500) (lf 1153030368069730352) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 134705812644005) (lf 3211609)) (node (node (lf 954846693886673028) (lf 103366442188812) (lf 954846693886673028) (lf 954846693886673028)) (lf 125907840311491) (lf 15906676941) (lf 112161864065100)) (node (node (lf 10805829777) (lf 990883187419037716) (lf 10805829777) (lf 10805829777)) (lf 121509793800333) (lf 17114783975) (lf 112156226453532))) (node (node (node (lf 204817) (lf 1144040763014561870) (lf 204817) (lf 204817)) (node (lf 103915728511141) (lf 120958896832544) (lf 103915728511141) (lf 103915728511141)) (lf 1777753) (lf 3326247)) (node (node (lf 7600842263877932630150) (lf 17181409403) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9002857884217955877012) (lf 120959433900100) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 9076870068535266394310) (lf 3506533)) (node (node (lf 2214797335) (lf 1044956069225103372) (lf 2214797335) (lf 2214797335)) (lf 118211393167559) (lf 17248936169) (lf 139650057412660)) (node (node (lf 125905424130211) (lf 1153030366190682132) (lf 125905424130211) (lf 125905424130211)) (lf 131405532684431) (lf 208915598835820) (lf 1026932875830526028))) (node (node (node (lf 1384593) (lf 1144052859253260390) (lf 1384593) (lf 1384593)) (node (lf 792729753094504590) (lf 846773497975144484) (lf 792729753094504590) (lf 792729753094504590)) (lf 12765696388194831515674) (lf 3522881)) (node (node (lf 10805715085) (lf 5903624713299868942348) (lf 10805715085) (lf 10805715085)) (node (lf 1126003273486450858) (lf 140753059119208) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 909421) (lf 3408249)) (node (node (lf 1269787) (lf 846773496498749454) (lf 1269787) (lf 1269787)) (lf 5436416069) (lf 2056437) (lf 1035944469373550597)) (node (node (lf 783718705347707014) (lf 972878684648833046) (lf 783718705347707014) (lf 783718705347707014)) (lf 5839151171) (lf 3195139) (lf 1144027566593130540)))) (node (node (node (node (lf 1138823) (lf 1144026467618357300) (lf 1138823) (lf 1138823)) (node (lf 15637815465) (lf 972878684917268506) (lf 15637815465) (lf 15637815465)) (lf 134705007206549) (lf 3326223)) (node (node (lf 15944059559947) (lf 138003474546720) (lf 15944059559947) (lf 15944059559947)) (node (lf 417827) (lf 1044936280431722544) (lf 417827) (lf 417827)) (lf 811075) (lf 3178833)) (node (node (lf 29139004465171) (lf 720652911562194956) (lf 29139004465171) (lf 29139004465171)) (node (lf 13624729795) (lf 17180639312) (lf 13624729795) (lf 13624729795)) (lf 1941613) (lf 17046757404)) (node (node (lf 88521357582479) (lf 990876590349172756) (lf 88521357582479) (lf 88521357582479)) (lf 13758980235) (lf 8389566549) (lf 139654889250940))) (node (node (node (lf 1613957) (lf 139654889685116) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 846768000148488224) (lf 1417261) (lf 1417261)) (lf 119311441748167) (lf 3490077)) (node (node (lf 1215980696489771014) (lf 17181376611) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 103915996995733) (lf 140752253747248) (lf 103915996995733) (lf 103915996995733)) (lf 8707908163813707907236) (lf 3342681)) (node (node (lf 1237015) (lf 101164465766412) (lf 1237015) (lf 1237015)) (lf 125908377247941) (lf 15906480301) (lf 126455514972165)) (node (node (lf 11208532131) (lf 1153018271562596372) (lf 11208532131) (lf 11208532131)) (lf 990904631520952460) (lf 206715971502168) (lf 139652338728988))) (node (node (node (lf 598041) (lf 139652204544084) (lf 598041) (lf 598041)) (node (lf 103915460010125) (lf 7969876233336327274528) (lf 103915460010125) (lf 103915460010125)) (lf 5973385289) (lf 3522861)) (node (node (lf 2214731791) (lf 17181925456) (lf 2214731791) (lf 2214731791)) (node (lf 319511) (lf 108863999950918) (lf 319511) (lf 319511)) (lf 1908841) (lf 3457383)) (node (node (lf 5972959257) (lf 990873291411587086) (lf 5972959257) (lf 5972959257)) (lf 127007486173379) (lf 17248919729) (lf 17047175301)) (node (node (lf 125906229469349) (lf 990876590483390486) (lf 125906229469349) (lf 125906229469349)) (lf 130855776862350) (lf 9445872513899808129212) (lf 139652205101140))) (node (node (node (lf 1646761) (lf 103363623280654) (lf 1646761) (lf 1646761)) (node (lf 1071953480082833550) (lf 140749837729828) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 16980353229) (lf 3195205)) (node (node (lf 1204243) (lf 7231790286609372577804) (lf 1204243) (lf 1204243)) (node (lf 1126002723126591642) (lf 17181409360) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 811083) (lf 3506553)) (node (node (lf 102815008776339) (lf 891813890819145742) (lf 102815008776339) (lf 102815008776339)) (lf 7047094345) (lf 2056439) (lf 1026938371710943318)) (node (node (lf 1035923583015338118) (lf 120958896750614) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14295916691) (lf 3449251) (lf 1144039661221216300))))) (node (node (node (node (node (lf 90119) (lf 17047175342) (lf 90119) (lf 90119)) (node (lf 3288670245) (lf 7231844337501482516506) (lf 3288670245) (lf 3288670245)) (lf 48933972254741) (lf 3227913)) (node (node (lf 1812062219) (lf 138003474448404) (lf 1812062219) (lf 1812062219)) (node (lf 97318524526761) (lf 103366442401830) (lf 97318524526761) (lf 97318524526761)) (lf 17248788697) (lf 3162439)) (node (node (lf 10134659219) (lf 6493929530858903093260) (lf 10134659219) (lf 10134659219)) (node (lf 103916332548268) (lf 17181409374) (lf 103916332548268) (lf 103916332548268)) (lf 1941707) (lf 3391869)) (node (node (lf 102264984453258) (lf 140750105985038) (lf 102264984453258) (lf 102264984453258)) (lf 14564270277) (lf 2056371) (lf 17046388741))) (node (node (node (lf 1335443) (lf 1144039661758087220) (lf 1335443) (lf 1335443)) (node (lf 3020251147) (lf 140750106083354) (lf 3020251147) (lf 3020251147)) (lf 9003002017000365523092) (lf 3326229)) (node (node (lf 81000833945388945089052676) (lf 124807187660848) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824099) (lf 972880885416919088) (lf 12550824099) (lf 12550824099)) (lf 1859747) (lf 3375445)) (node (node (lf 83417800140907063963435012) (lf 846767998806310924) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 55530505150531) (lf 8389500973) (lf 17046945799)) (node (node (lf 87971601760398) (lf 7969714097152671875092) (lf 87971601760398) (lf 87971601760398)) (lf 44535388872717) (lf 16980549861) (lf 139649519812636))) (node (node (node (lf 1171591) (lf 139651667673164) (lf 1171591) (lf 1171591)) (node (lf 11068532857727317475340) (lf 101165807829024) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 118211661586583) (lf 3277089)) (node (node (lf 96217938927759) (lf 12617277520) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025317) (lf 12617973840) (lf 134702591025317) (lf 134702591025317)) (lf 13208364209916567371846) (lf 3490139)) (node (node (lf 711652314142883974) (lf 1044938477039058956) (lf 711652314142883974) (lf 711652314142883974)) (lf 8412670172896167501956) (lf 1958063) (lf 17047076871)) (node (node (lf 55528894275619) (lf 140749837598740) (lf 55528894275619) (lf 55528894275619)) (lf 52232238784583) (lf 2072827) (lf 139649520746540))) (node (node (node (lf 1384583) (lf 139652338761814) (lf 1384583) (lf 1384583)) (node (lf 8707655931444491223180) (lf 972865486348484640) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14564384969) (lf 3424565)) (node (node (lf 5435957261) (lf 140753059471464) (lf 5435957261) (lf 5435957261)) (node (lf 101716906541208) (lf 120960776077400) (lf 101716906541208) (lf 101716906541208)) (lf 15638257893) (lf 3359091)) (node (node (lf 10805780629) (lf 828750301896114190) (lf 10805780629) (lf 10805780629)) (lf 8486466154191170060422) (lf 140753462198448) (lf 139651667558407)) (node (node (lf 8412526040113556504708) (lf 828753600967917590) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12396576851988690042896) (lf 140754603163886) (lf 139654889455740)))) (node (node (node (node (lf 548875) (lf 139652205232212) (lf 548875) (lf 548875)) (node (lf 11879653543) (lf 990882088310046746) (lf 11879653543) (lf 11879653543)) (lf 12544308434414017740820) (lf 3195149)) (node (node (lf 13624254603) (lf 103364160151574) (lf 13624254603) (lf 13624254603)) (node (lf 11879702673) (lf 120958896881702) (lf 11879702673) (lf 11879702673)) (lf 17181671640) (lf 3342663)) (node (node (lf 10403111059) (lf 828747003226963980) (lf 10403111059) (lf 10403111059)) (node (lf 401441) (lf 8560262135479863541828) (lf 401441) (lf 401441)) (lf 1958091) (lf 3506557)) (node (node (lf 18143888187405) (lf 140747018584078) (lf 18143888187405) (lf 18143888187405)) (lf 1663051) (lf 9224480056518695862450) (lf 1035953265466703877))) (node (node (node (lf 106501) (lf 139651668459596) (lf 106501) (lf 106501)) (node (lf 11611234443) (lf 120956614590490) (lf 11611234443) (lf 11611234443)) (lf 52232775721031) (lf 3277079)) (node (node (lf 112711552868493) (lf 140749300523056) (lf 112711552868493) (lf 112711552868493)) (node (lf 1387172460461703204) (lf 140750106263600) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 107598678076773038304280612) (lf 3539285)) (node (node (lf 117110136283283) (lf 792710505600253964) (lf 117110136283283) (lf 117110136283283)) (lf 97926681115941660810297348) (lf 1941709) (lf 1135001673023848492)) (node (node (lf 2214830097) (lf 990882087907393556) (lf 2214830097) (lf 2214830097)) (lf 121509793849541) (lf 16443547829) (lf 117660227125276))) (node (node (node (lf 204807) (lf 1144031966921408590) (lf 204807) (lf 204807)) (node (lf 103915460059301) (lf 140749837697056) (lf 103915460059301) (lf 103915460059301)) (lf 1108004270019068054) (lf 3309861)) (node (node (lf 113811198828687) (lf 12617277534) (lf 113811198828687) (lf 113811198828687)) (node (lf 9002857885867424759972) (lf 17181409464) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 135805324288167) (lf 3514795)) (node (node (lf 963857191810515078) (lf 120955674951692) (lf 963857191810515078) (lf 963857191810515078)) (lf 98531217785703672605851654) (lf 17114718415) (lf 1035926879268028468)) (node (node (lf 88255274378863047984037892) (lf 1044938477575929876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 52232104501263) (lf 1711436586065756268) (lf 17047175326))) (node (node (node (lf 1384581) (lf 139653412601946) (lf 1384581) (lf 1384581)) (node (lf 97318524477583) (lf 140752253616160) (lf 97318524477583) (lf 97318524477583)) (lf 977398781112287384) (lf 3522871)) (node (node (lf 9731956877) (lf 846754804666581004) (lf 9731956877) (lf 9731956877)) (node (lf 103916399648923) (lf 127558114279528) (lf 103916399648923) (lf 103916399648923)) (lf 15638241481) (lf 3539315)) (node (node (lf 14563942553) (lf 828752500919402510) (lf 14563942553) (lf 14563942553)) (lf 5436416071) (lf 679987) (lf 139651802259534)) (node (node (lf 96218610196643) (lf 882806692101259286) (lf 96218610196643) (lf 96218610196643)) (lf 5839167571) (lf 2105599) (lf 1026922981165400108)))) (node (node (node (node (lf 1204357) (lf 139653413191782) (lf 1204357) (lf 1204357)) (node (lf 12416524453) (lf 1153018271965249562) (lf 12416524453) (lf 12416524453)) (lf 134704738771141) (lf 3211535)) (node (node (lf 11476885643) (lf 101165807984672) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 972878686393663536) (lf 1466419) (lf 1466419)) (lf 17181638816) (lf 3490125)) (node (node (lf 14161240211) (lf 6493974566855176880140) (lf 14161240211) (lf 14161240211)) (node (lf 97322144410151951708749891) (lf 1044953867785797712) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 2056363) (lf 125353251864604)) (node (node (lf 1279039888305586188) (lf 990874391325884436) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 6107553867) (lf 958549) (lf 139653412601861))) (node (node (node (lf 1155205) (lf 17047175258) (lf 1155205) (lf 1155205)) (node (lf 12550758563) (lf 6493992592248802672672) (lf 12550758563) (lf 12550758563)) (lf 52232641372183) (lf 3375389)) (node (node (lf 918828891447050372) (lf 14765457507) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103916265447603) (lf 120958090870832) (lf 103916265447603) (lf 103916265447603)) (lf 128108474179749) (lf 3227993)) (node (node (lf 7822230218758660702340) (lf 101164465651724) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 125908377182403) (lf 15906676909) (lf 116559910576212)) (node (node (lf 88521290481808) (lf 828759098391920660) (lf 88521290481808) (lf 88521290481808)) (lf 130305886822541) (lf 17114783959) (lf 139651667558428))) (node (node (node (lf 335889) (lf 1144052857642647630) (lf 335889) (lf 335889)) (node (lf 97318390243469) (lf 1044938478381236256) (lf 97318390243469) (lf 97318390243469)) (lf 5973401685) (lf 3375405)) (node (node (lf 7600842271574581174406) (lf 17181925564) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 9002857885867424645268) (lf 140750643200068) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 9076870068535266394278) (lf 3539301)) (node (node (lf 5972893719) (lf 140752253452300) (lf 5972893719) (lf 5972893719)) (lf 127007486189767) (lf 16040927409) (lf 139650056749063)) (node (node (lf 99517413499043) (lf 140747421122580) (lf 99517413499043) (lf 99517413499043)) (lf 130855776895174) (lf 141304224522429) (lf 139651668230220))) (node (node (node (lf 1646737) (lf 16845865059) (lf 1646737) (lf 1646737)) (node (lf 1071953480082866342) (lf 891813892295540772) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 104576584825607806998102042) (lf 3547567)) (node (node (lf 11879456909) (lf 6051198665889813790732) (lf 11879456909) (lf 11879456909)) (node (lf 1126003273486450842) (lf 972885284268736580) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 893027) (lf 3424633)) (node (node (lf 50029725442067) (lf 792711605111881742) (lf 50029725442067) (lf 50029725442067)) (lf 5973286981) (lf 2007267) (lf 139652204494853)) (node (node (lf 8486285992611741450374) (lf 120958628315158) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6107586579) (lf 3227907) (lf 1144030865128063020)))) (node (node (node (node (lf 1204359) (lf 1144027567130001460) (lf 1204359) (lf 1204359)) (node (lf 15637881001) (lf 120958628347930) (lf 15637881001) (lf 15637881001)) (lf 9003002018649834406084) (lf 3178773)) (node (node (lf 42333143932939) (lf 103365099675684) (lf 42333143932939) (lf 42333143932939)) (node (lf 417811) (lf 140749837828144) (lf 417811) (lf 417811)) (lf 811043) (lf 3211601)) (node (node (lf 46731190509587) (lf 990879888347234316) (lf 46731190509587) (lf 46731190509587)) (node (lf 14161633475) (lf 140751984640088) (lf 14161633475) (lf 14161633475)) (lf 8389501029) (lf 12483543175)) (node (node (lf 87421577519247) (lf 1153006176934510612) (lf 87421577519247) (lf 87421577519247)) (lf 13893198019) (lf 8389566517) (lf 139654889177095))) (node (node (node (lf 122887) (lf 1144027568740614220) (lf 122887) (lf 122887)) (node (lf 24741897609229) (lf 846773497706709024) (lf 24741897609229) (lf 24741897609229)) (lf 119311441748119) (lf 3522845)) (node (node (lf 9961593089371192508422) (lf 17181728952) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103916265447589) (lf 140749300285488) (lf 103916265447589) (lf 103916265447589)) (lf 9003056068993060733092) (lf 3359067)) (node (node (lf 10256777027746147745798) (lf 140749837533196) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 7822338331541218279556) (lf 7449927759) (lf 126455515226214)) (node (node (lf 11476967587) (lf 103366442254356) (lf 11476967587) (lf 11476967587)) (lf 1062962225558880396) (lf 25233883240) (lf 17046388764))) (node (node (node (lf 598057) (lf 9298185950421209350228) (lf 598057) (lf 598057)) (node (lf 130304812884133) (lf 891800692518862880) (lf 130304812884133) (lf 130304812884133)) (lf 5973385241) (lf 3178801)) (node (node (lf 3288473615) (lf 1044959922616074328) (lf 3288473615) (lf 3288473615)) (node (lf 170427658059798) (lf 140750777417798) (lf 170427658059798) (lf 170427658059798)) (lf 7047274597) (lf 3539303)) (node (node (lf 10268893333) (lf 828744804337893390) (lf 10268893333) (lf 10268893333)) (lf 127008023044291) (lf 17248886961) (lf 17047175175)) (node (node (lf 125906229502117) (lf 6125039690877872898070) (lf 125906229502117) (lf 125906229502117)) (lf 1071970524325265550) (lf 9335178535360133824700) (lf 139652339318870))) (node (node (node (lf 7379454317793767374980) (lf 103364025933844) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1071952929991475342) (lf 120958896865316) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 139103053717709) (lf 3227973)) (node (node (lf 1543675923) (lf 666609716033650700) (lf 1543675923) (lf 1543675923)) (node (lf 103916399665325) (lf 120960776110168) (lf 103916399665325) (lf 103916399665325)) (lf 614443) (lf 3539321)) (node (node (lf 102815008776331) (lf 972878684111962126) (lf 102815008776331) (lf 102815008776331)) (lf 7047159881) (lf 2023651) (lf 1035945568885194757)) (node (node (lf 1384489) (lf 140750106050582) (lf 1384489) (lf 1384489)) (lf 14430134467) (lf 3514795) (lf 1144040760732860460))))))
set_option maxRecDepth 524288 in
private def p23706 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17245d54bbf8aa22efa383c5c90e0d2e161068b84970f012c5c340b181ee02c2592c5c716491b1e25086c6970701345c14b938aa62e4a2eec5c70bb92dee2e58b7a96e708345b94b5b80722d6a5acc21316b12d7601c8b5c985b022c5a941f5809607d20fbc04b03ed07e602581f883fb012c0fe4367809a0d9a1b2c04d06c90d8e026836286d301341b445e58b9217922f3c5c90bcd17862e485e08bd317242f441fb809607ea0f1c03b03c52cae0258b2a85fb172c17e40b7806e02da059c0370165070e25381c2864312941904139807204e209ac039026904ce01c813281ab011c06a44db8946136a32cc0390cb105260248148829701240a5414f8092053a0a6c0490299035e02380d681a3011c06840d3808e034a05ac037016902e601b80b8826f00e409b41478092051a09dc039027512ee25084ba897f128425f44d98946136226bc4a309ad135625184d483c300ec0f041e9807607a20f2c03b03c9079e01d81e6868300f41a0433f807a0cfa1a2c03d06890d0e01e8342868f00f41a342f58b960bd217bc5cb05ed0be62e582f885f7172c17d4b2f8b862cba25ec4a10979130625084c08bbf171c2ef45db8b8e176a2ecc5c70bb1306e2e18c1a980714c460145f38be6004a615c36f17e530a60688093184f025428d4c2580c2049c31086049847144c11c82370b1e10061ff84010059308618e8364983f02540694c1d808e012c13c4c1b8b8a21c260cca17031624ca60bc9c70312288260ac3f90849304e1c18387064130460c4818f1225303e0b882e0981b1514605c39907b5302600e801f0301301e2cd851f0b9f170c2e7465b8dca196a506c037007a0f0a4d5c397164d0f762a283dc8ba3170c2e84921935624840c68a0c980b15142b34a058a82158a34dc6e50d35246e488891b031a2812488c189031e2442369c43d0b1d19a60e585230932168c14c84af055e1b4c3728668980700dc01d828b0452099a600c663055d2ffe288856697fb09b417e4bfb8a8a15825fcc54109ad2fde57a8a7d09562b5a5fac6e50da5181e378860700c1192635281b10ce219225f9c3e917b32f6403046d18da21be43854bf182c601fa5f0c6b30c531c04314470982da2f82374c7090dd215c25f4c1b117d218b2310c7030c412fbe07f813e96ff05940a3460f96fe183a336c6f90cd92fb62d186eb8df21bac2b846658e1219925f5c6410c2b1c0430a46b78d6e2fa6378864497cf1a7c5f2c7030c1d2f8e0b78be181f201fa5efc60f0e0618aa304c0610c121ae25eec06107d62f665ec860697b71adc5ecc6f10d412f5e023827e8c9b1bc432647938f221e4c03f418582e201fa0c1c1850042060a5eac28b17a7151c13d4429840e0732210c4210af210a25e8c5270ba52f3e15482a71741178e2e485510bc52e362e38b8c8d631be435846dd8dca1b725e6c5cb0bb615ec17a44cb8936132a5e5c34b098d2f2610d82ea978f0ca41d64bc587320eea5e1c38900fd18ce3808632978318240304bb188c62ec25dfc5cb0bcd2ef626884f2977714bc2b046e18a8e159a280c6e10a012ee62a382768e0f16dc2f045fb8bf61c1a5dbc2330a352ed606783da97670cf41dd4bb187f2113a5d7c57b0b1a108a5d6c5cb0466154417a85830bd11afe38986be9757150c2f343fd87f60ff40164ba98b9617a25d3c0c90529114610e8294889b11442c0844c974b0e841cf802c9747128c2a583610b72136a5cbc399172d1756292859d0ba91b1e109820d097517fe2ff86c68d831c243604ba1873a0e6c0164b9f8052060218fc099063e045c0164b9d894a129c0164b9b8e1a1a5637286948bbb11f429c85dc973305f40bf802c972f14f45b34b958942169c29984ba9727033c5c8c23304f5132e1a584ca971f140436286e50dc12e3623d85a90bb12e2e23883ab0d7e1c4c3484b898d7e1c4c3824b8783ea15340fc4b85809607d42a68b468c131b8c3044b8386320d9216bc03b041a06f40f242cd859a15ec16b40b1806e09640584b818c422dfe381864296fb0434085858e80a7015c029808501492dee15082f496f3151c05c80b10a5e023c11a851a96ef160c2c6844a94c32ddc530836f14cd2dde1b8837b14bd2dd601c816900fd2d66268838516b12dce0de81e296e30b4416685af043213ca5b7c2d10b6212cc1a14b6d809a0c741cc836296d7083c106826496d30e041dd4b678b9608b428d4b6582e20e2c5af4b638a962d861cc851a8003003c0008407065528d6101820714692d660258b5896bf012c108807e96bb04240994b5b821205a40994b5983f200ac1b34b5782da06da5aac04d070a01fa5a9c25d16912d4608482c502652d3e5a480b3169b14f41324b4b81ea06da5a4c0370161192e381864a968b012c5a24b47841a012c0de81f8968b07e400c807e9687012c10781fa8d0f1c043434b41839617f2349c5c70a66169c2ed4659820e04e22fec3290b42028c24c84b10da217f432c8693167f091c27f83ac967b154c1ef4b3b87220eaa59cc35b0059091e2948246966f0a8416a44b9894212e233ac62d0de21862300c6010ce92cd619a802c9667077c598c4a1067a1302597c59f0a4e173a123c0a3048d0b9630a87010d390b8e172807905c52cb62c985250b9d2cae15381f8965316642e04b278b8a0fc42384b258b52177a591c0a30325) (q (ReplayFast.packedGroup 6 0x184c5e08007014d35ae0b1821105cd195626281ed06a619f432a4b6186860cfc29a8b609ad300bc07385f89acf133422083669abf038c017804101fe180c3108d5e9acb142428c83c09ac7009c01181869ac305b40788bc29abf063c0944d5d858a04da6adc4f30982356629584f29aaf121c2b346318cfa18c26aac407062a0caa6a9c073016535462a485e89a5b021c6968d129a9f15cc2c084229a9b140c28783c0997714f465d4d4b8ce2189a6a4c17105d1351e1b986069a8b141c28c82649a8714ec2d585de9a83045404582ef030d34fe15282e69a7b12dc1a14d3b822a163a69cc0ff025134de25a81e49a6b08340fa4d338886052a698c4cd09e534be08481349a5b349c0544d2b811602ca694c083017e029c693cbe50c2d349604180be9a47105409a44178966105c1a14d21811203bc0694b39880233f422581451671347e10b81e29a3b0a641574d1b82aa344c08186190c5a04fa5e1c03d178522160188035110934662d883fd0849345e06f80dd148134560b482c105d5344e04380be9a2303ac07089649a1f00c401a8033135934360b482d49a1701ec03e82e899f301d467c4d0980ea341e03982ea9a0b0fcc1f7885c89eb164c2df86fb0dea1b742fd84c709ea173a681c16305d134062cb8599104133fe62b85d099fb10042274cfb8b0616342274cf980e60ba267bc07b05d11c4e1c0871299e300f401b83be999708b46788cca99eb05ac09d4cf3845a0be2678c57b05f533be051819699db0aa417d4ceb81ea02e2674c1610299339e310862a99cb152c28d4ce381220602670c0ef0171337e33382b099bb16ac18082a10bb6142417d4cdb8532336609282b099af08245e045e38466178c2c182fc99ab164c2e84cd38b3a312265ac5211969334611982fc999f0e541d64ccd8d7e18da665c53b0606176a5f3cbe70151052608781489993144417e42b5838a0ad2663c5b10b1d331605183ac9987152c2dc836109a9330614c86ea997f16ac2ed4cbd845209a265dc2290a3532e60e582ae996f15442f44cb5865212c2659c1df05a932c6177858e995f2e9428d4c4b8b5e312a656c5af097132ae2cf85ce9953115c205414782be051a653c2a105f532960ef84ba9947126c3754ca185420bda64fc23905f12cce2d68b32993b167c2e84c9b8c0a1c1264cc6070c31325e0b2814c8ae319ac2b84c9588c6324e1fc842299232e242394c8f82da0ba2646c333083d322e15082d0991305840a34c87874e064a21cc3ef0871321631086029907077c29b84c089f313e42e74c818aa6146a63fc3ef081531f611682f498f70a842c74c7997b20f9a63bc22d16f531d60468b4898e7075c1324c718b6a15242f04c6f8cee1a82256cbf5095931b622b85c098d72b7c21989fa98d31ab43874c6786320d8a5bcc59507e6115c5bc4c4188fa310211ac3f9083d031611a80c504f5319610981f498c705a41704c61857604ca62fc32b0ce2018221cc4570871317629985a70bb11a8e35186f298b708cc13f4c598bfe182a5bcc32916f1315e2fd86f498ab1654629c4df0b7d314611982f4989f2df40994b4f8a422d3a5bccb790e01313623e84949897077c1674c498a4e173a623c5f50c2d31162d684b8988711e419e83f908c616b420f4bb3873214d423c8bb2988314e42ec4c3f8122034a61ec39907ad30ee2a885e6987312b420586ad0da930de29285ce986b14d42d6833d097130ce2998b8c9863164c615c52517de30a65c485ce8d371a6c3624bfd8a7211fc2ec4bef87e60e542384bd1842a07a25c5c39708e12de62058b6f8d0a1b0a5a8c10f028d2d3e19484ac964f03cc06b471386320d9a384c41308dd1c0e2f985f88e030e5459346f9808a30aa37bc5c517151bc601e8b6e8ddf011c61446ed806e2de2373c037169d17f629485fc8dcb172c5fe46e380822fba36cc21b0e1110a601984288d9f170c5e846cd82c60b82000c37700011af60b48b50895b126425641278062049a263c49b098d074e01981d2839f00cc0e741d1806607420e6c03303990cb601a832c865700d4195432f806a0cba054c02f0151029601780a4814f00bc053413f808204fa095c031025502f601f80bc817f00fc05f40c1807e03020f6c04303d904b6018812c866300d41984129806204a21a7c045069d0d460228350869b01141a64353808a0d4a264c49b0991181638986048d471c4c36c46818dc61a02309c6e30c25186e371861a8d1b1b8c351468b8dc61a322fbc6f10bed19fe378867e8c5b1bc431646238de2188a33bc6f10d1519be33b866e8cd719dc335465d8cee197231fc6770c7d1ab636786ac8d2f1b3c34b463d8d9e18f2280c6e50a010c5e37283168d531be437b46678df2199a342c6f90d5119c633886848d4b19c435e468f8ce21a9233ec6710d1d194e36686528c9f1b3432745f58e0617d233cc7030cf918d638186348be71c042f945718dde15c2305c6ed0ae118163738570862f19e418b40618c160182301c60500c117e63018060802717e400945f78bee004a2fac5f50025174e2e185d2965b170c59644738b8a11ca23bc5c508ed11c62e2847088eb171423a44af893212ba258c49909612d062948b40984301346104c1f808e307a609c4a518252dfe0248b7e97f3128c5fc4c2f8a5e3012506c52f14192f561148bd49757) (ReplayFast.packedGroup 6 0x26e41558aa313d2017c02d805701fa00a403d807302e205b419f8aa7147e0e942198e8b125a063c093861f0c4a1a1c3098e3f06a13a2e0108b489a870d446a1832e9d1307fc5568205150a07e45c384d49d0b13440fc4dc980b6015c0ff80fd004e229c4548e83154e3a146e489b9191e0b8c51f82ab054a0b547448aad040a2a140fc84d30b1e045c50981891b8f371c0d84e899cd227a402f805b005234f455084071aee189c35284611cd227a4743c431155537260ff8027114e22a40b48b7d05ce38f46e48a849d0b0b8c2bc8573114e22a416385af14ea08041048a8512e62ab2741c1ff1a913a060c68e5a9cff0e241a14e7d8e1239ca73dc1e11bae079273cc18d125a39de07a8e75876a02ca738ce71125939ce0b8838b08dd39c61d28e6f81ea02ca736c42f155539ae0c48a3e9cd32a4c0b181ff05d1399e059892c9ccb044c0138d85058e34da731c1f9150939862018407067e2a8272fc31907020cfa72ec0e7074e029a72dc085014d0f562db83d49cb30dbc1a64e5582aa2fa409f4d2981b60e9c1e68d289c9306640a447b38106036c05f4709955639247218a3f08d6118c23684031552121c20a870908f226e45528aa101d61ecc4968e5513d2395c509818902022e0272bc10f0295395651f80ff170206245098d2b1ca701d4728c2e9159d1ed60448e508f670dd41d3818f0f6a192424187b29ca303bc0594e21833e3882727c4370699393610c8b549c970f94350869d0cfe1854195800f017d39267218a3f08c611b40ac8155137227a4083814a9c8f19d468947298e521c9403f4e458a9e179a721c48d155d39061ba83e49c7f003c0534e3d84022a4c1628a749c7704246914d47808a351a71cc017003e01fa00ac015003a01fa71bcb7d02690b1e16382b90b1d38d61b783c707c938ce1da8413067d317e022831518bd04de09b82bb0592163a718c54b09ad2d6e1608b5a9c5f0234047851a9c5b12dc1a04e2b879a02fa69ec3891a792ff61068bfc9c530f2405f4e038062380a713c03102b60dec7014e25833a360a711c083074e02a2710c1650291387e0778b4897cf00dc07a807e87cf0dd407083a701062f9c1f34d438cf21a221eac54f0bd10f4e1828d4284e30f4c1ea851a84db09b4138851a89f70dac03b867b1aaa0e940594249886604fa121c24309f6092270ec38509a2308235bc1b10d6e118270dc4b505ad335e019815700820dfc66b4e199b9e04a2691c16b1a45385e10081b903a1385610f82170975384e039807708dd024e049826d01a92e060d88b810251384616482ea9c1f00d41bb8bc09c1b021c05e4911922223ea705c5ab0b4e0792704c26504d603dc0594e0781222e7268dc0dd1a35381620a8d0c9c072f0431281289c0303bc04480d09bff08542b24d0d82be041c09a4cf78946128410f8cf709e522fe18a88be91270b8c68682e8910322040c488929be314ec2bb8df10be2176a6fec16905d1220e0188035110537ee00e8063016537e610d82e89bef022406a4df585aa0b8a6f9c62f027d37be03d8dee9be30c1417188b89bdf01f41754ded82ce04ea637c15708622f8609f8be108c122fe2178c6e917322e445f4deb821204e26e9c15f1ba5183e30781b09173175c45c48e58bae23926f4c0210165379e0aa813e9bcb0e2c2794de38942129c10c81e49873086413348e38a420ca461c48db91b6101c4714de182d204ea6efc28b0ac50a6e08e829b05610e4e290832707260eb26eec21f05c1376e20a8cf4994b17ac2f24bbd8b5e32924b9c38517792586020897312c11826304846098df0dec1e3834d18de0f926ecc5030a1209ea35cc68b0d71375e29b84b89a6705946994dd58052052a6e9c107026537460b284431b95373e31386a508c12ef61098bbc9b9b0c641a14dcb870611ba6e4c4d303f1111e22384490b1d25ce02189731b92340c4c14dc98422260a6e3c6430c42049a6e2c10702be052a5fec1bd03c116a62d48bfc9b8703dc5a44dc1854e08dc17a4dbf82ce04ca6dec4c1043212e26ddc4f10ac936e60b58b5c9b6f03dc1df4db58092011c0d447a98f5236ce2f78baa9b6305b41754daf8bde1c1a6d6c02703c936ae25185b90ae136a621283b50845369e2968cc7860232fa2b8c3f9198d15ae0e585708ad315ac28185689797126c5e54da5971211d26d1c5cf17122e2a2decc570b7936860b1814c9b3f315c2e04d9d86c216e42254b2588fe2c926cdc08b05f12d8e2518b62966316b459846a38d46131a6ccc6670d521bac15884050b81365e27385410ac136560d98469092d1c1e2a187069b2706d424b45719a3a0a642b846d597ea1b1234bc6970da936461c483469b1f0a643024d8d8be231026c5c21f05d12cce29e8b329b130a8459b82cf02d204d26c3c4b7084912b625686fa994b14dc6524141804e00840a08cfc99cb0d9c1b18b6d19c9361608981110b1d360e04480ef169202cc69080d100230e642a98cba8017004400583c9017e0d346c0c67d0c3935fe07080a70c2219dc1e4834c9afb07cc2a682769af703c40cd81b69af310546b74d77880e35d607f812a8787140c28783be877b0f0c28383bc9ae70ee41d9851a8c9303ac32483e49ae30a9c11b82fa9a970db418a81291a960caa6b7c167026909ce1398cba9adb14dc25d412d81c600bc0ac812d0c4a))) (q (ReplayFast.packedGroup 6 0x48c553815b080e2a841c4833f074a2a94073837b17b912ce35083ea8247100c05a89b915520e2c01488a71152048c4f4816508de12246e88445147e2a8c6c28aab154a056420b83c706de2a841d386488247054c07e8123024e0aac549812d82e23772091c38b01fa187c3148d53091228fc237842b1bcd02d605a8a75137204b409181251b523724496818d14262aa40878117022a27a46a584b50082100c01882c9004e00a445388a9080e2a841a18aa5095212cc073837b0b1e180c3258e171d053726010801f01ea02cc1708aa7080e2a846d8c3b515510b861c582e09b53048c2018031059203f40148a3f0312063c509892d1552043c74689e9008212d469b8aa71c662a845528375178218bc6f3842b1ce6121c5674d37880e39841da8aa0825b26e409684d313d234dc51f8aa91b522a9c7468db106f62a926d8c153008200c416480fd1782189409582ab05c62a4a6d4cd531c72121c7294d37937204b426989e9155213ec71c8d371a9712245534d37954a03640a9804100620b2407e837b178218940958c5f855636c454944fb82da2a4a269c01f021e284c0c4818d147e24b40b08be6825b01dc1b5838507160e245518aa5154e2a840ad84b513d2043c0968e6b142512d61c58aa702b60e14551836b01fa38f4269412d80620b2401088a71152043c509818d125a38940598975074a317a05ac9b900620b24010801f114e22a405a89e9021e284c25a812d147e058469b8d4b09f606344968aa917ce03d471280b31cf20e144ba83a5154a2a845518c5f81c2317a6a5c029080634f455084071a7f390c55344fb937202d44f48d3716e204b451f8161096a0b2407e8021002e13ec7018aa101b22d545518aa51a96039c1d28e669a6f229c454815b154e2a4c7328d31888a39f25b8c0271a6d13ee05a89e9025a28fc0b084b513720b2407e801f114e22a46988bc3154603640228e02825b12d405a89e9021e284c08989b90592009c014818916e22a841c48d3d096e38b427d840303ca0e9415585b1025a36a44964b7196e22a9269bc04500862a8c7428a8496e302d44f4810f142626e40758d07154e05941c58b709a0f03ac0c4815901fa101c5c04b719372056438480b513d2229c45484b5022226e401882c9004e37442378aa3085611140228d851cca2aac2fc8d3716e20f1c34384c306a512d645388a91a7e2a8c69882c7154102d645388a91b922a8c6988aa1016a0b1e1ba8aa4816b37245518385005202d46b384b500e62a4c010801f002e009c45388a91cfa100416382e6896b005c6a98b54816b22a44538dc9154634c455089b9154e101c74b80b5152612a40a9804100620b2474a80610ce20cc41d28d070969357e0398be7125a0e9c55244b582a60b24010801716aa02cc0b6892d1abe28fa05ace97096a12a44dc88a9114e37245518d311542101c0a9804100620b24010801705560a940ef8d7705a218943408bc1066203641d28b55016a05b449680e3147d3a5e45488a71b922a8c6988aa11372054c02080310592009c0f282ab1aee18945e08a931d2b005c06c8b5502da3a4e51f8e8d81d62a9268cc021003e005c0138d189a630e14010801f002e009c0148d3d096e0ff40f282a50b6234c42c74dc99372054c0208031059203f4010801f002e009c0148d3f1b922a9c7468aa1071234f425b8e2d08060ff40f282ab0b6204ac6d48625125a2f04748c0e715493a360a980fd004e0c542038e691aee0aac0f284a9065e38f433d4e6981fa187c71ec629049137266a98d8785d22a4a6a9c171152534fe1b8836d154e13ec5504c0f886e2aaa378c63106a113ee1c58027005234f425b81e5054a34fc37844d382a60104164802107122a945508d6909f624b2164c2c915250b860b78be68593303c556820914ea009c0ff84d303c2079429b8205150a07d41148269059230d40108d5305c1134e0ff8027181e2ab41028a8503f2082453a801f002e008416483fd0806016c07e88a711520aac09782c71372134c0958aa30c4e1a946c38709154d361e73489e900be016c71e4c0f803e005c013802105920ff40ff8029114e22a474689b91b922a8c1c28e85150a080453a8c0f0b620b1c2668d671b0e13ca607cc0f03ca34dc6c34e8d825e318a6e4cdc91c7f0aac1714dc982360b242018e6913d2017c02d81ff01fa04ac31386a51b922a8469f8aa71c7b10cc2304d3f871200a445481711cfa105c6078d3f05aa36ac6e7c4b709e5372607e805b0592100c09586250d0239a44f4805f03fe22a418a8dcf065e2a9c25481711cfa0e2c60784f31a7e36aa164ce6913d207fc0148dc915460b8c15582a51c7e0b244dc8e8d05aa34f471e4e8d859226e471f82e3055637245518e6913d207fc01485af1cfe38f65508dcf1d190b2671f82e3054a07fc01388a7115204341648e3d0b1e3a0e54284cf03f1373e219805f00b635dc2038dce9c7f07fc0138aad041229d471f81e30a62372455182e30556009c556820914ea07fc1028a8503ea2e1c16289b91c7e078c7418aa7045209a473489e900b603f401488a7115209243158aa90c4235cc6bb834515413a260cd8d829c7f009c6e48e890ae638fc747c52b09713a366a48aa69c7f2ab41048a7505c6077c0ff82e9004e37240ff8aad040a2a140fc84c305c639a41048a75058a) (q (ReplayFast.packedGroup 6 0x284c08389e9016a28fc014810b021a048c2598db1125918ce01480070216043409180b5147e03ac08389e902aa04245098041059203f42fc86150c5204fc215863315461a944ba8d13078a0d8c03d8d868d4b001c08389e9016a28fc0aa80410052042c086812301d60b242fc8633154603f40848a13096624b400f801701de1a94553816b0d9b0e0c03f46a581fa0b24003810713d202d451f8029021604340918155008203ac2fc86290e2918ce003810713d203f405a8a3f02aa18a4607813e89a7021c71444cd8052001c085810d024602d451f80eb020e27a40aa8041059203f426985f90c52133409f8aa308560924553816b07161c22269c007004e00a401a8033154229d469e84b7025e0792266c38501fa0b2400381091426041c4f480b5147e00a4085810d024612cc49680eb02aa007c30a8629027e10ac1b18a93078a2dd468980ef12e9048e1b5837d06de2ab40918aa28967062c042802f01d6055402085f9058f18cc0bd4123914e22a41ba837b15422a9c20b8d670b1d02d6554848b155d001e55284b3024605842668aa71372001c2038aa1016a011401f8aa312ea0e040788e38816b26e407e80210966043c5098123099a2a9c003840715422aa473c82c7016a2ab41bf82c90d4a00c45e08625024e0aac3668a92800f048c35284b3021e284c05a8aad099a2a9c1bf82c7137200c416480fd0042009c45388a9000e134c0c68077125a2aa47378e251cea0e944ba8aa1007e2f0430186250cf234fc09540078966048c0b086a5016a2ab42668aa706fe0b1c4dc82c901fa008400f80171c0604a4022803f000e00243128aa312ea184c34080f100fe0e045508e5d1ce20caa091c6a50966043c50984cd154e0b1c4dc8a3f154a048c6838aa08247043c509818901fa2e0401882c917d20e0455181230df12fa6554810f142606240148e611a6e0e9449680850c1f183c05346a58d4a12ca5eece6d15451a9645388a9154a03ac07380e1147e24b4712897489f7101c5508aa9070234dc748892c896702d455684cd154e0b1c4dc80fd13d213ec2598aa1080e3a1c09486270d4a0dfc23044b389f627a405a8aad099a2a9c16389b901fa3a1c5ee8a3f096604a45f4861e89670dfc69884b31a4934c60208031059203f455280eb1782189409382ab1bde2a4a259caa906fe00c416480291cc234dc1d2892d154a038c6a384b29a4b2aa41bf804100620b2407e802915460e0469b892d01c62f0454986251c7e049a62fc3a507c92f766478a928987130c2628e6289f727a402080b5155a133455382c7137200c416484fb154610cc5ee8a3f18be2a8469880d901ea03c46a3892d12ea2a9430c83c91a49317e2668aa7058e26e47348c5f1aed34c655280b5155a133455382c71a6226e26aac92d1aa739d45544d3180820dfc1648021155239d44968be91ad12f765568aa706fe00840c78bdd125a2aa41c680771ce913ee4f480b5155a1334553837f058e26e427d83811542101c7438d309a7f0cc415584a90956079453a4d3188c21acc5f4c6290dc52f7601882c90052063c4968aa91d1a34dc30444fb93d22f7402080b5155a1334553837f058e26e401882c9003e005c3178bc101b213ec03f4bdd93d2133455382c701fa1c56743813e899b0b1c05a8aad137200c416480fd1c8628fc2668aa307062a94075837d0e2a134c4f480410bf218a409f842b152605c43844715816a2ab4552837d1c8628fc07584cd15460e0c16389b900620b240148be906c60f145ee89e9021e05945098e390e2a25d401f8c999932344a5eec031059203ac5ee4be981d6110c5ee89e88e2b28fc07589b900620b24064871516e12f760208b719782191632381b0899b2a9416480b5155a0b1c4dc80311c8628fc0758d470c8a13344f4810f05c2284a266c045016a2ab41b989b900620b1c1648e43147e03ac2fc8629181e1b8a170c18903610b1e4dc815902b634fc51f4123878e2aaa05ac9b9003e048c05a815902b628fc1708aa6816b048c5b880b5137200c4164801f002e0b1c553838b05c228fc6a9807f0e120364077842b12ea2a945f486e313d2043c2218a131546021c1b78c991c510b1e0918b71016a26e416480fd002e00a416381290c4a1a042668bdd074a36c455083771c1e35545518b5509f713ec7494bdd937202d45b8812300520b1c6f484cd859203f469842c78806101c5508aa907120ed419f4123937202d45b8892d02462f741638aa702b635fc07e82c91abe133471c80e309f628fa6bfc2c901fa0dac7488e029abf03f45b882c91a63036426642c796e20b2407e801f002e00a41c58417154234c44f481531aa601fc06c82c71c051c26384846e9a630e2c5b882c901fa007c00b816500fe03646988e0306da2a8c6a5c7091ba134c60878a13010a005c1c5801f02ca01fc02e8159147e2a4c6af80f11cfa2a944ba842b08862a8c18a8d7e97bb26e445388a917ba054c0ad89e9154e2a4c6988d8497bb24b4748892d024602d407e89b916e20b2426689b9016a24b40918bdd074a2dc407e82c91c060dac0148aa7058e2a8419f841315512f765b880fd0592380c1b581290c4a184c01488a71152029c0428a13022e04542c78bdd154e359c551836f15492f7607e82c9099b389c55244b5899a0d92091cb71137200c416480290806) (ReplayFast.packedGroup 6 0x3a1e17e81a50a1214646a883be9d0b100c2404e8381ee02e273ec5030a1e0eea36bc6d70cd6347273cc31b0689177e2ef82fa9ce31bd433282b09c4f14d425c8e27097538ce6de8e33067d2e7e0128b9e9cdb0dec63c44bf897612fc1c083190a6a0cfa735c07700f606da734c4dd038a12ea733ca1f149606244e24e65938a398e50f818d12750d7e026835f00592ba603e846e8d471a8c2df4ad981f206da45dc8bb116e18124facae913ea10dc56c4e6180fa07e272acae7138a101c56a4a97952e0c3c5244e5387e211d2721c049008e069a71fc4e9042a12ea71ec2a71b620bf2719cdbd00fa0e240f084ba9c6317141f886e89c5b0ba41694e2b80f2084409a82d29c53033c0d24e2783b22cd26dec4c11b7a0782711c28b1725387e2978545073230341eb8d511a8e0efa70cc5531769385e1cc852f181a35441e04e119292289c6c4c08b016d347e1508d8902122cdc68f82d09b130a846c481e300f2085c09a82d09c0714c42b34c73845631ca6fbc23316f5368606483dc829b36840a6815f05a132461ca8c91180d37d644982ce9bdf075c0e14dcf845a09926b8cdb11ae1373611485310a3537261c283629b63008c01381809b3702dc0468d9a979b14ec1168bcc970305645c040d38702034a09bc169026d308e2e58c228def0e5437b4bdd86f62f7263fc59d18fd36a60818e5485c305541704d2d81b634b2005c0e1001505060368140828f041c0a344d381c2134a6cbc0e11c5509260ab82489b0f03847114d7f82d238426b0c21f1ac10c5e24e83169a6b059469a4d2584323492268c38509a130fe10c8c3e8d4b0c043524d19825e34626bbc3891c59359e1098e849abf0e1c7194d5d8b6e32da6aac1691ab92f2e29f8bca9aa714ac6cb4ccb8606332a68bc0e11a2d34460768d108dc7054c37146bd80721af213ec5f104f935460448e1e9a97059c6974961807e25826a3c3811b9934fe0778df69a7b16d46a84c838b5e320a592c5391649319e1c08c66970b06f45c24b8387022e0a5b9c03b16e52a861528aa09a77063c4df4cbf82b6386265ec28b19790c161828cbe830b086c0c24d398a9a136269bc21503c134d6222814a9a630dec07685f89a4b0e246e746b9885e349435c84609a4b10bc1e3834c9a0f01040ab8606984f01f403b85470529024e07980d50126309a268c4d106c931ee2a2856518af141c1ed4c3f896e07925eec3cd07c92d862988564955b03dc2244aab81b6020c1e68e2b05cb0b941f24aa78132025c28d4aa58b5a2162551c09907451b1e36381f895430a8c0164a938056078a542c1bd1a6929d62a283990a5e146a509c525072a0ea24f4c5cb18f51bbe6038c5718a909b62978399181a09b407986ee915332ac14c8c9a914f1f7c3ec84830fc11f6e0b381b68e13108420f85b116b909f62968b8c84eb09f428882748d4b2dec2d585df8a12177a164c2c9077519563868bf5096113ee25284a1068513360788c3e898703d4224c08b1691105e297821d17860eea164c53d16920ef2091c375062a0f1c727411382a634e2069cc6706322d82002c00500fa01e4069842b1a62034c5ee80050892130c0028123000a01f401480d308561a944f48107022208846838d2481a7001426681131542105c55380d315461c2469b86a513d2041c4dc8031021e284c002807d059200a43ed84fb1cc20e9455483b5125a3a043088607008619523edc11315421f6c20b8aa701a62a8c3848d370d4a27a408389b901fa386242cc52b09751f6e35289e9020e26e40878a13000a01d4010818d1aa9044e08980050893085c5494113800a048c26e8005044229d425580d315461a944f48113089222a408888a7028a105c55381071372101c19187db0ae20b8a3edc4dd0fb612ce29584bc8227105c55386a513d2041c4dc8407064613740698aa30226001403e8029096634942b984251526085c53a84bf0956216220bc0d3082e2a8a384c6a513d2130c556837f1a962a9a261c4c30009105e3528d4b13d1034e35289e9000a01e403e8029114e22a4069837106da0dcc5538aa1155a105c38484451b09034e00280d30cab048c54240d395262a944ba8021000a01d40228aab01a60f141648217043e29d455681b90ca92aae69b86a513d2041c4dc8031021e284c164819d147e06247498b70954b2a941e78aaa954b00145528353098a1332552c6a513d2011469b8107137200c416486870bf203845524d378d4a27a408389b9021e284c002807900ea01f4164802100ba01540ad8aa7152608446a58217043e2a145518a75155a13140dc8709085605145558d3712ea021c1e780bf1b020d4a69bc0d3078a1952698c709154d34961b18e3106cd045e08b8d3a9a0f15cc6fa4be981062fa2607c0db12592cc629a8b3097d3036c0534b758a6a12ea38ac2510a351be618a8e588d4b12cc16e8a848c670f1c72c44cd955a130e10f8a9289670014091c211152502d603c8075036d001e01a83751781001655280b5147e001c08389e90212284c086810b059203f40108029024612cc4968633006a2a8400280ef1aa500163198005099a2ab401480070216043409180b5147e03ac0848a13004e25d43528aa309a60f2430c867709860d3a352c633006a2a84003802907021a9419f841b15511a963198035154203f416480070212)))) (q (q (ReplayFast.packedGroup 6 0x14bc1d285c305b2122c48888310f9e3a3440349118b3a1ec42e8870b0d52170422f85bf09ba173418587110c021c1435f84030dae05d43e788070a8e159414081a3034a0c446868d510c1e244216cc6a90b8211544658acb09221bac16c8c8f04222a3a139c5ef048a032c2ce85d10e161aa413988558a8e201a139c5bf09ba2d841458806848b13fc12280cb0b3a17bc2e887050d7e1c2c2e583a50b86173420182e3176a151c1198273061a3acc5658ea1116a22cc2438d7310aa2b2449a86d702ba183a139c2330a8e032c2ce85d10e0a1afc2e5828b180630745b186d702ea33445ea82770b162f3c1394b63846617bc065859d0ba21c2c33385cb07e20e942e18b631dd2388c7724bb58bde032c2ce85d10e16199c66d87a890ab255440f4245819613fc2e688551d3a091459ac2331ddd091674e80cb0b3a17bc2e8870b0d520fc429785cd166a3bbc28887a90fd6149c1228281178d2cd674e80cb0b3a174438286bf0e161a1415085cb07e217bc2e6840308ea1b5c1c787cb10163bbc2a28e171c3e0f5c289848b0b5e068c7438447064632a44084855819616741f885d10e161c1435f86a90b9614bc2f7840302ea11d436b838f18ee2cd42a382330a36128c2508e1f10a6315442a4b358a5e33c42e585ef08061f2c0be817f1016151470f83d7181a12840268d5104e20efc11b8b3491771c1435f8e9707e21c2c342870d0d2a38c227fc0cb0bde16742e185cd080613fc1718481159622dc2e883090e16199c77383f11176330440e48bb8e0a1afc17183f11d2e05d4382870b116e22ec660829719a2200a27fc0cb0bde16742e685d10e0a1afc27f882f108e202463b83f10a8e08cc3eb8eef02ea11d436b838f176a20fa27fc0cb0b3a17bc2e8870f0c7a1c2c354870d0cb61a5420185cd0902149477a88370f7e0a8463b87fb102617040518cd102ea06540c98407061e0eb427f8eb09deb032c292859d0ba21c1435f870b0d521a1438686950bde0fc474b8ef70f6216fc26e8ef51c6338c46674ef7819616742e887050d7e3a5c0ba85250e1a196c34a85ef0b9a0a8463b8eef05ee088c2848239046602dc3f587a90146091c667893b038a0c8c19482c30982205277ac323065220e42958cac9de70a042b24ef1845a0c32773cee70f7d3bbe17e82f905420c32122c0cb0b3a173c38586850e1a196c11185090a323ac41228809013606342078323077d336e66d88029dcb3b943d24eed89560cb2775c18d123d2d8e5b187aa9dd3336c40f4ee799b62092772ccdb0f993b8e1be83e496c71edc3dc82990a7a2d8c65187c29dc30a846684edf82ea1b5a76ec04b009a136a76dc51904cd3b6638585d09daf0e541d54955853225520fbc1bd03ed3b5629b84bc9da711542e0460f810a038c0c5860e9da306ac1884dc7820205646e34ecf806200d42074ecb8d4219fc19640cb8bde032c7654ecd818e03ea34bc697199d140624d853f0a0112b625685be9d9717c441e4e71824a39c4764c59718d93b1e1f78ca89bdf165c6f74ec58116061a761c0210269045e08b81869d6f1afc23a4e999bd634340d14e9387e220da718c18d081d37be24d8e308caf0a8c32b4d998a9216d426b4cb388ae10324aac5971b311c0e1c3833e8daf0fc41cb84748caf08ac6f74231846207cc0e1456b99062ef41c4833e864b0e641e0411f8b5e32ca065c5f10bde3adc761811f01960a2c41584030f8a0c340928e9318a1032e41588711836151c11985970f421e742e58403172609ec13b885701960e5c1928cd105c615ec2c582a7055200b42b58dcd0f8a04e45e78125090227122b5c82b07e2151c11985cb10022ff436b851b06361304439851d893215aa192c3f10b2e05d43e2812508ea1b0c3338ebe823f17bc2f887a11d861e7475b887107e2151c11985cb054231dc17e880102ea05fc0be8b9d0a3a0a042ae855f155a146c1c784750d861b243548601023e2e842cb83110b8206ac22a845710d612441d7822510ea31546568872844b07cc75c411f90e21f140ba83f108ea1b2431f86c50cb61a543cd879f0806212c2408657014614a41138225032606541d583ad048625540d781ad023e0df419282090e05147611982a105fa05fc438817518ee0fc42a385971726215c1cb84750d861aa428e8bc78aca1b5626e85be8a3b21c41f884750d8a1a5440084030a3a14bc29586d510963a644398241178d3b0e2f785f10fcd3b0657183a712753afe14c82b09d7b141c2b24ebb9176198a36bc51d0a5e14ac425887303960ca436b84b08dab14bc29586d510953ae62dc8bf89d6f17bc2f888189d673acc53a4eb5879a2602759c4a11c3d3ac605185290489195e0ba80a30a52091432b86bf1d2e21c2757c07900e60a52756c0a312693a664008e990f893aae1c883ac9d5327344a2818f14a93a6642584811d3128fe62a8872937314242888564925b24b451f818f13713a9e29485009d4b086c14a4ea386360e8a750ca4509162b2a74fc1691a5d3a7611682a105fe0bea63bc2ff18ed3a6e11982f89c4f16bc7134e99814602dc49849bb937628540c68930876f0ec41db851a8dab21cc2d083290daa3a5e1f88e909d2b287c525818b12753a4e154813905c626fa748c39508e9349e69387b29c1338bc059426b9c12022c13546d58daa12c2746c3991c31) (q (ReplayFast.packedGroup 6 0x33444044c7f82c2113a634c457065217546348c7e9cd3301c1614e338b2216fa22ec28b08b937be1ad83d69b47060c695822d04d13646240848e9a6f17bc2f24cff87e20ca4207480d87e2147c6d142c38b5e16c4161880d058616bc2d88573196e218266cc0cb18e1310674b8b890ba9156e2ad851a90bf0dd45f942c38b5e0b0c62088148aa314bc5db42c390be16bc2d585b10b2215ec2a8883918ee31443fe82c30196334c3858af10d52151c2df84dd177612022a8c5730aa2178606585e090bf16ac2d788730b5616bc2d8885f188315cc06585e495df153c1eb4adf87060d9a470c5ad0cd120ee2f68baa8def14a405186f6900b20ec2f78c3b100923061f984831b4520a629685d8897716b425d48278bf6335240ec35507b91d5e04180bc8ea7096455646ff874a397a34bcabb137a101c55946698b32199c3548d1d1cd23c622fec3950a52028c1d58375199d13660b38b5c88bf0c34567445d89ba07a6297856481a70b8c2cb8f3908ba117c40d830301a613742df86fb17ea07a406584c588fa2bc20f4c7ab0fda100c40e80a3169e209c29985a703d202dc01280231c6507a649f85d71275079e5a783290d2d034e22f845d1e72206c17180d315ea175c57740d38f560c0c33486ff03ce169c29984b917fa171c20180d3105207a472f80cb151a131456f41e98b4e032c62040d389422ff42a08eb909b2034c11b8d371751079e5fe87ed0b8e209c26f85fd1052207429684a303d2079c03e8eb909b200ac11b8ce48dff29f42eb8a788cd307145ca882709be12ac414852d0a82100c0658ad71776364222fc45d1e72165c171829908be137433483030dfe336468e87a7038a072c5ca87c08dff0a642cb86630cd61bfc2e080cb118222f430284051e7d19a614c85970f62336433180cb118222f4749860488bf165c2df86f50cca34740e2829919b21ec418187a70cd21f0429985a70976139c3e18def0f7d11762cb80cb08ba117c14c87531ce21f123a9c42b0b86238222fc597105633fc764445d8196165c20182e31de620ac3a9875710461eac2e88af10e161c1438886a90d7e18042df85c108ba117c41284811e76271c09d8d950f993cee1d2840715ae0ed449f8ae5031e063407383110dae082c63c4ef39e7a0a64065859705c617141f88f3b0f8a336477986629e7717142cb8f3a9e7b032c1718f3c9e7f100c4e38cf51bda125a79ec59710e2306c79dc5d1117a255279cc2e301962b3a79bc0211e6b01cc0994f338ab238ba35cc3710d712f3e2978cd10b162f3c5db4ef7965e072c77b870a9e6315145dd4c818466320259fc0a30a5616bc27384b909760c8c0e28b3e9e5f0fcc2418b8a80072f8400186089e5b17c40e74f2b890630aa794c52f0acd2ede2e58bb69c7b08dc71e4bdd81c22f72005c36f001505060328140975314ac5d44cb58b4232d2793c52f0df92d3e2d08b4e979b0c0c5e64d61808e3582792cb5500fe3c8e02383dc9153167c4544ae989ce30d21e0c3c1077a35341cd8e7f1775105e2978561082e159a470c45707de165c2018ec90dea1ba445e88e102e22ba41734f218b5631023c4c5330f113c7e0518948897b139c25e4b3d819e2cf2782c5b91e093c761458b609e370c641a04dd78b5a375a6efc5310a8e377a78bc2e315e5032606480fa9a730d2469c4ba98a822ea2657c545195d2f860ab8be0884716c420f842306723c5a61fc1bd187d3c662cc85be9c2305d47084f17826201fa182c463091d073e29d8304837306e40e74f158452151c14582769677028c2948b3a9e27113c788c5b917053c3e1fc8463089a113c2b985b917061092786c46309253216642812a9e170b0474a41ed87f207b2784c3f908c63bf2783c28b0acd194e29685f1180907b62318d9c839f194c32781ed18aa073a662c3950a523312782c36108a53c0e283850f0ac513662a084d89e0313ac2dc854106b2135277fc455092d14d624f829d0c090cd629a8ba1066a00b277ec5b9089d0cd619a83ba9df708b414a414f8a8216e427384d4822304440a74ef98a62158a759c5411d653bde33382ae89ff165c27f4c9b8932326c6034ef586b60c8266fccdf0e153ace2958eb29de722f46c74ea787223a9a778c21303f53ba655381869dcf022c7374b6f881a2dbc2384ee5819e154c70c851904f53ace27385629d63033c0d34ea18a62099a743cd3f034913e627c8e52985330a44d54e319d06159a70fc5b70b1d373633a80be92ab25543854b638a862d8a6c8cd910ac122ee19488ba9b8f086c6474cf18a8a159266dc1a70346024406a4bb78a8e2eda659cb0115f2101c4e84cad8106036c0544ca98a8e373260ec20f052909b61368c2e978f3bc417e46ad87de115c3564bb585e2146a5d4c4e70ac92d8e2db8ba8951f14bc19246fd87320efa356c597024a103435686fd0b8124461808df6822f2a9c08b4789807a00ec26044ff87de32ca139c1891b8d09162ce85c309321baa065c5ef019613fc12282730b3a3b9c2e882d98cd61c42139c8370b961e243c6852f0b3a0a8463b87fb18921c2c38886a90c0216fc76484dd10ce1f8413988130a8e08cc668817d02fe2e7428d83af174208944378c55195a21b2139c5c108aa16fc26e84910356204c18885471de5091612284ff04e6032c2e6830b0bde16742e8870b07e2) (ReplayFast.packedGroup 6 0x43c122472584ce0c32253cec31691091625384a5006e0912372c16d1791180e0b68ad88a27058c6fc45058086081430144fb84ba354217ac2f51112237c58842f58a16144c17a87cb04fe141427d858b0f9e1c9417e8841111a0b7445045058a16144c023804b04fd0bd617a86e50a0a13ec18488b485eb1d2437285050a26162c17a88d918060c32372c6e50e921f2a372c50b0a26128c3728b4704ee0a2c45d46e58a16144c372828b04ee222458846e589f6162c2bb82d3059e141428585130dca012c46f827b11720bf418546e589f6162c2bb82d3059e1414285851304ee09fc02388b90dca0c2a46fc4a3094e083c0fc48d991b2012c285851317ae23662c588d891b703c43ed48b98072129c2528091021200b2445c1890ef5141628284fb1171222625184a710cb084c0fc4505916a13ee28288651a1613ea432c2e319ee141401e85890942129467c88db162a0ba403d8065068211e42114655878a2e0a2b1c51f0b361954603450591be219467b850b0b1214142bb85630196239421281691111158e46f886519ee142c2c485050aee158c6fc8169084a222c472c4a10946262c43048df99ee236e0b8850b0a0a2222432ccf70a1614144328171111337e42b248659112219246ccb4d19a12226285850519ee086c2b248659bfa33dc47288df11ce23642c485771112109420388db10c9239667b88e70b16128425385771be2078c4728892969b05f40bf8b9c96670efc24047498a26162c25384a50e8a1d244038b9905f922ee25084a711752c5628584a1094a01f410d81e90681236e25084a30196218437788629117236c445473198061cc2589c0cb10c92c4628585050ac9263e0b081b69317137c431496f90b62134241885c917708540f14841821e381a34dc5470d3520b63e084df0f851e665e382f68f03140c62b477b99be173a3bbc04d1e451db64c583cf16251c0658e8b150792263a37dce19174d1b361c183d685b3327416c82b28d3714c478345f7807639321b1c3831a66110c01483628bab137c27a45b1988e02fa2d7c04d0d9916ae08d842087a30e5c797869b07a115d638286bf1d210f7e26e8bca87430e8406683de8a93128c25084f289c7149476b44d589b6135c18e8dc8899708640f14471854e08dc17e43cb9c5e02c21a3c395068d0eae1cd8550863714ac6e08bb718a20c6c2bd8dbc86b3004c16a82d1042e323a1a3c473199a2c8a194c53f09950c5e09c8deb19d90b0e2928caa823f0bfc74e82a1023e312c5998e9e848b022c016423f802601bc01d803900da38b2106c20d1c5508ee11682ff1699029626f8bca8027004c2b98d36802702942d885ab002621920f8c531197904160df823a814b0b0c0528c07020a1c2a052c5ab014a1f9a082c6a90209004e2c882c30026073660381bb8e161aa42df40c7849a370a052c013058616ac2bd81050df61bd45fa86c10bf62d3c05281bb1cd221c406388188377301c41e4105802638ca063ce8d19a23b7c42b40a5980e212a009c5b10b220aac161882d068e15d43cc8549014a1de42b9854109ba135476e8bf9020a3cac42d83590fba004c04d8c131622203c0f8807f036a3b32009c3470aea16442d882c3105a1e642a483950a3e301c386869507560aac05281050ae6150426e84d51e56216c1ac801309561de476e8bf90b5e15ec6098b1116c22dcc420880f02ea07c464882e900fe0f34063896e820b0b0c2ba85910b6220b41a387990a92301c38286bf055602941ca84dd0af62134661885b1a0a11d40ba8840802720b42c882c3180e1c2c35485c1058620b428f83470aea16442d887990a92301c3868695072a0eb450980e70e1619b415580a50ef61ddc2b9854109ba13541a48bf903d6139427180130ade3414304815705bd004e28f8c070e1a1a541ca83ad1426039c5fa84b10e0a1afc2e18499062e11c423a8c9b010a04140dd80130bee193c35081cd047e0fa2052c51f0b86139427184dd09320fc419485d518d23104386870b0e0a22ec5fa86950d0a1afc65a82451426333c67f840b1d9e1c0408280e7010a056c60e81270f02189466186130eda029411fc3cb047e3a9a3ccc4e509be138c15588490f321e5c4318c1d86520fc428f85d518821c3438588bb0d2a1a141228a13199e33fc205810501ce056c61243478586137c4378c1d0aea0d1c2a44c1d8b6221722bac2c309be13742d8857510ba21bc2a08c1c8aeb14bc16184df09ba16bc2d8857319b2218c2a084d51a8e1594729884d073215d2729c52f09ba0b0c26f85b119b2218c2a08565105a301c38286bf1e5e216c60987dc9b6f14641dd4cd98586137c66c85410a8e205a66cc4dd183b032c5dd45759b6e15dc2ba851b077e38bc1268b48982716c43bc857309ba2fe410785411dba13541ac8b1100fe0a3c4074b118af215cc2348143089d21064198cd1101d20b62d582c309be21d42a084dd0b6221940658bbb068e212a2f0c0f304de3072266c19b09990d1e16183290b56032c1d285af0b6215e42408b111cf20d141a38c13091d15262f08549105d17862a485b119b220b22a4c5ab0b6215cc729884b108215242f04e538b62394c69e88429ca70b0c2c885791a7a211c3eb8c070e0a17ec35f86f51ce205d472986d7071e20fc7498c6d10893a4e2a583611e0a067c1ef4e718af6))) (q (ReplayFast.packedGroup 6 0xbec39685290a461d8c3c785a71b190bee17d822d05b21e54181803500620b8c4df8ac31596106c18b42fb85660bec63b872c85f7004c16c87950a5236343b142b385660bec2cb877485f70acc2b6802f006a0cf43b18395075a1a4434c86bf0cba11d40ba880505f616643a642fb85b21e5401983011d3a0a8439682fb0446091a19ec59105b21e5429c8b2508fe0cf42ca878e867b00bc01a8031067a2cc44a589d304ba0b2c6de8023004e3cd45a942b385b21e540178033006a00c415981950c7618e45fa86950d0a12c4667878f0ec6158c3ba8b2508fe0cf4598894b13a628a41658b5d00e630b22b1c3f11d9d0ace3cb880502ea1cf416c8795006600c466889111d36178c6ae82970e9a175c3bf82b305c60fcc75d42d98ac61da416c872d0a4e164c39e878511821dfc6ae8796881f174c5c48f2e85b32014368878f023e1d344aa87630f0a167c2b18769006600d40188c9d05b21c2c382856f0d0a1afc2078f2f0eea310c3bf4955900a1b443c7811f0e9a167c2b187690a4a173c386869512a9047e29b822d05fe3a740ef811f04d51b4628f8c070da226a24aac02f006a3aaa2b1c02f006a158c3b1852512aa1e122b1c78513d21dd401980350ac62ecc3c749e98b3a0fc476786851db126a601980350b3612c24aac3950ba62e6c1d648d983f607f403e802b06c9005e00b88d89263005c5a645af802e16ba480c017179d108e00b842291cb005c79248e3802e32ba19ac01706690d7e00b835e91bf005c71348bd802e2a820c2c017030922ee00b8b389153005c67e4401802e1002406c01718450c7e00b831e8db3005c36c479d802e2e923c9c01717410ff600b83fc8f23005c5ce4789802e2d7a3bec01716c91dce00b8b54805b005c016407f802e01fa3b8c5cb03051d964988ab7074e2ac2379cf190e721bca3b0c5c91c3d0bae00b858705520a9c1168cae84f715141758e19019e146413d827f07ba0a341478355168a06cc0a181a68bb7382c2ed4659808a19623acc16b16210f4624183d08b43168440647578b3e3bda3aac59d18510836009820c8ea3172c640474f807e2c5226ac50f09a914862cb8ec683cf14840f3471b82a61c6a252c36d11c90eae25283aa87ff0ffc77a474b81b61d5a3a2c01319151d0600989e8859f004c16742d580260b52168c01305a116ce00985b28e7f004c68f473b8b8622a21e0c52f07810536009814c8e7316646c747378b32330239ac017071608745f147339b2e2fac0d847318332051a38dc0ff024d1c5e0098e1a8cb303ac46f42ad874e0ab21ecc15301fe10dc0078df284db140c28383d884bf3cc4617821d0a8a0e641eb826d070a1522127c25f049e09c22dac30b061a0bbc169c01305a5168e009841d0cb1154e2768a0489d70224737434d886e36a2007c61b0d1602fc007834c82d305a463044db842e0b146d68d54897b00bc06d85f889670e94189833e885b172c1508daa8743033c2a98c5a85d7005c2a985b906c2136c59e83a103e62e94200814508a50ab607188ba847f00c401788f483970a6403541bb93a2063c4a44071804a00a40c3406f861e293a036c377065500f60ab8ae68077055c09f4037802e01245f8401b81c20f2406040198a8213ac2b04017802e072c3994017847e00dc00b87510b2600640dd8017006e17443a84019802e137400d874b0eaa072c00c806f09be168c3a740178396005c3a2403987e611d200dc03b007a12ca00bc06f00da0bac2da806f00e2005c254801b002e00ec01e85ef17ed005e01d803d002e12cc00b859f0b86150c01c803b0bde36bc5dd8a7d117a271c3be8761055a2cb438586a90dd62ca42168af2802f01bc03885ef1b5e005c00dcd3d09e5005e01c89c7007a2b5c0368017003601c45e484bd08de0d9c5758407029631ac3b845b5806e072c3a045a383ea3662035c5a3197100de3c485cd00da01ac01c806f00e217c42da87930e2e1cc413e8daf0ec21dcc3be846f08ae00dc051871b039e1d2c1758125138500de3c48773007200dc48081250e96369c3ac45b583961d1439d85950e6209f46d787350e6e1ce465283f108ae16d447184df0e7d1cc623e8a0c8e5f004c59b44bd8a5600ec01e84bc8e570a645e3471b8e5e1e2439545eb85023b42173c955165d08fe150823e839717ac4d481cb0eca11e450641cb8bd626a4398806d00de1e443ce871b0eaa0b9c0e547918bd626a43c8871b0ea91e462f589a917921e442ca873105323bda5e4c03b007a16b42604bc789322fb24d4c039007a30ec65b85730b021de44d444c18a5613025d6c573084926a601c803d133715cc2c084268ef3121c212475d93523bac50545eb8bd61de43ae492391f6268c0c5899a8ef317bc61d41b9840206e22f5c779187617ac6018cb7175a160c11f830c8ef31de4069871b847e0a843ae41cb806e00ec3c487910e36072c0518922976f168447147898b4e1e225d3c04b008e1464287827e97330e0478d4b4f82fa0aa46684b1581c2001a588ccf5002638da4c5c5c70b960c22126c24d18e9239e12c830c8de31bc437148e5862a0d3246fc36f17810dce1b98bc08c3b187434783e89177062c72d48b9843e2f0a450c37b07ca2f6c230488d82062f82444cd2504cd210620d8d4a8bd3142c2bf85e905e91f6e07a87da8e93058472442458092) (q (ReplayFast.packedGroup 6 0x2cfe29685c7120609642d485e9167d09465ce85e683cb39ec0f2855504a12f3e2c985bd19a92dbe1198efa925b2dbc4964bc98b262ece1f9833c974b02443c04ba183e61e72543c9d1150e29625cec75d0bae1e125c4cc1914852e1e1818cf280972e4c1d0804b1629280e4d08919031a280a5b7c30f14892d9652c8a8713a22a7620a8b04897b00fc25e40c5970e031253dc5070a1e1582370cdd90dc129e649a89bf031a286247dc8fb14f6081c54e49d593aa29e405c49d58772297a4d3c6d10ffa269a47dc20b13a91626018802f11f515de2bb858b0b1215ba278c4f109de01fa5afc5070a1e1592577c52f15dd2c661bf837b1631049e0ad812692d3011401f896896ab0c3c5574b5387fa32340164b4d81fe2f825a2c581083d2cfe7998dc2820b146c7178104967b16542df4b39845600b20ebc17d04d6075c4714a338a0e143c2b348959aa202dc04783da90f7225444e818b10f5276e5198959031a276a0a7c2290a8e09e41338565037a359c16b814f168d2cb65968a4a966f2e645d48b82965b0c3c54c43c38a5e0f0a592c29306192c6e1f88b6e962b0a34147807e85270a44149807e9623151475e83d695df35342b24ab78a5e33c21e1c3c30acd2a6e54d89c695630e7406a4aa1879a0f1c4b446f186de1bc2399c0870e652a6e0c7893e95132a244de49c183122702539c399183d2756104863105ae29ca4a6c9d5031e2532175c58b05d51cce075873294d705f4535492f82b224ba54ac099030d030607080c082d3042c0b447ef82a635d23b6c0f50ed91b460ac87ee8433086436843ff8a8a30f21cfc39f07fd222e2948b3e8007055c00144a18b3e222a18dc4a106351dee2cf877a94bf38bc52f4a93834e390c087802c951b01c41b24a8b879a2c6a037c06f153d2a0e1c1836494df11140d34a6d8b9632c252fca831691295628c81c30f39293612e8b5300ea078a518ca9b061e29324ecc7bd0f7e120c3dc428981f62a2a143c289050e01fa4cfc9cd14aa06245124963945e27640c48a6c92bb063c43d48f192ba23c40c689628383008c0e086e6924729bc4ab818b14611db66f48d6e8ec7297c52147018ec61db4380492186160c2412e82d2922303840768978918303940738ab88eff039449141bb837629622f3c9210efe24444cf45e58bca179c2c18cc883c30f1c0f040dd91820372487c90f0316062447c4a8b987201fa16ac8bd05a923ae07380ed01c223aa544c18f126529ae0bf82a70059275e5358951031e275a543c189144d2a0e29e82530a35230607488c08c8b011c6c180890c8924560c6894884d314f41344911831e245247bc91111ed04662c1811894f302cc1318e2e92070964741475d92061d72516ca6b13ae06245164a699dde0c2a52fc9bd0312285a52bcdb1181226960c0879d13492906523830f1529283652a8945031628924a3c21f1a91226e4a38a568f2b08e406a42a99b820aa43ca46458b16162432248819102226a502c8bd05a1273e6e0802c935f05ac69746cd8a9e1b344d7499980fa01e42374903982226740c58902921f243c0c78998928f251c0c789ce859302b405782c893d30b2c13349e5859202ca1b4c38306d1277e2d68d6c8e2b27b416e8a8684c3098438a496b8a0e3b6a48ec1651cad0f3e534896b079e297a47ec031006a00bc47e40e381c624724e9c1ff03f618c24d7c36715dd26b6021804113bd26a602189e681c703a4071491d81c603b4072891c92cb0f741c18964934b02441ed499585ba2a224c4c5091b6d191608c8790800f03ac0208155000e19124bbcbfd1bae0b5a4b2c54f07b625561ee839f06cd2446074891091ef244407688f6897b12f430a87b2841f012c107807e9297056c575492f8e5a270a32fc0470cbd249650b8933055a2aca491c0db01ce25da166c21504360b3248bc97909a62ad2071c91701c603ac4974917922e039c52040dd81ba259406d89169237011c077807e9223345c6888976920b085410d82d281bb038c06e88ea91ff164c19e47fd82b21ff247bc0df12d523d6026838100fd23a60818c6e9183037c07288e88ffb056c0a989e48fdf05540ae899486e701141b947e98dc6339c08944a58792134c6c084a48f2f2a641038a788c6318c41058203151518c6541820515390d4e5468203153d092621982490c620d4a3cacc9f00591e3e0518cce8f0b246c491477f8316062448243d9879e0f623bac36f078e0f623b4c20313cd1d8e38083cd078e26223a6c31916ed1cf618185dc84a3128429b851a83c30dbc72741bf84a206fc0f0472d82b605744d0471986fe057430446d1896e2a4c6bb46b7876a34aa34cc15d0d6d1a461ba8ecb07c919866d088e48cbf03cc03f465d8cba23fc07588f48cbb039c07189a48c9b012c109807e8c7300d4019802f1249178e5a181c2802b005471c81868bbf004c15083010bbd165e26e8f188b231ff42f787ef177e1fa227cc59d09f1163e10586088adf17a42c745638be2369a154c2a902fa0bda214c219043e0b4a136c26d0acd02f62738e8e801b037c330865f0c9a1854214800d0179133e01780e5178103061e680c089630854167447f981a3804547433d872a369461b4321899e2d1a18bc39b06410bee0178033006a00c44d788f7076a26b216cc1b3036a01fa159c7850e32201415982d90f2a) (ReplayFast.packedGroup 6 0x1ae065880e802f36cc194806b014a047414b8b4f10d6215c3d083f3072e120c00b82a118ee3344400817502fe11dc3628bf50dba151c0dc884b07562eec01684dd179621d4273823105b621ca0dcc54710d60fcc42b8483072e11dc364863f0d8a196c34a86c305561e7c3cd85c5014614a437b83470bfa0ac40ca83e3035a21d46a9887309322de42ca83930dd60a7c14e812b0c3e18942f98bc1044e07241234017802e06e411985cb10960b5c400830d1dde028c70842d79e2a0a2c5ea8ca90f6a2e9c4b58eb305ad0b6e0e285230b2a12ba14bc11d1031071e09286ac823b02940358329075204740e38cd5054233444278c770a8e05d41cb870b0e0a1c3c35486bf0c7a11d42b682970daa2eea14bc7f902ea211459181ab1da6125a0e3c2a119a205d463b801717ae071c2ff870f05b5071e1f981c6823b0ca41d48b4f046602941fa8eef061a05d40bf8c511b820a5c08e88230f061fe40168757063621a208ecc51052e17141f9843b1e5e17fc387811d07bd10ee1f9881f0fea149c27e43f580d61a6c1d443df8d9e1fb21d4c0a510222f5c40542db8d9e1fd208ec70f0b3e32ac27b860a814b21c40358329014a219c08e8c770ff60b6c42e8cd30e161aa42ce8c6d10cd0b6e63b87fb0d9e1c2c35484790b26170422a848e823b21441508847102608cc6688c7702ea05fc6c487fb01460474240895685371aa463641d9853214943bd40a580d60ca4052881305c62b3c05e830c814b20944238813014a0c343fd8d9b1e3d029642382c3014a1c2a0dcc0bd061a2cc205ec28b0a8e3ca2052c6a90b2e377a035c3290b9601ac15081b90b8a0a6c17a886b1626215c3d083f309060e5c63b8801103208cc5a78cd102ea05fc23b86c50d861b7435886a9017a212c2a383ab005a076443984990b2a029459e86eb10ea137416d81f31a7210ea05ec85710d6120c1f9839708ee1b2431f86c30d521b1434a80cb0f3e1e6c2e2801305561bdc29480a3068e17f40ca83e3075a06b41918547056221d405e8873093216542df86eb09ca0a7c64242b18906171429f80ba853706e4194806b0542004c17a80cb18ee0a6c1cb8bd70ff21e0c42d85270d9e1c3438587050e1e1a5435486bf0c7a20445a78df719a205d423a83ed0ada1d04158884508f215443c985bb0b8208c422a82cb1a9d0ac60518ccf032a0c8c08d877913350a6e17a82a10fea213c36783f30e0a1afc4058cd102ea071e01c8e91071e154441f41b990e20ca403582a10b960bd40658c7710a2219c3c687fb10ba1b3c2c9870b0d52204c1198b4f1bee33442a3817502fe0474423855108f21e4c0ec85c110da315422a886f046207cc1658d4f09a90476367870f0c7a1c2c354870d0dba196c34a85930a4e004c1c880a3075a0654191811b023a21b4445852b09720f7c437411d86461e34052886f0b8216fc22a84ab084a090c1fe82811af901ae194811d0b8a06e4186806b10d620ac42b83f305320b8c2cc88b318b23cba035c1b9061a0ca408e806b0fda207c4118527081d01ae64e870b0e0a199c35f81c71e5e1e0c3fc829900d620444348e9b18a20c6c53541c78fea213c29383f309fa05d474d880a83730ca40dc811d0b8a21ac589882b10ae0fcc29882991e5e1b0c5e388e110e506e6194811d0372207c5eb88228373032c11e859f193a1c2c38286670cda1aa435f81c71e5e0a6c14c8d1d1e321704158837f17c2048416f846103721aea0e3cc9d0e161aa4333859f0b8a20d442783f31e32137414c8d1d178e07144ef8852823b047418687fb10262cc41718d9b1d5a211a08ec871023a21444128867019621740e3886d180e1bbc385886f0d52204c2a0845d1e31071e57484f4823b170c42888470f161e1c4128867019614941c882c30b3e0a6442e870d0e161dec1fa86950cce1aa4090811d1a3a07145948f1908b2137410489df10da12ac0e383a9075a35a404f85f2906b032c42646ad88ae2c6a21ccdd316ba01cc66d4329865210e45f1850388720ca43568835171e20dc28188330d5a1fc441780a30a5a194c5fd84dd043a13fc0f382951072033c70c8d5309de2552281c6ad0fe211ec2d48b8d105e140c051889512ad20d62f883289037039c63c46ad906a14ec2f881cf171a206c356883297c717b47224b8f9e420c1c2ee4521968221b227fce131b2510e6194883b06522e3c4188835106617c441b848313561b0c34286b109fe148421c812506460d2c40d880500263c8405e882f16f220e215ac5a7056a13022ecc52d0be217625c7c27d065336cc194883c971717bc72245eb94b225240c58a2687a317dc13343299b6620d4194883707e6201c0678e8d105e14942c985cf0e161c4419e86a90c0205d42df84dd18f617ac0d243299b662f8c41e40bb8696126c1f98b8b07a22e3c36280bb04461b74194827e89eb30d443784dd069613d25f1c837106a20c45ebcf2f0bfe1c3c66a4ba785162f5478a8ca90f6a2d1c4b547139e4e1c4c1ff473b8b5a3a3a1fac49d07ea1baa27ec59f0b9e1cec38284fd1d6d2e7600b8551174e24025c7c397171e3cba1fdc3fb19192cc600b8b4f0aa237045d3879285cb03841728d1294072c044ff8431160d15de2bf8576865307ac194490f921e280a1d1c0b9169235cc1db852f011e0eea0ecc02b0a56076428d8b310745))))) (q (q (q (ReplayFast.packedGroup 6 0x6e24585231ba6005c75c8ab7074a14a40cf848705c6116c318822107422e0c5188a9714820dec00d845d15560c3c49542218be207a4285850d002e148c171848708f214a40cf8dd3028601241d283b507da0c3412e8d41015e3b5411085b300fe111c1c643ed890e0de4171863108b623dc1f68ac707d60b0c5ec45298a5e14a42918dd305c6243c55b8e868a4714bc29185298a8e1592291c48b002e3ae455b8487089a2e0c1d08d3f034d14862978ab7002e068469f83f5090e11320fbc2e3125907060e089b916c21b9c5b5854103ed13fe2e584ff1b9d147613a8f151aa107066328a85038113fe6f1826089fb220c17d888504c113de49389b3031e28f21e7c44d089e16e41b243bf8b962ed21d0c52f16be0efa11fc6d10741080651a8a3b040228da00dc96901ba08fc53085f918f218541e7896d0036298a27acdd31bd60682274c3cd17e50d6e12982630a3504661bd88e8819b0d6c06682710456046226ac2f70e9a0aa225cc5730af2113a19ac0e105930f34689429f928a0a7c5124297877a1e4c164403d93ee2b8c50f89c515ce010401e86e3020600c41bd8be10c5239545c18d4711ea38fc0ff8d31153100fe5718a1f138a2b9c4c0803102b60dec01f80e11931000e72a89f7052e2b9c020800283ab013472f8381063223d45c18343066a13a40ea8b7487bf110436943cf95420f3a1d0c7fd134e055c4c8437987be0e8458b8379161512be1fc8bad176112ae2558a6706ee296a255c37b06ea29721efc37b07bd128e50d89c1148d11de22d82f508ba00fc30482d706ee2b4222ec8ed12b6063c4b3445b925e1cb452443f597060fd41df80771841116663c80430082279a08cc4011176046401640e981da03a45284457976205021a4ca530692288a21dc02b004e0d9403d813287ff2ec42dc8f0f06ca01ec5ae435786ae278a1fac6fd15620efa1f6c031137d0e4e045839287c7178c13343df86ea0df458743ab950a2e145c843a9875226dc3718907031e27821d4c76904061b8c4d843a186ee0dfc5864347868e294a1c9cd63115205140c3431782fa390c6e08a9308020d7c18b43919c2a351a1aec35d1346056c529438f86f60dd457b435d82ba05644e543579326063c48543498316250a1a3c9cb031e250a0ebc1d714310c9e6e98ddb089d0c96022803f12f90c6e68782da85eb29244e1818f12710b6e4e98a9714821cb416bc37b0c110b0e021803f12e10ad62318bae856328644df81891489050609d813919ea050205dcdc11ac5005e00b8bab0175093607b824d1ae50a7e0c689cc853717941944017817617b400b4231938e28840c6893e844f186c3d941d7831624d20e3c02309e601dc05941778b2616f205dc01704fa0ca400b81d7053e071c62e822702ee02ec1d285390782354414d82b105c62b6c50f8ae313020dbc1e482e4817708c405d87f90fee1fcc2c8848316f108c6429881f107e1fd45a0884c838f005c194829f03ae089c23e847b058608c40e380bb81a61714680882110b602ec6828d530a3a21820e3c3971a021fe43fb87ed0906071a118cd010ff62094433884710ba08c422b81251a0a0e440518529081a1aac35786950cd60eb419182b48587034c42640bb8b8a25bc421885b10c614a429f880f0a8e02ea158c4491c26123a14fc5f1002d0a7605b8f3701710a6e63383bb073a2db403b8b48852f1dfc4758936848f2714525818f127508c63fd8825108e148442e41d78652005c2f8822703ae08c40da852d0a8a194c228856084630ca400b85f103ae0ca400b82270be214b42a2827d0ca6158424b84ff1d5e08741c588e4844f17c45e641f3926a34ec522417781a6217208ec0cb10b9005e0528b8b002d02961948017014a05dc15080130eee0474113877710d6212c438839510322d3c0678b93074233440eb8e190f02157c0ba8b130f3a00e40f981bd0d8621d425d86a9147d089e0bc8545073214bc1ff8e170e263c9c2f4835d08f20d5c1a18ba91c7e08c20bcc5451aa2303444a417782f2005c194817703af033c1d08e1907ba2d6453d41778652005c0528777023a20443f585930d9e1c2c14d8176823b3a74498811c82f30ca405282a10026005c17a80cb0eee05dc5a780cf17260e846688e1907ba157c0ba838f0f3a0d240f981bd0b7621643a083ed02f2369466a417990de1754436417786520bd43bb811d0b86004c40887430e8e203c40987eb07e6164c36782270a4e1c34385870510121a5432d86a90d7e14d40518e910b8216fc66784e302f205dc22d84dd0646075c121ce8f1029075e19384e5095617cc6988242823b15142e5822d05fe3a742988b9703ad029605280170652047440c42278a8a14bc6068479172e3544192411d8eee2d3c1d0811d0391029605280170652172c2a28cd50e221804113423187b62d9c37d422785ea0b8c5678af1061a14c4701828107960c4449f81ab031e125c6ed89c6837315d416140a5814a005c19481b90393388c5c983a1061a0a345958c5083730294409881110060fcc2e1859f193a1c2c40b82991945029600b83290eee02945a783a1023b2e8470c40a58652005c40882e30eee204c052830d159a2b2c2458487148a2b24218842f13da2b146e9835d137e062450c817d02fe273a052c54b09462e5c29882eb07e61e64404817511fd) (q (ReplayFast.packedGroup 6 0x92c0bf82ef12623c041458b6707c6238c01687931d460c741c6407980e6374c03c4073890e005c22685f10386000c2ae855900e605cc0e0804d13160c24592830d034e24c41aa828b01250706039807981d207ca039c487002e11340e180030aba15645ae8109028201ec03c80730afa15fc2dc8ee916de146c6108271034d03a60e180030aba156400b84870392012412280e9038107260e18003002e1564556855d090e0964226804d01d222d40e041c3838607540e48dd31cc907260ea80030392123400b81c30abe06cc73284b9089a03e422b8ded0afa160c11a80e311ea2a3c10a88591731075600181c30be2239c56541c98392070e24581d7121e075c001855d0ab217c40e185cb0382239c44041c386120ac20e0c0f7038105060a0832683830934704414f8c5a00ea001c5f10005038e1fc856f083e3c4422640b387f2109a01ec13b027201cc745402b87623a8a002c0b31d51000e0028017085600f4015814f09b2066c0cc80e3061a0c24178853104ce05f40bf83ab091a06cc0da82e3007e113425c85f718f618c40ea8379000506fe4ca89f6816736e4248402b807a001400b808b029e13640cd819909863b9c07a8c0d091a06cc787844d097201340df830905de0bc412e817d0166075401581c31cfa13440f441bf807a053c26185310332066c07a808b17aa07041718714829f00141718b2c807f12e4649403d800a038c17181e5091a00f46e9819d1cca0c3412e82e30f2e2bb45718eb5007d02ce05681d5052d00f600b814f01c60c340f2848d089a013429881f701c60c3400b800503ca123425c814f0b9608b40d981b50166324c22682e30a6210ac01e40b3897211346f6845702660fe420f8577037e16e40108b8314ea02ca0f2c2e3000a07260d18dd31ccd06fe6e983f9089a12e40268457083e16e45c18545151e2e6429584f10ac9053e18480e3800a03761718aca819313c461a403397aa31d45e940058be2001200dc3a71141001606e8005002e1204245848705c6006c01980e30a8a1ddc0f680c9029e05140a1819f18f60f6c1ee8ee50bee3bc454a879d054e29520a7c44d095e05cc47a8b990a5636ea071c033002e001406e801b05c6121c24584811e1e01240a1819f037e0c3418482f10a62053c13383ab01c616e478085410512135a071c1c9058603ec0718403085607945c185f713a611da0f2c0e307f2100c215844b0ae6109469282da839300c401788f880670014245801701ba006c07182e30902100c2438dd316ba042420d8457089a01e403281510afa160c2bf85b900660f142a2839f03ca05fc0e4802d03f608dc0e18221061a093c0d34221802e10ac5648ac706f611845ed83e883cb061c5d28ee88067005c0028dd308ae16e42c1857d01ba2d7403c807b090e1134240841d0836006c24583ff184210ec0388033061a0bc429881e504cd00ce6288438803712041fc8487091636246fd87b51a5603a403b807500e62d742f4801b0a8a31ec0f6866107b613cc2d684251a4a351418482ef088e069a00dcd2b00e62d742f480751bf603a429887b501160fe42158f0f003605147628bd518fa08b412e80330aaa146c551831d1d462eb4225403385c623dc2018565097623ec2a081fb0586070c549831300662e0c18d40338586116c47b8a31152e00cc52041f785d61e6206ec0dd0916075c171890e83af374c0d1414187f2050206ec0050f6a122c0d2403385ae1ae40198a7680370fe42bd8b77166e1092002c017074a14bc00d81d7000a07dc02481431ba6067c0cc8ddd01ba17c40df830d06120bc4144836b1462117452083eb0d3a080630a80c083ef006c00285e903ae155429783a5002e10ac0fb85d7061a0c245b38b97075e11e4245848705c637ac071823f089a23f470e8a4105ea0dec1f586a10c5a0ea43038d07135107de00281d708f2122c6f581bf85c607ca002c1d70036155429783a5002e0ecc1da808b091600140248145033e09141718ec511ee0efc5b38dc1062e1124016807700ea0c4c27984a9159a2b1c4bd8ac3079a1a42002c487002e17c41d981d70036155429784b9089a013407481bf000a0c244988a5e800b075c00b801b0aaa121c25c844d009a03a40df844908f237ac24583b507660012074c5cb0afa0e4a002c2e302e60e14026852f074a02bc27f84fd00fe1934762807103fe13b40028365078a03a4171823f158e0e3c22c41bf876a14bc03b807500c615246b981bf0b720e8408b41d7803611e4245848703ee0b8c0eb8dd3121d075e17185e90be2005c2aa852f0342113402381d7061a0c244808b9707ea16e422b890e83af005c226838505c6038c1d2878508ae04e409d85b90052009c03c815106ca219427983c50dfa12dc1a481d7040228e401989ad1cda29420fbc48b0be2006c1d98555002e068c024814503ee262c186835b015a1e420fbc1a31ba60b8c15841bf837e356a00dc48b00362adc29782210be211e424381e91bd626e42a38541064a07dc5c28724864b0e941da8d3f06f20b8c5c288d911ee116c4e982fb064a018434783eb14810e86179880c8443006c29782210be207a44dc85470a8214846e98b850e4a1e12110cab70a5e15942a38d3f11ee15041da801b074a11e424381a109ea0de46b58a8511b20bec4e9845b064a181c35083eb0945) (ReplayFast.packedGroup 6 0x4862c988170b7e315426e8242819b164462987fe81433704066408f9836120404787e70fc21f5c66a8525072a1c340a687d904ba12ac05081750f9e04843cc82fd085a088c28087e482430a840a040a199aa1c44300870f0c7a1c2c35485930e4e1c8c201842b0322064c08d80a1182a004c3e683110242098a12ec1af04b9098e2df858f0b81097666a870b0d52164c3938723080610ac2df85c109ba1c64272873b0fc5053666a87110c021c2c354870d0d2a164c39387230fc20fe41e285451b3a05343f2825d04c2098c18885bf18aa0a0426e87e30a561592131c525035a062c0d784e310be333a130c4e10b7d097666a870f0c7a098466a870b0d52164c3938723080610ac0d785bf04c617020a6c14d0511023e047848083b31f9c3eb81d90f99023e12e88a704ce097414287cf0522023c3cc42919d3a1f3a0f8c53104520a2c4f481f0850b229c2f48183045a1dc46d881750a62238c68c80c58fbe1f9c3f083f30189099e3e7849704ce2cd43e542678b96099c0ba828484cf14ac133855518890a266d889a4850b1f9c3f187e10fae1f7c2ca8bb284cf17a46d8852b0b5a36f4553826684bb1f9c12e87e084cf34640c0426389c21c620a6c109021e05320a0c57b0b06050460a4261940e321c504425d8fae30c43ef41b98f8a1edc3df8395067a06e423a425b8f8a1edc3de87bf18562fbc0dcc59f0b3617fc3d587c10e1e320c36787a6818b1f843eb81b90f99008e05c8e8300ea1ed405b80b904ea008c062425581961eea127c0cb0fb9053623184ae822304440a6408f8a620baa015c08f005509362e182e684930dc4124424b8c8e1a341f442458be2125a11fc19d028d08c61d383ea844f10cc2524221800606da082c2610209083e00f8065026907ee03f8f0103f107d62a180e8801b003414241e5861629a41508cd10f29075e009882883ab339c3f741c98aae156a0d4c587022a3ba20b9c13b083a313a074c5691ab2159a06ec54109e50336154817f005900f6102837280070b8c001401788ce1132002c547162a355a001c03d0006005c21580cd000a03a46f681730332066c26180dc82e7005c001803d000a03a46f68231000a000c01e80cd098a33aa074c47b0609001600280cd0006005c01e80e91bd607946268d8881d311ec786400580060754001803d019a001407440dd95e6271c4fd8983127e2b9437183cd010603846e640cd807a000c00b80dd02e60334578819b078a10ac23e8ee715e6260c0e1893e819b00f4001817301ba14ec5c68ded002e2bc46da853b171a37c42e3842b08fa1224066819d12c20f741aa8e5f05b207fc4e3898315ae2b94575803102b6038411040cd9b6a06a4066844c82e7000c01e8bcd02e603740cd80170e0e07220b9c0dd000600f400b870702e606745e681c995e6260c57283cd106105ce001803d0a762e3406e8ded046206a426287b481bb00f4001853b171a3a6406e806e81d3293c510818b127d024e1198bd2807b000c0498dd3007a03a40cc817311ce08c20b9c173012603a40cc803d01f2374c17c81f714f105ce0018309159d024e01e8003002e03a40d980f902e60c34148825b01262fec3bb87730e6a1132049c03d02e60c3412d8291002e03a4473809301f2000c7878af10366122422688f50ee629ec599417383f6005c0748489089a05cc1b58381002e024c2158ac913da26fc56180ff080e2f820b9c0e9007a03e40d9820f0e29024e01e80e901f206cc00b80030856115c6f684d90266160c2018463003e03f4182841b03ea0724184830d164a334411e836b01262bcc0b98be1143a2b84569897f12720e9c1e68d2c82e727cc4f7890912be0f341f340e9802e000c01e80e901bb07540f28753159d00f60018af103920c241868017000605cc01e81d7033206cc0da822d091203720ebc03d0006075c6e9823083af00f40b9848903920c24186822d002e000c0da81b301bb113429883d10ad100f60b98489002e000c0e4830d036a06cc215825d03ea00f40cd8ee70d6e0bec4b08227153e081c53e403d82e6122400b81c90612075c3cc8b77009205144c5858b061a11c406e81b5033a06cc0fa826304ba000c2158569180a1b8401e85410ee62e0c0ff8d0f0586089e4e38aeb15ca2b5c4a5840712220b5a110c40705ad075e00b8003085602f45728af3122228844fd81d7130507ee0018b0483ef08b463a41f59bda04cc23c80211cdd079654d8a4e82e7000c03740e981d205ca05ecd510f6a02f46178d3e83af040c1e68d130c3218b401d86e315d6271c6ed8af083ab305c52741c980062b3a0e1c485044e1b2a0e0c9c91282063c52841739b2a04ea074c463092d03761318e2f06b60c7401640739e52150403c8072812737b40998465004211341aa80d4807b00f40fa40798a122ffa039c5690a6222241e1403d8aa607f2002c29d0b5200f2001c2e3002e000c002848d03860664226804d0aba156403c8073012605f40bf82ef12620bc41df831d005a17c42ae830d03660a2c12a8b251e020f8a049c5f1061101ce0398aca80f3000c0e18073155a096456540738916001603981c30006005c03c80050be2124423384691c862c9203cc0730386000c556825901b901ce00b80730286051402484870be203a40e180030aba157c2ac807913160c24592830d04aa))) (q (ReplayFast.packedGroup 6 0x2ae419288b1066e0cf4111893311822af42448abf05d62aea19ecab9066e0c941ba89791222392a19bc3c5099a25e41e68abe864f2afc6a5840315720c941ba831b12f224441e68e4a864b0e941d38ee712650c6e084819b19c50c5e3da80bb1aa10c26009816285f734d417d43059162051c0668a8885f710fc2b742f58212022c2618c77030d04860b680f5137a0bd450b8101157a2afc24481b715722aec001815b06f60aac090812b11d2187c4f58615033a25e448882c88243100c34b8e75076a009409080b885eb2af4458822312f203d455f8ab9079a24440458e771dce0e944de8b570912066455d869713d6056c175c4311141087e10f8772852f0a5c4fa42e789be2eda16dc547162a159a14dc0030916122422683290536337405240fb81f62dfa16bc0230925085639e821483ab0754371417782ee1b3a088c11113f90b0e2738bf917fa216214ec29d01490ac60118490855309f46c6847d1e52169c1e08e7d0ad2150473f8389004a13cc03a8b4883b309f429685c71b1a177423e8f290b4e07641e042a7857a374a14ec0030bbe140a01fc16702c200fa117c22f1671003e07083c9001d0a5e219843115b9035e04a802308d2119c231829708aa173424080d71bf20a4c3e785cb04be2c9c3ec8701087a11040ca845e852f0254011846908ce118c2e68547162a3ca424040d18a8a0f6a04acbab0b9a008c04a89991a9212043e785cb04be229c579409581a2008c235829718e22efc04a896506d21c043e4429780461f2c235846d08aa2c5406bc56919aa13740bb409598e2025403a80f303e903465d587ce812b035c0688025012a1b32148c20915010a260098df4850b14ac2788560805b1e746f7802c848b0c8c6624023848a008a10ac303042909ae1808d71050908566b8853b045a332c13585db00ea08546d142858d261cfc66e41c98bd207220d4c5e9035105ce2f4817284f317a41df42718bd20f7a133c5e913a9098e2f483a284c317a45d341058bd2041212ec5e914bd096e2f48a6c848717a470441178bd2045a112c5e9076d088e2f48e88843317a43a842178bd21d820f9c5e90eb107662f483ca838f17a455340118bd200420e0c5e9195106e62f48a74832b17a43a041938bd238920b1c5e91c6d05362f48270826f17a409b41418bd2111a09cc5e90ae103ee2f48d84819b17a46c140c58bd2339205dc5e9197502ae2f48b7c808717a437640378bd2146a011c0ab006e008c23c8255092d00de055802308f200dc5898496806f00dc0118479092e335438586a9049e17a40018593019620cc2df84dd101e15447708b4f0f26026446f822510c231544314037804611e424b80a5049d008e0558481004600dc3d84023806e008c3e287b70b2630dc38586a90b7e13743d485471dc23a6c78e830c8047008c20d8037092e02ec0ba80c50856100c19187c50f6e1efc29283950b2630dc19e870d0e160fdc34a86a914260eb42e085bf06fa026c0738699197e26841718043019a1ea2062c7bd0f8a1edc5e487be817700dc3d240a18a1214442b0404382fa31dc3978745014202ec10b8042806f02ac2408023082200dc3e7883d014a0c8c66a870d0d2a20bc29280c519aa1c2c35480030b2616fc26e8bbd173220e42258c550b722012062c7f10f1e20da01bc0230836100c01b80c518ee000a062c7e701f60c8c062842b05c6116c66a87110c021c2c354870d0d2a1f5c39187270fc2164c0ec85251426333c2df818f06fa039c13183108263151c78e40c585c6306c3eb87e10fbe1f340628cd50a4a0fcc14c84a10e0a225c39c40fb85423a7408f82ff05a22e7c6858340806f008c20d8037061a0b8c1588d8903e500de011841b01f60c8c01b8ee1026100de24b80a5085a10ac20183231b1200dc06681319032204c66a870d0d2a1fac6628808819b17a4178817f085a0a842a3827b1e1e3a8c0cf83bf0aba0332021c33703c500de1ae872f0e8a07042c483470432085c5a38d0b19f20dec230889b09ee00dc3598043040a0d5c31482d70dc6197207dc3230fae1f9c3f08cd50f8e149407d41218ad60d1207dc0a31736333a066c0fb04f22d1c1698d0b02c61e22061c139027600a403d833e8047008c055c5ef092d008e01187c500461edc2c98c370e1619b435487b1004602ac24085bf09ba1cec41685b9085a2fe45d887ab03d604f414c82de8157008c3d287bf04b61ef41f989d9037205d471487a8811f032c4194023811e000c2408013014a30540988d1907f2100c01180a5107a046c2158003019a320c09085410b723c04225829316c213b44b9807f0cae0d7c06180ab01f504864038547051607c41148b610f6a09e410981c710c9033666a87f10e1a1c2c38786950cb61aa431e882f19de03340d681af111620dc3ad875f107217f42c98b3d0b82139430440cd99de06b40d788370eb61d7c40285fd0b2605042e04023811e000c00980a509023054201842d18ee033408d80a50856000c425879b0f3e21d4400881901463b846fb802304f605d45ad8857032a24dc48c893d127214fc31d83e101d60f1c0d686090dba138426340cd80060294216840319aa1c3c31e870b0d52046c052842b0006004c0908ee11bee008c0ba82cb032206542608639035a06bc2c980cd0b8216fc051837f0ece21240a0c2610c11) (q (ReplayFast.packedGroup 6 0x540fd4273802a1352064c015019109b600a82d884cf00542784253802a2d4a128c0151629092600a8292847700541434231802a2952115c0151409084e00a82d4841f005445c4201802a09ea0fbc0150e69076600a8422830b005420b4181802a22f2090c015030901fe00a8be680d300545e14067802a1002032c015063d018e00a86d8809b00543ce4049802a1e4a023c01507f9007e00a807e803b07dc6b24015803a019403181b7003a36cc00a85cd03b201340238049014a11341ee848d0e021dba00ec121003e0194033806300d236cc3944015802a0134023801d07ba1dac6d9806303b201940db804d008e0124052844d091a1c0200ec01d0243390c604401d802a011c02481a10e41005600e871f03b2000c00980150bb1007e024804703410056023806300ca019c00e8069002a01240d081d9009a012414d401d83b200742b18002803b080400f801d03020482100cc0900ca007c0ec813300c606dc00e8b87169209420eccdb30e39070e6a78c930842112c2d68b98833f16e42a58ba319863b74109838b08d201fc1ee83d701e203cc2838d571a922cb20c4c013117a15ba0bdc53d045600da0b8c3a71035053622684b907f23c4c11a413788360ed43b640e981e203e42a2807500ee03a41b0826c825317c40ec41218602328207dc0fb088a325a087c3cd130d003e083800f029503162b98b4481830b145fe40bf80061ea205ec1bd1acd00861558002801f111421f8136800f2af400389eb00422aec2448e0514862afc55c89bd018202fc3b180c512f20f3405e8443156a0dbc00786cb090903160cf8304817f03040108abb0912290c00389eb1c0a26f40ac8ab901d62afc0d886410c8e1a1c34680bf08c6119c2218ab5078e1be43198e3509662aca060c42b017f008455d84891572001c4f58e05137a02f44bc8e210ec6290c07581590362191c3468abf0182022407780bf078a276461d8d3e8183001c4f580211576122455c8e05137a02f44bc8e210ec6290c0758a1702022e0420181590362190c5f28165126624943078387074a375419f40bf8f6a39d41d28e41156502f65218abf000e27ac0b280bd1cae285a05ec15903121cca010c00713d6012422a8023157e02f4215842f156a371400389eb0e92285c55c837b157e058422a88b1137a00c40ad8101017e24cc07a819312c225e448883cd1a261864311860703fe008447a8697025102fe018800713d61d2450b8abf15720584460818d017e06d40ce896112f20f346898d290c322acc30381ff11e902fe0038ce913d502f600389eb009211540118161017a06645a840bd800e27ac0248455004602f44998ab9157e001c4f58161017e25e4078819d036d02fe1e681c2817b285c00389eb009211540118ab906f62afc458819312f22444053c3cd010e187405f402182422a7a005c10f03323222003cab9014e2aec1bd800712f202f40108abd004601341078ab5080610cc0058be0814f001c4bc80bd0042290c55e8e3b082a05ac55f8a17079a346c21584371b962ad2003c0bd0042290c0758abd1162011c0538d51019a1ed407780231bb60ed471d816b1d3a2acc55f8a1701820ca4003834d03fe16bc55a40c180422af405380bd0f6a0ed45598035008e008c6ed80131162348c05580fd02d603bc52181550856119c220813f1c722ad431781ff0cb1029e02380bd00422af449980a701822e22053c047017a008452180eb02aa2af40d8864317ca031472e80a715660e9420d8e5f156a2afc24b834d1c76285a062c021157a021450b80c19c76008a05ec021148603ac55e8155115e22b44de80ff017a24cc54481b11702190432186470c2a18a4310868d1bce1c6c1f782990b4a1814353874b12f2011c011845508160dd411840bd937a03fc0108a4301d622bc45680bd15762afc06082e104e606243208da9069a2e0430a8435156a0a642d283830c0a1a9c205800703fe2a7c0b8891b0491030655e8abf142e03042158437156a03143da8479153e05c46e540c580422afc50b8a4301d605544bc80c50362080432040c580422af455f80c1086e2ad41c1842b027a22c4557814d034e0bc40628d2b1b120bfc6848a9e818b0ee45cf80c4829b0ca40c140c180422af455f8a4301d6055409e88b10dc618bc314868d0c3619040d88aaf02f62ad41c1814d018225e20a6cd51019a1ed407784fb0a7a094c00183b304ce08ec0a68cdb0a9a2a320bdc775064a38d205eceff00432ae41758a1702062af42448abf157610c41bd8be10076100c315862f0c6a186c01089bd0d2e02f44998e77076a022472f8916817b040c042818d02f5008655e848915762afc21882eb142e040c01d862f0c362ae41bd8be10806059c10780211266230405e80f104930b244bc40bd86f6055c0208431007618a46b481ff0c5e1a341f583a7156623d45e18ab515820f1c270824880432af42448abb05d6285c0818abf08622ae41bd8be1080635bc010803b0c5e1a3473783a517ba02f44bc431d804a0c744f2432592f20e943da42eb957a0c941758ab3157212244208abf157626f4218837b16990c962018abd1a9626f41758ab31572122455f8abb08620dec192897912220f643718ab50c5e397c34683a517b90c96078819b16ae2a7a175c323064e0bac34b848915790bae19389bd02a6) (ReplayFast.packedGroup 6 0xdec07080a681071224582408186c62bea036c00b144d018e681807516ad016e0118b0480a72d946868a86807b03ac57e400195fa2524073816d01f20004584821f041e07dc57d8af916020e9c004c8bf160d00063408afd1292039c031821b00022a040408b0119ae340c4ff400192922bf4031821b0012014c00040098d02184c30d8afd1292039c031836b02da2bec01e838715f20e9c18a805b065a100c25484db13a23a04004403d95f6086c01e89d100a70b14631403d9602186c57e894901ce00bc0b6815b06e600f454880530013289c004806c80a7184c30d8949122a014c269823d0bc2261a036cad903361ecc4c34009878a0f24266898680031a0430980e713a20dac1c1838116022be4659815b074e0004198806d015212a4004823d1c1e2dcc1028a9081030dac1c1838715f62be418a83a71dd9017615282ce80b70c541b6832a809f111409c404787f2070a01ac035118621dc24d804711920e1c0278031056621fc0b5841903e601462dc846e809f231c0ae889901d6011c464803511860174447804f093a014443c88cf010221fc07f818f170206c420186410c8e1a1c314868d03c2379c462842b00b50206043808080a302040288035118603bc35b88ca80b7319c72f83c5074a3b8c4688e731165014604088c700ba223c43e808710fe03fc028808310f2232c02388c9118e00d4461805d111e104c1da8e5f118a016c21b88ce810f011c0a888c88103231c02e888f1122040c040887d010e0142040c891013a0204042887901de00d404f88c2813b057444c805d111e040c463803511860104027849f093a17d4321809d10f203bc044809f9cea232a04ec18b00a9016e24e849b0de1011e023815d113101460708035118601744478041009e127c24e85f500a218ac1e283c9027e23142158c6680a3127c24e85b0808f11540d580fa806b127424c803503a223241bb805b065a0cbc43f83a50806232c46383a710f21db40114035813e014444c812d008e21fc01a8671013a232402e888f0082013c03080ed114a080c10582071166228c468889f0efa0b1468440ed80ba223c020804f0ce200d403081ff013a2324023887f02d619e446380ed10fa197c1c588d10a0a0824451889f04de2a12076c09d1192011c43f816b00a2226433f86110cf61a1c01a8113118a03b407b8879055a22440a8ce3b1195044e24e849b03a5011e01a8671013a232433d86290d0e01744478041009e127c24e849b01fe17cc04086e3085605440308113008e21f4452808310f203dc4598121118e0e0c46281d387920d3a0a8c051113204b607588c68227017444786e3085601040278061008e2294079805d111e0b7445988a304de1df454288d10412227a023c8770406082c10388b31146234444f812d037a1c5c73983210572011c2b7409d82a2014601a809f013a100c02888c9080e21fc0b38d2f1bda074c4484051813e19fc30886710cf600d402e888f0082013c24f849d118e044c06c80f901e203d403088a510fa21e402882071b0e020c45188b3113e08f42f980c101fe21fa089c8c702de027c33d8687006a017444780ed118a048c46740ed8ce201744478041009e0e0c2d781ff00c203b445281211165027e1ba88c6813b19c431386790d3e19ec01a805d111e010424f849d04ca21fc07f81130fde17cc155800304d2224418088790106027c04e887d099a0f141f288c686030994338862700ba223c43f81130fde0aac0018b4b02da22ca134c87f00ba21dc0ba818d010e21e4322887c84cb19ec314803500ba223c020804f093e12740b3826501fa04242f98891010e21f4078813f119e10dc16e8431118a22cc45188c9042216ba132c265119235e446541d3855619ec341864f00ba223c020849f093a126408185f3010e021443e88791aa208f40e9889f058a22ca132c8cf0cf21ad402e888f009e10c423041d19196121c469405d80ba0576465848b11a5017644c805d061e22920a8c45501f7008c465405d8a2622ca02dc377093a1264203832e80ab03ac0d840518406081445281f711a1013e027889902aa223c0ac887f020e22cc0ae88c900ba054443b849d093612646e2800f1a6610ac2018419118a350c461404f80ba016c24e8499009e002c447815310fe22cc6a58265080619443388268809f22cc44881d110fe0b8c0a9888f02b62324080805500a2013c43b849f093a004c07d819d10fa021c2fa86171c19074602e8877093a126c0e886890602223c6e28dd30856004c15d835102822312180c1571192123446941d180ba016c24e84990c9619e40e88dd31bc2223c201826982ae0cbc46484191185074624f849905560b140e84265893e126426c86bd055607460e8889e8393349c65640af847608a429e826904ca02bc0ed801e804b240c29c80b1073a009407b825918ea072459f83bb172a0d0a170c0d305c10bae2b1883b05c31eec00187dc85b73abc56c42198732086216cc5931b3e312216bcdaf100d0b566e98456859336cc42e42b188c636bc3dd419f86c2067a05dc0bb0f4906262458487050d02ee2f781888093012405d41898f462efc3d44015802a0622149c01505ad0a1e00a82b0850b005416d40d7802a035a117c015045d00b600a802c84f700541424005802a001204ac0150129008e00a802283f7)))) (q (q (ReplayFast.packedGroup 6 0xc6000894901ce2bf2000c04500362c0400789ff0012274407f805517c200c40ff8acf006a015402986a100362c0400789ff0012274407f840319662c1401d862f004605b45838afd00ae261c078800111ea066c14d405780362c0400489d1001e27fc1ec8bdd0dfe2bea000c8d71ac2033458480010416001a018c05500362c0400789ff0012274407f8153006201042fc86290075015600d80551601014e00d8b0100aa003c4ff800913a2006c58080311a0e07fc5828acf191e008a01ac01b1602003c4ff800913a203fc01888d5006a011402b8409080a014c57d837100b6188c683812705321bcc39c82091801016e3508afd00362c040298afb06e22c1c1e383e880a7006c580800913a2011402b8b051966100c00789ff1cbe0e941da8afd12920dec02d805f144e014c30886a117d20f944c383c50999014e00d8b01001e27fc00489d10062014c683405f81fe3a045ef803a80b7006c02d405780362c0400789ff0012274407f8cbf00ab0dec57e405383fe323c56740458036003c501401b801e27fc00489d101fe054c46a80350106296401e801b008a2e040d884030c82190c31486210dc61c6c21583ef0b4a0a646c78acf0cc639cc157820916110116029804515f5014e0418009160e2bf40dd801b00be296401e800f13fe274407f8153078e10dc3ba813f130e18bc3da868d18bd0116004808303760e0c02280f702422b3a022c01b000e080c105820715222c2405e8a808037020c52c803d001e27fc00489d102a600c4020801b130e2bf402284e9160d006e00d8afd008b020c52c803d001e27fc00489d101fe054c1b7837d06ea2bec5848af90632014c5c081b10806190431486e308560112029c083001206ec6af8b048037020c52c803d001e27fc00489d102a600c40208b710bf206ec00d86291aa2000c3718c7708560ca200dc00911ae03340dd400995fa014c0048063144e0364078898700da2c0400789ff02062c1c50183cd1c8e00ea004c06d001e27fc0318a2702060104580815706f6002400d89491ad218a402a401b8012014c5828b01001e27fc0ab8063144e040c09b8af90036261c3a7862f00ab280c01d401b80c6006c00788d7019a35446798a0306521eba004cb051602014c0b381ff00ae007c0348949026e2be402a83a500c22c243b9800915f501860308ace80ab014c09b8af900c6289c00789ff0eda13ac4c3822715f60e1402a8ace80d307fc0298b0502ce02041d283a715f2106c0618acf00d20b141488b088103015c580837b001e27fc0318a2702060fac501814f0d41018e582800f13fe014c0848d791602055c6a5841b15f2100c18d8479160e280c4c38ee7010e252200dc053001e27fc215806315f201b458081570102352c201808512922bf4073831b0036043c583408781b60f3400d408585ea1362040c06315f201b45808377001e27fc0298167144e2c1c4748403010216dc6f6808501ea1db42538e9d100e02bc6858ace810b014c0368b010856003c4ff8a27020600ec0ab806315f20ddc57e862902ce01044a48d6903fe3942040c05302ce235c2018b05061205ca036c08300a5018e029808300a6018c4a48137091d018e00784b9089a2c04215805302ce27fc46b80630806352c72f8a27074a040c01d862f0d1a2bf40b1837b01ce0f942dc865480c72c1c5808053001e27fc57e848f06f621044748a2680c3082c1048205155e2a045488257018101565848209040a2a0454882c512ed014e149816b001e27fc52c8b0711ae00f4029842b08c604d44d781f3005203f451384411bce36a457d862f160a17ac3458d5f15fa2be41e386f880a72c1c1498a59007a014c54e829280a705ac00789ff14b2235c09a89af03e600a407e8a2700a62bec1a684370bd6379c582862f1abe2bf4345812315f1014e1c1805115bd01167398ace801f003c0318292801f003c022806314b205940298dc50296274407e803d1701003e02a8b01080637440318a59007a01545808053080601b457d8afd06de003c12581b080a70114031891d00a501560318efe808b10ac036806314b22bf424b80eb0886118c57d804506de02044e8803102b2015463c8061074a19f4042405580c6125c233816503fe007c0318a59010227440ac849708862bec2318afd085601540dd80f716a901561b7806d00c6296402a86490c820e9434380858df2396457c83130e050206031849708c6111446b81f2801f05940318a5911ae0564567800f13a101b603183c5160e2bf424b83c70101018e5838afd00c601b41e6823f130d01b6031814711ae018c3988a27020e2bf4043842b033a261c0708d130c3219dc5828d6f0b4636fc20d8af90df22bec56782bb0281018e0418b0115fa0dec58389d102b6018c036898701c20f3404281990006289c58282ab020224541728d13074a18646758623039e3a14095406d80c6274446b819300d9021603189d102c206dc07a806d922a01b2031c083010e10ac5808afd06f627440058a27020232fc6598403091e02144a483b500c50216041808708562c0457e837b13a2002c5138101197e32cc20180e7010a396c1d280639cbe018c5838afd15f60f1c0438083033a09cc1ee87ac810b002c513808513a20404163860c80c7018c567408799d21d240418b07033a289c580898715fa) (q (ReplayFast.packedGroup 6 0x79c26e85691bf224fa053c5f11e42369c417409d8be20272012c5f1014e009404ec1d708f602743e74025815601b413e82c9004a02bc3df402584fa17c42e385dd08fa0aa401283c0815f21b4412884716821fea055c5f1014e08543e74017892a28cc00b8a7a81533b0456a40a7906e158c00187be80db17c40548533014e331c05583291b2a0b5c29985f10a8e01b41478566815717c429980a7198e1f3a054c5f1014e14cc66387b0814f029c3e780030f61029e2f88693060617c46198693060e034c175409f85fe000204ec21504d5014e02989f513f210bc4f8409b820e0bec6e2408994e233ac4ac406780ce112a043cb9903722e0a041cb6f0103086c258407f88c626ba03ac16d05c6323c6fc82a1042233446bd827480db151c2f8827a80d30c2c0004061828e324a007c16d001d00ee12f818908fd00a6014816d091624fa010c1d500421fa2014c16d1275001e003802700c2000c735852d050a000c3e540078052009c00181b71cd602d403f800f15b203c40038af1138e00045728983127e12244a5830d15e62bac11e83cd06f6072425e83a706a6082c1038ad715ea30fc53e4029804e003c26c8dd3027628844fd840315ca2bc42448af302322baa013c48b001e2bb4001800f1cd602d403f81b701e20184246848b004e1364014800b085627dc4e28ae312761b8c317861b13020f343d94029800605244e28ae3130224ec57389f7079a1ecc07f84310cea00ea013c003004e01a41ee8e650266042c01483670a960f6c28c82fd0f9d01a600188a6804f39946e98133021a009c77e81f9037d018e0a688a680c317bc0018e6b15b202d463881f480bf122c000400f8006003a02ec2491df1016e6d987aa804b04a45e88c270049015e74180b91c6215a403b807501b9015602a80df181d01564ba80e511dd014e09e8296806b16b401a403d8af200f2027c5991a3901262f78494807f05bc01f404184ba090a01ac33b04ce3a3a016cc7504c5005e0fb848e8013002400b80cd0b9617243e740178012354400b8259005a00c401a889d061e22aa01ac00901de00d40048d51002e000c016804f18ee0f4c04487b502860514029804900aa1634020806680930f4c2c185b7100e01042a3804880ab002400b8003005a35440188259002615bc15b8b2c80a7004c0598c9307f20ccc2228014809f35440018c770026022407787b5020e057c68682bd1b8a00f4027821703b20116129880703de195a020c0270cae04d410682e9124100b602081a30012354400b8259036600b417482110a3900b600480ef0112000c0d180171aa20f4c63b8041006a00b46ae81ab09f6026c169811b032e18fc3888cd5107900b62c1858d030200b42294041801235440018c7701de34fc0208034805b0c6418e40178012005c46680cc802f00246a88cf3008a005c029802d0b92201a029c009008a005c69f8d5119e6153c403402d8f6a34fc1cc8d510006004c679853d011203bc0bd810503662f1461e8035063223d4016805500ba04bc1c84045919a011200bc54700121ed46a880ef0062014c28a81b3002d014e6a887b50a7a000c029822900260224077831700920e6c152805502ce02ac057807d006a16e40fc828904ae09da02ac003054a084c16881db191d005e001853d015e2da400b8034808b000c0048d5119e6267c02281a280a731cc1378656808b004c6a880ef0f6a37140af8d0d007a00bc0578d3f00830f54403402f80fa11940ec401b88c60532004c01b001200bc0018041144900be00d88db0012006c506802f00830b0450f402f801228bc2488009003633d420c814713ba282c0aa8041008a28a4489802f08c628ac1de8375074e05c43e984830fa1011600d8cf502d607fc235801f1a123a52004c0090062006c02a80091ba60b045968057028d002602a80530012006c0228e9504223452022c01b01e2059c24681b70006004c15e8035008a01662be8585089d01160b380f1036e123401e82170ade16e402c80cf008a07f202cc167007a15bc2dc844d01c635bc01480271cc20d9202acacb003628340788053042205a45ab8d7f00060b1444940538012006c029801300aa03c40b38059194208fc4fe80410206016c15d82c516ae12341948aff085611340ab813f1b1618bc3148b19111a100c6b784bf112637e46858029068607fc55486391a62133c4a7405b9596016600d805500a60b0401881be80af3434079849108c600d202ac01b00a63c2c506405380a60b8c74a405380a6006a004c01b1246002402982c115e1014e0b380f1044101160ce802708e235bc4038463019e053201ec58107f2058a00dc01b0eba03c4018804505ba39940b6803d125206344da4035800600d46508328808b265c0c6890c806b000c194829d0d4a3a745c581e48037244c4ce811b01361d740c6801b01e200d44ee82dd1cca28440b6803d9a161e2201ac11b0136006c3ae803181e206744c7401b8236026c478801b0136046c14f875d031a05b401a81b700060aac15f8a0f006237e450a403181b600c201ac09b0eba036c07c8d0913760aac15f8a0f0063081c006c2410019006e04d8e62801f34240db40018002003c01e8a58801f0004007898701c22bf2007c00100b2036400d8b01001e27fc00488d70062088c0448a2714062c1473a8cb31119) (ReplayFast.packedGroup 6 0x28c248891f08da11ac0d681af04a22fcc141876480af037c04680fa805300a402b8daf0f9d015e0318029004636cc02b406381be06ac245800105fe02ac367870b0d52018a014c0291b661f3a014c0df0312000415585cb05fe02ac36787050d7e00a423c8db304be035c06588a713561f72014c0df01561b3c387863d0312025424481ab017602cc675840300da028c5918cef12a202244a980290202056c09581b70c3e03c430a833511e501b66d987d6807700ec6d987e480770aac01d806d0bde1f3a01dc49b01be02ac293803b1b66035c013824d0fb900ee2a285cb01be02ac597870b0d523c6426e82d908aa1bbc3888601055600ec171828703560c4405a8281031215945888c7b137214ac0438ce101521f5201ac0350a56099c00f8dff097501ae3d480db1b66204c2c9802500060a8400985cb0ba21c3438586950d5216fc26e8c770fd601ac6d5881718aa20546218e8f048a2022035c5930ba21c2c35485c108aa16fc26e806b0185036e06d8db3004a1ea206dcb6301b501de0c48566805f01dc017408d8bde093a035c5ef00d501ee3a9808c806b01ec01a403d8b0a00f2083c395072e20fa082cb3b079a23b2081c5411e51019e5a381bd0b720d7c03340f3807203cc03c404d969e013470c40ff84da119c01240df9b66037a07ec48b0acd03ee24a80f7891e03dc2b484dd08aa2f3a07bc60315e1009e07b80cb1b66174c38586a90fbe015c05d8027000e062401181ab00c7164c2df84dd0169001e1fc8063028e324c6a78013000e0a1a07bc40f019503a636780ae81af36cc3f040cb9b661f62064c70b0d52035a057c0ab1b6603240c480cb00b6164c3fb8003004a335400984630e1608d43f886a90b7e10b426e87ff18aa164455281dd067609b405740c98b26174438586a90191035e2c980c98b8216fc22a84dd01870a4c0d580b58ad20a0418888270ce502ae6d987c6813b000c0294075804a014a02dc5ef0021014e6d987b0808f16b4161403980f2114405040219de22d0c781401d81820002008c0bb0f6203742c987bf00221edc61b870b0d5216fc00e87050d7e199c1ca82550312170c01087bd07e600e40ba809d00b60b8c45b8736804303742c980470236008475f805a80431374009842d046a02bc416833b154a0774136401d81ba164c00887b7186e1c2c3548ed2802303742c9801108aa170437a85fb00410046065818904aa02ec03a87b10b9603742c98287036606d4064801d03721ee400887c3105a02ac29f86a28023062412a80bb019601d43de87b1050e06cc0da801d016a037406487c10a3e172c2c9854100a60ef401680110f51014e0dc83230672319c11284ad04da014c26e821b15dd02d66e28e57175e0bf203ac2b1050e06d43d8801d0b9606e400d800b05fa0be415382b48077172c29782190075008606e86cf180e1e9c3e0853701ba164c3d8811f00b6034c3dd85ad0cd23b62008c01102620a2c03a40118b96030c0088021016901d65d480750f81030e061805b05fe37da061c0dd0f6e1494145822d0b3e173c38586671a3a071475087b517a9008614587c3093608b406e85c30db61b7c36085fb0cca19bc06187bf01762e74598817505fe2ee427c805b03d6167c14c8ebf0dd20b7c1f980208187172c13040b58f861ee429f8f1503d6132426e813080eb137406e859b0399018603a87fb00c21f8203ac7e1000631dc41b406181861efc001802500c21c2c35480b50592167408e823d00d217042df845509ba204c149854700ea2eec0598af0816b030c41b82a1085a21bc2c985bf1026315426e8df719a221b40bf82010a8e14ac621873b1d4609e2030c6cf0185015e03080570fc1018623187dd08d211540cf87e500c2093c3f0854507e2125400b80e9030a09ec3eb82e70fc5018606f8489090e035a02bc4630fb2018424484870176009c3ec87dd07e2037c2c9845500ae103435386850d7e1c2c36b8cd3193a05d43e787c71d3a1f3202bc7d90fba046c09287cd002602d41e380f71a4206ec2f3805703060bbc3b8827081ef1c0421e8441032a1f3a05ac01311ba28b44eb81831a420a84138870080c302ec3ec8463004e093c24a80b500c102961c284b4804b009405240ef804a20f2076c025124103ae0128a6881cf00942da40e5804a3642071c0251ddd0386012830a81bf00943f340dd804a1f1206dc025103103660128856819b009442540c7804a2002061c02510e102ce01284808163009424084630045023601280b104b2023453440619516263201fc079011a031a013cdaf0f9e1f84013802516422c741e2842b0fce02cc0ba803f0fba118c58f802306f62234500814702c22d2c4ed403f804a1f9c4d587550b4217fc29387e30e1e1f1c64e811f0f99009e01283c503121f9c059824f02ea118c00d814700c2258c009803f004d0306012830c817b15642ae81c6816b133400440b38fb20e5c23985ff0e1e32743678c070f9a1f1c08f87e2815f118c1434007800e11a463f4069804a01a2045c08b089233e411540ab8f721f0c1a587bc814f08bc63a409d8f523b843d8405d8a82007c276805c804b17c45d5802480db0c1c0004025804a09f41704057929a2992012c0250ac61ec2012c09d0be2075c23d8f211e5a009403680a70a5a158c41c805706521fc44198d950146))) (q (ReplayFast.packedGroup 6 0x2dea00bc1ab001205d40278061020e064431d86370c7e1a5435f871108ea15b462480cd01b2028c08240158012001c0b381891af600546fc8af2802b0014006c09300d500166d98001000a00240b78d7b001600a42468489000e005c03881b500a603fc068807f0092160c2c684531506006403440058012000400281671af6352c084800b000e00940388d63030e06d404c809701a2015c03e81fb100e151c13f4005801200040058029000e00940cd8cfb06b200ac07040019b66001c00680530162000429781891b2a008c2338005000629bc0d3843f032a201a000c00d00a602c40c48d950046119c00180091c7611540488001030e0454024891b0cbe01cc2b484dd0fe205dc0774001801238ec63b82a1000235440248d490cbe039c2b481031a4a0f0a006c009001a001c029807f09210036003800d0022005400f800919f2112475482f11a160a8400985cb02fe00b40188121092100c6029828708d209c44a3878916222ee406a402d8022002467c84491d520054009802c803f00340088015003e1d12016c00900a605f40d384911a6a10fc12d401f80120bc412387531aa22f4c0358006802b0b8c0608aca801b00240c1800900e20054014801300a63254248846708d2003200ac029001203840458ea8801b00240148531049221542b281a9001a251c168889d110e03b44ae400d849214c40148013001215940d48117128e10a402882d303be3792004c00d008e36cc0068e9d002a003400380531d3a004c6d98009100e3254047869a802b062434d8806801b005400680ea802b001c00480150f0a35440d24015801a005465380071b6600240da83590b0e007c0218806803f0054003800906b20a8c0d981b5001a329c0298db3100e0a7c2a3848919f600c45e9827f059a07ea00ac003000d003628c8517001a005400f81b5000d007e004802d018203841768233005e08dc00a85110a12001c0d9801f0852159200fcc8f003e26e416984ef099500be4828294805b005401685110a12002414f802f01f203f2017c007002a002400183590b1a160c2888509031201dc029848903660b340508773089500b607a8c74802b002400a802d0f0a35440d28006805b0054288800901c203041768237047200b4169802f016e01ec52681e9007e12dc0c48988805f00243ae81890bcd00b600a80e10466146428885170a12002467c8ea5008201dc3ae40158a32145c006c011038236cc4034009801236cc0c48007001a00544038079014208740088b6f01e603e40d24015801a36cc4038007000631dc071400d8012062434d800700063b840344009801a36cc0268003001203d400a87b5017231dc015cbd5100d005600681671b660134012803d0006002407a8055091a00bc28a850f07360e641ce802b002a00b40138c771a1a113440380a5026100be0068055091a059c6d9804d004a00f40018013001203d402c812f005e0fec0ec80a7008a3544071880704a200ca022c003002631dc056804480b300340268db3004a000c00480f502ce3434253805918ee07044034055801a01346d980250006002407a8167091e005c0c284630a8e129c63b8806809b00343ed8008801b001c1438db3004a118c686804c8013001c001800d141a0af443d80090026068404d8286801b002400182ab02ce016c02e8055128a26145548acb058a0ba453f81ff0019017602d81671bf22b2a02dc003057a36cc02d80e119a201aa02dc00318ee07c4403403587ba151401a405788c60fe41e740539b660092026c0090341007600e8db301b9007600e805300b6027c05780c90d9d0076029801100b6007201dc03b0dca001c01d802900ae0bcc0cd81b3000636cc0148dc101f22b343d48547009a0a3413f81fb13b1015e0148c5118fa02fc16d403b81f200ec150808316f500ee01d81b31bf200ec6d9807500ae12340004057807606640d980f919f61134168808111ea352c01e805f0e1100ee01d8182809f02bc0634049920a10a42b44035806a2e62023c029002331dc00380030f522f5402380071b6631dc00182e3009200c43d480cf00210126003804900d6011c0038db318ee000c1718eb100232764008829308ce11a411d806e8093011c0038db318ee000c171822d03360bf43d480cf13b233ec246848915e1011e023818918ee0b8c576404798ee3c5a008cc770006004201dc60315b2059c3a240198a62006402e4029813a001a013c463046a0314210801305a9001e00380271b661f32013cdb3000e00a406f85c301a61f7406b8cd50e16199c354804f1e32071426e89df0fc6147c377872b004e1f941f981ed0fbd00a60558db3005200ec024805701be001c367870b0cce1f7c06981cb0b721f7402387e280af037c367870b0d52149c76487dd004e035a024c0df0d9e1c2c3548f1909ba199c2c98cc30fbe3b243ee8d1d0396071455287e2805336cc3e68007800e1f3c01480df0bde03dc02440079b6602ec03182a10b9600a402b8b0300da04e423180071a9e0bdc2a2812f14ad01b606f8cd50e161aa4581859300021f7c036848d15fe10c4088406381be0bfc074870f0c7a1c3434a80bb01ae02ac293802900ae009c70b817900c501b6769849080c7037c2938027078a1c9c39187d701f6028c2fe8cc509c61f2c1918063035612342d58cee80c7) (q (ReplayFast.packedGroup 3 0x1b1c01b85611a4a09fc032842514e60392007c00d0012030401d40078006002c002800f054201246474003801a371c2ac8009000a172c05e848d01f2002c003800318ee05f40cd8db305421d1401782d305e209fc0338024801b001c002800903360032005c0090212059c09a8d7b000e0054004800b00a606d400d80270a8a302c01a4015800a001c00481671af613641508109026a002c0c480170a322dec1658b5b00a611e400a8f09103a012c0108230802f00240848167026a11e400381890012059c6bd84d9036a034400c8b5b002b002408d84d9000a36cc00a81671af631dc04280168033001463b8df70072) (ReplayFast.packedGroup 2 0xe8001001a03e40038003001600140048db30022003c1508745005e0b4c02482f10a8e004c0bf817d0336014c07f806704fd004e00280090016001c008800f0e8a0bc400182a100920b4c00680f9005e004c56c816f0a8e001400885cb001238f40f1852b1aa6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23706 : (runProg 6 (evenMask 217) (s23706,get4 s23706 0) p23706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h27 h30 h31 h32 h46 h60 h64 h78 h91 h96 h104 h109 h111 h112 h120 h124
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u28 := (R u60 (R u32 (R u27 Z1401 27) 32) 60)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u32 (R u31 (R u27 Z1554 27) 31) 32)
  have u23 := (R u32 (R u31 (R u27 Z1558 27) 31) 32)
  have u15 := (R u32 (R u31 (R u27 Z1559 27) 31) 32)
  have u63 := (R u32 (R u31 (R u27 Z1560 27) 31) 32)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have good : Claims4 f s23706 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5192 u63 63),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z973 4),(R (R Z7291 u64 64) u111 111),(R u4 Z973 4),(R u4 Z973 4)⟩,(R u121 Z2125 121),Z3339⟩,⟨⟨Z175,(R Z6130 u30 30),Z175,Z175⟩,⟨Z1182,(R (R Z7530 u30 30) u64 64),Z1182,Z1182⟩,(R (R Z2399 u78 78) u109 109),Z3637⟩,⟨⟨(R u1 Z392 1),Z6743,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1533,(R (R Z7762 u30 30) u64 64),Z1533,Z1533⟩,(R u53 Z2736 53),Z3866⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z6988 u28 28) u46 46),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,(R u68 Z1848 68),(R u121 Z2937 121),(R Z4619 u63 63)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5381 u63 63),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1018,(R (R Z7352 u28 28) u64 64),Z1018,Z1018⟩,Z2184,Z3413⟩,⟨⟨Z243,(R Z6406 u28 28),Z243,Z243⟩,⟨(R u121 Z1268 121),(R Z7644 u30 30),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u121 (R u117 Z2538 117) 121),Z3691⟩,⟨⟨Z452,(R Z6792 u64 64),Z452,Z452⟩,⟨Z1706,(R (R (R Z7850 u46 46) u64 64) u111 111),Z1706,Z1706⟩,(R u53 Z2759 53),(R Z4116 u15 15)⟩,⟨⟨(R Z753 u111 111),(R Z7071 u28 28),(R Z753 u111 111),(R Z753 u111 111)⟩,(R u117 Z1913 117),(R u57 Z2954 57),(R Z4732 u63 63)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5670,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,(R Z7428 u104 104),Z1088,Z1088⟩,Z2223,Z3469⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R (R Z6531 u28 28) u64 64),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨Z1326,(R Z7687 u64 64),Z1326,Z1326⟩,Z2611,Z3735⟩,⟨⟨Z523,(R (R Z6842 u30 30) u104 104),Z523,Z523⟩,Z1761,(R u120 (R u117 Z2833 117) 120),(R Z4246 u23 23)⟩,⟨⟨(R u65 Z849 65),(R (R Z7122 u28 28) u104 104),(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1974 u104 104),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R Z4893 u63 63) u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5778 u63 63),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1121,Z7469,Z1121,Z1121⟩,(R Z2264 u48 48),Z3547⟩,⟨⟨(R u4 Z341 4),(R Z6685 u64 64),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z7718 u28 28) u104 104),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R u60 Z2675 60),Z3806⟩,⟨⟨(R u68 Z577 68),(R Z6916 u64 64),(R u68 Z577 68),(R u68 Z577 68)⟩,Z1808,(R u120 (R Z2906 u104 104) 120),Z4490⟩,⟨⟨Z911,Z7190,Z911,Z911⟩,Z2031,(R Z3258 u111 111),(R (R (R Z5035 u15 15) u63 63) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5257 u23 23) u63 63),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z986 4),(R Z7301 u104 104),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2152,Z3355⟩,⟨⟨(R u65 Z202 65),Z6162,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1211,(R (R Z7584 u28 28) u46 46),Z1211,Z1211⟩,(R u112 Z2493 112),Z3644⟩,⟨⟨(R u65 Z418 65),(R Z6753 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z7768 u30 30) u64 64),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R u117 Z2741 117),Z3875⟩,⟨⟨Z653,(R Z7021 u64 64),Z653,Z653⟩,(R u68 Z1860 68),(R u121 Z2942 121),(R (R Z4646 u63 63) u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5411 u63 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1053 117),(R Z7373 u46 46),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2188,Z3422⟩,⟨⟨Z251,(R Z6456 u30 30),Z251,Z251⟩,⟨(R u121 Z1280 121),(R (R Z7648 u30 30) u46 46),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2560,Z3710⟩,⟨⟨Z462,(R Z6814 u46 46),Z462,Z462⟩,Z1729,(R u53 Z2763 53),(R (R Z4120 u15 15) u63 63)⟩,⟨⟨(R (R Z757 u95 95) u111 111),(R Z7078 u46 46),(R (R Z757 u95 95) u111 111),(R (R Z757 u95 95) u111 111)⟩,(R Z1945 u46 46),(R u121 Z2978 121),(R (R (R Z4783 u23 23) u63 63) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5701 u63 63),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1102 u30 30),(R Z7439 u28 28),(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2235,Z3475⟩,⟨⟨Z316,(R Z6549 u30 30),Z316,Z316⟩,⟨Z1330,(R (R Z7692 u28 28) u30 30),Z1330,Z1330⟩,(R Z2635 u59 59),Z3741⟩,⟨⟨Z541,(R (R Z6847 u30 30) u64 64),Z541,Z541⟩,Z1765,(R u117 Z2843 117),(R (R Z4252 u23 23) u63 63)⟩,⟨⟨Z877,(R (R Z7131 u30 30) u104 104),Z877,Z877⟩,Z1984,(R u121 (R u117 Z3142 117) 121),(R (R Z4926 u15 15) u23 23)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5806 u63 63),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1126,(R (R Z7476 u104 104) u111 111),Z1126,Z1126⟩,(R u112 Z2275 112),Z3568⟩,⟨⟨(R u4 Z351 4),Z6716,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z7724 u28 28) u111 111),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,Z2696,Z3835⟩,⟨⟨(R u68 Z586 68),Z6939,(R u68 Z586 68),(R u68 Z586 68)⟩,Z1816,(R u120 (R Z2910 u104 104) 120),Z4533⟩,⟨⟨Z916,(R Z7228 u30 30),Z916,Z916⟩,(R (R Z2055 u48 48) u56 56),(R (R Z3263 u95 95) u111 111),(R Z5067 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5284 u23 23) u63 63),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1004 68),(R Z7328 u46 46),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2167,Z3375⟩,⟨⟨(R u65 Z212 65),(R Z6253 u30 30),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u120 Z1221 120),(R (R Z7596 u30 30) u64 64),(R u120 Z1221 120),(R u120 Z1221 120)⟩,(R u112 (R (R Z2502 u104 104) u111 111) 112),Z3671⟩,⟨⟨(R u65 Z427 65),(R Z6769 u30 30),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R Z7814 u46 46) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,(R u117 Z2745 117),Z3879⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z7038,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R u53 Z1874 53),Z2946,(R Z4690 u63 63)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5541 u29 29) u63 63),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z7394 u46 46) u64 64),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2196,Z3430⟩,⟨⟨(R Z275 u78 78),(R Z6492 u64 64),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z7663 u46 46),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2585,Z3719⟩,⟨⟨Z482,(R Z6825 u46 46),Z482,Z482⟩,Z1738,(R u120 (R u117 Z2783 117) 120),(R Z4186 u63 63)⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R Z7096 u28 28),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,Z1957,(R u121 Z2982 121),(R (R (R Z4825 u29 29) u63 63) u78 78)⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z5731 u63 63) u109 109),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1108,(R (R Z7447 u30 30) u104 104),Z1108,Z1108⟩,(R Z2240 u111 111),Z3496⟩,⟨⟨Z328,(R Z6561 u30 30),Z328,Z328⟩,⟨Z1337,(R (R Z7706 u28 28) u104 104),Z1337,Z1337⟩,Z2649,Z3778⟩,⟨⟨Z546,(R (R Z6873 u64 64) u104 104),Z546,Z546⟩,Z1789,(R u117 Z2847 117),Z4306⟩,⟨⟨Z888,(R (R Z7136 u30 30) u64 64),Z888,Z888⟩,Z2003,(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z4993 u15 15)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5837 u63 63) u109 109),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1165,(R (R Z7487 u64 64) u111 111),Z1165,Z1165⟩,(R Z2316 u46 46),Z3613⟩,⟨⟨(R u68 Z365 68),(R Z6727 u46 46),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1481,(R (R (R Z7729 u28 28) u46 46) u64 64),Z1481,Z1481⟩,(R u120 Z2705 120),Z3854⟩,⟨⟨(R u68 Z592 68),(R Z6960 u28 28),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u4 Z1827 4),(R (R u57 Z2929 57) u59 59),Z4554⟩,⟨⟨Z950,(R Z7241 u28 28),Z950,Z950⟩,(R u57 Z2089 57),(R u120 (R u112 Z3304 112) 120),(R (R Z5114 u29 29) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5312 u23 23) u63 63),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1012 68),(R (R Z7343 u28 28) u30 30),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2177,Z3385⟩,⟨⟨(R u65 Z219 65),(R Z6309 u30 30),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z7639 u28 28) u46 46),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,(R u57 (R u53 Z2512 53) 57),Z3679⟩,⟨⟨Z436,(R Z6782 u28 28),Z436,Z436⟩,⟨(R u65 Z1689 65),(R (R Z7838 u46 46) u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2751 117),(R Z4029 u78 78)⟩,⟨⟨Z732,(R Z7057 u28 28),Z732,Z732⟩,(R u117 Z1900 117),(R u60 (R u57 Z2950 57) 60),(R Z4707 u63 63)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5576 u29 29) u63 63),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),(R Z7401 u30 30),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R Z2210 u59 59),Z3454⟩,⟨⟨(R Z280 u78 78),(R (R Z6518 u28 28) u46 46),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1316,(R (R Z7677 u64 64) u104 104),Z1316,Z1316⟩,Z2607,Z3729⟩,⟨⟨(R Z491 u78 78),(R Z6834 u28 28),(R Z491 u78 78),(R Z491 u78 78)⟩,Z1749,(R u117 Z2787 117),(R Z4218 u23 23)⟩,⟨⟨(R u1 Z814 1),(R Z7108 u30 30),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1970,(R u121 Z3039 121),(R (R Z4858 u63 63) u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z5755,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1116,(R (R Z7452 u30 30) u64 64),Z1116,Z1116⟩,(R u60 Z2250 60),Z3530⟩,⟨⟨Z334,Z6622,Z334,Z334⟩,⟨(R u31 (R u27 Z1352 27) 31),(R Z7713 u28 28),(R u31 (R u27 Z1352 27) 31),(R u31 (R u27 Z1352 27) 31)⟩,Z2662,Z3784⟩,⟨⟨(R u4 Z557 4),(R (R Z6882 u64 64) u111 111),(R u4 Z557 4),(R u4 Z557 4)⟩,Z1799,(R u120 Z2894 120),(R Z4398 u29 29)⟩,⟨⟨Z899,(R (R Z7167 u46 46) u111 111),Z899,Z899⟩,(R Z2026 u104 104),Z3205,(R (R Z5011 u15 15) u63 63)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5989 u30 30),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1178,(R (R Z7518 u28 28) u46 46),Z1178,Z1178⟩,(R u112 Z2385 112),Z3627⟩,⟨⟨(R u68 Z377 68),(R Z6737 u28 28),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1497 u95 95),(R (R Z7747 u30 30) u64 64),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u53 Z2724 53),Z3861⟩,⟨⟨Z608,(R Z6981 u64 64),Z608,Z608⟩,(R u4 Z1834 4),(R u121 Z2933 121),(R Z4586 u63 63)⟩,⟨⟨(R Z967 u91 91),(R (R Z7245 u28 28) u111 111),(R Z967 u91 91),(R Z967 u91 91)⟩,(R u121 Z2112 121),Z3325,(R Z5164 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5207 u23 23) u63 63),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z976 4),(R Z7296 u28 28),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2136,Z3351⟩,⟨⟨(R u1 Z176 1),Z6138,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1193 32),(R Z7567 u28 28),(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2412,Z3639⟩,⟨⟨(R u1 Z398 1),(R Z6744 u46 46),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1535,(R (R (R Z7763 u30 30) u46 46) u111 111),Z1535,Z1535⟩,(R u117 Z2737 117),Z3868⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z6991 u28 28) u64 64),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,(R u68 Z1853 68),(R u121 Z2938 121),(R Z4620 u63 63)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5389 u63 63),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z7357 u30 30),Z1023,Z1023⟩,Z2185,Z3415⟩,⟨⟨Z248,(R Z6409 u30 30),Z248,Z248⟩,⟨(R u121 Z1270 121),(R Z7645 u30 30),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 (R u117 Z2544 117) 121),Z3692⟩,⟨⟨Z453,(R Z6795 u28 28),Z453,Z453⟩,Z1712,(R u53 Z2760 53),(R (R Z4117 u15 15) u63 63)⟩,⟨⟨(R (R Z754 u95 95) u111 111),(R Z7072 u30 30),(R (R Z754 u95 95) u111 111),(R (R Z754 u95 95) u111 111)⟩,(R Z1919 u109 109),(R u57 Z2955 57),(R (R (R Z4737 u15 15) u29 29) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5671 u63 63),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1097 u30 30),(R Z7433 u64 64),(R Z1097 u30 30),(R Z1097 u30 30)⟩,Z2224,Z3470⟩,⟨⟨Z309,(R Z6537 u30 30),Z309,Z309⟩,⟨Z1327,(R (R Z7689 u28 28) u30 30),Z1327,Z1327⟩,Z2613,Z3737⟩,⟨⟨Z526,(R Z6843 u30 30),Z526,Z526⟩,Z1762,(R u120 (R u117 Z2834 117) 120),(R (R Z4249 u23 23) u63 63)⟩,⟨⟨Z859,(R Z7123 u28 28),Z859,Z859⟩,(R Z1976 u104 104),(R u57 (R u53 Z3110 53) 57),(R (R Z4897 u63 63) u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5782 u63 63),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1122,(R Z7471 u111 111),Z1122,Z1122⟩,(R u112 Z2269 112),Z3563⟩,⟨⟨(R u4 Z345 4),(R Z6686 u64 64),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z7719 u28 28) u46 46) u104 104),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,(R u60 Z2680 60),Z3823⟩,⟨⟨(R u68 Z580 68),(R Z6928 u46 46),(R u68 Z580 68),(R u68 Z580 68)⟩,Z1813,(R u120 Z2907 120),Z4493⟩,⟨⟨Z913,(R Z7192 u30 30),Z913,Z913⟩,Z2034,(R Z3259 u95 95),(R (R Z5046 u15 15) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5267 u23 23) u63 63),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),(R Z7303 u46 46),(R u4 Z989 4),(R u4 Z989 4)⟩,(R Z2157 u46 46),Z3359⟩,⟨⟨(R u65 Z206 65),(R Z6166 u64 64),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u120 Z1212 120),(R Z7586 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u112 Z2496 112),Z3645⟩,⟨⟨(R u65 Z421 65),(R Z6754 u30 30),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z7803 u104 104),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u117 Z2742 117),Z3876⟩,⟨⟨Z654,(R (R Z7026 u64 64) u104 104),Z654,Z654⟩,(R u68 Z1864 68),(R u121 Z2943 121),(R (R Z4647 u63 63) u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5417 u63 63),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),(R (R Z7384 u46 46) u104 104),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2189,Z3424⟩,⟨⟨Z257,(R Z6480 u46 46),Z257,Z257⟩,⟨Z1288,(R (R Z7649 u30 30) u111 111),Z1288,Z1288⟩,Z2576,Z3712⟩,⟨⟨Z464,(R Z6818 u28 28),Z464,Z464⟩,Z1734,(R u120 (R u117 Z2780 117) 120),Z4166⟩,⟨⟨Z758,(R Z7081 u64 64),Z758,Z758⟩,(R Z1948 u46 46),(R u121 Z2979 121),(R (R Z4798 u63 63) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5707 u63 63),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1104,(R (R Z7440 u28 28) u46 46),Z1104,Z1104⟩,(R Z2236 u111 111),Z3489⟩,⟨⟨Z321,(R (R Z6553 u30 30) u46 46),Z321,Z321⟩,⟨Z1331,(R (R (R Z7693 u28 28) u30 30) u46 46),Z1331,Z1331⟩,(R Z2639 u59 59),Z3754⟩,⟨⟨(R Z543 u91 91),(R Z6859 u46 46),(R Z543 u91 91),(R Z543 u91 91)⟩,Z1782,(R u117 Z2844 117),Z4290⟩,⟨⟨Z882,(R Z7132 u30 30),Z882,Z882⟩,Z1985,(R u121 (R u117 Z3149 117) 121),(R (R (R Z4936 u15 15) u23 23) u63 63)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5816 u63 63),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1127,(R (R Z7478 u64 64) u104 104),Z1127,Z1127⟩,(R u112 Z2279 112),Z3570⟩,⟨⟨(R u4 Z352 4),Z6719,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z7726 u28 28) u64 64),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R u120 Z2698 120),Z3837⟩,⟨⟨(R u68 Z587 68),(R Z6940 u104 104),(R u68 Z587 68),(R u68 Z587 68)⟩,Z1818,(R u120 (R Z2911 u104 104) 120),Z4548⟩,⟨⟨Z917,(R Z7237 u64 64),Z917,Z917⟩,(R (R Z2056 u48 48) u56 56),(R u120 Z3292 120),(R (R Z5072 u23 23) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5291 u23 23) u63 63) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),(R Z7333 u30 30),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2173,Z3376⟩,⟨⟨(R u65 Z213 65),(R Z6254 u30 30),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u120 Z1224 120),(R (R Z7633 u28 28) u30 30),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u112 (R Z2503 u111 111) 112),Z3674⟩,⟨⟨(R u65 Z428 65),(R Z6775 u46 46),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1659,(R (R Z7822 u64 64) u104 104),Z1659,Z1659⟩,(R u117 Z2748 117),Z3881⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z7043 u30 30),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R u53 Z1877 53),(R u60 (R u57 Z2947 57) 60),(R Z4692 u63 63)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5550 u29 29) u63 63),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z7396 u64 64) u111 111),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2198,Z3441⟩,⟨⟨(R Z276 u78 78),(R (R Z6493 u28 28) u30 30),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1313 u30 30),(R Z7666 u64 64),(R Z1313 u30 30),(R Z1313 u30 30)⟩,Z2600,Z3725⟩,⟨⟨(R Z487 u78 78),(R Z6828 u64 64),(R Z487 u78 78),(R Z487 u78 78)⟩,Z1743,(R u117 Z2784 117),(R (R Z4198 u23 23) u29 29)⟩,⟨⟨(R u112 Z791 112),(R Z7097 u30 30),(R u112 Z791 112),(R u112 Z791 112)⟩,Z1959,(R Z2998 u124 124),(R Z4840 u78 78)⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z5742 u63 63),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1110,(R Z7448 u30 30),Z1110,Z1110⟩,(R Z2241 u111 111),Z3505⟩,⟨⟨Z329,(R (R Z6565 u30 30) u64 64),Z329,Z329⟩,⟨Z1338,(R Z7707 u28 28),Z1338,Z1338⟩,Z2659,Z3780⟩,⟨⟨(R u4 Z548 4),(R Z6877 u64 64),(R u4 Z548 4),(R u4 Z548 4)⟩,Z1790,(R u117 Z2848 117),(R Z4309 u63 63)⟩,⟨⟨Z889,(R Z7148 u46 46),Z889,Z889⟩,Z2016,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z4994 u15 15) u109 109)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5862 u63 63),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1174,(R Z7501 u28 28),Z1174,Z1174⟩,(R Z2319 u46 46),Z3615⟩,⟨⟨(R u68 Z366 68),(R Z6730 u64 64),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1490,(R (R (R Z7731 u28 28) u64 64) u111 111),Z1490,Z1490⟩,(R Z2716 u124 124),Z3858⟩,⟨⟨Z595,(R Z6970 u64 64),Z595,Z595⟩,(R u4 Z1828 4),(R u121 Z2930 121),Z4566⟩,⟨⟨Z956,(R (R Z7242 u28 28) u104 104),Z956,Z956⟩,(R u57 Z2095 57),Z3317,(R Z5137 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5339 u29 29) u63 63),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1013 68),(R (R Z7347 u28 28) u104 104),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2180,Z3386⟩,⟨⟨Z228,(R Z6310 u30 30),Z228,Z228⟩,⟨(R u57 Z1245 57),(R (R Z7640 u28 28) u111 111),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u57 (R u53 Z2518 53) 57),Z3684⟩,⟨⟨Z440,(R Z6783 u30 30),Z440,Z440⟩,⟨(R u65 Z1692 65),(R (R (R Z7839 u46 46) u64 64) u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2752 117),(R (R Z4046 u63 63) u78 78)⟩,⟨⟨Z733,(R Z7058 u30 30),Z733,Z733⟩,(R u117 Z1903 117),(R u57 Z2951 57),(R Z4729 u63 63)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5580 u29 29) u63 63),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1070,Z7411,Z1070,Z1070⟩,(R Z2215 u59 59),Z3455⟩,⟨⟨Z281,(R (R Z6519 u28 28) u46 46),Z281,Z281⟩,⟨Z1317,(R Z7681 u64 64),Z1317,Z1317⟩,Z2608,Z3730⟩,⟨⟨(R Z492 u78 78),(R (R Z6835 u28 28) u46 46),(R Z492 u78 78),(R Z492 u78 78)⟩,Z1752,(R u117 Z2788 117),(R (R Z4222 u23 23) u109 109)⟩,⟨⟨(R u1 Z819 1),(R Z7114 u46 46),(R u1 Z819 1),(R u1 Z819 1)⟩,(R Z1971 u104 104),(R (R Z3050 u91 91) u124 124),(R (R Z4867 u63 63) u78 78)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5760 u63 63),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1117,(R Z7462 u104 104),Z1117,Z1117⟩,(R u60 Z2252 60),Z3531⟩,⟨⟨(R u4 Z335 4),(R Z6626 u64 64),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u31 (R u27 Z1353 27) 31),(R (R Z7714 u28 28) u46 46),(R u31 (R u27 Z1353 27) 31),(R u31 (R u27 Z1353 27) 31)⟩,Z2665,Z3786⟩,⟨⟨(R u4 Z561 4),(R Z6890 u28 28),(R u4 Z561 4),(R u4 Z561 4)⟩,Z1802,(R u120 Z2898 120),(R (R Z4417 u29 29) u63 63)⟩,⟨⟨Z901,(R (R Z7171 u64 64) u111 111),Z901,Z901⟩,(R (R Z2027 u104 104) u111 111),Z3206,(R Z5015 u15 15)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z6016 u46 46),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1179 u95 95),(R Z7520 u28 28),(R Z1179 u95 95),(R Z1179 u95 95)⟩,(R u112 Z2386 112),Z3632⟩,⟨⟨(R Z384 u104 104),(R Z6738 u30 30),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1498,(R (R Z7753 u30 30) u64 64),Z1498,Z1498⟩,(R u53 Z2725 53),Z3862⟩,⟨⟨(R (R Z620 u15 15) u29 29),(R (R Z6982 u28 28) u30 30),(R (R Z620 u15 15) u29 29),(R (R Z620 u15 15) u29 29)⟩,(R u4 Z1836 4),(R u121 Z2934 121),(R Z4587 u63 63)⟩,⟨⟨(R Z968 u91 91),(R (R Z7247 u28 28) u64 64),(R Z968 u91 91),(R Z968 u91 91)⟩,(R u121 Z2117 121),Z3331,(R (R Z5171 u63 63) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5230 u23 23) u29 29),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z980 4),(R Z7297 u30 30),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2140,Z3352⟩,⟨⟨(R u1 Z180 1),Z6140,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1205 u23 23) u56 56),(R Z7568 u30 30),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,(R (R (R Z2426 u15 15) u48 48) u63 63),Z3641⟩,⟨⟨(R u1 Z404 1),(R Z6747 u64 64),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1544,(R (R (R Z7765 u30 30) u46 46) u64 64),Z1544,Z1544⟩,(R u117 Z2738 117),Z3873⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z6997 u30 30) u46 46),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,(R u68 Z1854 68),(R u121 Z2940 121),(R Z4629 u109 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5396 u63 63) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1030 53),(R (R Z7358 u30 30) u46 46),(R u53 Z1030 53),(R u53 Z1030 53)⟩,Z2186,Z3417⟩,⟨⟨Z249,(R Z6453 u30 30),Z249,Z249⟩,⟨(R u121 Z1271 121),(R (R Z7646 u30 30) u104 104),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 (R u117 Z2550 117) 121),Z3696⟩,⟨⟨Z459,Z6798,Z459,Z459⟩,Z1717,(R u53 Z2761 53),(R (R Z4118 u15 15) u63 63)⟩,⟨⟨(R (R Z755 u95 95) u111 111),(R Z7076 u104 104),(R (R Z755 u95 95) u111 111),(R (R Z755 u95 95) u111 111)⟩,Z1924,(R u57 Z2956 57),(R (R (R Z4750 u15 15) u63 63) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5679 u63 63),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1100 u30 30),(R (R Z7434 u28 28) u30 30),(R Z1100 u30 30),(R Z1100 u30 30)⟩,Z2225,Z3471⟩,⟨⟨Z310,(R Z6541 u30 30),Z310,Z310⟩,⟨Z1328,(R (R Z7690 u28 28) u30 30),Z1328,Z1328⟩,Z2623,Z3738⟩,⟨⟨Z532,(R (R Z6844 u30 30) u46 46),Z532,Z532⟩,Z1763,(R u120 (R u117 Z2835 117) 120),(R (R Z4250 u23 23) u63 63)⟩,⟨⟨Z864,(R (R Z7124 u28 28) u46 46),Z864,Z864⟩,Z1977,(R u57 (R u53 Z3122 53) 57),(R (R Z4903 u63 63) u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5788 u63 63),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1124,(R Z7473 u64 64),Z1124,Z1124⟩,Z2270,Z3564⟩,⟨⟨(R u4 Z346 4),(R Z6694 u46 46),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z7722 u28 28) u64 64) u104 104),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,(R u60 Z2681 60),Z3830⟩,⟨⟨(R u68 Z581 68),Z6934,(R u68 Z581 68),(R u68 Z581 68)⟩,Z1814,(R u120 (R Z2908 u104 104) 120),(R Z4510 u63 63)⟩,⟨⟨Z914,Z7197,Z914,Z914⟩,(R Z2052 u48 48),(R (R Z3260 u95 95) u111 111),(R (R Z5050 u15 15) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5271 u23 23),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z999 68),(R Z7306 u64 64),(R u68 Z999 68),(R u68 Z999 68)⟩,(R Z2159 u46 46),Z3372⟩,⟨⟨(R u65 Z207 65),(R Z6190 u28 28),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u120 Z1215 120),(R (R Z7587 u28 28) u64 64),(R u120 Z1215 120),(R u120 Z1215 120)⟩,(R u112 Z2499 112),Z3647⟩,⟨⟨(R u65 Z422 65),(R Z6760 u46 46),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z7806 u104 104),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u117 Z2743 117),Z3877⟩,⟨⟨Z657,(R (R Z7033 u46 46) u64 64),Z657,Z657⟩,(R Z1865 u104 104),(R u121 Z2944 121),(R (R Z4648 u63 63) u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5522 u29 29),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1058 117),(R (R Z7387 u64 64) u104 104),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2190,Z3425⟩,⟨⟨Z264,(R Z6489 u64 64),Z264,Z264⟩,⟨Z1296,(R Z7650 u30 30),Z1296,Z1296⟩,Z2581,Z3713⟩,⟨⟨Z466,(R Z6819 u30 30),Z466,Z466⟩,Z1735,(R u120 (R u117 Z2781 117) 120),Z4169⟩,⟨⟨(R u32 Z770 32),Z7087,(R u32 Z770 32),(R u32 Z770 32)⟩,(R Z1949 u46 46),(R u121 Z2980 121),(R (R Z4815 u29 29) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5716 u63 63),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1105,(R (R Z7441 u28 28) u111 111),Z1105,Z1105⟩,(R Z2237 u111 111),Z3491⟩,⟨⟨Z322,(R (R Z6556 u30 30) u46 46),Z322,Z322⟩,⟨Z1335,(R (R (R Z7694 u28 28) u30 30) u111 111),Z1335,Z1335⟩,Z2647,Z3756⟩,⟨⟨(R Z544 u91 91),(R Z6868 u64 64),(R Z544 u91 91),(R Z544 u91 91)⟩,Z1787,(R u117 Z2845 117),Z4293⟩,⟨⟨Z885,(R (R Z7133 u30 30) u46 46),Z885,Z885⟩,Z1986,Z3158,(R (R Z4951 u15 15) u63 63)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5827 u63 63) u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1158,(R (R Z7483 u46 46) u111 111),Z1158,Z1158⟩,(R u112 Z2281 112),Z3575⟩,⟨⟨(R u4 Z353 4),(R Z6720 u28 28),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1478,(R (R (R Z7727 u28 28) u46 46) u111 111),Z1478,Z1478⟩,(R u120 Z2699 120),Z3840⟩,⟨⟨(R u68 Z589 68),(R Z6943 u111 111),(R u68 Z589 68),(R u68 Z589 68)⟩,(R u4 Z1822 4),(R u57 Z2917 57),(R Z4551 u63 63)⟩,⟨⟨(R Z940 u23 23),(R (R Z7238 u28 28) u30 30),(R Z940 u23 23),(R Z940 u23 23)⟩,Z2083,(R u112 Z3293 112),(R Z5087 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5302 u23 23) u63 63),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),(R Z7339 u46 46),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2175,Z3382⟩,⟨⟨(R u65 Z214 65),(R Z6280 u46 46),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1229 u96 96),(R (R Z7637 u28 28) u104 104),(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u112 (R (R Z2504 u104 104) u111 111) 112),Z3675⟩,⟨⟨(R u65 Z430 65),(R Z6778 u64 64),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1663 1),(R (R Z7831 u64 64) u111 111),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2749 117),(R (R Z3975 u15 15) u78 78)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z7048,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u53 Z1879 53),(R u60 (R u57 Z2948 57) 60),Z4701⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5558 u29 29) u63 63),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1065 117),Z7398,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2202,Z3443⟩,⟨⟨Z277,(R (R Z6494 u28 28) u30 30),Z277,Z277⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z7672 u64 64),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2601,Z3726⟩,⟨⟨(R Z488 u78 78),(R (R Z6829 u28 28) u30 30),(R Z488 u78 78),(R Z488 u78 78)⟩,Z1744,(R u117 Z2785 117),(R Z4206 u23 23)⟩,⟨⟨(R u112 Z793 112),(R Z7103 u46 46),(R u112 Z793 112),(R u112 Z793 112)⟩,Z1968,(R u121 Z3036 121),(R (R Z4841 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5746 u63 63),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1113,(R (R Z7449 u30 30) u46 46),Z1113,Z1113⟩,Z2242,Z3506⟩,⟨⟨Z330,(R (R Z6567 u30 30) u64 64),Z330,Z330⟩,⟨Z1339,(R (R Z7708 u28 28) u46 46),Z1339,Z1339⟩,Z2660,Z3782⟩,⟨⟨(R u4 Z551 4),(R Z6879 u46 46),(R u4 Z551 4),(R u4 Z551 4)⟩,Z1796,(R u120 Z2890 120),(R Z4310 u63 63)⟩,⟨⟨Z894,(R Z7157 u64 64),Z894,Z894⟩,Z2022,(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z4996 u15 15)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5868 u63 63),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1176 u95 95),(R Z7502 u30 30),(R Z1176 u95 95),(R Z1176 u95 95)⟩,(R Z2320 u46 46),Z3619⟩,⟨⟨(R u68 Z371 68),Z6733,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1495 u95 95),(R (R Z7732 u28 28) u64 64),(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u53 Z2721 53),Z3859⟩,⟨⟨Z599,(R Z6972 u30 30),Z599,Z599⟩,(R u4 Z1831 4),(R u121 Z2931 121),Z4569⟩,⟨⟨(R Z964 u91 91),(R Z7243 u28 28),(R Z964 u91 91),(R Z964 u91 91)⟩,(R u57 Z2097 57),Z3319,(R Z5147 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5362 u63 63),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),(R Z7348 u28 28),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2181,Z3390⟩,⟨⟨Z230,(R Z6336 u46 46),Z230,Z230⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z7641 u28 28),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,(R u57 (R u53 Z2524 53) 57),Z3689⟩,⟨⟨Z446,(R Z6787 u104 104),Z446,Z446⟩,⟨(R u65 Z1698 65),(R (R (R Z7841 u64 64) u104 104) u111 111),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2753,(R (R Z4048 u63 63) u78 78)⟩,⟨⟨Z736,(R Z7064 u46 46),Z736,Z736⟩,(R u117 Z1907 117),(R u57 Z2952 57),(R Z4730 u63 63)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5586 u29 29) u63 63),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,(R Z7413 u30 30),Z1076,Z1076⟩,Z2217,Z3456⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R (R Z6529 u28 28) u64 64),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1320,(R (R Z7684 u46 46) u64 64),Z1320,Z1320⟩,Z2609,Z3732⟩,⟨⟨Z493,(R (R Z6836 u28 28) u111 111),Z493,Z493⟩,Z1755,(R u117 Z2789 117),(R Z4233 u23 23)⟩,⟨⟨(R u65 Z840 65),(R Z7117 u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1972 u104 104),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z4875 u63 63) u78 78)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z5767 u63 63) u109 109),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1119,Z7463,Z1119,Z1119⟩,(R u60 Z2256 60),Z3534⟩,⟨⟨(R u4 Z339 4),(R (R Z6672 u64 64) u104 104),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u31 (R u27 Z1358 27) 31),(R (R Z7715 u28 28) u111 111),(R u31 (R u27 Z1358 27) 31),(R u31 (R u27 Z1358 27) 31)⟩,Z2666,Z3789⟩,⟨⟨(R u4 Z564 4),(R Z6897 u46 46),(R u4 Z564 4),(R u4 Z564 4)⟩,Z1803,(R u120 Z2900 120),(R (R Z4418 u29 29) u63 63)⟩,⟨⟨Z905,(R Z7184 u46 46),Z905,Z905⟩,(R (R Z2028 u104 104) u111 111),Z3208,(R (R Z5020 u15 15) u63 63)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z6061 u30 30),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1180 u95 95),(R (R Z7521 u28 28) u64 64),(R Z1180 u95 95),(R Z1180 u95 95)⟩,(R u112 Z2388 112),Z3633⟩,⟨⟨Z387,Z6740,Z387,Z387⟩,⟨(R Z1499 u95 95),(R (R (R Z7758 u30 30) u64 64) u104 104),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u53 Z2731 53),Z3863⟩,⟨⟨Z637,(R Z6985 u28 28),Z637,Z637⟩,(R u4 Z1837 4),(R u121 Z2935 121),Z4598⟩,⟨⟨(R Z969 u91 91),(R (R Z7253 u30 30) u46 46),(R Z969 u91 91),(R Z969 u91 91)⟩,(R u121 Z2119 121),Z3333,(R Z5182 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5234 u23 23) u29 29) u63 63),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z982 4),Z7299,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2151,Z3353⟩,⟨⟨(R u1 Z186 1),(R Z6156 u46 46),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1209,(R (R Z7578 u28 28) u30 30),Z1209,Z1209⟩,(R u112 Z2492 112),Z3642⟩,⟨⟨(R u65 Z415 65),Z6752,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R (R Z7767 u30 30) u64 64) u111 111),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R u117 Z2740 117),Z3874⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z7000 u30 30) u64 64),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,(R u68 Z1859 68),(R u121 Z2941 121),(R (R Z4645 u63 63) u109 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5407 u63 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1033 53),(R (R Z7361 u30 30) u64 64),(R u53 Z1033 53),(R u53 Z1033 53)⟩,Z2187,Z3420⟩,⟨⟨Z250,(R Z6454 u30 30),Z250,Z250⟩,⟨(R u121 Z1279 121),(R Z7647 u30 30),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 (R u117 Z2551 117) 121),Z3707⟩,⟨⟨Z461,(R Z6808 u30 30),Z461,Z461⟩,Z1718,(R u53 Z2762 53),(R (R Z4119 u15 15) u63 63)⟩,⟨⟨(R (R Z756 u95 95) u111 111),Z7077,(R (R Z756 u95 95) u111 111),(R (R Z756 u95 95) u111 111)⟩,Z1937,(R u121 Z2977 121),(R (R Z4767 u63 63) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5686 u63 63) u109 109),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1101 u30 30),(R (R Z7438 u28 28) u104 104),(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2230,Z3472⟩,⟨⟨Z315,(R (R Z6545 u30 30) u104 104),Z315,Z315⟩,⟨Z1329,(R (R (R Z7691 u28 28) u30 30) u104 104),Z1329,Z1329⟩,(R Z2634 u59 59),Z3739⟩,⟨⟨(R Z540 u91 91),(R Z6846 u30 30),(R Z540 u91 91),(R Z540 u91 91)⟩,Z1764,(R u120 (R u117 Z2836 117) 120),(R (R Z4251 u23 23) u63 63)⟩,⟨⟨Z873,(R (R Z7127 u28 28) u64 64),Z873,Z873⟩,Z1982,(R u121 (R u117 Z3136 117) 121),(R (R Z4920 u15 15) u63 63)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5795 u63 63) u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1125,(R Z7474 u104 104),Z1125,Z1125⟩,(R u112 Z2273 112),Z3566⟩,⟨⟨(R u4 Z347 4),(R Z6710 u64 64),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z7723 u28 28) u46 46),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,(R u120 Z2693 120),Z3833⟩,⟨⟨(R u68 Z583 68),(R Z6935 u28 28),(R u68 Z583 68),(R u68 Z583 68)⟩,Z1815,(R u120 (R Z2909 u104 104) 120),(R Z4511 u63 63)⟩,⟨⟨Z915,(R Z7216 u28 28),Z915,Z915⟩,(R Z2053 u56 56),(R (R Z3261 u95 95) u111 111),(R (R Z5056 u15 15) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5276 u23 23) u63 63),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),(R Z7316 u46 46),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R Z2161 u46 46),Z3373⟩,⟨⟨(R u65 Z208 65),(R Z6193 u30 30),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u120 Z1218 120),(R (R Z7593 u30 30) u46 46),(R u120 Z1218 120),(R u120 Z1218 120)⟩,(R u112 (R (R Z2501 u104 104) u111 111) 112),Z3651⟩,⟨⟨(R u65 Z424 65),(R Z6768 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 (R u31 Z1614 31) 32),Z7810,(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,(R u117 Z2744 117),Z3878⟩,⟨⟨Z663,(R (R Z7035 u64 64) u111 111),Z663,Z663⟩,Z1871,(R u121 Z2945 121),Z4673⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5531 u29 29) u63 63),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z7392 u46 46) u111 111),(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2194,Z3427⟩,⟨⟨Z270,(R Z6491 u64 64),Z270,Z270⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z7651 u30 30) u64 64),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2582,Z3715⟩,⟨⟨Z476,(R Z6823 u104 104),Z476,Z476⟩,Z1736,(R u120 (R u117 Z2782 117) 120),Z4182⟩,⟨⟨(R u32 Z772 32),(R Z7091 u46 46),(R u32 Z772 32),(R u32 Z772 32)⟩,Z1955,(R u121 Z2981 121),(R (R Z4817 u29 29) u78 78)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z5724 u63 63),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1107,(R (R Z7443 u28 28) u64 64),Z1107,Z1107⟩,(R Z2238 u111 111),Z3495⟩,⟨⟨Z327,(R (R Z6557 u30 30) u111 111),Z327,Z327⟩,⟨Z1336,(R (R (R Z7696 u28 28) u30 30) u64 64),Z1336,Z1336⟩,Z2648,Z3763⟩,⟨⟨(R Z545 u91 91),(R (R Z6870 u46 46) u104 104),(R Z545 u91 91),(R Z545 u91 91)⟩,Z1788,(R u117 Z2846 117),Z4294⟩,⟨⟨Z887,(R Z7135 u30 30),Z887,Z887⟩,Z1995,(R (R Z3180 u30 30) u64 64),(R (R (R Z4978 u15 15) u29 29) u63 63)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5831 u63 63) u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1161,(R (R Z7485 u46 46) u64 64),Z1161,Z1161⟩,(R Z2292 u124 124),Z3579⟩,⟨⟨(R u68 Z361 68),(R Z6721 u30 30),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1479,(R (R Z7728 u28 28) u46 46),Z1479,Z1479⟩,(R u120 Z2704 120),Z3841⟩,⟨⟨(R u68 Z590 68),(R Z6948 u28 28),(R u68 Z590 68),(R u68 Z590 68)⟩,(R u4 Z1825 4),(R u57 Z2928 57),(R Z4552 u63 63)⟩,⟨⟨Z944,(R Z7240 u28 28),Z944,Z944⟩,(R u57 Z2086 57),(R u120 (R u112 Z3298 112) 120),(R Z5109 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5306 u23 23) u63 63),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),(R Z7342 u64 64),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2176,Z3384⟩,⟨⟨(R u65 Z218 65),(R Z6305 u28 28),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1235,(R Z7638 u28 28),Z1235,Z1235⟩,(R u112 (R (R Z2505 u104 104) u111 111) 112),Z3677⟩,⟨⟨(R u65 Z431 65),Z6781,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1680,(R Z7835 u104 104),Z1680,Z1680⟩,(R u117 Z2750 117),(R Z4026 u78 78)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z7049 u46 46),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R u53 Z1885 53),(R u60 (R u57 Z2949 57) 60),(R Z4705 u63 63)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z5565 u29 29) u63 63) u109 109),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),Z7399,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2207,Z3451⟩,⟨⟨(R Z279 u78 78),(R (R Z6517 u28 28) u46 46),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1315,(R (R Z7674 u46 46) u104 104),Z1315,Z1315⟩,Z2602,Z3727⟩,⟨⟨Z490,(R (R Z6833 u28 28) u104 104),Z490,Z490⟩,Z1746,(R u117 Z2786 117),(R Z4214 u23 23)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z7107 u28 28),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,Z1969,(R u121 Z3037 121),(R (R Z4848 u63 63) u78 78)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5752 u63 63),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1114,(R Z7451 u30 30),Z1114,Z1114⟩,(R u60 Z2245 60),Z3527⟩,⟨⟨Z332,(R (R Z6568 u30 30) u64 64),Z332,Z332⟩,⟨Z1340,(R (R Z7711 u28 28) u64 64),Z1340,Z1340⟩,Z2661,Z3783⟩,⟨⟨(R u4 Z555 4),(R (R Z6880 u46 46) u64 64),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1797,(R u120 Z2892 120),(R Z4311 u63 63)⟩,⟨⟨Z895,(R (R Z7162 u64 64) u104 104),Z895,Z895⟩,(R (R Z2024 u104 104) u111 111),Z3200,(R (R Z5001 u15 15) u63 63)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5914 u30 30),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1177 u95 95),(R Z7515 u28 28),(R Z1177 u95 95),(R Z1177 u95 95)⟩,Z2321,Z3620⟩,⟨⟨(R u68 Z372 68),Z6734,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1496 u95 95),(R Z7743 u30 30),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u53 Z2722 53),Z3860⟩,⟨⟨Z606,(R Z6976 u104 104),Z606,Z606⟩,(R u4 Z1833 4),(R u121 Z2932 121),(R Z4585 u63 63)⟩,⟨⟨Z966,(R (R Z7244 u28 28) u46 46),Z966,Z966⟩,(R u57 Z2102 57),Z3321,(R Z5156 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5372 u63 63),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1016 68),(R (R Z7349 u28 28) u46 46),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2183,Z3412⟩,⟨⟨Z237,(R Z6361 u30 30),Z237,Z237⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R Z7642 u28 28) u64 64),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,(R u57 (R u53 Z2525 53) 57),Z3690⟩,⟨⟨Z447,(R Z6789 u46 46),Z447,Z447⟩,⟨(R u65 Z1703 65),(R (R Z7847 u64 64) u111 111),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2758 53),(R (R Z4068 u15 15) u29 29)⟩,⟨⟨Z742,(R Z7067 u64 64),Z742,Z742⟩,(R u117 Z1909 117),(R u57 Z2953 57),(R Z4731 u63 63)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5662 u63 63),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1082,(R Z7424 u30 30),Z1082,Z1082⟩,Z2219,Z3458⟩,⟨⟨(R Z303 u15 15),(R (R Z6530 u28 28) u64 64),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1325,(R (R Z7686 u64 64) u111 111),Z1325,Z1325⟩,Z2610,Z3733⟩,⟨⟨(R Z515 u15 15),(R (R Z6838 u28 28) u64 64),(R Z515 u15 15),(R Z515 u15 15)⟩,Z1760,(R u53 Z2818 53),(R Z4234 u23 23)⟩,⟨⟨(R u65 Z843 65),(R (R Z7118 u28 28) u30 30),(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1973 u104 104),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R (R Z4882 u63 63) u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5777,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1120,(R Z7468 u104 104),Z1120,Z1120⟩,(R u60 Z2258 60),Z3545⟩,⟨⟨(R u4 Z340 4),Z6682,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R Z7717 u28 28) u64 64),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,(R u60 Z2668 60),Z3792⟩,⟨⟨(R u68 Z574 68),(R Z6906 u28 28),(R u68 Z574 68),(R u68 Z574 68)⟩,Z1805,(R u120 Z2903 120),(R (R Z4419 u29 29) u63 63)⟩,⟨⟨Z908,Z7189,Z908,Z908⟩,(R Z2029 u111 111),Z3209,(R (R Z5028 u15 15) u63 63)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z6129 u30 30),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1181 u95 95),(R (R Z7527 u30 30) u46 46),(R Z1181 u95 95),(R Z1181 u95 95)⟩,Z2391,Z3635⟩,⟨⟨(R u1 Z389 1),(R Z6742 u104 104),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1531,(R (R Z7759 u30 30) u46 46),Z1531,Z1531⟩,(R u53 Z2735 53),Z3864⟩,⟨⟨Z639,(R Z6987 u28 28),Z639,Z639⟩,(R u4 Z1838 4),(R u121 Z2936 121),Z4601⟩,⟨⟨Z970,(R (R Z7256 u30 30) u64 64),Z970,Z970⟩,(R u121 Z2123 121),Z3337,(R Z5186 u63 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23706 ok23706)
