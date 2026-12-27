import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s23637 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98964972896308) (lf 90117) (lf 90117)) (node (lf 90673421238059478307651596) (lf 1022405086409916438) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430134467) (lf 12616974396) (lf 14430134467) (lf 14430134467)) (lf 7986798679)) (node (node (lf 10403029131) (lf 12080021548) (lf 10403029131) (lf 10403029131)) (node (lf 9002857885867424759956) (lf 16845865020) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 23220273178) (lf 3162391)) (node (node (lf 1243006692703223812) (lf 126458199326806) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 13624713411) (lf 90169483231246) (lf 13624713411) (lf 13624713411)) (lf 128108608413863) (lf 3342681)) (node (node (lf 123156108083344) (lf 98964100481076) (lf 123156108083344) (lf 123156108083344)) (node (lf 114912724082829) (lf 10335272986) (lf 114912724082829) (lf 114912724082829)) (lf 7584211047) (lf 1089566))) (node (node (node (lf 1335443) (lf 1135019265209892940) (lf 1335443) (lf 1335443)) (node (lf 97318524477583) (lf 1022431474957811738) (lf 97318524477583) (lf 97318524477583)) (node (lf 990910679371776148) (lf 127556503011396) (lf 990910679371776148) (lf 990910679371776148)) (lf 1711436585663037500)) (node (node (lf 1171471) (lf 117659421818926) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 15235416144) (lf 1515577) (lf 1515577)) (lf 139652943757518) (lf 3309863)) (node (node (lf 2214797335) (lf 15435956326) (lf 2214797335) (lf 2214797335)) (node (lf 98530627489893313900199942) (lf 108861181181966) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 66528037642281) (lf 3457381)) (node (node (lf 10846892702916925472774) (lf 1035941171509903438) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 44535523139655) (lf 122060555943968) (lf 44535523139655) (lf 44535523139655)) (lf 62129454063665) (lf 15033171975))) (node (node (node (lf 581639) (lf 123154228707424) (lf 581639) (lf 581639)) (node (lf 11215841098488869093392) (lf 15235022880) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 135804250415303) (lf 1720444884563640382)) (node (node (lf 2214731789) (lf 12080578612) (lf 2214731789) (lf 2214731789)) (node (lf 103916399583387) (lf 6493974566855176880140) (lf 103916399583387) (lf 103916399583387)) (lf 1013431976714764496) (lf 3473723)) (node (node (lf 12416458905) (lf 1035941170838618142) (lf 12416458905) (lf 12416458905)) (node (lf 5436416069) (lf 7674674278363839266836) (lf 5436416069) (lf 5436416069)) (lf 614443) (lf 3457393)) (node (node (lf 3825541157) (lf 1135033558257041510) (lf 3825541157) (lf 3825541157)) (node (lf 8191291231262545068174) (lf 114360215797796) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2023669) (lf 125353251864606))) (node (node (node (lf 1253509) (lf 138547391594616) (lf 1253509) (lf 1253509)) (node (lf 31339638579237) (lf 1022418282294476848) (lf 31339638579237) (lf 31339638579237)) (lf 66526426882121) (lf 3326217)) (node (node (lf 1204243) (lf 125358016593996) (lf 1204243) (lf 1204243)) (node (lf 69823216705583) (lf 8559955861018387841038) (lf 69823216705583) (lf 69823216705583)) (lf 130307766132901) (lf 3457357)) (node (node (lf 34636831121431) (lf 113257214492716) (lf 34636831121431) (lf 34636831121431)) (node (lf 5302231115) (lf 7674674279463350894614) (lf 5302231115) (lf 5302231115)) (lf 9224444023323630321834) (lf 3375485)) (node (node (lf 3154485291) (lf 1022431474152505358) (lf 3154485291) (lf 3154485291)) (node (lf 123709085573321) (lf 108863462883376) (lf 123709085573321) (lf 123709085573321)) (lf 8389599349) (lf 8926461996)))) (node (node (node (node (lf 548875) (lf 1144013270325116980) (lf 548875) (lf 548875)) (node (lf 26941189349391) (lf 1022413882503069718) (lf 26941189349391) (lf 26941189349391)) (node (lf 14564352149) (lf 118759872987196) (lf 14564352149) (lf 14564352149)) (lf 16577781975)) (node (node (lf 11476787339) (lf 14362001452) (lf 11476787339) (lf 11476787339)) (node (lf 12416606375) (lf 811070) (lf 12416606375) (lf 12416606375)) (lf 16980386013) (lf 3293463)) (node (node (lf 12147957909) (lf 139652339056726) (lf 12147957909) (lf 12147957909)) (node (lf 1613893) (lf 7674638246268285353998) (lf 1613893) (lf 1613893)) (lf 8781695141208057757862) (lf 3473755)) (node (node (lf 12013838499) (lf 927843785336537146) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301325) (lf 14899429402) (lf 121510062301325) (lf 121510062301325)) (lf 8523735143) (lf 11678031918))) (node (node (node (lf 1089541) (lf 1026933973664432206) (lf 1089541) (lf 1089541)) (node (lf 792729753094504590) (lf 1022407286104293408) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1098999269854576788) (lf 122060556337232) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 139104664395965)) (node (node (lf 81605370723237347941498886) (lf 11677859886) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1515701) (lf 127558584336488) (lf 1515701) (lf 1515701)) (lf 193520556769312) (lf 3522861)) (node (node (lf 3825410069) (lf 983152) (lf 3825410069) (lf 3825410069)) (node (lf 127008023044291) (lf 14765113358) (lf 127008023044291) (lf 127008023044291)) (lf 1049465172316979368) (lf 3457383)) (node (node (lf 15503532199) (lf 117655798153302) (lf 15503532199) (lf 15503532199)) (node (lf 12322920481182758551566) (lf 792723698531827748) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 13577312605488510795824) (lf 15436144742))) (node (node (node (lf 1630343) (lf 125352379449349) (lf 1630343) (lf 1630343)) (node (lf 97318457376912) (lf 1022418281489170468) (lf 97318457376912) (lf 97318457376912)) (lf 122609976631447) (lf 140204511707358)) (node (node (lf 5436088337) (lf 113262180548666) (lf 5436088337) (lf 5436088337)) (node (lf 1548349) (lf 7674638245168773726220) (lf 1548349) (lf 1548349)) (lf 843875) (lf 3309887)) (node (node (lf 3959676955) (lf 1144027563506122782) (lf 3959676955) (lf 3959676955)) (node (lf 7047094345) (lf 114359142055956) (lf 7047094345) (lf 7047094345)) (lf 2056429) (lf 3424627)) (node (node (lf 7046897705) (lf 1022398488668962828) (lf 7046897705) (lf 7046897705)) (node (lf 8781650092016033906830) (lf 127554355527716) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2056439) (lf 138547391594526))) (node (node (node (lf 1384593) (lf 12482723870) (lf 1384593) (lf 1384593)) (node (lf 33538661720085) (lf 1022435874480783408) (lf 33538661720085) (lf 33538661720085)) (lf 12691792317210438467608) (lf 3260685)) (node (node (lf 1812127763) (lf 138552156323916) (lf 1812127763) (lf 1812127763)) (node (lf 12685090993) (lf 675618013592076302) (lf 12685090993) (lf 12685090993)) (lf 9003074085041039229124) (lf 3457359)) (node (node (lf 34636696870927) (lf 138546787516460) (lf 34636696870927) (lf 34636696870927)) (node (lf 13893214411) (lf 10066837526) (lf 13893214411) (lf 13893214411)) (lf 7584194637) (lf 3473789)) (node (node (lf 11745452195) (lf 16845488142) (lf 11745452195) (lf 11745452195)) (node (lf 1008921229322191048) (lf 14899609648) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8389566517) (lf 1035923580733145134)))) (node (node (node (node (lf 1204357) (lf 927853682350473292) (lf 1204357) (lf 1204357)) (node (lf 34637770743823) (lf 1022435872735952918) (lf 34637770743823) (lf 34637770743823)) (node (lf 14832836757) (lf 13288128574) (lf 14832836757) (lf 14832836757)) (lf 13872496543863466164312)) (node (node (lf 1155085) (lf 917548) (lf 1155085) (lf 1155085)) (node (lf 16577405079) (lf 1022435875957178438) (lf 16577405079) (lf 16577405079)) (lf 123710025162959) (lf 3408159)) (node (node (lf 84023517438318590189256710) (lf 15033368672) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13758931139) (lf 101164599672846) (lf 13758931139) (lf 13758931139)) (lf 66527500755045) (lf 3375457)) (node (node (lf 88253503491431971867082756) (lf 1035930176393625658) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130306960629901) (lf 8560118000500578123808) (lf 130306960629901) (lf 130306960629901)) (lf 8523735087) (lf 12080021511))) (node (node (node (lf 565253) (lf 1135020364721520718) (lf 565253) (lf 565253)) (node (lf 1071953480082833550) (lf 1130506871300915232) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12618104419557713788998) (lf 122060556402776) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 1139548161054572732)) (node (node (lf 7600842263877932630150) (lf 102266661453876) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33539064422427) (lf 2056414) (lf 33539064422427) (lf 33539064422427)) (lf 123710025212065) (lf 3244337)) (node (node (lf 5973155865) (lf 17046683768) (lf 5973155865) (lf 5973155865)) (node (lf 8486466154191170060422) (lf 6789077440436839301140) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 909421) (lf 3391851)) (node (node (lf 15503581351) (lf 9371981942711529554020) (lf 15503581351) (lf 15503581351)) (node (lf 131406606508239) (lf 7674674287159932289060) (lf 131406606508239) (lf 131406606508239)) (lf 958515) (lf 16912449541))) (node (node (node (lf 335877) (lf 126452763590758) (lf 335877) (lf 335877)) (node (lf 12550840499) (lf 1022431475628900388) (lf 12550840499) (lf 12550840499)) (lf 135804653068439) (lf 3416479)) (node (node (lf 11879456911) (lf 126456320278586) (lf 11879456911) (lf 11879456911)) (node (lf 68723570810925) (lf 103363488743436) (lf 68723570810925) (lf 68723570810925)) (lf 1892579) (lf 3195205)) (node (node (lf 102264984453258) (lf 125352379449374) (lf 102264984453258) (lf 102264984453258)) (node (lf 14564270279) (lf 693636810148102166) (lf 14564270279) (lf 14564270279)) (lf 2056431) (lf 3375481)) (node (node (lf 15637749927) (lf 1130506869958737932) (lf 15637749927) (lf 15637749927)) (node (lf 53331750412361) (lf 11140579366) (lf 53331750412361) (lf 53331750412361)) (lf 2056419) (lf 102263507337260))) (node (node (node (lf 1646761) (lf 15033171998) (lf 1646761) (lf 1646761)) (node (lf 103915996995733) (lf 1130506872911527992) (lf 103915996995733) (lf 103915996995733)) (lf 14564384969) (lf 3244303)) (node (node (lf 14161191059) (lf 125358150811726) (lf 14161191059) (lf 14161191059)) (node (lf 12617973936) (lf 999883789201260558) (lf 12617973936) (lf 12617973936)) (lf 9003074083391570215076) (lf 3424599)) (node (node (lf 1318945) (lf 1135002771931398190) (lf 1318945) (lf 1318945)) (node (lf 13893197963) (lf 14899396630) (lf 13893197963) (lf 13893197963)) (lf 7315693613) (lf 3383707)) (node (node (lf 12550758539) (lf 1022408384810631188) (lf 12550758539) (lf 12550758539)) (node (lf 1008921229322158224) (lf 7674728341350577111096) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16980549813) (lf 837768495663366196)))) (node (node (node (node (lf 1204359) (lf 1035940073407561804) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122169870) (lf 16845553686) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832672917) (lf 15570108478) (lf 14832672917) (lf 14832672917)) (lf 2089211)) (node (node (lf 81000834017446539126980612) (lf 98967723868206) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135252279705766) (lf 1022435876628267088) (lf 135252279705766) (lf 135252279705766)) (lf 1144037465621446862) (lf 3244321)) (node (node (lf 14429642899) (lf 15301738596) (lf 14429642899) (lf 14429642899)) (node (lf 15369609413) (lf 1044913185855356942) (lf 15369609413) (lf 15369609413)) (lf 66527500754985) (lf 3514795)) (node (node (lf 8412526037914533249156) (lf 963882477960216652) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8707854109071898132620) (lf 107762877497376) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040911023) (lf 13825515598))) (node (node (node (lf 1613957) (lf 117656670568534) (lf 1613957) (lf 1613957)) (node (lf 62125695688749) (lf 1022435873407041568) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441748119) (lf 15571058792) (lf 119311441748119) (lf 119311441748119)) (lf 210015244697710)) (node (node (lf 1140973581) (lf 123157382692916) (lf 1140973581) (lf 1140973581)) (node (lf 11584834534455803985946) (lf 7674485122781442850828) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 123709890961617) (lf 3326265)) (node (node (lf 14563877015) (lf 102262098051102) (lf 14563877015) (lf 14563877015)) (node (lf 4899528773) (lf 87970862596116) (lf 4899528773) (lf 4899528773)) (lf 909411) (lf 3285391)) (node (node (lf 3288670247) (lf 1135032458745413732) (lf 3288670247) (lf 3288670247)) (node (lf 131406606491847) (lf 936838887815757860) (lf 131406606491847) (lf 131406606491847)) (lf 811091) (lf 17046741118))) (node (node (node (lf 79791760605869320014184452) (lf 1135033558861054054) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1466531) (lf 15235055652) (lf 1466531) (lf 1466531)) (lf 9076770979996205891734) (lf 3211529)) (node (node (lf 14026940557) (lf 139650460008506) (lf 14026940557) (lf 14026940557)) (node (lf 139100906021045) (lf 14765096972) (lf 139100906021045) (lf 139100906021045)) (lf 57731139018789) (lf 3162439)) (node (node (lf 18144022454295) (lf 95665028186156) (lf 18144022454295) (lf 18144022454295)) (node (lf 15638012101) (lf 720658407912374294) (lf 15638012101) (lf 15638012101)) (lf 1859755) (lf 3473785)) (node (node (lf 12416589993) (lf 1044959917515800588) (lf 12416589993) (lf 12416589993)) (node (lf 101553310987325458780586000) (lf 103365904662576) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1859763) (lf 123154228576300))) (node (node (node (lf 1812045835) (lf 983070) (lf 1812045835) (lf 1812045835)) (node (lf 103915996881045) (lf 1022435875017654328) (lf 103915996881045) (lf 103915996881045)) (lf 1008925627905540248) (lf 3195157)) (node (node (lf 12013756563) (lf 138552290541646) (lf 12013756563) (lf 12013756563)) (node (lf 1597507) (lf 999887087736193038) (lf 1597507) (lf 1597507)) (lf 108203214782563847118798886) (lf 3211609)) (node (node (lf 10625756950164884619280) (lf 927840486801653812) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 44535388872717) (lf 87971265249306) (lf 44535388872717) (lf 44535388872717)) (lf 16980484325) (lf 3506559)) (node (node (lf 33538393350157) (lf 1022431474555158548) (lf 33538393350157) (lf 33538393350157)) (node (lf 679955) (lf 14899675192) (lf 679955) (lf 679955)) (lf 8121147495) (lf 1008905281503756340))))) (node (node (node (node (node (lf 155655) (lf 98964972961844) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 1022407285433204758) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 107764756545596) (lf 14430134419) (lf 14430134419)) (lf 17114783975)) (node (node (lf 11476770955) (lf 12482723884) (lf 11476770955) (lf 11476770955)) (node (lf 9002839869819446395028) (lf 114355853721662) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 190221015138330) (lf 3211543)) (node (node (lf 10182836929063844724740) (lf 14362214486) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 13624729795) (lf 7674593210272011567118) (lf 13624729795) (lf 13624729795)) (lf 135805189808295) (lf 3359067)) (node (node (lf 2617548835) (lf 1144013269855240244) (lf 2617548835) (lf 2617548835)) (node (lf 121510062301381) (lf 114359544709146) (lf 121510062301381) (lf 121510062301381)) (lf 8523751535) (lf 245767))) (node (node (node (lf 1597587) (lf 1135019264605519879) (lf 1597587) (lf 1597587)) (node (lf 131403519221927) (lf 1022435873004388378) (lf 131403519221927) (lf 131403519221927)) (node (lf 1098999269854691476) (lf 114362497499206) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 208915598835772)) (node (node (lf 43433863667727) (lf 123156980039726) (lf 43433863667727) (lf 43433863667727)) (node (lf 66524279119913) (lf 124809335472216) (lf 66524279119913) (lf 66524279119913)) (lf 1843297) (lf 3375405)) (node (node (lf 3825410071) (lf 15436021862) (lf 3825410071) (lf 3825410071)) (node (lf 98531217821732469624815622) (lf 999913476015652878) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 108807751456828358694338600) (lf 3359079)) (node (node (lf 10847144904496058220550) (lf 113257751642190) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535523106831) (lf 14765260832) (lf 44535523106831) (lf 44535523106831)) (lf 13577312605488510992464) (lf 15301640197))) (node (node (node (lf 1171591) (lf 1135030260326170720) (lf 1171591) (lf 1171591)) (node (lf 11216124826914660876304) (lf 16845635616) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 119311441649815) (lf 1148555360443678942)) (node (node (lf 3288473613) (lf 138550545711156) (lf 3288473613) (lf 3288473613)) (node (lf 1126003273486450858) (lf 87970325725196) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 1013431976446263456) (lf 3506491)) (node (node (lf 14563942553) (lf 113257214492702) (lf 14563942553) (lf 14563942553)) (node (lf 5973286981) (lf 103364025614356) (lf 5973286981) (lf 5973286981)) (lf 13355938164704931299370) (lf 3482023)) (node (node (lf 7046766629) (lf 1144040757646000230) (lf 7046766629) (lf 7046766629)) (node (lf 8781587041621250719886) (lf 1044956070835716132) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2007267) (lf 126452763508766))) (node (node (node (lf 1384581) (lf 360478) (lf 1384581) (lf 1384581)) (node (lf 33538930286629) (lf 124806381420592) (lf 33538930286629) (lf 33538930286629)) (lf 66526426882073) (lf 3178765)) (node (node (lf 1543675923) (lf 126457528238156) (lf 1543675923) (lf 1543675923)) (node (lf 69823216705567) (lf 81373390077966) (lf 69823216705567) (lf 69823216705567)) (lf 134705812644005) (lf 3359055)) (node (node (lf 34636831121423) (lf 1135030259721961516) (lf 34636831121423) (lf 34636831121423)) (node (lf 630859) (lf 101165136543766) (lf 630859) (lf 630859)) (lf 1941613) (lf 3391869)) (node (node (lf 3020251171) (lf 1022435872199081998) (lf 3020251171) (lf 3020251171)) (node (lf 123709085573265) (lf 114361021104176) (lf 123709085573265) (lf 123709085573265)) (lf 8121131109) (lf 138547391594540)))) (node (node (node (node (lf 548883) (lf 1026922978548154426) (lf 548883) (lf 548883)) (node (lf 34637904994343) (lf 1022418280549646358) (lf 34637904994343) (lf 34637904994343)) (node (lf 14832787605) (lf 14765490236) (lf 14832787605) (lf 14832787605)) (lf 2023655)) (node (node (lf 13624270987) (lf 15033172012) (lf 13624270987) (lf 13624270987)) (node (lf 12416606359) (lf 15235317828) (lf 12416606359) (lf 12416606359)) (lf 139103322218701) (lf 3326231)) (node (node (lf 810731505810817156) (lf 125359358771296) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 55530505150531) (lf 8560081961807954444302) (lf 55530505150531) (lf 55530505150531)) (lf 9076870067985174806694) (lf 3490139)) (node (node (lf 1351717) (lf 963872582355566650) (lf 1351717) (lf 1351717)) (node (lf 130306155323533) (lf 127553684439066) (lf 130306155323533) (lf 130306155323533)) (lf 7449927759) (lf 11678048302))) (node (node (node (lf 106501) (lf 1035941172919189582) (lf 106501) (lf 106501)) (node (lf 1071953480082866342) (lf 1022408385615937568) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1761367) (lf 14765654096) (lf 1761367) (lf 1761367)) (lf 139104127525053)) (node (node (lf 113811198697611) (lf 11677925422) (lf 113811198697611) (lf 113811198697611)) (node (lf 1515689) (lf 1859804) (lf 1515689) (lf 1515689)) (lf 193520556703776) (lf 3359023)) (node (node (lf 5972893717) (lf 16912449648) (lf 5972893717) (lf 5972893717)) (node (lf 127008023109831) (lf 14899331086) (lf 127008023109831) (lf 127008023109831)) (lf 1049465172316979368) (lf 3506535)) (node (node (lf 11745419427) (lf 1135024762163953750) (lf 11745419427) (lf 11745419427)) (node (lf 12322920480632667160590) (lf 7674638258362913259556) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 974965) (lf 1089648))) (node (node (node (lf 204807) (lf 125353252028516) (lf 204807) (lf 204807)) (node (lf 1466419) (lf 124805576114212) (lf 1466419) (lf 1466419)) (lf 118211661586583) (lf 1148555360443678942)) (node (node (lf 5436219409) (lf 117660227125306) (lf 5436219409) (lf 5436219409)) (node (lf 33539064504365) (lf 8560081960708442816524) (lf 33539064504365) (lf 33539064504365)) (lf 811075) (lf 3350935)) (node (node (lf 3959644179) (lf 117655261069342) (lf 3959644179) (lf 3959644179)) (node (lf 7047159881) (lf 14765162516) (lf 7047159881) (lf 7047159881)) (lf 1941707) (lf 3473779)) (node (node (lf 11342766245) (lf 1022405085738827788) (lf 11342766245) (lf 11342766245)) (node (lf 1712209) (lf 96768163708966) (lf 1712209) (lf 1712209)) (lf 2023651) (lf 95666437472300))) (node (node (node (lf 1646737) (lf 13690830878) (lf 1646737) (lf 1646737)) (node (lf 64324987297813) (lf 1044959919931719728) (lf 64324987297813) (lf 64324987297813)) (lf 12691900403601495359512) (lf 3326221)) (node (node (lf 10134659219) (lf 139651667968076) (lf 10134659219) (lf 10134659219)) (node (lf 12685090977) (lf 999881590177972238) (lf 12685090977) (lf 12685090977)) (lf 9003074085041039229092) (lf 3490127)) (node (node (lf 34636696838159) (lf 810743597954924590) (lf 34636696838159) (lf 34636696838159)) (node (lf 13758980291) (lf 108861718052886) (lf 13758980291) (lf 13758980291)) (lf 7584194605) (lf 3506557)) (node (node (lf 12550791339) (lf 1022399588717477908) (lf 12550791339) (lf 12550791339)) (node (lf 8265082710607389065360) (lf 127555160834096) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 7852564533) (lf 95666438012974)))) (node (node (node (node (lf 1335429) (lf 963882479369502796) (lf 1335429) (lf 1335429)) (node (lf 34637770711055) (lf 124809334931478) (lf 34637770711055) (lf 34637770711055)) (node (lf 16443449541) (lf 13959299134) (lf 16443449541) (lf 16443449541)) (lf 13872496543863466164280)) (node (node (lf 42334217674763) (lf 983084) (lf 42334217674763) (lf 42334217674763)) (node (lf 12013854871) (lf 124809469542470) (lf 12013854871) (lf 12013854871)) (lf 140202833862871) (lf 3522847)) (node (node (lf 10256777027746147745798) (lf 138553498501216) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 125907840311491) (lf 8560136005003482988558) (lf 125907840311491) (lf 125907840311491)) (lf 57731273498665) (lf 3408225)) (node (node (lf 125906229436579) (lf 1135009369001164858) (lf 125906229436579) (lf 125906229436579)) (node (lf 8707854109071898132676) (lf 103364830920736) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7449731119) (lf 12080701492))) (node (node (node (lf 1155205) (lf 1008923973201428566) (lf 1155205) (lf 1155205)) (node (lf 1071952929991475342) (lf 124805307678752) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12618104419557713788950) (lf 14765719640) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1139548160517701820)) (node (node (lf 927837190414786694) (lf 112162266251316) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 34638576050203) (lf 15571116136) (lf 34638576050203) (lf 34638576050203)) (lf 123710025179345) (lf 3309873)) (node (node (lf 10268893333) (lf 139654889193596) (lf 10268893333) (lf 10268893333)) (node (lf 8486466157489772093574) (lf 82473304375316) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 893027) (lf 3441003)) (node (node (lf 8486285992611741450374) (lf 125352379547748) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 122609573945487) (lf 990893084097576996) (lf 122609573945487) (lf 122609573945487)) (lf 974947) (lf 16912523388))) (node (node (node (lf 335889) (lf 126451891093509) (lf 335889) (lf 335889)) (node (lf 12148170915) (lf 1022435873675477028) (lf 12148170915) (lf 12148170915)) (lf 135804116066455) (lf 3514795)) (node (node (lf 14026940559) (lf 12483166266) (lf 14026940559) (lf 14026940559)) (node (lf 1423171021246464044) (lf 936825693676224524) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 1859779) (lf 3227973)) (node (node (lf 10403070090) (lf 126451354222622) (lf 10403070090) (lf 10403070090)) (node (lf 15638012103) (lf 999883789738131478) (lf 15638012103) (lf 15638012103)) (lf 1958091) (lf 3408249)) (node (node (lf 11879653541) (lf 1022431474018287628) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192783) (lf 127554489745446) (lf 62128917192783) (lf 62128917192783)) (lf 2056403) (lf 112159112134700))) (node (node (node (lf 7379454317793767374980) (lf 15301640222) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 99517816152213) (lf 124806918291512) (lf 99517816152213) (lf 99517816152213)) (lf 14564384921) (lf 3260687)) (node (node (lf 10403111059) (lf 126457662455886) (lf 10403111059) (lf 10403111059)) (node (lf 12617973920) (lf 84671925010446) (lf 12617973920) (lf 12617973920)) (lf 1892455) (lf 3473751)) (node (node (lf 53328528793625) (lf 8264979113515059462196) (lf 53328528793625) (lf 53328528793625)) (node (lf 1679437) (lf 127553416003606) (lf 1679437) (lf 1679437)) (lf 8389501005) (lf 3408255)) (node (node (lf 24741897609229) (lf 1022418280415428628) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229187940496) (lf 8560226100085774745656) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2007269) (lf 918833288956182580)))) (node (node (node (node (lf 1204363) (lf 112159112429644) (lf 1204363) (lf 1204363)) (node (lf 91277957943849737030778894) (lf 1022418280818081818) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16443482261) (lf 114362363281476) (lf 16443482261) (lf 16443482261)) (lf 2056379)) (node (node (lf 79174300680324) (lf 102266258800686) (lf 79174300680324) (lf 79174300680324)) (node (lf 135252279705750) (lf 124809469624400) (lf 135252279705750) (lf 135252279705750)) (lf 123160269340878) (lf 3277089)) (node (node (lf 963853893275631750) (lf 15301804132) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8412634141899923931268) (lf 9529966606) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 66528037642341) (lf 3375461)) (node (node (lf 1026919682161262724) (lf 9298194953222417596492) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8707854107422429315212) (lf 108862389141536) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114718415) (lf 13825531982))) (node (node (node (lf 122887) (lf 117656670634070) (lf 122887) (lf 122887)) (node (lf 62125695688745) (lf 124809335013408) (lf 62125695688745) (lf 62125695688745)) (node (lf 122610110881991) (lf 15571075176) (lf 122610110881991) (lf 122610110881991)) (lf 1720444884563640382)) (node (node (lf 2214731791) (lf 125356405981236) (lf 2214731791) (lf 2214731791)) (node (lf 11584825526706189451290) (lf 5903624713299868942348) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 123709890961569) (lf 3359035)) (node (node (lf 10805780629) (lf 927853678659469342) (lf 10805780629) (lf 10805780629)) (node (lf 5436416071) (lf 8560027921910960783380) (lf 5436416071) (lf 5436416071)) (lf 909387) (lf 3375473)) (node (node (lf 3825541159) (lf 1144039658134372452) (lf 3825541159) (lf 3825541159)) (node (lf 122609439662223) (lf 1044925280483262500) (lf 122609439662223) (lf 122609439662223)) (lf 811059) (lf 17046683655))) (node (node (node (lf 1187975) (lf 138546787516421) (lf 1187975) (lf 1187975)) (node (lf 1466515) (lf 1130506871703568422) (lf 1466515) (lf 1466515)) (lf 9076798001593970114710) (lf 3227913)) (node (node (lf 11879587985) (lf 113263388508236) (lf 11879587985) (lf 11879587985)) (node (lf 16980091061) (lf 14899314700) (lf 16980091061) (lf 16980091061)) (lf 107598678076773038304280644) (lf 3211591)) (node (node (lf 18144022454287) (lf 1008905279020367916) (lf 18144022454287) (lf 18144022454287)) (node (lf 14564335817) (lf 999887088273063958) (lf 14564335817) (lf 14564335817)) (lf 2056395) (lf 3506553)) (node (node (lf 15637815465) (lf 15234859020) (lf 15637815465) (lf 15637815465)) (node (lf 101553901283135817486237712) (lf 11811668016) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1728691) (lf 125353251864620))) (node (node (node (lf 2885787659) (lf 16912449566) (lf 2885787659) (lf 2885787659)) (node (lf 134702322458773) (lf 1044959920468590648) (lf 134702322458773) (lf 134702322458773)) (lf 5570650139) (lf 3227925)) (node (node (lf 14161240211) (lf 139651802185806) (lf 14161240211) (lf 14161240211)) (node (lf 4765294659) (lf 87970459942926) (lf 4765294659) (lf 4765294659)) (lf 108203214782563297027211302) (lf 3227993)) (node (node (lf 1297089471455625232) (lf 9371909858729212428340) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 59928551661581) (lf 96767358402586) (lf 59928551661581) (lf 59928551661581)) (lf 15906676941) (lf 3539327)) (node (node (lf 59927477755949) (lf 1022435872601735188) (lf 59927477755949) (lf 59927477755949)) (node (lf 1761491) (lf 882808885621538876) (lf 1761491) (lf 1761491)) (lf 8121147479) (lf 1026919680013271092))))) (node (node (node (node (node (lf 155659) (lf 98964099989511) (lf 155659) (lf 155659)) (node (lf 26941189349415) (lf 1022408384944848918) (lf 26941189349415) (lf 26941189349415)) (node (lf 14832836819) (lf 108864268189756) (lf 14832836819) (lf 14832836819)) (lf 17114783959)) (node (node (lf 13624254603) (lf 13690830892) (lf 13624254603) (lf 13624254603)) (node (lf 9002857884217955877012) (lf 124809065988158) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 190221015138330) (lf 3227927)) (node (node (lf 1243022086067363844) (lf 14362280022) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 14161600707) (lf 8560036925811680657422) (lf 14161600707) (lf 14161600707)) (lf 9076870068535266394310) (lf 3391835)) (node (node (lf 11208532131) (lf 1144013269855305780) (lf 11208532131) (lf 11208532131)) (node (lf 114912724033677) (lf 118757591285786) (lf 114912724033677) (lf 114912724033677)) (lf 7584211023) (lf 1105950))) (node (node (node (lf 1597603) (lf 963883578881130574) (lf 1597603) (lf 1597603)) (node (lf 131403519221903) (lf 1044959918455324698) (lf 131403519221903) (lf 131403519221903)) (node (lf 1098997070428668052) (lf 14899789894) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 208915598770236)) (node (node (lf 81604190059559036492267526) (lf 125356003328046) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1405154423310975000) (lf 124809469689944) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 53332287299617) (lf 3440941)) (node (node (lf 5972893719) (lf 138553901154406) (lf 5972893719) (lf 5972893719)) (node (lf 127008023060679) (lf 114358739402766) (lf 127008023060679) (lf 127008023060679)) (lf 128108541542600) (lf 3408231)) (node (node (lf 10847144907794660253702) (lf 1135020364117442638) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12322920481182758551622) (lf 14899478560) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 13577312605488510992432) (lf 15301910628))) (node (node (node (lf 1237127) (lf 1035953267547095140) (lf 1237127) (lf 1237127)) (node (lf 11879702697) (lf 1022408385884373028) (lf 11879702697) (lf 11879702697)) (lf 135804250415255) (lf 140204511772910)) (node (node (lf 5435957261) (lf 139650057355316) (lf 5435957261) (lf 5435957261)) (node (lf 1126003273486450842) (lf 738667308863750156) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1013430876934635680) (lf 3522875)) (node (node (lf 14564139161) (lf 113257751363614) (lf 14564139161) (lf 14564139161)) (node (lf 7047028805) (lf 9932619796) (lf 7047028805) (lf 7047028805)) (lf 1958125) (lf 3359091)) (node (node (lf 3825606697) (lf 138546787582064) (lf 3825606697) (lf 3825606697)) (node (lf 8781650092566125297806) (lf 14765293604) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2007251) (lf 8926396446))) (node (node (node (lf 1646725) (lf 11677319198) (lf 1646725) (lf 1646725)) (node (lf 33538930286613) (lf 1022425978875985968) (lf 33538930286613) (lf 33538930286613)) (lf 66526963769417) (lf 3195149)) (node (node (lf 1812111379) (lf 13691125836) (lf 1812111379) (lf 1812111379)) (node (lf 69823216607263) (lf 5682272792713718054926) (lf 69823216607263) (lf 69823216607263)) (lf 128108474179749) (lf 3408207)) (node (node (lf 17044242358287) (lf 125351842578476) (lf 17044242358287) (lf 17044242358287)) (node (lf 647243) (lf 103364159832086) (lf 647243) (lf 647243)) (lf 7584194661) (lf 3416479)) (node (node (lf 3959791659) (lf 1044959917650018318) (lf 3959791659) (lf 3959791659)) (node (lf 123709085556937) (lf 118759067680816) (lf 123709085556937) (lf 123709085556937)) (lf 8121131061) (lf 810743599364210734)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263507779642) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189316623) (lf 1022425977131155478) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832836805) (lf 14899707964) (lf 14832836805) (lf 14832836805)) (lf 2023639)) (node (node (lf 11476885643) (lf 15301640236) (lf 11476885643) (lf 11476885643)) (node (lf 12416508055) (lf 16845930564) (lf 12416508055) (lf 12416508055)) (lf 16980353229) (lf 3195163)) (node (node (lf 1237015) (lf 126458870415456) (lf 1237015) (lf 1237015)) (node (lf 11953832472922519257092) (lf 96766553096206) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1908841) (lf 3539291)) (node (node (lf 55528357437477) (lf 1008908578629353530) (lf 55528357437477) (lf 55528357437477)) (node (lf 130306960629957) (lf 8560027928508030550048) (lf 130306960629957) (lf 130306960629957)) (lf 7449927727) (lf 12080021509))) (node (node (node (lf 172037) (lf 113258624057422) (lf 172037) (lf 172037)) (node (lf 8781442908838841073806) (lf 1022413883174158368) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106587207) (lf 14899871824) (lf 48934106587207) (lf 48934106587207)) (lf 1139548161054703836)) (node (node (lf 783705509597364358) (lf 138550143057966) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1515673) (lf 2056412) (lf 1515673) (lf 1515673)) (lf 123710025212121) (lf 3457327)) (node (node (lf 3825475609) (lf 17046683760) (lf 3825475609) (lf 3825475609)) (node (lf 7896134315035445444742) (lf 127552879132686) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 128108541313192) (lf 3342697)) (node (node (lf 127005338427555) (lf 1035953266674679908) (lf 127005338427555) (lf 127005338427555)) (node (lf 122609573945543) (lf 8560081973902582349860) (lf 122609573945543) (lf 122609573945543)) (lf 958563) (lf 1089656))) (node (node (node (lf 335879) (lf 125352379449351) (lf 335879) (lf 335879)) (node (lf 3959857203) (lf 1022425978070679588) (lf 3959857203) (lf 3959857203)) (lf 135804653068487) (lf 3195139)) (node (node (lf 9731956877) (lf 123157785346106) (lf 9731956877) (lf 9731956877)) (node (lf 68723570860085) (lf 96766418878476) (lf 68723570860085) (lf 68723570860085)) (lf 811043) (lf 3547567)) (node (node (lf 3959644171) (lf 1144037459110920222) (lf 3959644171) (lf 3959644171)) (node (lf 13490512069) (lf 14899380244) (lf 13490512069) (lf 13490512069)) (lf 1941675) (lf 3506547)) (node (node (lf 11879653543) (lf 1022407284762116108) (lf 11879653543) (lf 11879653543)) (node (lf 53331750412365) (lf 101166210285606) (lf 53331750412365) (lf 53331750412365)) (lf 2023635) (lf 95666571690028))) (node (node (node (lf 1384601) (lf 13825064990) (lf 1384601) (lf 1384601)) (node (lf 101716973740181) (lf 15235153968) (lf 101716973740181) (lf 101716973740181)) (lf 12691900407449987383320) (lf 3162383)) (node (node (lf 10403094675) (lf 117661569302606) (lf 10403094675) (lf 10403094675)) (node (lf 12685025441) (lf 82472901722126) (lf 12685025441) (lf 12685025441)) (lf 8707908163813707907236) (lf 3244369)) (node (node (lf 10551816850933027127310) (lf 837765195719196718) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 13758980235) (lf 114359276273686) (lf 13758980235) (lf 13758980235)) (lf 8389501029) (lf 3539325)) (node (node (lf 11745452171) (lf 1022405086275698708) (lf 11745452171) (lf 11745452171)) (node (lf 941365585509941392) (lf 103366441533496) (lf 941365585509941392) (lf 941365585509941392)) (lf 16980549861) (lf 95666438078510)))) (node (node (node (node (lf 1597573) (lf 1008918475643289676) (lf 1597573) (lf 1597573)) (node (lf 91277957943850287122169894) (lf 124809469149206) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564237461) (lf 1802302) (lf 14564237461) (lf 14564237461)) (lf 13872496543863466033208)) (node (node (lf 9887652990688889487364) (lf 16912449580) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16577257623) (lf 1044959921408114758) (lf 16577257623) (lf 16577257623)) (lf 140202833862863) (lf 3178785)) (node (node (lf 10256777031044749778950) (lf 139653010145376) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 13758963909) (lf 103363622961166) (lf 13758963909) (lf 13758963909)) (lf 66528037642343) (lf 3473761)) (node (node (lf 810740302977712260) (lf 927853680941187148) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8117504253868195217548) (lf 122056528609312) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114718439) (lf 12483338298))) (node (node (node (lf 1220741) (lf 1026938371710943318) (lf 1220741) (lf 1220741)) (node (lf 1450033) (lf 1022425977802244128) (lf 1450033) (lf 1450033)) (node (lf 12618104419007622332438) (lf 14899937368) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 9335178535360133824700)) (node (node (lf 927837190347636870) (lf 113261777895476) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11584834534455804051498) (lf 5903597691702104670220) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 123710025179297) (lf 3227961)) (node (node (lf 10805780631) (lf 95665028186142) (lf 10805780631) (lf 10805780631)) (node (lf 8486466157489704943750) (lf 84672327663636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 893003) (lf 3457387)) (node (node (lf 1384489) (lf 1135032458745348196) (lf 1384489) (lf 1384489)) (node (lf 122609439695047) (lf 846766894060372004) (lf 122609439695047) (lf 122609439695047)) (lf 974931) (lf 16912449543))) (node (node (node (lf 335897) (lf 126452763656294) (lf 335897) (lf 335897)) (node (lf 12148170899) (lf 124809469263908) (lf 12148170899) (lf 12148170899)) (lf 9076798002144061571270) (lf 3383707)) (node (node (lf 10805715085) (lf 12483231802) (lf 10805715085) (lf 10805715085)) (node (lf 12685107381) (lf 8560226075896518934540) (lf 12685107381) (lf 12685107381)) (lf 1859747) (lf 3260741)) (node (node (lf 12483518610) (lf 126451891093534) (lf 12483518610) (lf 12483518610)) (node (lf 14027399365) (lf 84672461881366) (lf 14027399365) (lf 14027399365)) (lf 1958059) (lf 3424633)) (node (node (lf 12416524453) (lf 1022435872064864268) (lf 12416524453) (lf 12416524453)) (node (lf 62127843434513) (lf 101166881374256) (lf 62127843434513) (lf 62127843434513)) (lf 2056371) (lf 113258623778860))) (node (node (node (lf 1138699) (lf 15435874334) (lf 1138699) (lf 1138699)) (node (lf 103916265447573) (lf 1022425979412856888) (lf 103916265447573) (lf 103916265447573)) (lf 15101272265) (lf 3326223)) (node (node (lf 12013723795) (lf 13825343566) (lf 12013723795) (lf 12013723795)) (node (lf 12617908384) (lf 6493974567954688507918) (lf 12617908384) (lf 12617908384)) (lf 57731273252903) (lf 3490135)) (node (node (lf 1297054836638023696) (lf 918833287546896436) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 44535388921869) (lf 720660606935629850) (lf 44535388921869) (lf 44535388921869)) (lf 8389500973) (lf 3441023)) (node (node (lf 33538393350181) (lf 124804502372372) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728595) (lf 114361557975096) (lf 1728595) (lf 1728595)) (lf 2007221) (lf 927840488210939956)))) (node (node (node (node (lf 1335435) (lf 112159112495180) (lf 1335435) (lf 1335435)) (node (lf 97318524510375) (lf 1130506870898262042) (lf 97318524510375) (lf 97318524510375)) (node (lf 16443285653) (lf 14765555780) (lf 16443285653) (lf 16443285653)) (lf 2072701)) (node (node (lf 918813498284261508) (lf 112161863598126) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135252279607446) (lf 1044959922079203408) (lf 135252279607446) (lf 135252279607446)) (lf 139653010940118) (lf 3227941)) (node (node (lf 1253401) (lf 138553766936676) (lf 1253401) (lf 1253401)) (node (lf 1630279) (lf 7674728318260832927758) (lf 1630279) (lf 1630279)) (lf 62129454227497) (lf 3391845)) (node (node (lf 1026919682362613892) (lf 1008919573745631310) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8707854109071898083468) (lf 8560226086891635212320) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17114718383) (lf 14362386518))) (node (node (node (lf 188423) (lf 1026943869269082208) (lf 188423) (lf 188423)) (node (lf 62125695688721) (lf 124809469231136) (lf 62125695688721) (lf 62125695688721)) (lf 135804653084887) (lf 210015244697662)) (node (node (lf 3288473615) (lf 126455917625396) (lf 3288473615) (lf 3288473615)) (node (lf 11584834533905444192282) (lf 82472767504396) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 123709890896033) (lf 3391803)) (node (node (lf 12416393365) (lf 1008918473160097822) (lf 12416393365) (lf 12416393365)) (node (lf 5973286983) (lf 7674638249566820237332) (lf 5973286983) (lf 5973286983)) (lf 909355) (lf 3408241)) (node (node (lf 7046766631) (lf 1135033558256975974) (lf 7046766631) (lf 7046766631)) (node (lf 131406606491791) (lf 11006361636) (lf 131406606491791) (lf 131406606491791)) (lf 679987) (lf 8925839390))) (node (node (node (lf 1253511) (lf 138547391594608) (lf 1253511) (lf 1253511)) (node (lf 12550824099) (lf 1022425978204897318) (lf 12550824099) (lf 12550824099)) (lf 1777753) (lf 3260681)) (node (node (lf 14027071633) (lf 117661435084876) (lf 14027071633) (lf 14027071633)) (node (lf 138551150198964) (lf 127552744914956) (lf 138551150198964) (lf 138551150198964)) (lf 107598678076773038304280612) (lf 3260743)) (node (node (lf 34636831121435) (lf 1008908577555300396) (lf 34636831121435) (lf 34636831121435)) (node (lf 15638077641) (lf 87970996813846) (lf 15638077641) (lf 15638077641)) (lf 2056363) (lf 3187075)) (node (node (lf 15637881001) (lf 1022407284896333838) (lf 15637881001) (lf 15637881001)) (node (lf 123709085573325) (lf 7674728336952530599984) (lf 123709085573325) (lf 123709085573325)) (lf 9224480056518695862450) (lf 126452763508780))) (node (node (node (lf 1812062219) (lf 17046683678) (lf 1812062219) (lf 1812062219)) (node (lf 6936804533563976614036) (lf 1130511271226540092) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 23220338762) (lf 3277077)) (node (node (lf 7748434236364146507923) (lf 123159664394326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5570617411) (lf 7674584203072756809742) (lf 5570617411) (lf 5570617411)) (lf 131407277777095) (lf 3277145)) (node (node (lf 15100813465) (lf 9298167918430513791028) (lf 15100813465) (lf 15100813465)) (node (lf 12249124497688531386436) (lf 103364428267546) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16980484301) (lf 1089543)) (node (node (lf 33538124849165) (lf 124809469132820) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728707) (lf 936852081955291196) (lf 1728707) (lf 1728707)) (lf 8523800679) (lf 1026919677798285319))))) (node (node (node (node (node (lf 286731) (lf 1135006071070359604) (lf 286731) (lf 286731)) (node (lf 34637904994347) (lf 1130494776001740822) (lf 34637904994347) (lf 34637904994347)) (node (lf 14564352197) (lf 114361826410556) (lf 14564352197) (lf 14564352197)) (lf 2089207)) (node (node (lf 10403045515) (lf 13825065004) (lf 10403045515) (lf 10403045515)) (node (lf 9002857885867424645268) (lf 127558583386174) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15101305037) (lf 3277079)) (node (node (lf 12147925139) (lf 138552827412566) (lf 12147925139) (lf 12147925139)) (node (lf 8338874188302428700867) (lf 91268994875406) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9076870068535266394278) (lf 3440987)) (node (node (lf 11476967587) (lf 918836586081779770) (lf 11476967587) (lf 11476967587)) (node (lf 130306960662733) (lf 14765211674) (lf 130306960662733) (lf 130306960662733)) (lf 7584210991) (lf 1089580))) (node (node (node (lf 7158066364012550996100) (lf 1008919575154917454) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218744414351) (lf 16845586458) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269451923604) (lf 127556637229126) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 1711436585663037500)) (node (node (lf 81605370651179753903570950) (lf 126455514972206) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1405189058262794264) (lf 1044959922616074328) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 193520556769360) (lf 3457325)) (node (node (lf 2214797333) (lf 139653412798566) (lf 2214797333) (lf 2214797333)) (node (lf 127007486173379) (lf 118756785979406) (lf 127007486173379) (lf 127007486173379)) (lf 128108541542568) (lf 3424615)) (node (node (lf 11745435815) (lf 1144027563506401358) (lf 11745435815) (lf 11745435815)) (node (lf 100949364581849158054887438) (lf 127554087092256) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 111225344864161882050265136) (lf 15301640199))) (node (node (node (lf 1368199) (lf 125353251962980) (lf 1368199) (lf 1368199)) (node (lf 11879702673) (lf 1022413883442593828) (lf 11879702673) (lf 11879702673)) (lf 122609976631495) (lf 140204511772894)) (node (node (lf 3288604689) (lf 112162668904506) (lf 3288604689) (lf 3288604689)) (node (lf 1126002723126591642) (lf 90169349013516) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 827491) (lf 3195197)) (node (node (lf 1269787) (lf 1135020364117164062) (lf 1269787) (lf 1269787)) (node (lf 5973352521) (lf 8560226080294565445652) (lf 5973352521) (lf 5973352521)) (lf 1941731) (lf 3391859)) (node (node (lf 7046832169) (lf 1144052852273938544) (lf 7046832169) (lf 7046832169)) (node (lf 8781650092566125265038) (lf 14899511332) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2007219) (lf 8926461982))) (node (node (node (lf 1253521) (lf 12080021534) (lf 1253521) (lf 1253521)) (node (lf 31339638464533) (lf 936845486160740400) (lf 31339638464533) (lf 31339638464533)) (lf 66526963769369) (lf 3244301)) (node (node (lf 5570207763) (lf 13691191372) (lf 5570207763) (lf 5570207763)) (node (lf 1432179320012783646) (lf 5903633721598635327502) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 130307497435301) (lf 3440975)) (node (node (lf 34636696870935) (lf 126451891093548) (lf 34636696870935) (lf 34636696870935)) (node (lf 614411) (lf 122055857520662) (lf 614411) (lf 614411)) (lf 8389533805) (lf 3441021)) (node (node (lf 3959808043) (lf 15234875406) (lf 3959808043) (lf 3959808043)) (node (lf 123709085556881) (lf 14765391920) (lf 123709085556881) (lf 123709085556881)) (lf 8389566565) (lf 1026916381478387758)))) (node (node (node (node (lf 1138821) (lf 1135009369605242938) (lf 1138821) (lf 1138821)) (node (lf 34637904994319) (lf 1022431474689376278) (lf 34637904994319) (lf 34637904994319)) (node (lf 16443482329) (lf 127555966140476) (lf 16443482329) (lf 16443482329)) (lf 66527500640313)) (node (node (lf 7453250302387237781643) (lf 15435874348) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16577405095) (lf 1022431477910601798) (lf 16577405095) (lf 16577405095)) (lf 138553499295948) (lf 3244315)) (node (node (lf 10256524826167014998022) (lf 15033303136) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11953940559313576148996) (lf 8560117990604973473806) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 62129454243941) (lf 3318163)) (node (node (lf 55528894341157) (lf 9298167921729048674362) (lf 55528894341157) (lf 55528894341157)) (node (lf 121509793800333) (lf 96767761055776) (lf 121509793800333) (lf 121509793800333)) (lf 8523735119) (lf 12080685108))) (node (node (node (lf 303109) (lf 113258624122958) (lf 303109) (lf 303109)) (node (lf 1071953480082866318) (lf 1022418281220735008) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 48934106488855) (lf 127557308317776) (lf 48934106488855) (lf 48934106488855)) (lf 1139548161054703804)) (node (node (lf 927820697673220230) (lf 139649654702126) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1531963) (lf 1859806) (lf 1531963) (lf 1531963)) (lf 123710025212113) (lf 3211569)) (node (node (lf 5972959257) (lf 16912449656) (lf 5972959257) (lf 5972959257)) (node (lf 8486430125394151096454) (lf 5903633724897170210836) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 128108407095464) (lf 3359083)) (node (node (lf 15503515811) (lf 9298194966416557129828) (lf 15503515811) (lf 15503515811)) (node (lf 114912858267791) (lf 96768029491236) (lf 114912858267791) (lf 114912858267791)) (lf 958547) (lf 983047))) (node (node (node (lf 598023) (lf 1135032459349426276) (lf 598023) (lf 598023)) (node (lf 1482931) (lf 936838889090973732) (lf 1482931) (lf 1482931)) (lf 122609976533143) (lf 3227907)) (node (node (lf 10805715087) (lf 125356808634426) (lf 10805715087) (lf 10805715087)) (node (lf 68723570860077) (lf 7674674273965792755724) (lf 68723570860077) (lf 68723570860077)) (lf 1876195) (lf 3178821)) (node (node (lf 10404224882845061103626) (lf 1035953265466703902) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 14027399367) (lf 127553281785876) (lf 14027399367) (lf 14027399367)) (lf 1958115) (lf 3252619)) (node (node (lf 12416524455) (lf 1022418279878557708) (lf 12416524455) (lf 12416524455)) (node (lf 62127843434573) (lf 103365233573926) (lf 62127843434573) (lf 62127843434573)) (lf 2023603) (lf 98964972404780))) (node (node (node (lf 1646745) (lf 14362001438) (lf 1646745) (lf 1646745)) (node (lf 103915996995749) (lf 16845766704) (lf 103915996995749) (lf 103915996995749)) (lf 15101272279) (lf 3211535)) (node (node (lf 12013707411) (lf 123159127523406) (lf 12013707411) (lf 12013707411)) (node (lf 12416589985) (lf 693632412101591054) (lf 12416589985) (lf 12416589985)) (lf 9003056068993060733092) (lf 3359063)) (node (node (lf 10551816850382935736334) (lf 927837188266770478) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 13893198019) (lf 14765178902) (lf 13893198019) (lf 13893198019)) (lf 7315693645) (lf 3359103)) (node (node (lf 12550758563) (lf 1022407285298987028) (lf 12550758563) (lf 12550758563)) (node (lf 1008921229322190992) (lf 12348538936) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2072821) (lf 1135002772535476270)))) (node (node (node (node (lf 1138823) (lf 1026932874152804428) (lf 1138823) (lf 1138823)) (node (lf 91277957880799342247591950) (lf 1044959918186889238) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16443449493) (lf 1818686) (lf 16443449493) (lf 16443449493)) (lf 2072827)) (node (node (lf 9887797105876965343236) (lf 17046683692) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101167016493206) (lf 16845946950) (lf 101167016493206) (lf 101167016493206)) (lf 140202699579599) (lf 3211553)) (node (node (lf 14429659287) (lf 126459138850916) (lf 14429659287) (lf 14429659287)) (node (lf 15369576645) (lf 122055320649742) (lf 15369576645) (lf 15369576645)) (lf 62129454243881) (lf 3490145)) (node (node (lf 1026913085091496068) (lf 9298086866831360507980) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8707800064226900869260) (lf 10737926176) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040911055) (lf 13691297868))) (node (node (node (lf 1351813) (lf 1035945570965700694) (lf 1351813) (lf 1351813)) (node (lf 26941189365801) (lf 1022431475360464928) (lf 26941189365801) (lf 26941189365801)) (node (lf 122610110882003) (lf 1818844) (lf 122610110882003) (lf 122610110882003)) (lf 2089087)) (node (node (lf 1187857) (lf 117659824472116) (lf 1187857) (lf 1187857)) (node (lf 11584834534455804051482) (lf 6493893502061884063756) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 123710025113761) (lf 3309881)) (node (node (lf 12416393367) (lf 98963563118622) (lf 12416393367) (lf 12416393367)) (node (lf 1646665) (lf 6789122476433113088020) (lf 1646665) (lf 1646665)) (lf 892971) (lf 3506539)) (node (node (lf 2751782949) (lf 1144039658134306916) (lf 2751782949) (lf 2751782949)) (node (lf 122609439694991) (lf 103365099356196) (lf 122609439694991) (lf 122609439694991)) (lf 974899) (lf 17046683653))) (node (node (node (lf 598057) (lf 126451891093511) (lf 598057) (lf 598057)) (node (lf 1532083) (lf 1044959919126413348) (lf 1532083) (lf 1532083)) (lf 9076798002144061571222) (lf 3178761)) (node (node (lf 11879456909) (lf 138550948364346) (lf 11879456909) (lf 11879456909)) (node (lf 16980091067) (lf 114358605185036) (lf 16980091067) (lf 16980091067)) (lf 1876069) (lf 3342661)) (node (node (lf 12483518602) (lf 138546787516446) (lf 12483518602) (lf 12483518602)) (node (lf 14564270277) (lf 6789122477532624715798) (lf 14564270277) (lf 14564270277)) (lf 1859787) (lf 3449251)) (node (node (lf 15637749925) (lf 124809469067276) (lf 15637749925) (lf 15637749925)) (node (lf 62128917192781) (lf 8560136023695180660784) (lf 62128917192781) (lf 62128917192781)) (lf 1859795) (lf 117656670355500))) (node (node (node (lf 1006739467) (lf 917534) (lf 1006739467) (lf 1006739467)) (node (lf 101716973625493) (lf 1022431476971077688) (lf 101716973625493) (lf 101716973625493)) (lf 15101272217) (lf 3178773)) (node (node (lf 14161207443) (lf 13825409102) (lf 14161207443) (lf 14161207443)) (node (lf 12349472928) (lf 720654009865863182) (lf 12349472928) (lf 12349472928)) (lf 108203214782563847118798918) (lf 3178841)) (node (node (lf 10625756950164884619280) (lf 9371864822732938641460) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 42336231399437) (lf 999887088541499418) (lf 42336231399437) (lf 42336231399437)) (lf 7315497005) (lf 3473791)) (node (node (lf 26941055082509) (lf 1022425976996937748) (lf 26941055082509) (lf 26941055082509)) (node (lf 712787) (lf 1044956072177893432) (lf 712787) (lf 712787)) (lf 8523817079) (lf 963869285229969460)))) (node (node (node (node (lf 1597579) (lf 1135019264605519877) (lf 1597579) (lf 1597579)) (node (lf 97318524510351) (lf 137999044558874) (lf 97318524510351) (lf 97318524510351)) (node (lf 1098999269854691524) (lf 14899773508) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 208915598835820)) (node (node (lf 112159850864772) (lf 113261375242286) (lf 112159850864772) (lf 112159850864772)) (node (lf 135251876954262) (lf 13959454800) (lf 135251876954262) (lf 135251876954262)) (lf 139653010940110) (lf 3227943)) (node (node (lf 1677910037) (lf 139653278580836) (lf 1677910037) (lf 1677910037)) (node (lf 56630687948871) (lf 107761669537806) (lf 56630687948871) (lf 56630687948871)) (lf 66527500738601) (lf 3424613)) (node (node (lf 1368103) (lf 1026933972255146062) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 114359947362336) (lf 1695823) (lf 1695823)) (lf 16040714415) (lf 15033475168))) (node (node (node (lf 319495) (lf 1035951068523839584) (lf 319495) (lf 319495)) (node (lf 62125695672337) (lf 1044959918857977888) (lf 62125695672337) (lf 62125695672337)) (lf 122610110881943) (lf 210015244632126)) (node (node (lf 5435957263) (lf 12080513076) (lf 5435957263) (lf 5435957263)) (node (lf 103916399648923) (lf 84671790792716) (lf 103916399648923) (lf 103916399648923)) (lf 123709622460577) (lf 3440955)) (node (node (lf 14563877013) (lf 1008919572671741982) (lf 14563877013) (lf 14563877013)) (node (lf 7047028807) (lf 96766955749396) (lf 7047028807) (lf 7047028807)) (lf 811051) (lf 3441009)) (node (node (lf 3288670245) (lf 1144040757645934694) (lf 3288670245) (lf 3288670245)) (node (lf 8781650092566125297862) (lf 8560226089090658467876) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13651122103079349665842) (lf 98964972404766))) (node (node (node (lf 1187973) (lf 138546787516423) (lf 1187973) (lf 1187973)) (node (lf 1482805) (lf 1044959919260631078) (lf 1482805) (lf 1482805)) (lf 66526963769431) (lf 3293449)) (node (node (lf 14027202705) (lf 123158993305676) (lf 14027202705) (lf 14027202705)) (node (lf 34638576082975) (lf 7674512145478718750734) (lf 34638576082975) (lf 34638576082975)) (lf 130307766132933) (lf 3342663)) (node (node (lf 18144022421519) (lf 112157702848556) (lf 18144022421519) (lf 18144022421519)) (node (lf 15638143177) (lf 96767089967126) (lf 15638143177) (lf 15638143177)) (lf 1663147) (lf 3219847)) (node (node (lf 1400875) (lf 936826794463068174) (lf 1400875) (lf 1400875)) (node (lf 114912858316945) (lf 107763951239216) (lf 114912858316945) (lf 114912858316945)) (lf 2007157) (lf 8926396460))) (node (node (node (lf 9597722763) (lf 11677319212) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759972) (lf 1130522266342981692) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 23220338714) (lf 3326229)) (node (node (lf 1220629) (lf 125358687682646) (lf 1220629) (lf 1220629)) (node (lf 13356277955) (lf 8560027918612425900046) (lf 13356277955) (lf 13356277955)) (lf 131407277777063) (lf 3293529)) (node (node (lf 15100813457) (lf 9371954894725486215220) (lf 15100813457) (lf 15100813457)) (node (lf 12249124497688531386380) (lf 122056125956122) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1957999) (lf 245765)) (node (node (lf 90673421238059478307651620) (lf 1044959918052671508) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1728659) (lf 1044938474622795836) (lf 1728659) (lf 1728659)) (lf 8523800663) (lf 1035926879268028468))))))
set_option maxRecDepth 524288 in
private def p23637 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x185c31a46338c2e18ca316c6170c5933b60238cec958f07e40fa8ac69af7028c18f8b20811702b4044808b0ac135e6596815b171535de19884d3060a17726bac5dd01fa35c2201c55903e207bc2ee84018802100c0134d739726301c2528c089ae315642ab808f19a535be2c484f89adb022c0574d6b8ae2063c0ff4d6986c20f341d44bd1963608345e84d6787f610926b2cd53004203cc0d9829e802f005c00c81529ac730fc38d4d2b85c2358a3b1cd2b0ec5358e2c8876e994f179c2b686208d4f1d0c3534bff831e2eba5fdc3f708fd1dbe3108ca70edd1aee35d8bfe8dd31d0c37446bb89b22fea32ac6550d751a9638f87570d4935860db8a5e9abf00d401c842508ba129a393c7270eae1b9a6aec25705311c863a187209ab7162427b465b8e9e196c02c4d419a8201626acc71f0eae1d9a3aec6f70d031d7434047478eca1d1c2df4d4d9a9a1a126abc6f90cf31d7c33c495d859a257237dc6fb0e9e355634c817a9943038c088466582ea32843324d53808a011c14f4d518bd61d263ab87490b7d353e34a866d8eba19b26a6c74f0d31352e3af86649a93050c06d80729a8f03740394d4588da197602c865d0df935066a0865a9a871bec6a0c74f0dd91a763a7869c82af034c039415582ae006c0aa448585721b142424429853e0a6407981370235108621085c5085134fe18282ff083d31fe30c8c7e8d8b1b14366870c9a7b186430185950c8932ae30b8caa9a1f15342a48545198f343c32246f18eae1bc2397c5430b46331c39747318b0a0f3c2a1873107491bae38c86ea9a77307c26c8bc69a731b3436247298e861ca269bc5490a8a181c3224d3586ca34ba3b7c76f0d7618ec699c5b7056934c62d28235045534be1fb847c9a5b05242404d2b8eca1c4a694c7610dc71dc43714cb1899232c2693c5fd0b1218e2692c0d1015d348e0f58cd09a430c7c27b4cd58e2e335267dc1eb19f5347e227829e9a3b095c6574d1b86d20e4a68cc35900e51a6e34d8d178cba016235ac74f0d6934560eb852c8e631cc43b286e48dff1bfc35bc70f0d6d344e1fb843299d311bc6744d118b061c0a687c5cf058534362c186389a171224318c2d70c611cd639a85428c63186c2f786308c87181432146518ca21d8a684c3cf0b51341e29a8624998b0d8c2b98cc48cab19543b086209a0b0dac2b04d0386320e4a381c7170e063352674c3fb08ad1c0e38186390caa16ac6744d018ee21c0a66ac48108fe14ec66a4cff80d601bc0c04cfd865630f238bc76f0ee6195432887610e0a33f2329c6530e2d315630d8c5499fb120423f85350b5e187a67dc2d718bd311e30d8c46997f15d465f4cf987fa0ffc0134cf78c3618143234cf58c36192a1b7c37106de009a679c5fd0b1218ea27dc4c909f533c62688597065618242854cef83a2072c2754ced89a213540d94ceb8caa1cbc2a1470b8ca61c2a674c7610c3d339e12b8147058f186c1634ce58ae6338e66f861f19c31d8432a87030ede31c266fc3650b1e16ac2d7863919bb0fbc23e4cdb8eca1c121b5c36d06d6009a1f7c3ef0e093366011815299af32d43ba4cd58b6a18e2669c4d309aa009a668c61b04ae0b1a667c5ff0c711b863a186e0999b122c2be863299971694664c7630eca1cf2659cc3f0e751aae2b58cb30b4a1aac663c7710e7533163b986510e0a1dbc32a87610c3e16bc23e4cc38b0618ea660c57b0ac132fe3128cbd8ec232ee32a876f0c7132e6653876e996f095c16b8cae996b1d5c3934cb383c208e410a4c439886150a658c31f09f532be2aa8551058532b629b85410b5208241d44cab891217bc3164ca98e06329e3b887608d5b1d0c356465d8e721972652c25b0bba03dc14d44ff85fe0cba111c04709fe088c0d94287806e072c0c2819884fb09f42e38286994719e4650c75f0d2d327e0608174993b03c407785dc80a3014c02880790129326e306811a9933093c14d4c97806a093c12d810a987b182c61e4c95886e10f42ee4c93806a04f40394c91830a065a293c5f505010ed61da8526991f165c1b485608323011c0e78072800f03b40854001800e00040e08190991b03b409e810a9917113422385dc99130d3c1d683f0990f01241a98072990b2e9c2d08b9e9907134430c86030bb9026e019809a99030bbc5ed46d98eba1b621f2c3e500e5189e35d86c30caa194c3b0870b08fe12042d785350c4d31fe2ce864482db0b7c051816c98fb16f4241462f8c2e15e42f6862e98f70d7403945338a6614dc2df82b50e921d5c35f464198b6190263cc7710d750fbe328877287d30fa403583ee86ff0f341b0837e98ef0f3425546bd8d7a1b0c32886530ee61c2c31c853b0901314e2f782570c360b5c629862e89d3133c2744c758d0a1d3c3384c738c1a1772638c58f06ca18e42da847c98df18e429d847c98db052415e4c6b84ae1772634cc3f0e21319e12882c298cb185c3184c63899e0c642784c618bd215d4168862098bf186c12b82c298bb051c2424c5b8ee631663b286bc98af185c3174c5584ae07ac1614c538a9a0b0a628c3cd094d313e38187050caa19443b08773189b187c2988638989705240f3847f189316f415e4c4784ae0b12622c5430ee6310e3b287308c9318643244c4182920ae261fc7710edd30f626885990362142a293c3030669149629280710a4d) (q (ReplayFast.packedGroup 6 0x25ae31085370ae60aec4c3496992da0b344b5496192c2095c303861918fe34f432285550b360b1c0a3854f0afe095c65b8971137a26944b484c906ca028c24087090dd21d3c1d58571063e26d44d585f307f61772140c2570bbe17a42f085e7130226cc15482d5099e0a0420585dc92f3188c30f82c90aea0b0c2ac81ef03e225943ef8cf90be617724b0c2570c0e34f432285550a9e166c16182c7028e258424389990e161dac4bc499f81460c7c1d5497984ae0b0c1648de112be18842f485e11301257e2b9895e92c3051c164861909360fec2ee85df0be617d44b286210ed21d843908d01134612041b289a112c225e44cf818f0a2213724b2c56d0aea25924ccc9990902125c4ca440384a2100c6334e238ca21882710c3650b260eaa15fc2bf0bb9387e1b18d2c9c3b187c65c863c9c370da46f1c5971bc538662ba861e9c2f384c23f4da78ae6369a70acc4f19a9257e2ba895e9c2705244694e118e2e18f2707c54109011d3e2c9874e9c1b14342834999890211fc1b183f7133126561b283631329382e0a482bd0a8234b2704c1eb1bc1268e4d1847e9c0f028c2c982188d371a6c0ba4d698146164c6b44e058d8a1202701c5e11b2138061b280a30b260ea26ffc0d5072d26a6034806d0301268e1fb848113520d9424b89a2995f17042e38caf0c891cd62ce81eb0e6937f6035831a9bf715042414df987f6108a6fbcca9090137d6188841e9be7019c1f94df18a6a187a6f7c59f0ac137b612885dc9a831d8c25443db869207246a083da9bd71c2c3bc863c9bd317dc2f08cbc9bcf15b42f3861e816b022405a4de58106026a6f1c32b077d313662684a89bc30b546334ddf8c0616543254cbd989e11f429a853b197a187a626c7130e22194461f8c4c98df30fc6374ddd8a1a0c742824ddb88ba18426ecccb90c41375e2cc85049bab06240ca4dd385fe0cb26cbc1590865122e2458d969ba31654301835106be14126e7c5950c06142c28281d10a5d37361fd841e9b9705645b44dc9973e2e6c1d18afa9b8f1dac30f4dc581e6326a6e1c30d1b831b2c02c4dbf8af217b43164dbd8dde1d426ddc2a104fd16fe38585be9b3f15e46cf4db9810e02b26dbc6510ea536d62f185110c251cae0ee852c8dd70d941fb87250e56336c37586f509060eac0b284349b67122421146b38d66195a6d8c1bd0cb536be09e810a9b5b07ac161464185c6190415b4dab810e02d26d4cc9d02151d363a68c3a9b4f32a431042b9857219ba6d2c1131b471a043264da18be613a26cfc5ed09d13676243831907f611bc2f9841e9a070f741b4857b090e340a6cdc5251b3315ec6814d978afa18b26cac0871a49364e04380ae848f091c12280728c9316743244d918ae6187a6c7c57b0be60c642744d8d85ae18ba6c5c579195536262f08d878ae634846c2cca90c3d360e06980b29b031ba438446438b36190a6b7c57d091a18b26b2c0dd0301356e0ad84aa9a430fdc663c36308f932b62cd84950c95328657d816115d914a60ed852898970d9423e4c358cae1acc1214bf988be18423b8c1e705791d960ed852c8ebf057c5d247578dce1bc4218475581a202ca3a7c1e10e590f062a983c08e9b2fe43078c348e970bfc19847458a221842398c3610e611d0e2c98cac8e830b7c625408b8086022a39cc25b1ac910a66a984288d5708e435547378c02348239ac619198d1cce2648d6e8e4700f4650471d8992356a26dc4c709b513de26484f6861b00c4186430f80620c3a04cc02b013102560158094812f00ac04b4113807a044a088c03d0221045601e8114821f00f40874103805a040a052c03b014902a601d80a8814f00ec05341a3807e068a0d0c03f034104160168104834b00fc0d24101805a0402191c04106450c86020832089f3132427c47198eca1c7232fc7710cbd1bbe3b887228dbb1dc437746d58e721b52334c7390cd119ce39c86728da71ce436e400d8e9e0032366c74f0da51a7e3a7869e8d0b1d3c342467b8e9e19ea354c6cd0d511a4e36686928deb1c6437a472d8e861cd238fc7430e811c3e3ab87548daf1d5c38f46cb8d961b5a382c6cb0e591c0636587008dbf1b2c36f46c98e1e1b22359c70f0d651a8638786a085731d7c15c46d18ebe1b42363c75f0d8d1a363af868c8b7f1d342df46618e9616fa32fc7450b7d150e39b85428cb31ccc2a140598cc2016232bc65f00b1193e32c80588c9b195c02c400d8c9e003215cc64d00190ade1718149056e16f415c85410b6e14f431d87730eca1c1424144dd898e13726b6c0431ad934960218d248c8718643214c9b808a326a111c1cd044533be2678cee89ff012427f4ccd8c2e33326bfc58f199d319e30d8c66876b01241da4c9183963242646c0351919001e01a80069afb020404d41b3808e06ca198c04906610cd60248334865f0124197432d80920cb2199c0490665191e30c86468c8b1864322464b8c32192a0cbc037032d0c1e2698306821700d408540b1808602c205ac0430169142e268850a8237011408d40b3808602ca056c043015902be02180ae813b00cc04e409f8066027a275c4cf09d513be26784ee8a131344284450789a2141a282c4d10a09065601b8194833b00dc0ce4199806e06620cdc03703350c6e01c831a8587186c16142c58c360b12276c4cf09d913c626784f08c6b) (ReplayFast.packedGroup 6 0x3ab412188ae9dd7090c4564ee98a1a146c6c788a49dcf0c741e583be8ddf1bbc3b04ee58ed21c7c2d14ee38656182422a4d558cb63552770c36107493b7e1e5850d0b453b7628d86109db7098c26e4ead9d5a17dc4554ead8b0618e43b986511d5a314c4564ed98bde315a647c4d1191d31ae30d8c6a9daf1dd4387861098c717cc6314ea99d521372766cecd11593b5624686329b7b18446de84f69d9b17bc7664ed38c7614f415a4ed18c263b3e387873e9d9b22a4766848918c93b36245889d0ad222ac75582c9195615e443f88a50a360b5c44d81e505b62264126818f09ba1c6c63c898110c9198639686609d8f075c0ce4eab9d8e3aaa765c59b0c893b1e76388aa9d93186430382909d8f179444c82db0bc618bc4524ec585b63192761c5830ad20f5c2d14ec183ca0ad2755ceab11593afe2be82189d7b079443f4ebb8a1a08d42d24eb98c16177274ec5830bee146c74e4eb78bde319274ece9d0c7536ee3bb87750e421c3c26e8613031636ea75ac5cf04fd3a9e75387769d671c6439e4e459c8a1dd2758c3fb08f13abe28d84da9d5b159c30f8eab8bc222aa754c7190ea53a9e38f85a49d4b159c30f4ea3996618e2750c2cf10fd3a7e18c84268807186c2014e9d9966168a74dc0f701ea177274cc07f019a026a74bc00b000a0e8c05383210ceb1b7c33a4c978266042c2fa8c9b192e177274ac59904553a4e0718102873b15142a98396872b0e742a583949d230ce417d81011cea0c32747c0c1005600f40718e8d8c9e3a2e33c81009d1315342af83989d0f0d741f9405580ae015402986fb8df611a21e3c6df0d150f061e083c68cd70c34365866a9d0b14b4741c06d08f13a0606f83f29cff019c23c4e7d87120fca73dc0d907e139e61a983329cef15142a983989ceb1b2c33f4e73828611e2738c5a1187539be038806907e1332e2b38cca9cdb0cfc32d4e6b8c0e191a734c60b0b3206c428346358be218d2733c3810716158214ec1c1005e00f40918d16852f0a742e782969ccb07744b54407880e104c2ee4e6381f2177264ec0e302010a4612785dc84f7075c0108c9d04f6138c0cc428b85220a2c2ee4e618526177272fc0e5020139761d6844f0659396e040809c811b02340a94e5980ee029c04b8e579a9619ba72ac1031c620442729c25b004d394603b80a89c9f39043384e4d80fe03340574e4b8b6616ec724c63b1c8f316c15a4ccb9996187a717c36f1c5d1a160af81211c8603a433886850221346601c8d18940f00fc01e8a069c8b1c3c30944318bf6117c2184e4380fa029a720c685021d38fe1a38a9c9c7b17f46798cd70e391d2e1a6874a9c771c3c3ba4c738c36095c6394e399972189271bc0d5013d38d606780b29c67165c0d7850a9c6319e43414e2f8b2e1582716c08102a538ae04381529c53033404f4e278b2218ea57bc16515ed38963288c609c2f095c14d4e138bc2188a4d0c257134226ca707c6690cf9343e68b8d0e9aa717dc31e4d0f8dfa11aa65bc1b1053d32be079811a8e731ce40d9801d02a531c60f08e06938f166c4d9c6070c8926862aa82c690bf17dc70e42818bea17720b7c16f10be0a022dbc70d0e1634e43bc85b690bf217c24689959c262654240836311c926564968e130e161de43868d390b6e234a42fc48910bd25b62cb86090656141242fc49f093a0b5c3178257196e0b141618dad0a9a07c462b85c50c1a217c0a982ab01e61ce4195850508b225ae1af852e8d7b063c2f584dc850305bc4b582811c2e16d42de896d1326271c0a482e31a5a1af42a082bc92db384c66a892c850324ac14084b112da1d8461f8995092224a4496899f920626661fb8de8932b24b463888f4850312741408761187e24b466a814719a224a40f585f711522646172863c8b6f0b8c31f863d0a7a16dc15e497985ca25e24b5c96b1255261e154824f0a4d25e62c8863e92db121c4b6895f0c4925b616482f30552224463088be8503095c3068d530c360a044bc4961933e234a349c5f118ad090e16b8caf1a1e315a0fdc60718fd05be12189610c0e186463f8d3d0c8a15142bf854f0b3625b40a489870e121c340fd86931a720fec0b7898d9956126a4c3c999090212341b289a483f71c2438686931a7205bc2f781fb0bb925b64c9896d131232ac2468e13131a261c4cc8d811ad125662fc874890bf0a6c17982f1022e216e06d8180843317c416d8c5683f705242e3824b18ae25a416482bb03ca25620b7c6e90d5a217c42d8971137a269416f81e709920d94051816f18821cb40fd821892eb09640d9496b8e161dac4ba861f0aea22424b4c2df03ce31b2121c9610c0e31fc69e86450afe166c12184b10926121c4ca8e1309021c24386870b0dd234e43b58969132226844cf896b12eb1784494496b8c4225ac2b9824d12e9267e16688be9323384c125824f125222fc2f082cd12d525a64c4898b12da267c4c842438c0e19142cd854f18fe186424d83fb12d217742ef85f511a605240aa8243134712041b288f484871c2c3b5824292d3181c63f824f0496384c0aa88d3117e17a416689690c4e383c15d49698e161dac12782439702188c16f896882df0b7c0f3814906ca164c0518e0102da0eac703816f0436032419d81b90486048435949a185520a6c14c82f7039a09240d980670042046a4c0c1490575))) (q (ReplayFast.packedGroup 6 0x3d9c1864ded8c3637b273fc0d10115393e1b0837c9c87390c0748e4e846301ac73f422984621554114477b8ef618fa7c3c60d08b13e160678d929f070aa464c4f81885e3012592c3d301462c927bfc5e11dd53df65b88b4d1ac3038c6b04c9d823e3272731c44f0235096e12d80fc81f703ec7314f7980ee3de27bdc52518c715ec6314f6f84263dba7bcc0b9012d3dde17d833906193dd603e8f3e9ee701046aa43af869e0ebc1964f71877639326abc1011aae11aa7b7c4f503493db60ac81769ed70d440a1843b096a11e278ec2671e393da60208e8c9d7300840d9825b1d713d9e37e84689ecb0e3c04e4f6381aa02727b0cca302e93d7e0628379012d3d7603c80969eb70cec1904f1783ba01ca153c1230392043c15386b70d11358608f8f171ac13d662a583c89eaf01dc05c80a69eab3a6c08d4f5386a20cb27a8c1d7190d3d3e2048417051539b60208e6c8033004400c80729e9b019c0358eb09e9700f40ac869a86030c0418d4f498e8e1c9427d4f47800a025a7a2c04105f6370a7a1c1271cbd09d613a8c8c810b020c04285609e6f10fc79b4003805a05ec34b86990cf2196c00181009e83084c0524f0183963c0279fc3a3014d390e0b28e429d1b00b47464f3d805a04ac1a38e8c9e7701dc1bc80989e73122475b4f37827232ba79ac03301aa01ca799c33905f60c84798c30d0da21b6a797c5e10c41190e24b86429e5b087c11285609e5710bc0884f2980da01bc280852c9e4f12c40c0428789c60a1a792c139087e046a791c657054b1adc1524f21825604046ab846881ef112407b811a9e3f0edc6b64f1d83820a9278dc3bb06593c661dd8d929e2f38c40804f1582ee328c0804f13869a0eec6e94c7b81be31ea788c221036600740584f0f80620d0c68b4f0d80fa0292785c42f142d334e0438cd28d0b02ec3424a219446129451049e181762782783c11f1ac3038c0874a45948a358452b4f05825e049c4fd4b21964205d2781c48d063529160e181bd14892c7e58f8910833309dc0cc4e9d953a12945534e7d80fe02c254dca9b094a2a924fcc9fb094a27e2730c65d156535de10689e48f27159474e465d899e134432e44bd897a18b23aec1110eba11a232ec65d0f2630d628a851b122d2c9e05c8d168df304cc37c4b218d2a1a040874199899e13540cc4b1f899e1344486851112152c460638c34942b010401e8a0c900b172c2eb84d109a6116422b83ad065d1ff61af852a8f27133c268878b9242144448c47058766393204acd4b01291bfe3c7879300e51ae63c4878b00e51ace1c183550635197626784d10a47246c494850f1245140e06c8e7c88a71acc120419983aa0662225ca93154a10bc50a441d839a06ca198c36509010a561ae829381be0fc20d4c5830bee18ea025c03d00962bb2027c65d08d1013615386ff08d5012e4f389e9007e2c1c0208b21052a140c20e85010662112c0258b27052606a42038f0109dd012e22584d7007e2c1c1468b1100822c8414a8501165a13cc025804f009a183c29187050d720a9a225c331007e2c1c1468b1113ce27a40208b21052a140c20e8e9b0a022cb41438b0108962c9c30788051e06099c0858ae2889700fc5838331050e2c044f389e900822c8414a8503083a140459682930bba101c204844a883b0104590803f160e0a542808b2d0a060cc44f489e70b8e17cc146828716222c0420e8b27080e105c225cb1f08a62b8a14ac331007e2c1c0208b21008a27a44f3829505260a3458887fd0886112c59385f3050e3c14580841d16591ff6588803f160e0104590874b163e35dc2f9828716023c14596841d09b22c9c3fe84171cc13c160e88f049aef0104590874b162200fc58389e91aee01c41a88353164e3c045968b1f160213bc7834f0586a614aa20ec5f31e0e183c58f8805083a39861338ae28df303ac0854331807e2c1c0208b2113d2279c2fa8e610bea00fc5838041164227a44f386f91e1604dc09c833116222c9c280860f16591be62fa825f0006012c78581091e0a2b8c37c867902053c2e2fa803f160e27a44f38295051a329408d4f0985aa311a782c04b009e04d409c8afb164e3c142364f078c1e136442646fd8daa1bf2229c26709b21ff2225c44b08a61772730c44b08a63982198c06f06620c1414a8e609e0b00fc5838041164227a44f384a5164a2cac1a783ad1cba113c19983050a06398264dcc9b1cc13c0e099813715c6099c5884f01830a06526b7c5ef1add3bfe12b860b05353bf612e81ef05853bee27881d709d13be609f80069d5f178c7574dff81ba37fa77bc0d507313bd60678db8997732ec3a84ef383aa0672776c3fb18e5100e3048402886310c4454469385b21a4a140c3fb050132f62ff83f71979369e6d38d209dd7376431c4ead8bde18b239bc4c90e6d33de09a811a9953187c6548c4a88633aac67b88a107ee3bb445685671dd63ab4457860708613bc62fd845f19eb187c6db861088633ab44578365113e166c77688ad115633dc45085fb0ace0fdc7558cf51146117c30f87670de21c3c2188611063a143428a8505114d33d61b2889f0b36125467a4eeb8c3e32a423e4cf79d5a22bc7558cf70926125c451889f10ca3bac6adc3d306ca16142b3861f0ed21d843b586e91a02194c1d48d5b09013bbe302864699ef3ab467b88ae9ddb) (q (ReplayFast.packedGroup 6 0x15ec1894fd783de3f5a747c33b1d1d403e24890588d7b15c435e4dbb8bc636ea762c0690a5d3af63018c7e8e93079c75e470d8c06403a29fc7070e1a1d2469c853f057517c62f88ec4a11315e480450878a364202842c06707d518d616d86349d9f146c76e8ecf2101420e38984a6a10316141e985a2a0ff16042d142198af2086283ec3090a1a367a72ac0e31ca941ee0f382b49a1315a46844eb38b0a0f4c759445b8c12116a83ccd590c3d41de17f831aa0eb19ec64e50738b72331a838c3d30b5141be1eb85690b5141b61e58d98a0d7160c2d14ee1879a3b826edc5f31b1e0c642868ddb083d1d76092875ca0bf17d420f8423062a417a834c423084e11d418d50078ae6401a833c553073541962c881e70e5911ee2dc847b03ca15ac39650639d5e3b74184845d083d3b762f18edca0c3162449043ef87de415a7dac1dd1f69417e0848072898311bc24884c0a0bb224416588be890b117c25342b7856e316c242505b8a2a1cda82cc3fb08de3b8a22dc32b08b5415e2c7863a98e308e46385055814638827f2cfe50a15414e2a28e7707360d541f8505183b2324a827c067049141360a08180a097181463f5037a06e06a2824c02102a137761b085a31bba0e920d6c1e903591a4e1ae83ea85b30b64633854d0d25411e0f28fef86c23fba822c51509ed410e2fb8d0ca083160c667503f89a2149455946a58aca08e435e86a51ad53d8e0408f62a07b0b840d4503b85c63b02724c24d0bee36d6170859103ce3922130c5111b6a098426e4fdf8472161c28d8fdf0b491c6e63c871aa073093c1548298a06f1dcc62c8ec0a06b1a540bc50338b260d84675500586ca4012818c607205f1914323859b093540b62c88f6c9c4b38943b9502b8b1e18e2814c5110d7934ae16781e50aea34aa813cc551dfa06ca812c6071bc30b547c18de1188e03cc0464fd58aca1cb27e9c1951fa63f52788c1cd1e21408e06780aea043036c80fc1cd0491394e12c8e52a03b3024607860f17d9406e30285dc850b00dc01a8284a03309647e84fc782663f1a0f8c1f119a1405e0a485b708fd37ae6f58bfaa02b30fc0d44ed3839606ca635c4cf0bda31aa6ecc5830ace37621f7c3ef18951afe35f87751da514e629f8538a02701dc05c8098a0230da41cb500f8b2a1412806c71f0e29402e2bc84f0a01300e401b84f09d77033c0454959899225620d6c1ad1d75401e1b0872ca00b164c3965003808e012428549c58b022712800c1471a453ffe0c281b289f3160428a85f909f13ff628a85f90c251aae0cf86aa9ff70f3c7274ff98992162c3964313804a0c4c7e84ff783620a627e6ce691f9a30f27fac06f00da14ba759c5650a36168a706ceb30b450856356871f042a16940cf8e0c8cb31b5c32c42bd8e0e1c343a48d390a7e0af2375c31f0dd61cda1bac3750b513fce1ee8ff186d20e6204ec0d701393fbe2bb872c9a13161468449c58a2a16924dac9c5136a14444de49c18a3627027f6c71f0b513fae06b809e9fd315142a983929fcf161c2d24cd9803e33627f2c0490652009a7f1c1cf03653f8606c8d7c9fbf3acc35e4fdd845608a42cf8d929d2b06c474a4cb78c1632da4d8c51513613f6e1158d2504653f6600f80ae9faf09747dc82c69fab14b427544e99df614b42744fd39fa201c41ac8fd299df33bc0d94fd3832a13aa27dc58b063e1bac27d4fd189e23bec0ca4cdd999e0fdc66e4fcf99d61cea7e6c1dd06a614ba75ac5c11d693f2e0d8860b1cd20a6428682a10c253aee2cc822b1d76141a7e4c1eb18cd3f1e075811a9f8b15b42f384dc9f870d8c6fb8de687cb0f9c1f24fc1829238427dfc51b1d4f39140d44d318b0615940d4851b1d4d347668e89b28a77166473481b10a1a34c2242c1490c7e18f429e853b0b6a12127dec35306593eee6308cb912f13ee600e802102a53e862a285c10c893b4676885a49ecf0b440f0823918c235ac354c6a90ed937666ec863a9d8309341658ec09e9313247a44003824e000a7a5c1211e950136098804c9c5f13447174f1586863d9a6abc1271e2904ae0958d569e8b0ce47a247318ad21cc237ec33d0df93dfe1a58fa09c8705947214f6f837a3dba75ccced1d713db62fb8f7e9d2f04847b64e8f817e3a5a742c1211d1d325e0758c969c970d7c74245398a72392a355c5870d553e761a58f9c9f2f04a47cb4d47808a351a7bac0bf1ee93cfe05f8f3e9e5704947954f3b817e3cea788c0d11e213ede09381009cb302e472c4fb586be14b26dac5f91b693e2e1d98d82865f0d4c1974eaf8aca3aba39bc58b0e6d39761a78e5c9c67182c7194e518172394273ec1d3032d25962b389648e6717f43994723823e1c8a38ec5fd0e39226e218889a809700ec02540cd819a39f276ac57d1da9374e1a68dd289ff0d3427f4c91806e324212ac2551f15347e61e81b11a3d14262cc85089f67074c0ca4fb183b614ba37ec12505f610bc18786fd08d53ebe06c809e9f5b17cc2774fab869e0eb41994fa99b26167c6dc4fa7807a049432d432f8a020cba7d2c0d30766364a7d1c59f07853e860e48f9f8262196a7cec1310c1e11b27cdc0d71af93e660688db89f2f099c0824f9581b20e2472d4f938cfa040a7c8cdcf0a493e3e0ad8f0c98f7076c63d4f8d81be076c1244f8b84a6009a7c4c43b0935351e09a8d469ecf) (ReplayFast.packedGroup 6 0x6cc0e7812313e526ee4fa85d19bfa03742e585d7082a115425b81808a5329644ed405d80ba060226dc33d1f3d02a626784d109a628dc1aa86b314b20c6c4e58373005601dc05c80970cce198c33680a90406136c4dd8a2b041a14a451644db8cf600ec51f833f031a28e420a89ed193a280426d8a2f0252072432d44db851a28ac1098a32831b0cfc34f803b0bae170c22e8f7f084628bc0cc8a2903863e9c500828d14663dbc515409f863a02842a7855707960f0c04f8a8b1476133c26988f1031a14341ac8f0309b623e20c6c4d111e6133c4788ab3147d027e545809f1516155c18e854f01420f2c1e185cb031a1744206879b0962191424f479b8b96175c22a8dfd0897112c47645d189a223cc26788f10aae151c269839906360d645598aa8831b155c18e854f01420f2c1e18a8b0f3600e42a38d71142606341cc8cd2831b2a2c18e85570a9e02841e583c30f3600e46b88a130b96175c2e185d90ba235d444380e1017e00ec206818d13aa2a9409a84cf09aa3c9c25889a901b6065c53481f714a5063609a8887099e13540c68f27096226a406d81971385063644384cf11e213544fe8f3d036a06340cb8a5494270c742e585d7082a03ac22c88ed08322a8c2178a129cfb0b3c3104cd38bae133c26985c319a60c6a559c50f11e92a865598e7d154144162e591038a9e1912880c6b30072153c2ab85d70bb2134402484ff0e9635c41e28419089e03f218ac42f0eb9017601c85d7099e134c037806d00ba019c0a183150635027e06a809f1555417e3228498862b417c2eb85c3062a108c09d80190215027e1c7809e9ecb133c268852494b3133c269835514b1136e2f3856d09b537f609a8cae8103133c2698081071e37f47b24969808a03cc4b450ff896643f606e90fb8286060287cc9b3093d43de06a8180a1eb04ec6b250f386b611e2877c54721dd43c61c48faea1df170c31650ed819e06024b4c4d509a600cc4b450eb839a088467646b58d321ad478ec1291e3943a633c8f42a1cf153c2ac822f13754396288850f1251438e2d28cc91c7543860a4887ca1bf24cc16688d8941b281450b84f5141938fe86e889699d31be4674434b9c7e0d2c1a48a989c7f38fc55346b3899e134c35950dd91b20b3c499471b8d7a1c6c760507983b6391a6dbcdb70c2529b60e881b294b30e1418d49b7890e0c6a4d8c9b7136240fa26dd07909b5270e52c8a6d03ee276a4ddc1d119d926c626889b10a36143c4e149b1899e13444d889ba9cfb16845364d77899e135473e4cd386ae108a4dbc4d1099e14944db49bf81e6334a4dbc4cf136e13444df89290a222aca52fcd7714bd436e1ad83f0a1ab133c86a46a583c21a926d9c3fb08de17bc6d950d98926191a86bc927126214544964ae3968a2cfc1078ae2a1ab0fec2f98c7282af0d6c0ab50d38b0643462b38f6c98672e8c61984a51855433e5f18bc103ee2b5a6d1c3451b4543362b985e10a2a3b946c84f598a8a3d6267ac5e119e9432e6168c2507462caa841c3cd2106432666d8651198e16bc6c850c7894e1c4c862ccdb1a691d162fc8744a187163c84a50c18ee619446f34d799af22e9a31fc5750c7d3d4601b8f50a17f008c19642b98572029a85ec60d04b2177285dcf2d011542e61e68c2a9a3f095c0d88d23196e347c14c90b7826e32ba85ac2db1e7142ce16a8987188e317c076808ca1630b3c0f282e1215f164431d50ad892639aa855c3651a6a36041d54cf382b62c5a399ccf319ae1cca588c6011621427e11c8d089fab131c7ea46558caa0aea723c4d1099e14aa3b7c7210d7918ee3b7863b0b62391a31dc63b0b561dba797c5ab1a193bb630385f505b60aa481c827f0c5e324271dc5670c410c0e285850706063ef2703c1d7032d07be12e81ef058d32c612b85f505520b5413f4c7d96ca057c58a4bb58bde3bb2588c58b196125a60408026880717d401b8035050509462fa8251050a100a3b8c5110e6d1a460a489810b7a11fa1e8c3f70292120a10dcddf213d05ce0a48365176a1b043848c7d12d105b616f814906ca05b40b986c10e121dc20b9c1730146164c1b282df03ce131c35686e9176a38ec703821b1c0215940dc83d1162105b60a4836502da1a4466d8c590ee3120c2de87709b7b17ec18f858b1b792fe62fd8bf89c77131c71d4db79b6e3cba854c31d214f144438e4dbd8a2236f2852c2e11a610a961528688a14730b425f8ba4a143177c2e38fca98df34046374e3b8ae21d3a719c5f7208638ec76e4d338bfe241231fc1e1188518f6195845b1bc638cc08c836e8a7b18fc31e853d1a652ed60f39004857b0af424146bb8d762ed24aac50f12a9427e2928c3aa13b160c31f509b8c021baa3a0cd0118f21d027fbc5c70b823fda67ac5f90ace145467a50998ace13e4377861e9c8b17dc72290429373145428789b89c23058c5944dc7892a39aa0d5c1ab03d208aa6c2c5730b6a16ac6c28cc68e2f151432245318e2e3354708863f0e1616ac2988dc69e2f0d7478b509786c633723b1c3d30ace129c3b1861ea12b17dc31c44eb8be613aa849ce77212310341ce5049803a4122847ce3b199d423603b80a49d2f057c05d8e971a9e3c32845c13b000d16fe69083f70b7d37be0f58dee9f8b3f146ac8de6a0b30d8c39642b785c60ada814c571205140fe267903e8627)))) (q (q (ReplayFast.packedGroup 6 0x8b41468a14813f01740978a8b15561acc26784d109a62a7474e80c9013e13fc1a6874b073e0c6c215837308d1027e02e812f15162aac3598e9d013e276454e80c906962a54020802b0c9e19e40018419009e27fc21581a11f6e04dc070811a813f2a54020805d15162aac3598a9d01923a74097834b083227fc016810480072a2c55586b30696017426784d3041a027c00180a1154e2a744ec8e9d019210641c789ff063600b41a68a9500820416027864f034219e44b48f43144902865458aab013e000c02e820d0d660d2c26784d30832028453c8a77139e27cc25280c9071e00b418d834d14ea0104027864f085e19e45058f4312d2286a050ca8b15561acc20c83c3013e000c02e820d069602845558a8b08321acc02e81a3153227ec4ea80c90102041432790e91441068e5558a8b08321acc02e860f093a12944fc89d3071e02047148a210346136e0728e8c893b2aac54584190d66017408289110192068c2438e2913a50f0e26784d1005a27ec307849c81432a2c555809f0006133c268803b0142183c42690e510ad02864ea80a113c50416555805d1516193c02c86790e023e744fd89d51e860204511409f813e071c0e481c314c235dc524409f94f607140e08a6b1aee295a001c3c300ba03045458aab0d660d2c04f8419000627fa04fca8b15561acc04f83c300ba0304015820d0696136c7b98a74813f0f0c02e820d15162aac359834b020a027c20c89fa813f0174060802b1516133c269860f1222027c20c8d45008227da082c3c300ba0304015820d15162aac359834b09b6041430787af1aa904160828a9089b7133c269834d0636121c58f43c380ba08345458aab0d660d2c2688a9b1d3a12fc4fc83c314f207240828a910e96113c7428a10820b072402e80c10056133c26a80410c9e19e40828f9704be066c52943c380ba2a2c55586b31d3a12fc4fc8a9b09460304015820d069600e42528a770c1e072426d8529151e010432780590cf21c042a78557193a11ac507842b008a26fc1e1849a8a53017454584d10e96113c7428a0e89b701745458aab0d662a6c060809109a2288426d8a8f09fe0eec88044db81ca3da225fca8b08322aaa24ec85321ca21220ccc9cd0332273a234c34707b2350c234444b82b63dd2059c1590165108e217804e845b010401f8a5c841b04bc0968a78839f06d46768a44834703244f041a1954e3c2c54a40b381d21d72050c38f1c51017602e8a411516068405985cb0a9e175c4f380cf155e02840c083bb026a1164322849c83432aac2588aae816710542068cd30342201405941a18aae151c06e8ef68167103420a8cd30a9e155c2a384d1073202a425a846f0e960efc72689e68153035487d40a1819e172c0598c7f093d027e1a689b680bb2a2c02e809f15160284268839f09fe133c292865d153a0e8c54a40a1951602842eb86b30b8602a421140ff823e3952054c0dd097e03fa050ca8b14b213441cf84ff014200e409d80a9008a03ac2e88d7081532a2c26784d306aa0c6c1b98a5901ba0e7c05486671ef206844eb40a995161054268839f09fe0d5452c803903462a4c4eb80a91549068e1aa80dd034312dc1f84183896e43d2054c0b9005604ec06e803b0142153c2ac833d01523e9c26d8a0b033206445018a050306068483c81dd045a282403981f7041a1f320d0ca050d3e28340d140a98276037426784d5036a01cc02380a9031b065c52240a9836a391a04fc4d1073e13fc26784d3146a0e8c51b8a3d06aa1acc52c831b13960dcc7bc86670cf6027c20a8a390d3e272c05c802b007602840c68a3f20f2439c5168a2b041a06e40d084db030628bc0cc8a28813f172c2a785d70b8627b42118c9d0966280421f905e80bb2a2c04f805d146a02a426784d3069a0c6c268874b09fe02842a78557078a113c50081cf071e28ea0e7c3730aae151c4e583991ef21064333907513d902a651a84d109fe0eb451e405d9516133c2a384d109a602a41aa86b301ba296418d81cf00ba3fcc7b288f311e2439454a41cf899e134c1aa831b09a213fc1ee80dd01ff1acc02e40a981422a2c2a78557099e13447308359015213fc3a583c5092226a429540a98aae153c05083c3099e2a2c730835909a214ac050854f0ab2076c0e88a6514ba08b4106889e813f0284545854f0aae133c268831d013e02a47b280ff07862a744798ab311e103fe26784d306aa0c6c1b985291ef2396433386630cf619b472880ff039e192c2258a6313ea29cc6bb8f971495192e2e5854f05ca19144d841cf8a52133c269835506360dcc7bc86630cda394472c80dd0d66172c2a781cf05ca26c432584b700b9073e07f81cf14e6112e1778a62839f105429484cf09a60d5418d83731ef2199c05c802b063a00e40e78d470895073e01d81b509b62a1207fc529099e134c1aa831b06e63de4331866d1ca2080c333867b1a9602e4015803b0142134426a820f041a03fc52f81b3039e072c0da8a7b14ae136c7cb8aa7082a27fa07fc0dd0d660c742eb85c3067e071c327879b01fe108c402c4bf00b91e6e52c80390f3620140228d7101d627d2402c9c3082a112e1aa8805099e134c18d8a5901ba1acc2a3805d1fe612dc225479b823a133c26983550636296406e86b30a8e26ec4e1841500ba3fcc25b879a9387134426a89f113d6) (q (ReplayFast.packedGroup 6 0x33f43eb469f8cba43243a987130bee33146938ce50d3e20ac73490a10a1a1f0234fc1f30cba3f0c0a38cc51a4e1a7c37587af059e0adc67e87c28f5f197469387a199fa2342375c61d000207ac16385c7091e1baa389c1f300021974488881d0e2621842f38de70ec230fc3d083cd105e361c693883b19fa21523d0c65d000207cc488871310c220746f3876b0ca61d8468085e70ade33546c28e1d095605743e347138002207432e89110bde0d8c494858307ae337441d83fb1abe1c4c3888cdb187e331c120c5b51a1907ce12080010cba017c0198037007201943d08911109620742f984f10ac624a41f981f30fc11e8632e87a1107a0f6442188410bc21f343ec47a18cba0904000805f006e00e403287a107b217cc278856307e61ebc41087d3103617843e6ce190a5314a43b047af806600dc01c87af0f8221740f9c58307ae2b5c5e08c1b153e168c1bb81f31f9d1f062fb80350072178470187670ec21c3c680861108ba10941fa8cc68f5f1f8c3ef8e030b060f5c77247a18482000432e8817108e160c2b4879b87ae168c3a5c73b0a5330fc8214241806e00e42868fad1096211c28a8e691089000632e8d6f006e318c000850d048214a4358c84f0a2239a442c45298cba0004120803718c61ac432e850d0a5215b42888ce31cd220aa294c65d105214a467146b18482143401b8c6313321a7441a884712da1abe28a88448d3b143428d8511107225b449042418a1a35bc01b8c63109621842f3824121ca21544b68cbd107509066b78861006e318c425882f0ada338a04cc2d11ed900063d6803700c60194631852f0f5600dc5e48035169e00cc56e8d6f0f6619742c185f706e6080c2f085670dda3a94665876703ee030c0df82410e1e1ac435786130d3a352c00080988ddb178413482671b6d1bae0308035007201942108eb1084d197632e87b88b97172c1cd46b3898e354234cc5630ada159c80488468cbb197434c904b0d3f00d401c80610946019423c84210c3a00dc2478c630d3d1a8e2178f328d3f1eb43d2879d0bc215b4778851b0f55197632e879e8d331a7c32e86991085197601a803918fe19242e085cd0cba12b4212469f89461ecc34cc061006a00e403285ef18fe1734302847908491a4669685410d2119ee0b28b5a8cc7176c213465d806a00e4325c5c10b9a109a2ebcb7515ee2d622e8c1c3068a3a122e5c36907e1170e0fe87ce8ab3202c1ec880e8a5315b42ba87da89a7178477844bf898e33ac3518d6a893b00dc01c857b0a5a13b2234c035007211bc210440399fa1f0c3e4860d006a00e423783fb0f8e109422a85f50be60c743df87c1214e0b343778ca687b317b484443c3849e0aa420142858bea093c142438f81a2407a1a5c34d20ed0c56015803b164d08b60e68296841b05640908b20839f35340ba41a38812105c2ee417b834608b40e788d911aa17dc10688cb02f6232431c8d270b22234467e889a845b1dcc32885f31bce233a106c1a3039e23642ef8cbc82f723540e7817b11b1073e469818d119a177c2f985ef119e235446b856d0a363bc46f388cb0ed21c7c84386431191068e2f788d6831b06342f988ce831b17040c688d918fe226c65688c910d2234c46a84d70b26146c10d8493119617ec37581a19a7a23420c6c8d50bea22c42ef85f30bde233c46b88d30103146c2c1856d0bee0204686417b8be6233c2f788d70ada17d4458858f1eda0b4444140818eee3db472287211db50136307804c8007000c18485c30101028609d8180813f04ec79340818bae109a02ec2fb0641000e5458003081a2aaa029c0c702f5002e0608f43000b383c7ae40039eca00140da80030142002a001c4bf000a06d40018a8b15561acc1a5805d099e135426980810386014c1c7831b069a027c146819713de29445258a03149a129407181610629014e002809f097e001404081c3000606d40e381a100a60a340c641a1899e13540cb8a46831b134426a81b30406017487580a113de27345258a0313ba0584846810598ea3c1a050c4cf09aa065a04fc1b5099e13540c64081897e00140da800315162aac359805d099e135474e89ff032e014c02e8a8b148a073c52b8203037e0a345438a6b142e05848758f0713ca1a1c74b8673144a423404089d880172a9c0e18a52800b2a2c5558419013e27ec02e8f050006002c0508a8b15561acc54c80c90696136c511800501022752002c09f00ba2a2c55586b306963c144fd8a990192000c00580a109b6288c0168aa7152239b434c800500723a140bb8a11008a26fc4f181631509002e002805d15162aac359809f1532032400182a10696133c26884d309fe0d341cf831b0832121c1b9838f1e0a0f6408286ed0f42196a002c09f15162aac359834b00ba134454d81a113aa00143a5844f0832284474289f8800b000c15081a1020a027c4ea805d15162aac3598a9901920d2c0508a9100160dcc5458aab0d66017420c8f0513f2193c6a58097000a3a32005c05d15162aac3598a990192133c269831b083201bc78289f90c9e016474284db1a961b7c7468a11144200140058caf012e10ac1e68f5a834301745458aab0d66027c54c80c900060d2c26784d308320e3c78289f9063601ac1a680a109b6396c51041998c9e352c7ae409f8cba027a082c02d005e00ac0cc89c88143) (ReplayFast.packedGroup 6 0x17c03182490ab2054c85287d08ab3018c032856f07b214bc1bb800d0bbe15643fd82e1206d177e01b851b1a622eb4170818f0fe115be2ef856f0002017c01b806304922eba2efc00d10ba177c1bb456f801a21741bb85df001a21741bb8591006a00dc01c88610bee18ec59f856f0fc60f0c40385e504ce063c768884f0cbb14347d6463b8002017c03182488bbf08e43f1456f801a21742b587e289b300dc5db82d706ee1e5472487ac88d300cc01b8ac687f309346da43778002018402f806300ca1ae2008c2e10c7500360068761187e0fe482187ac801b00341fc8ea51bce178400842079e5e3a92008c037103a318c425400d801a0fe42b3805f006600dc032837307e611a41eb8bc115ae00443b48e030c4a07f43f0401180be019400683f906e60fcc019846907ae2b5c01c8c1b06ee00dc5e08a9f0b0600442b380010e3e1cb42d185a90a1a13647d6884b0fce081c0d4401187ae159c000803700721ddc3b9871f0ca2168c2d480110a1a3eb43f382390fb511a6006891107f20c2e2f085291d4907ce1eb8c2a801b00d40198029002a00dc01c806300ca177c006856f03e610841858c63072a14bc1e583dd0966428c1968c3b178e2b6c5a68c1f024e30940e180c11e890c2e01a803903e6108422e85df07f2160c01b881d0bc20c2c719850d1f5a205a0f9c5df090e1e5a006c5df0be607cc243840f103a003440b41f38bea177c1fc803500721084234845d0cba07cc4018c610fc107ce2f98e3303e6205a32ec3f90ec230fc82183f90b06333c41d45df87f2197c32e85df1d49197e32e85f306c61d8461f87690e3e0fe42b385830002018402f806300ca1ae43d287ad1faa146c0d482070b4919761fc85830ade425c3ce43f987f21f7a31dc1e7215d0fe61e183f888070b3c31d43f9880600043f583f912521d842fb8c3f13221f12201c5e10bd2200a1fcc0010fd600dc6958c61101a32c4400437f9a1a32e4752418d98f230fc171853c82a71f8c1ec87da80f7160c2d240118bce3642000c37f0f66054c0008011031a054c2fa806100be018c03286ff0cba000400883f902a617d41bf807b0aee177c34c876118f23b04171865f080633943cc44038cba1244201469998c2188416787f08cbf054c2ef865d0f5a01ec6c887690e4226642f985f507f21fdc41a865f0d79054e1bf86990786201c1fc869d101e0046008800f02a51a7632e82cb056e1f2234cc6990f5a01ec3e0865c8d3300042b7865f807200dc2868fad06fe1eb403d865f1b121ac232fc039006e14347d687ad106a144473488368adf00d401c83fb08de10921fcc7df0cba01ec3d6837f208633143f1437f800219743d6807b007200d424484211b660f6422e83630f56160c7198cdd1069078e2c1909680f7000401a8033006e00e4031806500f62074631848703c6212a03dc0010cba00dc01c806300ca01ec0f9881707b23eb42f988210a5a1a644cc8ce31026403c408430b8bee00d401c842108d21174409908f0c2107ce01a80330052005401b803900c60194631848708420e5423483cb09660f742978847065a2b6c8518c3b169a307c6128127018214847a2407b800200d401980370072018c03284d700f6121c0f1c421072a12cc2978d3b187501ee2f184c70cba17dc006845d08de01ec3a88edd103501ee409865d187e1b741fb8d131a4e197c0868819049632da006c5e3006a00e42108489104226642b6861f1026338c3b483fb10221ca4212900f0922170440c90a908a9000632e80350072018c032800103e6135c38985e3001a20540f1850d0a561f4c18588212182430c408837f1c323f143b3818f0e1e1fcc5fc85f500f50dfe03080650f850c2e000800d00c601940f984d703c61f4c295850d102a1c4c2f1865d0bee018401a80390c3a17bc18587af084a430c23c8cfd10210c2e2fb83f507f631bc409875117f1078e000800d102a07cc38985e30cba17dc01a80391cd220642888d270eea430438788210c222fe42f7845d00f7359c4094051806600e456e8c2106f230ba006c1f30e261974006805108ba38cc42040518bc61974028882700f636444cc8761106630fc67e8d27107d01ee32e803500720d8c2fb88430bde10941fa85db07f620cc66e8c6f0b121d447e5883e80a300d401c83630b1e339466e88430f9a20ca006c36303e615bc38984c70cba080c014869f0d3a1f1c22e845f08ca119c3ea858f079a430c3bb87730ef21b84374872d19b6194c1bf8e4f074a0ea403d8cc7090231dc060830b00823e3c1fc86710cde003432d8d4b03c601423eac035007220c441287cd8bde359a3e3c69d0cba07cc38986eb105a1e6e6288c6921851a763c3869f03e61c4c2f1865d0bee135c01a803900c6019434e850d0a561e6c308861308ba0a843e38ff708491f1e32e85f70bb63f2a3cdc65d0e2617dc0f98061006a00e403287590ea21c8463786bd07ea1e6c21287c399fa11e234ec7870cba07cc38986eb0d3e1a74663870b0ef2349c73489208d3b197438985f703e60fd41fb8e690d3a1ebc69389208f5f1ddc3ba87210e1e1eba34ec7130d3a07ca3d7c5e3006a00e435e861108ba10943cdc5f50bde201a214cd2304ae33f40d8860b0851054e0a98d228dd715bc2c1851b0f351a7e32e81f30e26178c6728d87198a349c34f87d50fba))) (q (ReplayFast.packedGroup 6 0x41b7436b80020daa3c3c00119f1064600081908f03000464340278002009a039c00100e51df630d815488470494211476f910e223c35d886283ef2b440fb8bb68edb186480d475f8b3a16540d94751994205ac0b18b5c8e4f048c087471387f6325a1bbc14306ed0836074820c8dff178c6de405f879e017a379c61b1bdd1bb62ba8e7c8dbb04d40c046c3826a3c9a181c5530605135626a90bc8d77162c84d46b98bc2426202ec33900b900ce1b88032871f08841c746b58c0e3e0a358c24f1dd91abe05c908c8d4b17d46f6427f8bea09fa0d3c245034e08a234fc5f51b7509862d882608d3b154c82946998bfe365a32fc2e31f8119762fb8ea68c7700c47a245eb8ad23fea2efc00106be076c6a445c381ee326a143c5f5050d16fe5d28c1702c62caa2dbc2d1118910d61fb84351c421ba437945a78ede1dda2d2cb6f02ca2ca22b7c1490b6e34b22acd0431ac63aba277c12f025a1852276cb2b0ebe2dc226cc3bd076e1582141c5f5050512fe09b80f7051512763aa83bd1cfd11a60008ca51a090f0e1cd839906aa0e9e06983f08503093c140437b80023c5a140c60d05010dde67f8478833300ac0cc432182b20442186c1290d6a327a004c6730da6029c0048320850b0bec19c830e84d7183424f8454842301ac034852c841317ec2c2831f0a2a13dc39383a482db0a5c4ba829a82a703047ae40b1805a00ac55d40ab8aca17ec22f8ece80cb17ec22f8edc80c7161438f86e9079e377202fc3610b0a0e92028c51509f23ff430885a520d606e41a381310196013a01cc3d71a4234043888484806f0d0c1864035824a0442019c1ed0156023a014c6c31a721c2c3b68d070905004e079829e801f07ac115400d805603047a5400187860ddc0068029000200d401b80331a7a01940098051001e1fbc3f485670fda17e45a786ed1791004e01b803909de3e84276400f80ca004c031800106ee34f40d9805f001d01961bb8d3d00c60194296405f9832084c5e9405186ee34f4019816d10aa143c425400f801e017c000828501622c64009806300020ddc69e81b3001e017c14280b1001a00d401b8b0515fe2b84105826904ce2c2c58982e9161d00ce0288033108e0ddc69e8153125101460198051108d00ce019881b06ee018c0328d3d09390146014885d001a3f140c787de80670a14019882d00be01941b983ed06ee018c69e882b105e14b428a80508067017c032828506e60fb40008033006e018c10487eb079e092486787ca841308242bb81e106f60d841bb800d005208441e7885d18c21da47fc8ddf10a1084602f800100c60924032828506e60fb400780b1006609ac11c821103ee11a455c426b8aee078402f800100c609242c9836100ca0a141b983ed001a00a401a8037167a2eac533826b04d2310c7f7873d0ed216a4310885c86f7017c00080630492164c1b08065050a0dcc1f6800d006a00dc01c84bf074e11a410481e109b22f7459e8bab14ce09a47f7876906f5082601487df04121f8a25fc377001a00a41e783cd10ba1f7c42085e905a2124c6d3883886f700dc02f8065050a0dcc1f68bab001a00d459e826b14ce00a401c837b097e310c39e862110ba213c32e85a689b300dc10781f7177111a60198ac9041e2b4a1d3c05f0002018c124859306c20194142837307da003c058800d005200d4019803700722c7455c8afd15be2c241d4837b03ee09a413586e51c461f8a108c02910ba00342f4859300be0194142837307da003c00080b1006e293c57e8d910ed2401c1088bb8841315a400685e90c3e0f3c2b4859306c2017c032828506e60fb41bb800f000202c400980630ed21d84374871f0b52168c2868209074e277c18e90330e1a08140d98b0284130f3c2b4820f04122a0c81943d98abe0e5a142c9c706ed005624a84972061003600a8285001a202476587bf001e000402f80ad0ff220043f2806507e22c943fa4015850a003440490d900290a160068607101100563fb80010fca0034404805f001e00540328cad01621fd469e832d0f7e35ec3ff41f98c0e3572014c1f9050a00a20fecbd9159a07f45d741f985b600a20b6c1530d5d018612b829e8053018402f806300ca1bfc1bb8d6f048607e41ec800100521e243d2877d0f5a1e7c3cb8795098e17ac12684690f3a190c0b6879888d317ec2df416d82da1e021bbc00d0f71098e2fa8ec883f30f643d2800100c2017c03180650d721eb43d5851b1e7242d4164878f0d4a1e1a0a9c51b0a222142006c00d0fc20ddc1e181f904c615bc0a9818f08d21362131c80104721f3a0fcc3c30f1e00343f0856f02a6017c0008063049200dc5ff415387b21e92006c00d0ade156416b806300ca0f6429785f707860ddc2c8800100be09240a987a5006600dc2f185650a362eb47688acb17ae098c2e1415380be000403182490ade0f0c1ec8377006e211c40087df031e2ea417287c4801b15bc2ac82d700c601941ec852f07860ddc01980370072003442388010fbe063c3e282e50d7607e4562400d8ade156416b806300ca0f6429783c306ee003411c81530f9e177c17287bc8bbf146c2f185f7006e00e47df86bb04c62eea2acc06300ca15bc1ec852f0bee0f0c1bb800d006a00dc3d585590472054c3e887cf0bc6146c17083f91d4e098c1328b3a8ab30f0c1bb800d0002) (q (ReplayFast.packedGroup 6 0x26b611889771a7a392c4bf498583b21f8204ac12115b202545944983838a1a6a4bfcc2b17ce168461c497b8fc209143aa497786b60fca3fec4d1099e1ff455040199e4a04e437f801906be2a824bac523185525a60eb8dd4908321045bd4853990a2e3a407c853081e1014206880f0bb9214e001885292ab21cc4aa89678a3621e2137c26f1ba9255643c887110de134c43d43d986d236621ccc3690afa0e621b6c54d07b1023e1b6808e92a3318c6cc8f010605253e6e983191b9d155e43683cf10d5151e2a385570725094e1298526927f103473b425384a609f2428cf011baa0a6241cc2550a4d174641c85d1079e24fa3afc1850ebd172e2e583948dff04e437f407180e23a0a0d1c851034524f630c84d10c06320c428c27110a124ee0ed87e090c324bc46a82cd1181217644e83d711452166437803910d5215e43583d710e121562f487628fa3011c14b46ff8c32046c3038e9a82bf21d4439886f10da1bfc43c412382be048a291c7d10fa60f4c46d4351986a148a199c3510665214e203839490a304fc6d44469849e0a0a12cc25908d1213e2b285e31d523b72426c82b19463d0a425c5671dca210a424c9b9138226ba26dc12709b5210e2f48e3a906b0d7c68a451d9b3e0d7c41a41238a3a2cbc0918b368ba320e449e430d8ba22d1c56a830d177d172e1ad85ca8cc7198c4a88515129d20de42181c103922f0a2ebc5d7106d198e28d89548a2f171c33141cd8a4a073428b8b90908f181c0b648458f961f9423c48358a5a14940eb900a869303241a48d5482bf049c41a409580ee057c64f80a50d2e08e404a45d196c22d045f98bf11762174456748439766070c5fb41cd838207245c64047808e07340394841971e05645af47518ea22c6c5cb815f16d120fe06280c91585191e63f86470c8a151424e451d8252049c08f8b568a2f148428e851713591f8602187e09007011c03945d78bae200c0b1816115c920f641e8c2f067e308a41ec3490676309a41dc1d303b209f2419c83315ea02e4560483987ae0f4c49d483796f22bec0b28b5c88972d545b68aed08962daa41ac12d02422cc2419c0c101762ada418c35f08f120be2b385e121c5172e2e583f2905b2e0c5cf815916d90d36024834d00e520ae09381748a1f146c2878966905302f40618ab48227038c08948279ba60cb41828426884700f4211482596e6057c5964821969e206c5b9481d81b20fca40dc479085620663918e311939205e1a88443027211e240ac0311b85204e3408f068b93174c2e4835f06a61152408c55b0a92185c247840d1bfd19ae1a082fb0cd5203e2a38557072d20361d18f750cb719d402e4097818a193432d866d0cce3d5c1e6809684e717d413985dc90172f340dc8bd4814b05d46a780a4901339d414248079fd6026c2bd8084854b047c1528f06900b182422c471b8a361c6a401cb5116ea057c57745d78bae05a40ae816715cd175e2eb815b02b22ba233dc8030cf60564575480396ee19ec57c4801824a390a3ffcc2b15b20de460e47fb961a0e8c5f047f9838207145d741fd83fa07de56381f68fef117c863472d8aea07841b285930fee1cb43848769189616bc70c47f78b7216b465447f5997238623f9c3d30b0a0d941d28d291d491fc61b187ec8fdf05246808c791bf631023e2c7c5218515be1b1856e8fdb15a438f86e106fa41f42d1440383ca100a3f5c57521611fa61eb83630b521cf466d90731885000602180008207048c07182650205061e0c381948fcf171c2ed841e8f67033c78d83bb1fb11c4e3898fc6870b0e147d7459d86360dcc00543ed81be0d741f644e589ca3242119ce9b19ed004e691825703d6181c2ce8299053e08ac1198013026e03443d98d928cf7056c33d47e580da413a3b7c76f11111f8e15b88d28d67093435987068fc3034403947df90e21f760a488cc8fb7033c06882f68fb3011402382968faf011c0e88072833706240cd47d587c60f8403947d387ae0f3447a47d1921e237c1e788ee8f9f00f40718da48f9b223416588ba8f9701ac03882488f932dec5c185a117151f1e18f90aa8f8b1de43298c768a630b8c0a4853084a7094c0cb44f785923ce2216c5fb196a1c3c4ac84f7085a184216cc2d904861f144d882d71e723b545da897f12ee26144bd8039130509fe2f186d70e1e1374309818b054209fa3e2cd8d05ae31541218897123e24b449884310ae23f7a3e1cfed0eed1f062cc81eb0362348c2148fdb010e08ca3dfc06f1be51ef62b483d720fd1ee601580c31a2d1cc60678f1886eb15a438f83750e591856264831f0e610f6e06486150c2213bc1ed47a58b0a0f4c3d247b38c86046a335cf5f06f219aa3d7c24f04fd1eb621f8fc68f57058408a463d8ef2116e84e8d531251100616d88be879304c4791437183963ffa0d7c60b0b2e400c678832b12da06bc0e8836f0ba610041b88de307920d74069808b1d0e15ec297436f92da33c40e881af0656182c2cb90030c7a115422d811902720dbc00083c88f4b129c80685a28f3f08e47f3479d821600840ca47578ace38e4820458b8e6e335c6bf41578c020c7c2c5836507ee1d5c1d240018002055a31ec0010c791e660008fe48f2f000472943e580020f923cac0011a8d095600082548f1f000463d4789800238ba200c0010801091e000824686df) (ReplayFast.packedGroup 6 0x20fc20a8c1d18722e8c5b78be715b22e1c1a281c7001920fe2398471097227046c78966812b0254416c3b3106520a62bd8ff0884f0f64416431b81e638b20e8cd6f0bde0fa441489768227327433b8681022500966df847107f617bc31684270a8a0c6c00f8023004a25fc4b5852503a21e62416c96b105a149223cc4790fae33c23b2c6851659172e321841508ba172c41f857b0ffa10f425c876492cf21cc4b3882093830d6c40e897701a602524ddc52512d639bc416c1d119e120a631680d31eb1169641683730b4a26ec56c8be710522ca2395c72b137f10fc2ec49bb96961c8c5b749b990f221ec67a88748bab171c2ea4811897620423d5c1210f551e7e2b5879e936f04d4876432182420c824c2c567210108b6155822c89f7180427d497b823e3a4a089c11f02251d7e09d90f68397072c3af42158b0e08520ccc0c1033102062f2808092ab160486647998c121e624a7c24f05b92156436887b10e221544334945857e05524a0c0850135025612a809480ff01fc04d493f8c2e43bc0d148458a4630b241fc5490ab60e6a180c5ef1b7e18b421383010a8a0d2c1df483786a22082117c22f0a0a05b2152cb4917822fd41528b6c812b2e8c04a8be69067034c86d42bf8c360afa414c6830d0e352c339901304721aba002c0c5000917666168e7117d117562ea85d90345137670684dc8f7f17cc74f45099bae14246488eb48ecb21f443c8e3310e51cd6661807b996601ea37fc8eb0b0623a447590d111cd19ee06480bb1645151e43d887d21a621e21c9c547034615242ad83928c77379416345d183a6143a2a7cea30b51143e129819c89732e945c4815916e111e61af84e90a4910261af8764880b2e1c5b781591745000e0018e6a8787143c4464397928e251467a894086af030c0628be2862330841bc8adc860f159c2b488e884ab20a4419423189720fa204ac09516dd065e09381211665023e33d8b888003065c2ed85530aaa1514118840d072e0c1c86d8001011d08c62a985550a8a0e6c34e83c30622023e02d808f04a9065e0348e6f127d01c62a784070809000e8828607000601c420481970d4a05520e6cc7d1725065e0388ef9000501c60388e990f7d057e0c3856081ef08c46be407181ee057c00187bf010e3e9407b83731e6e0d5c256849b02aa3ee41188071106e166c1dd8d6f1b1e1034056870d06da1cd40cb884504560ba40918955039a0d4460c816116e507360e68b9f17362e6441f863a86af000c3df8357092a1bfa1abc0030f7e3e9407b83951b1e3c4c1ab89b91e6e01c423c81451f72065c2e8484583f606ca3dfc0f70f7e057e69e815e8f7f211424a800319b23d4c25688371e6e253c38687be929f363c07b4845937e000c07b8d8f1ade20dc79b875112a920964128ba6907b0d7c7c840f781ee05540014837896a0dda0abcb5f02c22f6a07bc0f7000612d424a8f371a7a1bfc0ab47bf8ea216720abc45d0ea2055a37fc1fb1b55174641b8ad917462dbc5a5883d1d0903de3df8d3d1c9603dc0a2847906ae090c247897f0c9631fc42240f7800634f479b807101ed10162ee84050aad097612e802689673e6c17b40198ea21742001d031000612b425984b5092a006437f8e4d13091bfe7e38d3d02be175c69e8d8f0b3b198c61c415f86be14b40eb8f7a800700648188495096a12cc256859d1c9a34f422e800312f6104c18c86ff0bae057a2cec019206212cc2568495096a0e546e9835706220c644a78f9106a22b745d38b4f0b3a2e2a4d8c3691f45211e4238bea930b10541ca495592aa21cc2b6887a9053031c41441fd83fa218a4bdcfe90c961912005cadd169e2e9c0058b8a927f424434e493d824204b45b145a196e62d7c2d08b6c908f2f2c27a8be08aaf151483340f58aa6151406e80d501e90a9613382a481eb24fc6ff401981ea12b420780190aad03d600c86191d6e40c424a84b508ee11d44d882f5108e01147928fc7048e008407a8003130e181c69e87551f66101c1798fb51f5a214e1a88d78908f26c417989850bad210647483cf11f120b60f985a58b4a2e1a0f9c86b03e621c2395c8530f92056441688410b422dca2abc48f1a6e315a00cc72b08ea12d424a80191f8e102420b8557027e117449e815712f6175a07ec0fd16f22d740b38b968e57006409f84791ba201c47e3855705d203da2abc7bf0aae12d4256897f06be1caa3fec4170345155e00c87bf00e21ff420b86190c0e068a07bc1fb108d006600c80f7095a26ea07ec0fd170205845aa40fd82ba372a00cc0f7095a1034202840f00e208c43df86190ffa155c31580190936166c4db804309b23c7c1dd808b011207a41838027205e173c07e49b781ee12b411880710f7e103c00c89b70bae21c442c8878937f34f472549b781ee12b467f89b8904f26dc59f455781ee12b424740f78aae117400182ed2062125423a80f70bde36fc65586ff104e15146e789bf0bae055a4dfcd25003e19142e6906881ef40c423a8477092a000c2ab80f712f626fa07bc0f71342098c16e49bf8aae0bb42eb89b0937707ec42243b7876e42ea4dcc4b51ce51efe1ad84b30f7e11e2395cd3d0e560bda4dbcb4f0b422d224d6c15b1635155e4d684b5096611d42ab49b190f221ac43789af9b1221ea2abcd3d05ee1cac4bf415790da155c437815710e9))))) (q (q (q (ReplayFast.packedGroup 6 0x35bc7f582ed00b610340888d9f12da002a047c001012a0b5c176847308e2006402d81790822103408881231b3e09143f0808e82f335bc2f783fb08e218b418085450a9624fc22083be824702540008d6f1fd6006416b82ed00b6104420681111b3e25b404780d11b72002e1a8800b0622048a047c96d08e611c41e0844302aa023c41b4019812a00040e8822503a207cc21d843d087e10dc04a861700b6000417686290c56251464a81a308e212342068feb02f21c346cf861705d2191c2eb820b0032198c1868b9c844b17bc2398471087610f421f84370c2e0ba46df862d1f6215143ec84d5052e1414123841c8417074c13741f3893e074604a805b1ade21120bcc1db08123ec430484f104de1772088c40d0bde0fec238840902223ec20a9cd6d1e59048e1a88c2e81633de472b86ae814f08943aa409580b6000417482ed08e211cc04a80a700861f6c1238db9091e2e8c6158c15170e057442b40a7891e2e8c60a8b2902c607ca04ac001012a11cc23882ed05d20dcc05380430fb624ec123896d1b1e3a646dc8153082202c42e540a7812a0004176805b08ba029c213896d024610fc3a889b88247025402d80a7084e25b400082ed08ba16fc4dc40a78002025432183fb08e20bb402d82c9081a103c053843f0ea2151a053c369073e10ac1e083c50b7e386c22184410a8a102427489450cc6029a04ac09500b6123c4ba409588e2000404a80430eaa11cc12340a982ba305a04ac00105da0ba402d80a9086e10fc21e843b02f2186463f8d3d0c8a074484980d7049206d40e987fd0bae11742158123054a02541cb41d19f362514209839c82f3127c05440959b920f4c1ea8095206902a600082ed05d2016c0548eef08561d445d28c2d182e2dc4595867b127a1eac340869502f20f4c4a389490d0a04e62b38d108153000422182ed00b616fc865886c814f2dcc5d387651715016e239800106b6016c17480df0fa1016e21f8c37088a016c21c840f1289016e000835b1d0235bc053800106b60a4c1768235059202a409f805a815300041ad80a701be011c00082e9052d016e32183cb08ba02a441685d700b621ea054c4b91ef9029e053843f0886074405440b1888a0b02054c00106b6029c1498e8101be02a416e80b104ae18ea058c61b088a02c412b840681630da41cd854d19a102a609c8047088a40e2053c00106b63a041c183870a060a4c176837301be103c2398411008e11e46788d8f02a5016e2b386250ed21dac38f86530b52129c2c1894c80030004003c4cf09a20d4481f4001800e10341fd840f0162000417590fb135208444b58609014e123c20790fb1022177402d80a90286359420680f506da15ec12c419797a2082c1078b0683233504312417582ea06440b3816915d90646579816b16a905d658d8b6902ca2e02058c007081a0fec207800105ee39947da8609014e0aa405841118c12029a058d0d505b9029e30b862b05b640642ee4095832e19b4340844b02221c8c0748b3480e30bec19c832280030c842398d6507f6001c207832106b6140c000897707d202dc069839f12da01c404a8853128a10f42df4095800e103423984110cc610ac0538443104101c62068d9f091d000600383fb081e0c846c781910002251421e84450c1213b404a4001800e0c841ad85030822103c1fd83731b1e12340c8817508e602c42228817000210fc2df40019b1e0dcc22e81530a0a21542a8800100e102c6190835b000e140c208840f07f60dcc6c7840d032205d412a842b0162023c21d849f1b9e054e1a8800a8163054c0584175873e25b41a88175001620942228944832320b40c840b181622d72190c9bf000e1684208882708e60fec238840f0bb210f44a287c910361cac0b2816721f6033c58d40098e46002434340a795ba309c6108b2d00ba01dc33a80a682eb2b7472c8b2c816302c401e8ac316722e9c5c78b99023e1c8c0e380c31b45054e1908153024205d434a86970d02352c7a3811082a72d540cb815286432af41908abe82a719940a94321824201fe07481cf022100960748320800f2aac003802506be01fc1fd83450efa43ec4d4821112d618242f982bf129e17721a2c007004a43ec10886090582001c01290fb135225ac067839321fa0fec05487bf068a205c1e08974872710f421f8025028602a46b290fb019e0b041a2c42b0b4901fe6df89a90a5d009661b843d086e001c03f800706be00941c9843d05820d121c9c43f0856036473d881d071620b41cf83b11fc225045138a4314321a144f44025986e001c21b843d004a01fe4a282f70be63992012c07f087a009421b800705920d1420a8417072617543ff876d0dfd0d1621d843f086e0d143df8427107a127a1a2c40503e500966b785ef127e009203fcc37000e26ec21b843f087a01fc160caad0ff901fe3df89c0800f001c054807f087e30da03fc2c10bb20b04003847101b239ec40e807f12da363c7f0808f0b390b06003847112fe036473d881d07160ec45568940812b198c61d4007800e10fc23980951aca176204ac007087e1764003843f012a0646238883301a625b41f98d8f06a230ea04ac007087e205c0e882c91cd616fc2a3400792fe001c2398d64800f25fc2398471012a0d140aa82c105aa0bdc00389c11b1e259c2df80d31b7206447ee4345812a) (q (ReplayFast.packedGroup 6 0x1a541cb42918d2a0a423fec6950ff90afe34a82be904b1a547aa43b78d2a0eda403c695100d08ce34a82328e271a5438945c38d2a170a25fc695097d127634a849c85031a5414044d98d2a1362379c6950de50a2e34a828a90471a547a748218d2a2ed2352c6950d49021634a8084903f1a5479640fb8d2a03ea40ec6951d35204e34a8c9a84c71a54131427b8d2a09ea408c69518e5022e34a808a90171a5465248058d2a322a2b0c6950ac1177634a85dc8fff04e4494429b84ae089430682f705320a6c08b804680bf121c02f47f78f8210c23f4c89718c223123edc2c9188d1f5e18f90548fa7067c3068d5c8f9b18e469385ff1201130e2b3895e83bf130c3d581df0292231a3d5c7ab10ed077e04b81de8f5f05bc248c8e9120e24bc1fb8cc70e161de4821892a860f348c218416f89221d3c183816f0ee6343229acce30f5e23d2183c929133e24aa0b7c65119b60c1c701816e8987128c028813903be2392028c92b00a224ba248c909126623ac6c4893086634004218430791ce3484482420b8416220c16688808413232c16688b682df23ac4cc88dc80bf017c10484c302de255a104c05f125223940ef84c30926362448141df925224b44cc8ce51bd2331448188f507ea349c2488ee31241017e02f887b125e077c47483630986125424988f91082241c1048d35124a1c2430186e918fe380445641df925e24cc43d90430eee160c18388e906c61dcc66d847d0b7241640ef84810292339c46b405f80be21e443587ab0986124c6c4886e80bf0cc426184950926017c2f08ea50ec2340429a88db1a6a237229ac5e11d4a1d8468087690dd20d8c6c484810a6a23b202fc8e711ee24141e78d210e121ba402f8e01063e22ac75e892286630cc42f08ea50ec230fc3e6904311d51f3619885e11d4a1d8461f8d010ed21c8469087cd0fa2052404b88d92166435444b88c508e2247a3e8c3630bc237dc75247cda086242229ac585079e2e7c0ad83a88663239c04b893080a310ac2c185f720861ddc3ba87730e521c7c3878cdb08fe0cc424085af0a6a0d8c4cb8823103e3b8c028899a8f9303b471547af99c6025c46d45418a82312203dc07b1a4d1eae435887b012e21f23bdcc7f08611db63aa81538d2a03440a947658b0241123a7c5f71a65103e3a7840f16ee05a457c474f881e2e52395c5830b1e23d22d2c5910b4910560a38414811f171c0474097998a3614686403b8076025a391c3d912a11c362b487e8814b02ec0524423867a108a28ec5ed0a39100e2ba84028dff234444782cf12491a567b28e608d0b32643d782970c163b4a046c155011a319a33dc2a90f5d19d6306829108923262336c7f91e45175e2f085d68ccb0ecc1f4441d883a202a203c40702c605745794663883636a2124c0db049111ce239829a8cab037464441b3852e3bfc0d9464787120fa231dc01d0329040e33c810282db10fc0b6462980de1e72307c0d52099182630291030ed917160c38cc103391346195880488b33b5471b4457863217cc2124197832e2f6c5e582131619105e22c834b083d0ce62808a6c86470bec19c8f31064506be0d78df8854f183c153416d8c1a05b20d7c5c10b8a115a0cdc4170a0208420c4c4d1035d023e0cd8189011d0e4606b839082bf3b1c0eb857b02bd175e28a8ea5199226122eac50d063a1c3446845cb87a61fda2d2c2e1001641ea199c3330b4915462868550880b1014821456587960f6226ecd8f1dbe0f6219ac56509b90c1618283348b6f0ffc75c45a7803a0a0a2d2cd3f066915466c7855087df07841b283ef0b6a16e4622905687df0d9462583ef0e1216cc3a74547863e151a2d0c60b1a3d08062b5823903c208022cec51b109d154642489b48a9717843084547962214fe1098e208a0b17dc71345038e161dac70944f1846a2712276c6511d49133e2f2824d099d11e611c882e850715ec23c41cb83960a0a26acd8f1215133e29f848287fb0ff46fa4479863217cc7e844739fc60a7a238c51b0d79018e2b48062889709342f2853e888b182c0d89038888314544174439a08e22321ccc48d073110de2088c0a87230e444a044278172390a20ec1bb038a2f2a20bc3531e521f5a0eac1d503290fc6037806707e1105620a841302ce2baa054c0a9174910560b48413962e2dfc0b28b66881f103c0ae8cf2881f2dfc0b18af08813037c743409d813a00747d9440796f22bec0b48b9687e70fcc48944058a36169a0f9c2e503e50fce45c82d111150f561f983d505a225721f9c97d12e60b3c4ad43d592c60b2c4c7439781b20e5c7d743c59126117c444439d83b61e044d88248872f3794733420d819208321c9c08d18bd0d6e2e6841e868b1f34467432191ae230c16588948623234c49582cf112102562918094861b417446943018a3622ea160c5670ad62252156c9330b6e225a152c06b1d890a4e0d88296852317d4148426f85ca3154218425990261a5212ac2e305ca226a112c2ad055601ca105c2cf05a222c20f9c5e110bd07462fb8cbb0c2505e60bc8ba0834701bc842417998521294618412390e621e428888748223016c46940958fa62392047c57b1fa1016e1718ec118b6354a00cc57503ca1952005cd390ef5001e66f8ce10c45000600380950002023c1128019011e025416b81550c2e17bc21e81a30002) (ReplayFast.packedGroup 6 0x2b340608127003e3d820d5c01f009221c425281ab17c50ee627e83b91cf112b60e78f2a89430dcc250425984b220aa03fc42b00fd128617c8036836f0ecc1d340af809202bc5f180dd0db906ae8788be6815f012436e8bdb015e2dec09a804900d6033c06a81ab161a2b340b48e5910e20f5c43b40af80921b740678b0d015e2f541468c81179608a410984d2815f04d402490f7159a1b7406789a9018a37146fe80af167e0a84025802d14de2fa479b81b717ca2ebc3fc83470cc106de33a885083570e7c3fd8be91cc6113c85f404997ce01242508be4809301245af804508ba06ac028404997ce01245f184af17d101262568be5068e136458681b7171e007c5f384a300a201245f0842f1d1e1d72256c4ad08222f9a26cc04309b212b2271cf5f08322f7a26cc1b717ce104402844ad836e2e3c0648121003e128c59f817784b205da250c4ad17d1089e13b8f00836f2f9c0d5c4b117d106961b983791ec62b320abc3ad1ba5045e0b882f4803f055c5f486b317ca1d245bd801f094a2f8c7d281a4803f1acc5f2801f0856113c5f080af167e00b40d5833d0082049c08b804e8357032406080bb17c62b343828b0c822f007c22487a914de06ac5ea841d03921fe45f58287022e204a0d5ca6f097e0a342fa8bcb036e06f45d78beb09c63bca057ca6f0e25009e0728f20803f007c5f181a507663e2c0fd84a0803f1ea408d86b3004e007c05781a5961a058c5ed40af97ca0d1c25280c9026e2f547e38b3f005a019c036806f024e29bc05680af07762f8461e8041034a089c26c81ab03921fe45f584e10a5506ae0648b3f005a35520d2cbe1008230f41018be5068e01b40378bcb083a195c35081a50a5a211a013c7a90236019c0228bdb02ba058c5bd8b0d010e3ea46dc81ab004d1ea60798b7b0e9305745ed46b397b60574358cb7b1e6e2fa2093ca6f025e04b4090812717ca2f545af8823167d1aa674c8b0c8c7725ec12f863b0135099e071829d04ce3e4a330c267079117c60ee87808b97078411c821482ff05fc0be80728aef058c10780a489ff167c2cc84fe820b05ac0828f4087230e447f541ff8aea190435481fe8a67180429944418b0211020e5c6b50c0e26cc81c824f05523f1c0e5453f8bc217dc6ec4483930e1c4c35a424385be0b9446c405f9a7a120c825853f1242090c02f90ad1219120e29f8483138e23ca241c53f1242000c49189010b9624342bb891706ca0fdc2fd824310ea12240a485f109061acc45e45778a7e1ea46df87d100a114fe12184c90e921ac42bb4533863e13241fb83650e8e3d2433086e50a7e14ca2bbc9b30b3623d40fd84d310ee1ebc2bb81728d63090c3a4856b0d62412c2698643099242b43f1805f02e621c23f1c05f11dd1ac63f185150b021d2412187ef0d6226cc0fd859b09a623b445a85e5049a1e7c216873e8fdf0e7c73589b30a8a26323f1c2430e921324494856b1366166c47b81fb09a605cc43c474991221d2412147d1896239aa3a4c9b303f6166c3a488870fa22224856805f11151f4630a8d6f1109090e12188d10486220c46985811ade231c4d981fb0a8a134c65581e104721c3446647af9ade239202fc4d300be35bc2c381e7055e128c0aa87d10c86148c1f48b830292218c3d7886a8fa30abc0aa800310b2161c0f38149170a117c1e288dd0f5f08e4386405f912615ac02f8d6f11cd017e02f8e1f10f1017e1b181e70e16017c69e89228e5f131c28d872e841b1c2c32986f517f612a4253820d1a25134e45584d311511aee622909489a70c844578eab20861dcc32884d31d4a22b2269c321115e410c3bb872110fe15ac2fb84d3114a11c428d889905b6093c34f44d3864222bc821877318b2336c3bb858311361d2443f84d305920b6c44c824d057611ec6638d6f1139134e19088af0b061aec76a889d10ba1fc2218c45d04d50c8645486bb114610c444d8eab09a6190c44f886502aa0c841e98d5b115a35bc1f48b8289a7228445586bb114600e444e8d6f115a159c77484d28d7722a444d8ecd1d421ebc450886511361f4417188af1b8e34f444f88a70d76145445547d19d9a1ebc450886511363aac3e887611c751f461fb87ee8f5f226c190843102aa1ebc457849317111ebe44d8865056e226c190843102aa3b3416688990f57289c14046958bb6102c293468585521a12320c5750c41133e24485ef0c5a15144d984ce8b3b063c2ce44cf88de14d424485ef18ca0b242678695125221e42c18d0b0c82235234ac4cf091217bc63282c91b16117468585431c66163643982b7119d133e2378535091217bc63282c91ade24c447582d905b6231446c890907ee0d8c1f784ce8a8724b43f188768a6b1d3c48485fb126112466308d5908e102662c1809886430524432420b84160c821f7d0e111b10f8e2568050815302a45c443e183862eda161c58f07dd0a6e2b485771121017e264858d0a850146244805f00a212bc73541dfa02a1cea0b7c2e905850146243816f1266017c25784a309220fec43d80a900a105be243816f00be12bc1f0829b07f6077a1f0c7af0537055443e88d902922e220b7c05f095e130c0b787ab0a6a23ac496893101521f420b7c3e107c60a6c0b746758d2a19d22e2c6950b89198e34a8662904f1a5475d415f8d2a057a1c8c695072109ce34a8272872f))) (q (ReplayFast.packedGroup 6 0x21dc0d1886f01f2143443681230e7e32d439b8d3d10e9048e436805f10f603e4286898510e2048c2b385850b460f2c24389b31a7a154c6cd41a390f221b4735849310e2017c43d89b310ee16542eb8874824703e4286886d1cd6017c43d877f0f0621ac130886f092621c424790b92192361484183ed0d26068c6b28753003e02dc5d1812f10f2178423289830c2503e607c886b024621bc130c87900be26ba091c05f01f221ac4368e6b092621c424783e9217103e64368e6b00be21ec6c7887301f221bc249887110f2379c3b4871f1d6621da07cc879085639ac24d805f10f6363c439856d0bce121c1fb8d3d0bf610ac43984c710da21d4091831f0ee2309c392872906661c643a387590bea09844334017802e03e20d2c0170349039e00b80e687c7005c1f1417f802e05fa028c01700a1105e00b9050844b005c1124401802e20e21f2c0170fa90df600b85de86f7005c1bd4251802e09421b5c0170f2d0d6e00b83e486af005c79a4341802e1e3a197c0171a310ca600b8788848f005c12342e7802e0daa15fc0170f0d0a9e00b8c9280e7005c039426588be09762fd820c84b3160428a87651dce168a125c56b0b95090613f873e8457186c14041fd82d62d4a0f6c5830a9d06a63e181a8808b17fc6f5404398260e8c60840178f0a010c022801702e905462c2907081f303e412e815083cf17dc76b81a8839f15ec27441ad8b0a0d841e783a88357079c29941a589620f8a0c4c6c10eee14f208ac7090eee090423e411183f60c8201fc03f0bde122c01f84890bde133c6d986171b161c4c3068114807f2084088848d0312017c082849f007e239c46a856f126100fe4ca83fb0bde185c01f88eb11b215a41eb83631c3e1c2468086e10e3e1c441be84a7061211746b3871309a2249c86b87bc807f160c82187770e3e00fc463836307ae3b0c3f6851b119d00fe821877318b2336c1718e1f007e12042a0901683130444246812790e2017c43b886b10f221f442b83632086160c3bb871f0fda3b0c28d8872822f2e5c4d68b80810b0b2c43e88690b4a134a019c085006504461fd85ef0c2e04446e68df91d5a15f42bc812682233adc08b8821000224a4200892d10ee0444448412786961c4c7c34119819e028208bc5ef0c0a1c5c316411587f6105a082c10511fa017c48a8d6f11be078c487410590e2185c41085ef020a092c44588cd03ca35bc46f8363022a1f7c7028c6c822b017c48a82e310422332082c3fb0c1a1772081c3fb04c503fe7eb828281ef33f40c440e78c1a14ec0d88c3d0b3206b40f683290f321e5c08c8cb6815f17041ad40499012040201fc8c7029221aa01dc03f1b61007e00f8b8f015e2d7c01d804916f6059c5ed404997d22f9c00f8b8f015e2d7c01d80491f4a039a024c01f171e02bc5af80ff167e047c024815501ee2f845f1833b0206033c74c8f851dea413456683bd1c1207ac5ea83570456099c7808bae8207007c5c780af16be039c01d40ff81ee2f8400f8b8f015e2d7c0c187c9083210445f18bdf17ca1fec0d286a281ef00ec00f8b8f015e2d7c39880e7961a05ac5ed403b803e2e3c0578b5f01ce2f94092803d009203dc59f813b0ebe02846b28acd016e033c5f1802b161a0d1c01d8bd905d62f5407f908b02162dec01180e1084e1c9c153839f0ff61a1c5f5832f083a0c5207fc25f04f219b201dc2c90092007c5c780f7167e1d7c56680a1019e2c3403b80e717ca04ec6b28be3068e00ac0578b5f024a21c40fe803b17ce03fc13b8bd5083a07240c28beb022a19bc6a584e281ff007c5c78049027626a43ce40f7803e2e3c02480e717ca02bc5af80f717b2040c566887103fa03fc12f826517aa413464080b7019e2c3403b81051e022f2a07fc0ff08be21e2081c0f717b2007c5c78049015e2d7c3078bd501c61c9c081868281ef007c5c780af16be038c01680491352039c5f282eb17aa0a9c39387d917d61a2434186870d6e19e478e8baf01ee019c31d802d003e2e3c02482eb015e1f640738be516be038c5ea82a717d61c9c34386890d6e3c745d780f719fe2b3408b8be30356049c58641ab803e2e3c0578b5f01c62f5439386870ce601247ab839f07e1045e00f8b8f05d602bc5ea8b5f01c62f6c39386890d6e3c745d786870ce61a0c33c86c901ce2f941538beb005a049401e8347018a345c20e8185022a2c3472f8b7b1dea080c17382af02a9045603b8f3f0d5e2f84101833881ef19cc00f8b8f009233fc4d480af16be039c5f28125007a35940c08f3517c602dc0678acd068e2c3468b80771e7e1abc20e8be10406061419c40e78092007c5c78be708222cfc0a180af16be33fc40d401f97ce03dc5af80e7003e2f9207bc0e717ca0454358401f88222cfc07b8acd0182007c12c40f79d322f9c586811516f6039c5f28f9517c62fa407b8049073e3e243fd40f7822a2dec7ca8be301ce2f94024801f17d210345ef83411e6e2d7c2088b3f017603dc215843b00122f8208ac117018202ec08a411797ce039c5f28411022d049e0db8be8822f2cfc00f884c822b1aa456640e7822e049c00f804914de06ac56680c101ce21c4389887908be2d7c08a8127003e073a073cb3f05922fa400f804910e221e422f886f07f620645af8451094a3edc7a180e716f6055415f85ef08fe140c43d44a58356) (q (ReplayFast.packedGroup 6 0x24442f090b311720fcc7b3882f1216143486a81ad1b0e23f2102c50d0d55004e44583b1121e159c0f58013122a160c70488b918c21da43b0871f187e14ec693890c80273154164888b121e0ec432480130b42067c48689110bc213e43778640836333bc2db83288353161430e8011035223ac10282ad118a06c442542058352225c00888eb06ca16142f085670c3a06c42d1873d19b6194471d90dd1c12134c31f8f090b7231720d8c50d0a3606c20d4c5850bc2159c0d485a309da1cf20d4c0111a7a06a20d6c4d511bd06a628a814d8a1a0d446c788e282231c3c36b85f520c6176c13f4011879e06a40a68011022216142b481ad126217846c887690e3e168c1c884d3213e225a0d6c3cf035205340088ce502230d842c28569126624bc2fb902b03da1ddc374871f0752168c08884d3041e1d0c54490048223143428a839880c71da43bb8206802300440a6892f1cd606a41e780630642044448281ad0dca336c69041ad86c216141d2831d063e30f4491411186e6124c1f48911091e42e2031c063120a124c48880331ad24324372406386c216142b480631246185418f83a50dce1b8c65a873b162208142d440638c06165403187091a41004608882310bc206a401980a3035a00443724231806606a405181ad0dc61cec0a681a9213e22520a6c05f015706a41e780ab12620d842c2814d047a246a0a6c893098e0d842c28c53022a411c46a40ab84623ce4118861d03520d842c283cf06e60fa41d880ab0fda1c2438a877721861edc3dd82d911b2312c2408d2d094e12ac2dc814d08ce08ec15882b317f908ee1b085850ad208ec62180a5057902ae1e781a90c3a0ec416b81a90c3a0ec40558eb30e7630fc861890907f615a41b083cf0dc6161428d87a5074a117418e826a85af0d842c28569123e1e8c3d385f721861e6c3e2877703da119423380c70dc21ba438f85eb074a3b0c14285211b8108c62f783cf06e608c41f4805f093e30b215ec6e5035908c61e781890c5606941b98c2d046212f40284189859206a41b08585079e017c16b82db1b7e100c0c4888311620af4467418986c216142b4841d0066161417187930a7210e40c4441d912e231448f81e5098e1964238440391aa224c4608931123607947ea86c1207600ca0d4c8f7110e109c20188c911f610741e785690352134c23e874b20d506a617082390351100e2018c5311f1109e201805f11f1107620188f90b061072201c8f70c3a0f3c1b9840307d223bc701876b0ca612ac253817108ba123c619440391ee178421384030926361c476447d8a1a145473488f2884f39ac201c09711f50f3e1b98523079e100c21388fb08fa124c4768d8911ed11f61e784271cd623ea213c403079e23dc2f08d91079e14a447b4403879e23e420188b5084e314c4648887059611ee15b8032884f0f3c20ec05f11f5100e1e788f906e642d429143f98af60c9a1f6c8f912da24921d8c10512250e6673489248723143473490d684970e441d88646841317841258bf90a1a08242fd845f0c3e0cd6106876a849717843a98cdb0ca237c469742098ae615b447581b19b1e247a04cc9030362026426941b1801607ec48440998132241c48285e1119600cc3a087611d490266125800b8016240a008c6511b21002e0d8800b11fa22dc465809909a6004448384f70e9e0fe2008c1b10132134c46585670412004204cc9050132232c19a88b700660b8c81b8888866b02640d8c8cb0b0606c44838889073200ca04cc8891c1222dc19a89070ace026219ac00b1a1623f215ec5e50a36063c19a42938ade00ca125c05f121105ce16f8365029205cc2dc85ad0b6616ec15e41b1801642d4082400b87da0a4c3bb80330c6e002c0d884d305ca1ab43058889049631c42cb88ec87db00cc2c1890711120a4c3b9865118c222dc1cc90b311950e6617184028017160c3e687770e3e240448285151d8623742be848d1daa18d416b8889116e002c46541b1921200cc2c187c10c1606c44658889001640e445b4293a086241208dce690c163f341498cfd1fea3fdc405811a86d7146c41743339b8a0a62193c3690de5090628d82411d85002e81d82e3001503de24b80f684c317843f985d70baa261211ec7ed022908ee2c383d70e1a129c255823d0476119c232869a83ff070c26d41e987a60cd20e5c60d0521069e1549039052e18347e341a3a02e16f41718e0a824f0d8c1eb87ec82470b3c0f281fe81f342b40e5408b91d6231c44287eb11d10216474805f11d501a62aa854d01a6022a019c03310f6005443e80f910ed00ce431812310ce01a4434824d002a00cc0424069802a21f401984d30b2221e42fb86390eee1c840918d8d10e6219c431847110ed00ce431812710e2005443e8879006621b42c790c30eee1c7c43b856b07a6168c28685151cd221d2019c59f002a33ec093887110fa21e42fb812310ce1794434886303ca0b2c126861710ee15ac68687770eea1dcc39087290e3e1c3c62c8471057621cc0a385ed0af200cc0d1855f03d2098443a8fd304b2145403481a707663b0c6f2839910d5098661e8fcb064e0daa0d1c71f0ad6005443e85830a7621d423d8958824f122443b8879024e36fc4394127802a21f40918867080a218a091d0b505b6048c76a886a82470dcc09340f9861621e200ace6b002a) (ReplayFast.packedGroup 6 0x340e381b9181e14045e7400d803600345b24025809e302c208804b1ae6302420c8c0306862e4c56880c10082303400d8b65024200f406f8025085e30141d6834f052a0cb420b83eb181e0be45f6837303922052012c04f15a201345be80791726006c5b2815901d20094341868d029e0abc04c404f95a201345be8b9300362d940ac80c1024201fa026cc0b0822012c6b98419180630245688041181a006c5b28b9302421f2458a81cd00ee0134600857717b2037c14a807119123012026c01b16ca0eb47c0839f075a3d5c32d8c04809704e4020cc0d07c6302a015c1571805008e0648023180d009e060825b15a1008e06080bb00462b4458a83dd1c51008e54080c7018202ec5ec8ad1162a38a406683810716207a00dcc0d004e04d40278bed004612d43d68f25168603840948f6b180a01040158c070676006c0258ad101aa1b7200dcbed037607140e481c1005e2f3c5ec8c0f176e006c601404b818a3a32015c43f21e5008e013802300562b4405c80c501862c546038bd90766029c25b90f88057009c02a8c0a80473024540802315a21c4c04e8b7d168603940278bed026200ac6028041067a3a340e281c1005e2f645db8c030ba2135c024402b813a2df4072802701aa013c5f68131026a3dc407d804b1d1a06d40e48781181d008e0278bed181204c404e8b7d004e04d40158c05089e03ec7318fc7004603845a18e5d180e00141bc8c03042200bc746402b809e2fb46048131067a00ac020804d1a2e19f404e8b7d1502397c3898b42809b02745be8079009e2fb40138135038a07240178bd9181e01341a08c06813b03cc1c9815480ab0354361404f809e2c540138c01051a2f3c10984d305de08a2027c027019e1b0c605404d8cd6300a013cb93004e0bcc85b803b96fa00cc0ae8c00805f2fb40e08054804f2e4c075842b087e113c6048c05025e010419e802f168600b4013803b15a2013c0264055847a2eda027cc09067a01045c9812f1502128c6b98c0b00aa054c0278b1506e60e0c7bc8c030cce1b347bb4055972630246b98bed168604bc00f812d038a1ee47d2867d1cbe2df2027cbed168600b46048409181e40740e48d0e8077009c5f6802f168600b421f8c09089e301419e8041172604bc21580eb0076128c6b9870518162c541c48f9516fa03940ad898317b2102480e812a8077302419e8b93025e10ac37d40278076009c18d8b7c804f013c0178b43087e30242278c05067a10ac013404f950212fc2fa803b005e10fc604844f180a0cf40208b93025e03ac6b9870518162c541c48f9516fa01f4027826b003d013e09b80d906f6303c5a1809d03fe2eda01dcad1087e01546b9803b009e300201dc137005e2d0c016843f1812113c602833d172604bc0758fa518020a3458a8bcf02c601dc7a085770ce22f6401d8341181d015621f8a81097e17d460580510209013e5c98b7d02ba00ca026c055009d00be2288449172603ac540802f009a12fc20d8c0a805f2a040178bb704e61be2075c0c9018202ec6038ad10e0a2c52026cbed087e30242278c05067a01045c9812f085603ac0278d7318022e4c097804f09462fb4026869b181e058c1ae81ce81d704cc0758a81037607240e08bcf181e2edc14385c281f70d1c07d8e5d180d04b658a8b9317da04b400f807704d715dc6004071824a10bc6018c0f067e00ac01e826b17b209ec14286fd0d9e1b2c36c807100ba13cc27a8519073e2f3c13c805884f700f46078c03085e04941358bd908ba0cfc015827b0db21bdc235901d0a3e193406082ef172509ee1358bd9067e00ac038805d09e613d42888513073e2f3c68782799e2202e458a426b867e00ac06181c70c9e193468786d10db20a14288807084b702ec74c8b14847b2fb40dd81c9179e139460742118082012c7898c04839f06dc58a411d89c2381a07dc33d0686301417f8c0281e3303c1478287150203ec13d881d07fe096a00dc0f100360bbc5f640f186fa302406d828703a62a0409d80eb01da03c47a8834116ca2df475c8c05180e08842178b1502ea203200dc2a10036008c2008f00800b001472f406f9b1e04742f9831900d6174c212835f0af63bec296406b80d601bc0e7406b8af617cc18c8efb1b1e0664808806b05060074108809a832f065c26941b18fd224ca035c3190af6363c2f98efb0332404474c811d18c60da40c981cf00d60d7c1a98de508ae3e8c0d885cd2071073e18c85f3039d06661ae83df00e5047611e8411091a15ec2f983191df6363c631837304d60d741ef8389054e01cc08e8109026604ec1418f0104f2186c50382dd2092082c53f8a3114e2296c53e8a1d13a206ec1a1819884f3318c6c7835d0af617cc18c8efb07be01cc084813b054e0da40af859f1f1a0bda135c31918c615ec2f98efb2022019c3ce8d8f04f209dc1088e99073a0bc2033c0670212169c04d423d8af617cc18c8efb1b1e346c1ae852c8477133426582b884633cac1e3842f00e1081e0ed832e835b08847cc41538cca3e2c1d9838702a504e60d682c9121e04e4438810500260ec42b389110bc218843b082631a020fd43ee847e835b04e430c8483020904e61d8890f122a06b409c41059116004c46681e5117209341d885e9020a0f54376876118f20aec0d6c7df0027243c08283b11116004c26985870472)))) (q (q (ReplayFast.packedGroup 6 0x178c3a2402d834a123a015c55d00d10096178800905e5008e06883b680130bbc004822d052e00cc011817504420922011c2ef05da002411681551dfa31540d94009826a216c01182ed1e7200941058008804f082c0024023804605f417682ef04ae0b141249021066608b2012c2ef05da009401385f5004605f406d867b034e074c4018371030a11d430586850e263f1c2e98dcd064a069422a40278bea149c2ed851709761092012c0db02fa00940138047034d009e01282ed062e19ec64881a6804b0bb4177827d1076143c18b817e804705f417682ef048e09140118025004e106418b8252804f0bb40118fc9004a05541778695034a00cc0be824708ea17d4212867b034e32441c781750e263f1c2a485c91b41009601282ed00463f240138009062238fc0be824708ea17d412280db05de00ac6e68421015e3f1c7c1402b858208d4103834d062e142437f835100f5009e07c8022804b0bb479c402385da3ce4176802318aa082a011c2ed0009006e24383191b3215ec77d835a800b00140048027172500260028023001a2a040048b15017e02e405e8c0715a22f6460684b704960e1421040099d32001456880c5180e30341d984b719fe0e9a002c01b16ca00345a180e3023e04040118c0900362d94025842f180a10ac0028c07181a0d1c0068b43023e00b401e8a810cfa345c0048bed04ce06ec0e281c9176e2f3c5ec8c0f030a140419c83b9023a0ed410e85608013006c5b2803d001a2d0c016811f004630240028c07068e19f468b86770d02012c2178c05085600ac6068d7305de007c0e38c0f00763c1a002cc0d000a006c5b2800d168600240e68d60801300ac25180090caa3012004c009000a00ac25180231812006c5b2800d1686038c08f803d067a10bc746802f01ba009460180231812006c5b2842f067a00345a180e3023e04ac748804906e6147c3498c0e805f00345a1801b16ca073440c4009800a006c0118c0916ca00bc602842f073e2c540068b43006a00240e680dd01c6047c01e8e8d004a300c02e8e8b0db500d60118c09067a3014017c3ad181900160028c0c804b0d5401b40058056128c0118c09000a0cdc1a381b7180d00160158023006a30140128c071ae600140438ef502aa336400b8dac800b033c0118c0900362d94217800d1686047c0168b7d1d322b44002804d06b2303c3e78041005d0136002800d1686006c5b2803701c6047c01e8e8c806f06d4017814100e500960118c0900362d9425183b31c9a06dc5688355004900d60158023001a2d0c00d8b65006e00d45c98d731f4a2df40ac8818806b00ac1dd84a3019e3dc439890231e3e2b4471a8b7d011200d41a781b6806b006c5b2800d1686038c08f803d1502301c605800509fe15841c6834b09be139c01a8e8c800b006c5b2800d1686047c6018379000900de1dd84a30046302400d8b65001a2d0c071811f08563c4c60181010cfa19a436a8037180e35cc7b8902315a201d47af403781a60d3c1d784a107d500ae02580231812006c5b2800d1686038c08f803d085630342178c05020219f401b8f3d1e1e00ac603403780362d940068b4301c6047c080867f0e02008c604842f180a3034215805708da00dc5c98d61009a2fb480e81bb03362f3a026c03b181e01060e382ef17b100ee00d8b6506a61ecc58a816b180100de00d8b65001a2d0c071803b1aad008e00d8b65001a2d0c08f8031094600dc5c9802302ee00dc5c9803b803601045b24037806212d46064031807600c401b814321ee302c0aa8c53091e10341b68c5e806f006c5b28b93008200da018cb7d006e006c0188b6480830584600403b807643f45c9403b808200ea025c01b16ca00340898b42808330347d2801b21fe073401bc00d1686006c6b08b64804b0d74038400d801a00946038183181900c60b38c00804b0094006801b16ca00c45be8037016e036c06780d5003e2c545688165086e3024092834700960e7c1d18c051ba6300c02086830d0e352c33983151e7608dc786404180622df401b800d019e2c5421b8c0900362d9409280408097006c4008b64808303a40b2810e806f302c006809f181900d61f08c0e806300c40064025801a0094018d08b01da0232012cc0d001a00c45be8037180a302c226844700362d940748025180610dc6048343024a10ac006813b1502198c02085f504e600d44028bb70d0e1a2c136870117da11ac14e901d016e1e040ed82f0806f2df40128c0305f6006c5b280e9086e30241a181250856003402080350eba08c434186870d161b443698701006e0c3c02e846b06e614441cf83cd181e301c06e86928083003400d8b6502ca02840678b14806312c4605400d801a10dc604400d801a300c012c4191815003622e8b93181a03ac006801b16ca04841a1802517b2035c018804117da04f402585f106f630146b9842f05f602cc78a8b7d06e6396a025cc0f038606f45db8227179d010600680d7150207240e081bb181e2edc5e781850446201c64840259726031c01881c5004a2fb2018c45d001a010460680311ae643c4605403180362d94018842310e230147b881cc804b071c0df81b9176e2f3c13b80f11b5d0036606801b16ca2e4c0908ad10182302c20884191812300c1a1804b1ae601345be80e902b2013c012800d095a3012006c01f1f56) (q (ReplayFast.packedGroup 6 0x11c18c841f07fe02bc1fe8c63073e165401b8893030a06a4173906c80ff01f40338897073e34f41e1876e80fb019c44b84931b3a01ee44688930a36086a033c891008e35bc44a82c100f6224c6c7850d18c60c642c185f7208617843bb87750e3e1c3c2d186111bb60f2c22e83ff1b320e5421082e700ce064c085407b912235bc44a82c10b06011c44688930bee410c2ac851b1c6602047b6830908ba00fc16487e70d3d01e646a82cf125d01de1cb839a80e33c0401b40698f3e134a023c041008e01a40388077090e04e4498861b050208244844077808e4094038c03f008e01042438139091a01c444b81b112621da4390805d121224b42388075a1aa247a038c069007e17a40238041090e04e40388c610ed21d843b587210dd23404329807500f201dc238805d00f623b447883fb0be60c64631808f0c1101ee3218fd7050623fa03bc07711ee190c482407986ca0f4c39687631ab6161424083a9095601f409780a480ef01a401f8c610ec234040238bfb028e07bc1418d2312363d9c2694075925231843b08d01090e04e402e89030c8623d41b2872d06621202038c5e91122224c752876b00d6190c44483c504b901ae44383d3035101a6246892f091a0104499804700d2409401f4069890e04e42468047112a01a4495890708be17ec12f8fd70506167448e4069808212344998895090e04e4495806907f61814352803f0bca43543e08643123a134c47c818f0a36164c0f44069890e04e4246892b07f61814352803f0bca24942a8858121aa190c48e88f9031e07a2023c041090e04e42468047126601a404c892f0066117c2fd83f711ae05245fd87070de2344c08686b5007e082c2254069891a011c020893300d2190c47c406987f612340238041126601ac2468047008201a4499406b84c6082a034c36511ae22540f28619050200fc031c24d00ab00cc69686c51301011e02a804680bb17ec22f8334808f011c020888311b2232446a84870272178470c87690e3e0984469404780821234023805511aa178470c876b090e04e446a805d04ca026202ec0410c86236202ac48d0082011c019804d83ca0b3c0a486270d220aec38585b10ed61bb2023c8971126220c0198047059200d410540478292384c022c6270ec234043484041808a0104023805509a6013446a8d23028e1ffa026c57519c617dc2f08999009a38542c481471a4623243d0809880ab16442ba8703028e013446a80550b561f6c65f40559c321d8461f8979006501362f087f52129011e44988830bee17844cc8c4f19aa22240a390d51a4600cc4b281f309a501162468047091a010444a804d09a624bc2c8848d11ae121c09c845b0eee1c8430d8045120e0fec86a81cb123a00fc2b890290d7a0b0c28683ec808b17dc31e86f50ca60fdc0228cdd08be0d9c21984a9024203a434c814f1c821a3a026c0550099015e106877880ab1234023c92f1256123402088d7112a0b0482187770e421c7c023404d89a60b940194047890e04e42468e09007e11c448e857b1b1e0c9c286908111f1010602082e300650106019845b0ee6316431e870b034500fe460802f807e230c45f8567009200ec462802f116a163c1058f6c807f001c01785ef1e72122424588bf031222ca003c8c1027200ec462802f116a163c86187770ee61de43748cdb0ca6001c4598d211dc2331c62888b7063a0fd421840079ade012401d88c5005e22d4461820b000d00be01f88b1005e22dc01d88c5008e0104269804d11861234459836319ba162421488bc809b00fc458803b118a013c01788b707ee011c2ff8c6f0ec218746f3848f07f222ea020c03b118a00bc45b80470b2233741b188b3091a0134461403f8076231401788b707ee405c019402f807623140178033008222c4298803f1185010601d88c51042230c02085af0b6a0dfc45f40419042230c01d88c51bd22302017c03b118a013c09c83fb06de22f469387750e1e011c1cf878d0f22230402a845d081a00bc45d80410a3a230a020cd270ef2194c25484a70bfa0c2c02040558076231402783fb06de22f4693877319b61ddc3948033008e183422a831d0e3a429c28688bb1b1e22cc2478e1f18d622c2027c0470912013c45b8049116200ec46288c3201e22f42fe865f0065013e02388c1007623144cc84891185012602488be809b2664460404998a6230c02487730ca23a942f088c0809300ec4628d0d007623142fb88c0808f011c45888bf0076231462988c3009216ac2fe85ff1d4a22f445b8761006633f461f897909a5012645f803b118a011c4588c531186018c38f80971166159c2c1804906fd011e02680471185013601d88c5009714c401940498bce137445d4047917e011c01d88c50b06230482187770e3e012409383011d8501266b788b2808f04e402388b3006600ec46282af056e0b24666820a808f04e402388c3117e15a41b1803b118a160c6df88c1110222ec0f281e30e5e22dc1e584c0808f22fc01d8097118901062f087750ee61c3c3288e0307b500ee30388bf00be230c2b389c7006622d431b8c7f09a605cc01d88b0807b0da46c78c6302be165c035403b9182231401d85151a7a22f201dc8c51182181c4d98d1d0ef615fc16482d9118611e444040378a163ef4283402785ba009a01ac6190905008e1de8022805f) (ReplayFast.packedGroup 6 0x19440718c61105e22c4021c2c900bd010630585f709a608e42b581ed0bee08e42b585870086038c028808b0082363c4678f6706d6146c45882c90f3e044439f4051802225b484b8098808708e42b581e10fd640f41708777042a34c42cb80b91b1e03ea00cc2390ad607842c387b7020a03343dd88d906d61784220882f0246247c32089270a1a062c3b486a70d5a1c7c10085a9018a182c63184eb11d61514684807b0126141c10a85bb033e090c00c8217029608ea001c4d3000624c401980eb0fd63eec46090b311a9000e26986070006010c6f080788087230416880ea800734f402185870472000c488856b118203ac42187690d4e1c7c100879f02a216a483780910796000c47b835111ce00bc41440438c0e18641548f8320720dc43898468804307ec001c0031a7a42b46e380210c0e005426988f51242240c0518601063e13ec21a819f021a0182010c0031a7a42b46e3861900ae014449a89531286252c49c859306ca008418f8937218a1b9439283ab074a151c1e58043060a181c14840519b8e000c028896f13120b7c60b81a5182901462698dc7215a34f400185930146014416f8149163636ac5c040578192030c06380c1017a02fc1b287d71b020f42028c4d311a202cc4c487c71315008616685e9049a06aa001c015215a000c6e38051004202343a88155215a42dc3038d3d00ae07e2010d0ad000602dc02d8e6b096e181c6e380511a7a18640aa800902ea08cc67b85c7004202c4175829914da25fa058c0251fc6023a02dc6071a7a42b47eb825700b62682028c0b11c6a0142089cba31c223052087cd9118c200da013c0271b560b1a085c0cd041224c2013c1eb0169002e005802680f3002c03c4105801638fa045c00b01150406005820a81f7002c42040f980160ab2079c00b058103c6005886081df002c86f40ed80161ec2075c00b125d03a6005889481cb002c48340e38016235a070c00b1249037600588f881b7002c47440d7801624aa069c00b0f69033600589328193002c4ab40c7801626aa061c00b134903060058970817f002c4c940bd801626f205dc00b05b902e6005891c805b002c023802c8163360c71a84c4815710f43fe40a78bc217ec22f83351d49027e56d8b2b0b7e02c2038c5f300e100de01b8884810b33c4102896c80f707843538375040101c6631831300e101b62c181df0b45018e3fb892080bf0aa4012405b9bfa11ca014c6230c4a16bc2d8853700520aea02bccaf00da1ce202ac415082607f4578404f828a20c2017c0a7001735bc005888500162394031804f0a36238401784d300aa314c46382e1206e0864459404f80c6015400588e5005e134c2fb8885047215ac39a82e118a6231a017c00b1ade221402a800b1ade33ec4638063009e016c017404f809e3afc03180550272002c2fb861711ca0a0446e845f00ae4102027c05500c6017c16d804e80bf1224005805f00f618c4463407b98a605ec245405f806636fc031802f00160154171805f0afa2394470871b1109017e02a80631b7e00bc171824d0bee18b431985c705921afc387805f1cd201ec60c405f805e17947e58524809f027c012400b98a6002c027813900be0a4c02a405f80c6015446985832086049c3bb404f9b16002e0058c5300aa18dc05580630e5623d448c88d3053622441b080848017013c05c8c5305b604e402a80630c2e002c02f8039050223fa02fc5690bee017a005c06300aa04e42fb8617049e24642f1828106c6002c22f8cdd041a16442c4875b09a63f2c49040b998a602e402a83730c6e265401940b980c6015402781390dd6314c467888d00c600bc02a805b80b600ca027c05500c6185c68590b51e7232ac02782c90ac602e42c6840508f6220a05cc9191122234c1b180850b221624269811b124102160f284c70d75017e127824080ab018c05c802f05b2017c46c8085112e079416588d9005e09341b180548173017c49690b502720b6404280630c2e00e41408098816f069473540b39272028c4c440858c3a35bc04240639ade314c44988d503ca239c02f893106c6018c31789291236160c7ea811480c70b2416d80631181025604a8138814f011c24740a5982a083c59440a180ee06646cc409f8552027c11a82a1000a00fc2f2862f0bee3b642b18c53061a160c768851b0689027e17a807f80fe0024154803f0bca0bac317801f05420aac04f8583014211640fb888d0a360742050c2eb0c5e067204fc07f05520bac0028c53061901fe03f8009003e0aac16482a9007e082c04f8c5f188e01ac62a81871dea134c571820f04d22c02040c081055200fc175809f1e72009a04fc00505560aa462f806b030e02765a2826917790206154803305d600140408c5518a609541564081800a0aa4040408f8452065a046c407022d02261fd881081033ce4105407f85d6001203ec74d0bb224a203dc3510f1624a2035cc8d1b5e03bc16240679dfa4122032c051098900de448803700ca04e40338d6f112a01ac44940779b1e0c642bd8d9907360d7473d406580ce225c30c804706d2166c032857b063201dc1ec406580ce00dc03d8065112901ee033805f112d01964468de70ece1c3c09c8897112601943218888806f019c44b8037110e1254681807a806f35bc44a839f00fa01fc6c7850d0ede17cc03388970006))) (q (q (ReplayFast.packedGroup 6 0x160c2b38078808b12e4019403b982e05a45954035852e08843a8402989a608e4074401d8bc217a4460400783f6134c0148607003a001a014c643000f080c30380210c8a155462f89a1000e00bc6d580a5003d0076656902e8037006c00e8029006a051c06b88f511221cb4183401d803a035c4948e130042190c09c805d120500d600e80d71252384c3b08d0117f600d43218902806b007406b89291c261d8468089a28053007401980d711a605240228028803b006c06b801d059a0b2401a803a803b006c46980d7204a00ec1688890803724b406b801b09862394019863719c6331447a89791a4e134c49080470852150a00dc01b123200cc06b801d008e134c8608978808f0b240198c55001a055400c830d05c6052450f8280803b035c48c85e712ca00cc31b85430c4242cc3b0803f112230fc7dd8d2700c5006e00e801b0092318c6c781d70632011c243864b084211dc41a835b0e45011e6c7804718c6007418c802f106a1082023c0470092006c00e804d0aa6016a026c31900e200bc325404786d2006c6318d8f03ae01bc2cb804c803b00746c78c6303ae011c296859706d2006c026c0d70b8a186c4b0804c803b012400d8c631b1e075c4b48f01003a011c296805109322ac430585f306061774205807680a3180c2ca8070808f318c6c781d7003618a200ecc631b1e075c00d80490c52121c6318d8f03ae0c64296801d015e04fc3ce401d890e318c6c781d7032a007418c80710e46155c1f3809a8037011c63181931b1e075c18c857b00361efc21085d307fe0afc1af82e71b320e6c06c808300e620d423b8c8f07e1006e63181931b1e075c2f9810702120b9c00d80a080933674024855b00a2016e017807680a310ac18c837300de0cac2798a9706462a32026c0bb0009012663182811b1e075c2f9860d07f637542ee4043806216fa011c2c900b6242200accaf0119004e012800705ed003e06781f10159001e02682d50c36004c0198015000e00244988049019a225c02185750ed2014406880230a8a15346688f991e3224b461e800f124d01460178112809b004c00a88d90026013400a80cc809f1d446ca80fc809b004c0198015009a225a009c013009e0032009c2d5006608d416480130092019c17284d300d2160c07980790f82014203cc5e91eda3bac2fe87c1124501a649480d7112217dc2f287c10aea4184775406780ce24a406b88911c4a354a033d09d0b061ddc3b9871f0ca241bc02180db008e3052011c0230ed9013e164847a802b00540fd89c70eaa26cc0048007006204e40038619001215142cd849d011a3e6c0178c3301be1a741f440318ea23cdc046402d815200ca003c02f186d00060038031009e26a40a18181019e019c6b2800108ba05c4494802d00d2110c1e090cb133a269c06185f70bc23132034c007009e183470b8c99017500b601880070012013c4d481430302033c7a680d51aca0004164845d02e210fc21e843b027200cc06b817500d21df401688e5015603d43df8e89054a08ba033d04b1dde34f40b6404f86ee00c625a84bb186d001e00380210101001e87e837700f20bac027814310b60aac30682a919fe08941ab80cf000e00cc269807b0062023c146828902ea3be43be806715c6203c0ca8269012a2f0203dc96d011e409c005407985d60aa462a800a809f07741af804f07f63ed42978d3d0be60bac00282a9000e2044077807f01e101ae035810080db027400240698ae60642030c4ef0691006600c809880bf006404c83ef02aa1eaa02cc02501020bd2028c0d7008301440754019808201644968059112e033408289310bc219043b3870f0032134c21585350f761edc006805f21ae249c2a586130b02110435c846308c206ec216823f049a3c8a02fc4450015010602f800d00820b3c03085e10eae24a2020c0590016017c07580d700a211140204061859e19043b0818d0065017e02c80e91122225c185889280b7369c475405980ae128c2159030808717a4087400d81c623542f088d300b623240218e3b0ed21d843948c3f001a02646bf905b03422362006c0e311a623542f080590272016c0218e3b0ec230fc00888c7119205ec23790c3090e0fec46c8df90c1218142498ce904e2003202dc8d300b623642c188d50bee038c2b385e100863baa02dc0591b8e04e202cc8d300c2235402d805911b2038c2b3805f09463a943b48069014e0262034c71f0e52166c24b80f711a217e412c406191aa016c02c88d90946038c1b488c700720f5c04c895501ee234202fc0e30bc2235202dc8d51192038c2f080331ab6234a02cc0e311a60c2c46a4057804204e2021c04304be0402028c0e10a2a17dc02b805101c6016406e902b0b161ddc0728e450e520a843e984f880b3014402c80e2801f1ca438f84f9138a067c11a800e80b314542fb85830c721ddc394871f09f2067c02c859f001e03cc278405980d203a202bc5e5007e00cc859805705c6038a02bc5f719861dcc62c80e10a2a1ccc0cf85e5007e16c485980e901c6079415a82c9034e261a028c5150992034c07685f70b0603cc01982e30e6a330c71e865d00da079c0e287770eea1dcc19e80cb026231641e480592076093436f845312b210b483282fd07423d6a021c043007d01062fb84d3047215ac2c380410a1a1e7c39a873d05c2) (ReplayFast.packedGroup 5 0x1c4848005021604e2002c00b000a002400687e50f96004401281d900660f943f0804300c9004600580010032000c16a803f0bca134c00280070c360044066889700463d9c01e891e8023000400c80070066002c00182d5007e179400682e9059208d400480f30a6a134c2c384a30c720b940f6853f0eea2e5c5f7873501a603b438782a300c1003600580010032000c07984d3000e007c02c823900520b2401540098016000400c80070012007c02c82c90025002e000801918aa0b240028001003203cc704803f000e002c0668931112e17a4248802307f2247a005c0010032001c29a8e090b0618e43b98651003a1f04020400580020064003853501e6002c00282c9001a007c00981eb0022160c31c87730ca2007474a80408023000400c8007002200d4066401380020064079800709a6000c0168028801b00cc00080190012095c027800d004e1f9400a400d8406002400282e9000200640088d231b2a12cc00b809e800b002c01f80010032001c019800501f2009477e806b03aa09bc036400b802600060008567001600cc00680970042134c00182e50a0a40b43bb82c9006e1c7c7dd82390f3e00fc4e2825102990086006800b000231541648047045600fa006c00b001a001c44b8001007e24c42488074801b08ac005c00b0042017c006804b000300c432180070002002a018c0cd006603ac82187770e3e01042fb858301e603a401880e709a5000e0018892806b23ac0058007007e225c498849101fe247a018c99105ca1ddc04286ad18e20372016c239005740b444b4017834a00ac262846f003200b400f80170b9e00cc79b80311f32087c0b78034802f33640d2802b098a00b400f80331e6e00c404381ad002e0a7a016c1a50056131479b8b6f08de00641578ba3024208d425182f700a61a5c33c86c7193a2d2c024827704ea097c5e2800503ea0b4a015cfa5096e06940898032803b0074310400180ae001c0aa80010946040c24d40218206002a007c01d0c3d000660b8001004200b45c480330056003c01d402b8066003417190e0801f348c0074013a1660062000c00115620064140800a80030004019840f0002011409c802f19a2348c026802b102e05e2000c051188e014402289a919fe1e54004800105d6004c04485f30a5e01f2028c045026a2ac400585f500a217341fd882480a3002c2fa804515620a2c1408012808b0144022803300aa0094067904c80a3011402880330002015408c8019005e06ba028c61b00663344691854d0aaa011441380548027004c02889b700250146019803b1bfa2e22026c5550abe02d401583be8093323484582f6808f)) (q (ReplayFast.packedGroup 1 0x1944000801901e60c2c0078e09000500160008019000e00140048139005e30dc24c90410ef2194c075803908be38cc24280db0aca02e2004c0010032) (ReplayFast.packedGroup 0 0x6c00480010006039418589048007001400490410ee6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23637 : (runProg 6 (evenMask 217) (s23637,get4 s23637 0) p23637).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h45 h46 h47 h64 h78 h79 h86 h91 h95 h96 h106 h109 h120 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s23637 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4298 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1100,Z6174,Z1100,Z1100⟩,⟨(R u121 Z2123 121),(R (R (R Z7740 u64 64) u95 95) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4752 u14 14) u78 78) u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1337,(R (R Z6568 u64 64) u128 128),Z1337,Z1337⟩,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z3422⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4871 u14 14) u78 78),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u65 Z1692 65),(R (R Z6958 u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2649,Z3732⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5412 u120 120) u124 124),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1954,(R (R (R Z7369 u64 64) u95 95) u128 128),Z1954,Z1954⟩,(R u53 Z2807 53),(R (R (R Z3974 u14 14) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4506,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1161,Z6270,Z1161,Z1161⟩,⟨(R u106 Z2184 106),(R (R Z7817 u64 64) u128 128),(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z281,(R (R Z4775 u14 14) u78 78),Z281,Z281⟩,⟨Z1394,(R (R Z6670 u64 64) u128 128),Z1394,Z1394⟩,(R (R Z2453 u79 79) u109 109),Z3505⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4894 u14 14) u78 78) u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1787,(R (R Z7021 u64 64) u128 128),Z1787,Z1787⟩,Z2684,Z3780⟩,⟨⟨(R Z938 u27 27),(R Z5743 u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1978,(R (R Z7483 u46 46) u47 47),Z1978,Z1978⟩,Z2878,(R (R Z4023 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4658 u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1203 u32 32),(R (R Z6346 u64 64) u128 128),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2223,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4796 u14 14) u78 78) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1481,Z6781,Z1481,Z1481⟩,(R Z2501 u128 128),Z3594⟩,⟨⟨(R u68 Z589 68),(R Z5007 u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u4 Z1831 4),Z7122,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2735 53),Z3829⟩,⟨⟨(R u4 Z984 4),(R Z5866 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2025,(R (R Z7556 u64 64) u128 128),Z2025,Z2025⟩,(R u121 Z2930 121),(R Z4098 u79 79)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4722 u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1290,Z6450,Z1290,Z1290⟩,Z2250,Z3359⟩,⟨⟨Z387,(R (R Z4843 u14 14) u78 78),Z387,Z387⟩,⟨Z1568,Z6899,Z1568,Z1568⟩,Z2599,Z3675⟩,⟨⟨Z711,(R (R Z5144 u86 86) u120 120),Z711,Z711⟩,⟨(R u53 Z1874 53),Z7242,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2752 117),Z3873⟩,⟨⟨(R u53 Z1027 53),Z6078,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2061,(R (R Z7672 u64 64) u128 128),Z2061,Z2061⟩,(R u57 Z2947 57),(R (R Z4178 u86 86) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4310,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1132,Z6186,Z1132,Z1132⟩,⟨(R u106 Z2166 106),(R (R Z7762 u64 64) u128 128),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4759 u14 14) u78 78) u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u91 Z1369 91),(R (R (R Z6597 u64 64) u95 95) u128 128),(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R u106 Z2386 106),Z3428⟩,⟨⟨(R u106 Z482 106),(R (R Z4875 u14 14) u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1712,Z6976,Z1712,Z1712⟩,Z2662,Z3738⟩,⟨⟨(R u65 Z845 65),(R Z5538 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1965,(R (R (R Z7396 u47 47) u64 64) u128 128),Z1965,Z1965⟩,(R u53 Z2817 53),(R (R Z3982 u14 14) u78 78)⟩⟩,⟨⟨⟨Z35,Z4530,Z35,Z35⟩,⟨(R Z1176 u95 95),Z6294,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2188 106),(R (R Z7837 u46 46) u47 47),(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3203⟩,⟨⟨Z304,(R (R (R Z4780 u14 14) u78 78) u120 120),Z304,Z304⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z6694 u46 46),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3534⟩,⟨⟨(R u4 Z560 4),(R (R (R (R Z4898 u14 14) u78 78) u120 120) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1805,(R (R (R Z7033 u46 46) u64 64) u128 128),Z1805,Z1805⟩,(R Z2715 u120 120),Z3789⟩,⟨⟨(R u91 Z952 91),(R (R Z5811 u120 120) u124 124),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z2001 u47 47),(R Z7503 u95 95),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R Z2883 u64 64),(R (R Z4032 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4681 u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1231 u86 86) u120 120),Z6358,(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,Z2228,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨(R u4 Z352 4),(R (R Z4815 u14 14) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1500,Z6823,Z1500,Z1500⟩,(R u57 (R u53 Z2518 53) 57),Z3611⟩,⟨⟨(R u45 Z615 45),(R Z5011 u79 79),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R u4 Z1837 4),(R (R Z7162 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2739 117),Z3837⟩,⟨⟨(R u4 Z990 4),Z5958,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2029,(R (R Z7566 u64 64) u128 128),Z2029,Z2029⟩,(R u121 Z2935 121),(R Z4114 u79 79)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4737 u14 14) u78 78) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1305,Z6474,Z1305,Z1305⟩,(R Z2264 u42 42),Z3376⟩,⟨⟨(R u1 Z398 1),(R (R Z4847 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1643 96),(R Z6908 u95 95),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2607,Z3684⟩,⟨⟨Z719,(R (R Z5188 u86 86) u120 120),Z719,Z719⟩,⟨(R u117 Z1900 117),(R (R (R Z7264 u64 64) u95 95) u128 128),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2756 53),Z3877⟩,⟨⟨(R u117 Z1062 117),(R (R Z6100 u64 64) u128 128),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2077 u120 120),(R (R (R Z7686 u47 47) u64 64) u128 128),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u57 Z2953 57),Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4470,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1143,Z6214,Z1143,Z1143⟩,⟨(R u106 Z2175 106),(R (R (R Z7781 u64 64) u95 95) u128 128),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R Z3073 u64 64)⟩,⟨⟨Z228,(R (R (R (R Z4764 u14 14) u78 78) u86 86) u120 120),Z228,Z228⟩,⟨(R u91 Z1377 91),Z6634,(R u91 Z1377 91),(R u91 Z1377 91)⟩,Z2432,Z3462⟩,⟨⟨Z515,(R (R (R Z4886 u14 14) u78 78) u124 124),Z515,Z515⟩,⟨(R u106 Z1743 106),(R (R Z6991 u64 64) u128 128),(R u106 Z1743 106),(R u106 Z1743 106)⟩,Z2668,Z3758⟩,⟨⟨Z885,(R Z5577 u120 120),Z885,Z885⟩,⟨Z1970,Z7442,Z1970,Z1970⟩,(R u53 Z2821 53),(R (R Z3987 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4546,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1180 u95 95),Z6312,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2210 u47 47),(R (R Z7843 u46 46) u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R Z3207 u128 128)⟩,⟨⟨Z330,(R (R Z4785 u14 14) u78 78),Z330,Z330⟩,⟨Z1455,(R (R (R Z6708 u47 47) u64 64) u128 128),Z1455,Z1455⟩,Z2484,Z3547⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4902 u14 14) u78 78) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1815,Z7042,Z1815,Z1815⟩,(R u53 Z2721 53),Z3803⟩,⟨⟨(R u91 Z961 91),Z5856,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2011,Z7516,Z2011,Z2011⟩,(R u57 Z2918 57),(R (R Z4041 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4694 u120 120),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u121 Z1268 121),Z6378,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2234,Z3331⟩,⟨⟨(R u68 Z366 68),(R (R Z4821 u14 14) u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1518,(R (R Z6847 u64 64) u128 128),Z1518,Z1518⟩,(R u121 (R u117 Z2544 117) 121),Z3633⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z5044 u79 79) u124 124),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u68 Z1853 68),(R Z7179 u95 95),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2743 117),Z3858⟩,⟨⟨(R u68 Z1006 68),Z5992,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2035,(R (R (R Z7604 u64 64) u95 95) u128 128),Z2035,Z2035⟩,(R u121 Z2939 121),(R Z4134 u86 86)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4744 u14 14) u78 78) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1320,Z6496,Z1320,Z1320⟩,(R u106 Z2270 106),Z3385⟩,⟨⟨(R u65 Z422 65),(R (R Z4853 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z6929 u47 47),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,Z2611,Z3719⟩,⟨⟨Z758,(R Z5308 u120 120),Z758,Z758⟩,⟨(R u117 Z1913 117),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2760 53),Z3881⟩,⟨⟨(R u117 Z1069 117),Z6118,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2081 u120 120),Z7706,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u121 Z2979 121),Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4494,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1153,(R (R Z6232 u64 64) u128 128),Z1153,Z1153⟩,⟨(R u106 Z2180 106),(R (R (R Z7796 u64 64) u95 95) u128 128),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z251,(R (R Z4768 u14 14) u78 78),Z251,Z251⟩,⟨(R (R u91 Z1389 91) u95 95),Z6654,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,(R Z2448 u109 109),Z3471⟩,⟨⟨(R u91 Z535 91),(R (R (R Z4890 u14 14) u78 78) u120 120),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u106 Z1755 106),(R Z7007 u95 95),(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2675,Z3763⟩,⟨⟨Z914,(R Z5676 u120 120),Z914,Z914⟩,⟨Z1974,(R (R Z7467 u64 64) u128 128),Z1974,Z1974⟩,(R u117 Z2845 117),(R (R Z4006 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4606 u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1186,Z6330,Z1186,Z1186⟩,⟨Z2219,(R (R (R Z7851 u46 46) u64 64) u128 128),Z2219,Z2219⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R u4 Z335 4),(R (R Z4792 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1471 u61 61),Z6725,(R Z1471 u61 61),(R Z1471 u61 61)⟩,Z2491,Z3587⟩,⟨⟨(R u68 Z581 68),(R (R Z4975 u79 79) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1822 4),(R (R Z7081 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2726 53),Z3823⟩,⟨⟨(R u4 Z976 4),(R Z5860 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2020,(R Z7533 u95 95),Z2020,Z2020⟩,(R u57 Z2926 57),(R (R Z4046 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4702,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z6398 u64 64) u128 128),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2239,Z3352⟩,⟨⟨(R u68 Z373 68),(R (R Z4825 u14 14) u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1533,(R (R (R Z6880 u46 46) u64 64) u128 128),Z1533,Z1533⟩,Z2576,Z3642⟩,⟨⟨Z706,(R (R Z5069 u86 86) u120 120),Z706,Z706⟩,⟨(R u68 Z1860 68),(R Z7193 u95 95),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2748 117),Z3862⟩,⟨⟨(R u68 Z1013 68),Z6022,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2052,(R (R Z7651 u64 64) u128 128),Z2052,Z2052⟩,(R u121 Z2943 121),(R Z4162 u86 86)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R (R Z4748 u14 14) u78 78) u79 79) u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1331,Z6514,Z1331,Z1331⟩,(R Z2293 u124 124),Z3413⟩,⟨⟨(R u65 Z430 65),(R (R Z4857 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1659,(R Z6943 u47 47),Z1659,Z1659⟩,Z2635,Z3726⟩,⟨⟨(R Z783 u32 32),(R Z5369 u120 120),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1937,(R (R Z7306 u64 64) u128 128),Z1937,Z1937⟩,(R u117 Z2784 117),Z3885⟩,⟨⟨Z1090,Z6146,Z1090,Z1090⟩,⟨(R u57 (R u45 Z2102 45) 57),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,(R u57 Z3001 57),Z4286⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4302 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1129,Z6178,Z1129,Z1129⟩,⟨(R u121 Z2125 121),(R (R Z7747 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4754 u14 14) u78 78) u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1338,(R Z6577 u95 95),Z1338,Z1338⟩,(R (R (R u45 Z2320 45) u46 46) u61 61),Z3424⟩,⟨⟨(R Z464 u42 42),(R (R (R Z4872 u14 14) u78 78) u120 120),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u65 Z1698 65),Z6965,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2659,Z3733⟩,⟨⟨(R u1 Z814 1),(R Z5414 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1961,(R (R Z7387 u64 64) u128 128),Z1961,Z1961⟩,(R u53 Z2808 53),(R (R (R Z3975 u14 14) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4507,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1162,Z6274,Z1162,Z1162⟩,⟨(R u106 Z2185 106),(R (R Z7822 u64 64) u128 128),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R (R (R Z3181 u46 46) u61 61) u64 64)⟩,⟨⟨Z301,(R (R Z4777 u14 14) u78 78),Z301,Z301⟩,⟨Z1409,(R Z6674 u46 46),Z1409,Z1409⟩,Z2454,Z3527⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4895 u14 14) u78 78) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1789,(R Z7024 u47 47),Z1789,Z1789⟩,Z2690,Z3784⟩,⟨⟨(R Z941 u27 27),(R (R Z5747 u120 120) u124 124),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1984,(R (R (R Z7485 u46 46) u64 64) u128 128),Z1984,Z1984⟩,(R Z2880 u64 64),(R (R Z4025 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4666,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1208 u32 32),(R (R Z6348 u64 64) u128 128),(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2224,(R Z3258 u128 128)⟩,⟨⟨(R u4 Z346 4),(R (R Z4797 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1495 u95 95),(R (R Z6792 u64 64) u128 128),(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R Z2505 u128 128),Z3595⟩,⟨⟨(R u68 Z590 68),(R (R Z5008 u79 79) u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u4 Z1833 4),(R (R Z7136 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R (R u53 Z2736 53) u61 61),Z3830⟩,⟨⟨(R u4 Z986 4),(R Z5867 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2026,(R Z7562 u46 46),Z2026,Z2026⟩,(R u121 Z2932 121),(R Z4102 u79 79)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R (R Z4733 u14 14) u78 78) u79 79) u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1299,(R Z6458 u95 95),Z1299,Z1299⟩,Z2252,Z3372⟩,⟨⟨(R u1 Z389 1),(R (R Z4844 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1569,(R (R Z6900 u64 64) u128 128),Z1569,Z1569⟩,Z2601,Z3680⟩,⟨⟨Z713,(R Z5176 u86 86),Z713,Z713⟩,⟨(R u53 (R u45 Z1879 45) 53),(R (R Z7247 u64 64) u128 128),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,Z2753,Z3874⟩,⟨⟨(R u53 Z1030 53),Z6082,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2065,(R (R Z7677 u64 64) u128 128),Z2065,Z2065⟩,(R u57 Z2948 57),(R Z4182 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4398,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1134,Z6190,Z1134,Z1134⟩,⟨(R u106 Z2169 106),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4761 u14 14) u78 78) u86 86),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u91 Z1370 91),(R (R Z6626 u64 64) u128 128),(R u91 Z1370 91),(R u91 Z1370 91)⟩,Z2388,Z3430⟩,⟨⟨(R Z487 u78 78),(R (R Z4883 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1718,Z6980,Z1718,Z1718⟩,Z2665,Z3739⟩,⟨⟨Z864,(R Z5555 u120 120),Z864,Z864⟩,⟨Z1966,(R (R Z7397 u64 64) u128 128),Z1966,Z1966⟩,(R u53 Z2818 53),(R (R Z3984 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4534,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1177 u95 95),Z6298,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2189,(R (R (R Z7839 u46 46) u64 64) u128 128),Z2189,Z2189⟩,Z3204⟩,⟨⟨Z323,(R (R (R Z4781 u14 14) u78 78) u124 124),Z323,Z323⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3536⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4899 u14 14) u78 78) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1808,(R (R (R Z7035 u47 47) u64 64) u128 128),Z1808,Z1808⟩,(R Z2716 u124 124),Z3791⟩,⟨⟨(R u91 Z954 91),(R Z5812 u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z2003 u47 47),Z7506,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u57 Z2914 57),(R (R (R Z4034 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4682 u124 124),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1235,(R Z6366 u95 95),Z1235,Z1235⟩,Z2230,(R Z3263 u95 95)⟩,⟨⟨(R u4 Z353 4),(R (R Z4817 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1505,Z6827,Z1505,Z1505⟩,(R u57 (R u53 Z2524 53) 57),Z3613⟩,⟨⟨(R u45 Z618 45),(R (R Z5025 u79 79) u120 120),(R u45 Z618 45),(R u45 Z618 45)⟩,⟨(R u4 Z1838 4),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2740 117),Z3839⟩,⟨⟨(R u68 Z999 68),Z5970,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2030,(R (R Z7577 u64 64) u128 128),Z2030,Z2030⟩,(R u121 Z2936 121),(R Z4122 u86 86)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4739 u14 14) u78 78) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1308,Z6486,Z1308,Z1308⟩,(R Z2266 u42 42),Z3380⟩,⟨⟨(R u65 Z415 65),(R (R Z4848 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1644 96),(R Z6914 u47 47),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2608,Z3686⟩,⟨⟨Z722,(R Z5204 u120 120),Z722,Z722⟩,⟨(R u117 Z1903 117),(R (R Z7277 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2757 53),Z3878⟩,⟨⟨(R u117 Z1064 117),Z6102,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2078,(R (R Z7687 u64 64) u128 128),Z2078,Z2078⟩,(R u57 Z2955 57),(R Z4238 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4478,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1146,(R Z6218 u46 46),Z1146,Z1146⟩,⟨(R u106 Z2176 106),(R (R (R Z7786 u64 64) u95 95) u128 128),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R Z3074 u64 64)⟩,⟨⟨Z238,(R (R (R (R Z4765 u14 14) u78 78) u86 86) u124 124),Z238,Z238⟩,⟨(R u91 Z1381 91),(R Z6642 u47 47),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2433,Z3467⟩,⟨⟨(R Z517 u27 27),(R (R Z4887 u14 14) u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1744,Z6999,Z1744,Z1744⟩,Z2670,Z3759⟩,⟨⟨Z899,(R Z5582 u120 120),Z899,Z899⟩,⟨Z1971,(R (R Z7452 u64 64) u128 128),Z1971,Z1971⟩,(R u53 Z2822 53),(R (R Z3988 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4594,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1181 u95 95),(R Z6314 u95 95),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2212 u47 47),(R (R (R Z7845 u46 46) u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z332 u79 79),(R (R Z4787 u14 14) u78 78),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1461,(R (R Z6710 u64 64) u128 128),Z1461,Z1461⟩,Z2485,Z3550⟩,⟨⟨(R u68 Z574 68),(R (R Z4903 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1816,(R (R Z7052 u64 64) u128 128),Z1816,Z1816⟩,(R u53 Z2722 53),Z3805⟩,⟨⟨Z966,(R (R Z5857 u120 120) u124 124),Z966,Z966⟩,⟨Z2012,(R Z7518 u46 46),Z2012,Z2012⟩,(R u57 Z2920 57),(R (R Z4042 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4697 u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 Z1270 121),Z6382,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2235,Z3337⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4822 u14 14) u78 78) u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z6850 u95 95),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3635⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z5047 u79 79) u120 120),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u68 Z1854 68),(R Z7185 u47 47),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2744 117),Z3859⟩,⟨⟨(R u68 Z1008 68),Z6006,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2038,(R (R Z7632 u64 64) u128 128),Z2038,Z2038⟩,(R u121 Z2940 121),(R Z4142 u86 86)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4745 u14 14) u78 78) u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1322,(R Z6498 u95 95),Z1322,Z1322⟩,(R u106 Z2272 106),Z3386⟩,⟨⟨(R u65 Z424 65),(R (R Z4854 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z6931 u64 64) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,Z2613,Z3721⟩,⟨⟨Z765,Z5333,Z765,Z765⟩,⟨Z1924,(R (R Z7292 u64 64) u128 128),Z1924,Z1924⟩,(R u53 Z2761 53),Z3882⟩,⟨⟨Z1082,Z6126,Z1082,Z1082⟩,⟨(R Z2082 u120 120),Z7721,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u121 (R u106 Z2980 106) 121),Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4498 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1155,Z6250,Z1155,Z1155⟩,⟨(R u106 Z2181 106),(R (R Z7807 u64 64) u128 128),(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4770 u14 14) u78 78),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z6662 u47 47),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,(R (R Z2449 u79 79) u109 109),Z3472⟩,⟨⟨(R Z541 u79 79),(R (R (R Z4891 u14 14) u78 78) u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1761,(R (R (R Z7008 u64 64) u95 95) u128 128),Z1761,Z1761⟩,Z2677,Z3775⟩,⟨⟨(R Z915 u86 86),Z5700,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1975,(R (R Z7473 u64 64) u128 128),Z1975,Z1975⟩,(R u117 Z2846 117),(R (R Z4008 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4610 u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1189,(R Z6334 u46 46),Z1189,Z1189⟩,⟨Z2220,(R (R (R Z7852 u47 47) u64 64) u128 128),Z2220,Z2220⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u4 Z339 4),(R (R Z4793 u14 14) u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1472 u61 61),Z6733,(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2493,Z3589⟩,⟨⟨(R u68 Z583 68),(R Z4991 u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u4 Z1825 4),Z7093,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2728 53),Z3826⟩,⟨⟨(R u4 Z978 4),(R Z5861 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2021,(R Z7537 u95 95),Z2021,Z2021⟩,(R u57 Z2927 57),(R (R Z4047 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4713 u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6412,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2241,Z3353⟩,⟨⟨(R u68 Z377 68),(R (R Z4838 u14 14) u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1539 96),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u96 Z1539 96),(R u96 Z1539 96)⟩,Z2581,Z3644⟩,⟨⟨Z707,(R Z5081 u86 86),Z707,Z707⟩,⟨(R u68 Z1862 68),(R Z7199 u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2749 117),Z3863⟩,⟨⟨(R u68 Z1015 68),(R (R Z6026 u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2053,(R (R (R Z7659 u64 64) u95 95) u128 128),Z2053,Z2053⟩,(R u121 Z2944 121),(R Z4166 u86 86)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R (R Z4749 u14 14) u78 78) u79 79),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1334,Z6526,Z1334,Z1334⟩,(R u45 Z2313 45),Z3415⟩,⟨⟨(R u65 Z431 65),(R (R Z4858 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1663 1),(R (R Z6945 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2639,Z3727⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5389,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1943,(R (R Z7342 u64 64) u128 128),Z1943,Z1943⟩,(R u117 Z2785 117),Z3886⟩,⟨⟨Z1091,Z6150,Z1091,Z1091⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7733 u95 95),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 Z3002 57),Z4290⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4303 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1130,Z6182,Z1130,Z1130⟩,⟨(R u106 Z2163 106),(R (R Z7753 u64 64) u128 128),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4756 u14 14) u78 78) u86 86),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1339,(R Z6582 u95 95),Z1339,Z1339⟩,(R (R (R u45 Z2321 45) u47 47) u61 61),Z3425⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R (R Z4873 u14 14) u78 78) u124 124),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u65 Z1700 65),Z6969,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2660,Z3735⟩,⟨⟨(R u65 Z840 65),(R Z5416 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1963,(R (R Z7391 u64 64) u128 128),Z1963,Z1963⟩,(R u53 Z2809 53),(R (R (R Z3976 u14 14) u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4518,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1165,Z6286,Z1165,Z1165⟩,⟨(R u106 Z2186 106),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z302,(R (R Z4778 u14 14) u78 78),Z302,Z302⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z6678 u47 47),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,Z2472,Z3530⟩,⟨⟨(R u4 Z555 4),(R (R Z4896 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1799,(R (R Z7026 u64 64) u128 128),Z1799,Z1799⟩,(R (R Z2713 u120 120) u124 124),Z3786⟩,⟨⟨(R Z942 u27 27),(R Z5748 u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1998 u47 47),(R (R (R Z7487 u47 47) u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R Z2881 u64 64),(R (R Z4026 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4674,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 Z1213 96),Z6350,(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2225,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨(R u4 Z347 4),(R (R Z4798 u14 14) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1496 u95 95),(R Z6797 u95 95),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R Z2506 u128 128),Z3596⟩,⟨⟨(R u68 Z592 68),(R (R Z5009 u79 79) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u4 Z1834 4),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2737 117),Z3833⟩,⟨⟨(R u4 Z987 4),(R (R Z5869 u120 120) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2027,(R (R (R Z7563 u46 46) u64 64) u128 128),Z2027,Z2027⟩,(R u121 Z2933 121),(R (R Z4106 u79 79) u120 120)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4734 u14 14) u78 78) u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1300,Z6466,Z1300,Z1300⟩,Z2259,Z3373⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4845 u14 14) u78 78) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1573,Z6901,Z1573,Z1573⟩,Z2602,Z3682⟩,⟨⟨Z716,(R (R Z5179 u86 86) u120 120),Z716,Z716⟩,⟨(R u53 (R u45 Z1885 45) 53),(R (R Z7256 u64 64) u128 128),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,(R u53 Z2754 53),Z3875⟩,⟨⟨(R u53 Z1032 53),Z6094,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2067,(R (R Z7681 u64 64) u128 128),Z2067,Z2067⟩,(R u57 Z2950 57),Z4190⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4406 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1135,Z6206,Z1135,Z1135⟩,⟨(R u106 Z2173 106),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4762 u14 14) u78 78) u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u91 Z1375 91),(R (R Z6628 u64 64) u128 128),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u106 Z2391 106),Z3443⟩,⟨⟨Z493,(R (R Z4884 u14 14) u78 78),Z493,Z493⟩,⟨(R Z1734 u42 42),(R (R Z6981 u64 64) u128 128),(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2666,Z3741⟩,⟨⟨Z877,(R Z5568 u120 120),Z877,Z877⟩,⟨Z1967,Z7409,Z1967,Z1967⟩,(R u53 Z2819 53),(R (R Z3985 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4538 u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1178,Z6302,Z1178,Z1178⟩,⟨Z2191,(R (R (R Z7841 u47 47) u64 64) u128 128),Z2191,Z2191⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z328 u79 79),(R (R Z4782 u14 14) u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,Z2481,Z3540⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4900 u14 14) u78 78) u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1813,(R (R Z7036 u64 64) u128 128),Z1813,Z1813⟩,(R (R Z2717 u120 120) u124 124),Z3800⟩,⟨⟨Z956,(R Z5854 u124 124),Z956,Z956⟩,⟨Z2008,Z7510,Z2008,Z2008⟩,(R u57 Z2916 57),(R (R (R Z4038 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4683 u124 124),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u57 Z1242 57),Z6374,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2232,Z3319⟩,⟨⟨(R u68 Z361 68),(R (R Z4819 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1507,(R (R Z6828 u64 64) u128 128),Z1507,Z1507⟩,(R u57 (R u53 Z2525 53) 57),Z3620⟩,⟨⟨(R u45 Z619 45),(R Z5041 u79 79),(R u45 Z619 45),(R u45 Z619 45)⟩,⟨(R u68 Z1848 68),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2741 117),Z3840⟩,⟨⟨(R u68 Z1002 68),Z5974,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2032,(R (R Z7587 u64 64) u128 128),Z2032,Z2032⟩,(R u121 Z2937 121),(R Z4124 u86 86)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4740 u14 14) u78 78) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1317,(R (R Z6490 u64 64) u128 128),Z1317,Z1317⟩,(R Z2268 u42 42),Z3382⟩,⟨⟨(R u65 Z418 65),(R (R Z4850 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1646 96),(R (R Z6916 u64 64) u128 128),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2609,Z3691⟩,⟨⟨(R Z729 u47 47),(R Z5231 u120 120),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u117 Z1907 117),(R (R Z7282 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2758 53),Z3879⟩,⟨⟨(R u117 Z1065 117),Z6110,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2079 u120 120),(R (R Z7696 u64 64) u128 128),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u121 Z2977 121),(R Z4242 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4486,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1151,(R Z6222 u47 47),Z1151,Z1151⟩,⟨(R u106 Z2177 106),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4766 u14 14) u78 78) u86 86),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u91 Z1387 91),Z6646,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2435,Z3469⟩,⟨⟨(R Z518 u27 27),(R (R Z4888 u14 14) u78 78),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u106 Z1749 106),(R (R Z7000 u64 64) u128 128),(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2671,Z3761⟩,⟨⟨(R Z911 u86 86),(R Z5659 u120 120),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1972,(R (R Z7458 u47 47) u95 95),Z1972,Z1972⟩,(R u117 Z2843 117),(R (R Z3994 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4598,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1182,Z6322,Z1182,Z1182⟩,⟨(R Z2215 u47 47),(R (R (R Z7847 u47 47) u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3209⟩,⟨⟨(R Z333 u79 79),(R (R Z4788 u14 14) u78 78),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1469 u61 61),Z6716,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2487,Z3583⟩,⟨⟨(R u68 Z577 68),(R (R Z4933 u79 79) u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1817,(R (R Z7067 u64 64) u128 128),Z1817,Z1817⟩,(R u53 Z2724 53),Z3806⟩,⟨⟨Z970,(R Z5858 u120 120),Z970,Z970⟩,⟨Z2014,(R Z7522 u95 95),Z2014,Z2014⟩,(R u57 Z2921 57),(R (R Z4043 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4698 u124 124),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u121 Z1271 121),(R Z6390 u47 47),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2236,Z3341⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4823 u14 14) u78 78) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1527 96),Z6872,(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R u121 (R u117 Z2551 117) 121),Z3637⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z5048 u79 79) u124 124),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u68 Z1857 68),(R (R Z7187 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2745 117),Z3860⟩,⟨⟨(R u68 Z1010 68),Z6010,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2040,(R (R Z7642 u64 64) u128 128),Z2040,Z2040⟩,(R u121 Z2941 121),(R Z4146 u86 86)⟩⟩,⟨⟨⟨Z175,(R (R (R Z4746 u14 14) u78 78) u79 79),Z175,Z175⟩,⟨Z1326,Z6506,Z1326,Z1326⟩,(R u106 Z2279 106),Z3390⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4855 u14 14) u78 78) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z6934,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,Z2623,Z3722⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z5359 u120 120),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1928,(R Z7298 u95 95),Z1928,Z1928⟩,(R u53 Z2762 53),Z3883⟩,⟨⟨Z1087,(R Z6134 u95 95),Z1087,Z1087⟩,⟨Z2083,(R (R Z7722 u64 64) u128 128),Z2083,Z2083⟩,(R u121 (R u106 Z2982 106) 121),Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4502 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1156,Z6256,Z1156,Z1156⟩,⟨(R u106 Z2182 106),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3158⟩,⟨⟨(R Z277 u86 86),(R (R Z4772 u14 14) u78 78),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R (R u91 Z1392 91) u95 95),Z6666,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,(R (R Z2450 u79 79) u109 109),Z3491⟩,⟨⟨Z546,(R (R Z4892 u14 14) u78 78),Z546,Z546⟩,⟨Z1765,Z7010,Z1765,Z1765⟩,Z2679,Z3776⟩,⟨⟨(R Z916 u86 86),(R Z5734 u120 120),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1976,Z7477,Z1976,Z1976⟩,(R u117 Z2847 117),(R (R Z4014 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4650,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1192,(R Z6338 u47 47),Z1192,Z1192⟩,Z2221,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R u4 Z340 4),(R (R Z4794 u14 14) u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1473 u61 61),(R (R Z6763 u64 64) u128 128),(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2495,Z3591⟩,⟨⟨(R u68 Z586 68),(R Z4995 u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u4 Z1827 4),Z7112,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2729 53),Z3827⟩,⟨⟨(R u4 Z980 4),(R Z5864 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2023,(R (R (R Z7538 u64 64) u95 95) u128 128),Z2023,Z2023⟩,(R u57 Z2928 57),(R (R Z4050 u79 79) u86 86)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4714 u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1279 121),Z6422,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2242,Z3355⟩,⟨⟨(R u68 Z378 68),(R (R Z4840 u14 14) u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R Z6883 u64 64) u128 128),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,Z2582,Z3647⟩,⟨⟨Z708,(R Z5108 u86 86),Z708,Z708⟩,⟨(R u68 Z1863 68),(R (R Z7201 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2750 117),Z3866⟩,⟨⟨(R u68 Z1016 68),Z6046,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2058,Z7661,Z2058,Z2058⟩,(R u121 Z2945 121),(R Z4170 u86 86)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z4750 u14 14) u78 78) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1335,Z6540,Z1335,Z1335⟩,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z3417⟩,⟨⟨Z436,(R (R Z4869 u14 14) u78 78),Z436,Z436⟩,⟨(R u1 Z1674 1),Z6953,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2645,Z3729⟩,⟨⟨(R u96 Z803 96),Z5401,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1945 u46 46),(R (R Z7361 u64 64) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u117 Z2787 117),(R (R Z3895 u14 14) u78 78)⟩,⟨⟨Z1093,(R Z6158 u47 47),Z1093,Z1093⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7735 u95 95),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 Z3010 57),Z4291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4306,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1131,Z6184,Z1131,Z1131⟩,⟨(R u106 Z2164 106),(R (R Z7758 u64 64) u128 128),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4757 u14 14) u78 78) u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1340,(R Z6594 u95 95),Z1340,Z1340⟩,(R u106 Z2385 106),Z3427⟩,⟨⟨(R u106 Z476 106),(R (R Z4874 u14 14) u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1706,(R (R Z6970 u64 64) u128 128),Z1706,Z1706⟩,Z2661,Z3737⟩,⟨⟨(R u65 Z843 65),(R Z5528 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1964,(R (R (R Z7394 u46 46) u64 64) u128 128),Z1964,Z1964⟩,(R u53 Z2810 53),(R (R (R Z3978 u14 14) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4526,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,(R (R Z6292 u64 64) u128 128),Z1167,Z1167⟩,⟨(R u106 Z2187 106),(R (R Z7832 u64 64) u128 128),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R (R Z3183 u46 46) u61 61)⟩,⟨⟨Z303,(R (R Z4779 u14 14) u78 78),Z303,Z303⟩,⟨(R (R Z1419 u27 27) u32 32),Z6682,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3531⟩,⟨⟨(R u4 Z557 4),(R (R Z4897 u14 14) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1803,(R (R Z7030 u64 64) u128 128),Z1803,Z1803⟩,(R (R Z2714 u120 120) u124 124),Z3787⟩,⟨⟨(R u91 Z948 91),(R Z5749 u120 120),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z2000,(R (R Z7488 u64 64) u128 128),Z2000,Z2000⟩,Z2882,(R (R Z4027 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4678 u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u96 Z1216 96),Z6354,(R u96 Z1216 96),(R u96 Z1216 96)⟩,Z2226,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨(R u4 Z351 4),(R (R Z4814 u14 14) u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1499 u95 95),(R (R Z6805 u64 64) u128 128),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u57 (R u53 Z2512 53) 57),Z3599⟩,⟨⟨Z599,(R Z5010 u79 79),Z599,Z599⟩,⟨(R u4 Z1836 4),Z7161,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2738 117),Z3835⟩,⟨⟨(R u4 Z989 4),(R Z5871 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2028,(R (R (R Z7565 u47 47) u64 64) u128 128),Z2028,Z2028⟩,(R u121 Z2934 121),(R (R Z4110 u79 79) u124 124)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4735 u14 14) u78 78) u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1302,Z6469,Z1302,Z1302⟩,Z2261,Z3375⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4846 u14 14) u78 78) u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1574 u27 27) u32 32),Z6902,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,Z2605,Z3683⟩,⟨⟨Z717,(R (R Z5184 u86 86) u124 124),Z717,Z717⟩,⟨(R u53 (R u45 Z1891 45) 53),(R (R Z7262 u47 47) u95 95),(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,(R u53 Z2755 53),Z3876⟩,⟨⟨(R u53 Z1038 53),(R (R Z6098 u64 64) u128 128),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2071,(R (R (R Z7684 u46 46) u64 64) u128 128),Z2071,Z2071⟩,(R u57 Z2951 57),Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4414,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1137,Z6210,Z1137,Z1137⟩,⟨(R u106 Z2174 106),(R (R Z7768 u64 64) u128 128),(R u106 Z2174 106),(R u106 Z2174 106)⟩,Z3072⟩,⟨⟨Z225,(R (R (R Z4763 u14 14) u78 78) u86 86),Z225,Z225⟩,⟨(R u91 Z1376 91),Z6630,(R u91 Z1376 91),(R u91 Z1376 91)⟩,(R (R Z2398 u78 78) u109 109),Z3445⟩,⟨⟨(R Z514 u27 27),(R (R (R Z4885 u14 14) u78 78) u120 120),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1736 u42 42),Z6990,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2667,Z3756⟩,⟨⟨Z882,Z5570,Z882,Z882⟩,⟨Z1968,(R (R Z7433 u64 64) u128 128),Z1968,Z1968⟩,(R u53 Z2820 53),(R (R Z3986 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4542 u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1179 u95 95),Z6306,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2198,(R (R Z7842 u64 64) u128 128),Z2198,Z2198⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z329 u79 79),(R (R Z4783 u14 14) u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1447,(R (R (R Z6706 u47 47) u64 64) u128 128),Z1447,Z1447⟩,Z2482,Z3546⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4901 u14 14) u78 78) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1814,Z7038,Z1814,Z1814⟩,(R (R Z2718 u120 120) u124 124),Z3801⟩,⟨⟨(R u91 Z958 91),Z5855,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2010,(R (R Z7511 u64 64) u128 128),Z2010,Z2010⟩,(R u57 Z2917 57),(R (R (R Z4039 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4686,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6377,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2233,Z3321⟩,⟨⟨(R u68 Z365 68),(R (R Z4820 u14 14) u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1509,Z6833,Z1509,Z1509⟩,(R u121 (R u117 Z2538 117) 121),Z3632⟩,⟨⟨(R Z620 u14 14),(R Z5042 u79 79),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u68 Z1851 68),(R (R Z7172 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2742 117),Z3854⟩,⟨⟨(R u68 Z1004 68),Z5986,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2033,(R (R Z7596 u64 64) u128 128),Z2033,Z2033⟩,(R u121 Z2938 121),(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4742 u14 14) u78 78) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1319,(R (R Z6492 u64 64) u128 128),Z1319,Z1319⟩,(R u106 Z2269 106),Z3384⟩,⟨⟨(R u65 Z421 65),(R (R Z4852 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1649 96),(R Z6923 u95 95),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2610,Z3716⟩,⟨⟨(R Z731 u47 47),(R Z5264 u120 120),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R u117 Z1909 117),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2759 53),Z3880⟩,⟨⟨(R u117 Z1067 117),Z6114,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2080 u120 120),(R (R (R Z7704 u64 64) u95 95) u128 128),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u121 (R u106 Z2978 106) 121),Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4490,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1152,Z6226,Z1152,Z1152⟩,⟨(R u106 Z2178 106),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z250 u14 14),(R (R (R Z4767 u14 14) u78 78) u86 86),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R Z6652 u64 64) u128 128),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,Z2444,Z3470⟩,⟨⟨(R u91 Z529 91),(R (R Z4889 u14 14) u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u106 Z1752 106),(R (R Z7006 u47 47) u95 95),(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2673,Z3762⟩,⟨⟨(R Z913 u86 86),Z5661,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1973,(R (R (R Z7460 u64 64) u95 95) u128 128),Z1973,Z1973⟩,(R u117 Z2844 117),(R (R Z4002 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4602,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1183,Z6326,Z1183,Z1183⟩,⟨Z2216,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z2216,Z2216⟩,Z3211⟩,⟨⟨Z334,(R (R Z4790 u14 14) u78 78),Z334,Z334⟩,⟨(R Z1470 u61 61),Z6719,(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2489,Z3586⟩,⟨⟨(R u68 Z580 68),(R (R Z4948 u79 79) u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1818,Z7071,Z1818,Z1818⟩,(R u53 Z2725 53),Z3808⟩,⟨⟨(R u4 Z973 4),(R Z5859 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2018,(R (R Z7530 u64 64) u128 128),Z2018,Z2018⟩,(R u57 Z2922 57),(R (R Z4045 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4699 u124 124),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6394,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2238,Z3351⟩,⟨⟨(R u68 Z372 68),(R (R Z4824 u14 14) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1530 96),(R (R Z6873 u64 64) u128 128),(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2560,Z3641⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z5052 u79 79) u120 120),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u68 Z1859 68),Z7191,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2747 117),Z3861⟩,⟨⟨(R u68 Z1012 68),(R Z6018 u47 47),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2044,Z7650,Z2044,Z2044⟩,(R u121 Z2942 121),(R Z4154 u86 86)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R (R Z4747 u14 14) u78 78) u79 79) u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1328,Z6510,Z1328,Z1328⟩,(R u106 Z2281 106),Z3412⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4856 u14 14) u78 78) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z6937 u95 95),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,Z2634,Z3725⟩,⟨⟨(R Z780 u14 14),Z5362,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1931,(R Z7304 u47 47),Z1931,Z1931⟩,(R u53 Z2763 53),Z3884⟩,⟨⟨Z1088,Z6142,Z1088,Z1088⟩,⟨(R u57 (R u45 Z2095 45) 57),(R Z7728 u46 46),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,(R u57 Z3000 57),Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4505,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1158,(R Z6260 u95 95),Z1158,Z1158⟩,⟨(R u106 Z2183 106),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R (R (R Z3179 u46 46) u61 61) u64 64)⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4773 u14 14) u78 78),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R (R u91 Z1393 91) u95 95),(R (R Z6669 u64 64) u128 128),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,(R (R Z2451 u79 79) u109 109),Z3501⟩,⟨⟨(R u4 Z548 4),(R (R Z4893 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1782,(R (R Z7015 u64 64) u128 128),Z1782,Z1782⟩,Z2681,Z3778⟩,⟨⟨Z917,(R Z5739 u120 120),Z917,Z917⟩,⟨Z1977,(R (R Z7478 u64 64) u128 128),Z1977,Z1977⟩,(R u117 Z2848 117),(R (R Z4022 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4654,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1198,Z6342,Z1198,Z1198⟩,Z2222,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4795 u14 14) u78 78) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1479,(R (R Z6778 u64 64) u128 128),Z1479,Z1479⟩,Z2498,Z3593⟩,⟨⟨(R u68 Z587 68),(R Z5005 u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1828 4),(R (R Z7117 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2732 53),Z3828⟩,⟨⟨(R u4 Z982 4),(R Z5865 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2024,Z7555,Z2024,Z2024⟩,(R (R u57 Z2929 57) u61 61),(R Z4058 u79 79)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4715 u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1288,Z6442,Z1288,Z1288⟩,Z2248,Z3357⟩,⟨⟨(R u68 Z379 68),(R (R Z4842 u14 14) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1567,Z6895,Z1567,Z1567⟩,Z2598,Z3651⟩,⟨⟨Z710,(R (R Z5134 u86 86) u120 120),Z710,Z710⟩,⟨(R u68 Z1864 68),(R (R Z7237 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2751 117),Z3868⟩,⟨⟨Z1023,Z6077,Z1023,Z1023⟩,⟨Z2060,(R (R Z7666 u64 64) u128 128),Z2060,Z2060⟩,Z2946,(R (R Z4174 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z4751 u14 14) u78 78) u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1336,Z6552,Z1336,Z1336⟩,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z3420⟩,⟨⟨Z440,(R (R Z4870 u14 14) u78 78),Z440,Z440⟩,⟨(R u65 Z1689 65),Z6957,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2646,Z3730⟩,⟨⟨(R u96 Z804 96),Z5402,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1948 u46 46),(R (R Z7367 u47 47) u95 95),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2806,(R (R (R Z3973 u14 14) u78 78) u79 79)⟩,⟨⟨Z1098,Z6162,Z1098,Z1098⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7739 u95 95),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u57 Z3011 57),Z4294⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23637 ok23637)
