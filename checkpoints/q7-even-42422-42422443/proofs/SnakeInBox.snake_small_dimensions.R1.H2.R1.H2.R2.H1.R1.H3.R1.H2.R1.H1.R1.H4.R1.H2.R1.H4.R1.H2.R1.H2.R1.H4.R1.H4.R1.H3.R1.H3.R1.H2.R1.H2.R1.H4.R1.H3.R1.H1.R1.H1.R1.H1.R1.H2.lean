import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s20632 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 126454441230366) (lf 155655) (lf 155655)) (node (lf 105015240155303) (lf 792714903646765076) (lf 105015240155303) (lf 105015240155303)) (node (lf 1126020317460381850) (lf 17181687888) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 141304358756543)) (node (node (lf 1243022085866012676) (lf 12482871354) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 3825639465) (lf 140747555438614) (lf 3825639465) (lf 3825639465)) (lf 136904835899561) (lf 3522869)) (node (node (lf 1548437) (lf 139653278580836) (lf 1548437) (lf 1548437)) (node (lf 13624729795) (lf 1153025968949411872) (lf 13624729795) (lf 13624729795)) (lf 13577312605488510992432) (lf 3506545)) (node (node (lf 10847144907794593103878) (lf 999883789201260558) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1761491) (lf 1153029268558086192) (lf 1761491) (lf 1761491)) (lf 2040055) (lf 622599))) (node (node (node (lf 1105927) (lf 102266258800686) (lf 1105927) (lf 1105927)) (node (lf 16174686377) (lf 140747421122580) (lf 16174686377) (lf 16174686377)) (lf 1876195) (lf 3162371)) (node (node (lf 7895918115861830975622) (lf 9372080998813587701818) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11585104749883086422042) (lf 882808891392950298) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 811051) (lf 3227973)) (node (node (lf 122606352326811) (lf 1022413881966198798) (lf 122606352326811) (lf 122606352326811)) (node (lf 126457193447558) (lf 6789194542823244169252) (lf 126457193447558) (lf 126457193447558)) (lf 958547) (lf 3416479)) (node (node (lf 7046766629) (lf 792711605111881742) (lf 7046766629) (lf 7046766629)) (node (lf 134154915823812) (lf 140750106329144) (lf 134154915823812) (lf 134154915823812)) (lf 141303956299961) (lf 1144031962157006934))) (node (node (node (lf 1384583) (lf 131953073193006) (lf 1384583) (lf 1384583)) (node (lf 11363716797751741530148) (lf 720658409925640214) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 57731273252903) (lf 3178773)) (node (node (lf 10805780629) (lf 1135026961187029070) (lf 10805780629) (lf 10805780629)) (node (lf 4228341807) (lf 8560027928508030550048) (lf 4228341807) (lf 4228341807)) (lf 7584194661) (lf 3178841)) (node (node (lf 7010483411371519295630) (lf 124807724630084) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 5167996995) (lf 6789194543922755797030) (lf 5167996995) (lf 5167996995)) (lf 2023603) (lf 837756401169678366)) (node (node (lf 3154468899) (lf 1153025967741452302) (lf 3154468899) (lf 3154468899)) (node (lf 119311441649815) (lf 140750643232836) (lf 119311441649815) (lf 119311441649815)) (lf 9445854497302812229816) (lf 1117018059967332359))) (node (node (node (lf 3288604689) (lf 12080234548) (lf 3288604689) (lf 3288604689)) (node (lf 12819308695) (lf 8560117995003019984918) (lf 12819308695) (lf 12819308695)) (lf 66528037642343) (lf 3244321)) (node (node (lf 14698143899) (lf 139652339056726) (lf 14698143899) (lf 14698143899)) (node (lf 12819226783) (lf 828750298540867616) (lf 12819226783) (lf 12819226783)) (lf 7584210991) (lf 3457381)) (node (node (lf 10773132748219717271556) (lf 5903624714399380570126) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 100949364581849158054887438) (lf 828759094633889840) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 16712114357) (lf 1116988374160179246)) (node (node (lf 1941681) (lf 6493947549655459119124) (lf 1941681) (lf 1941681)) (node (lf 14564384921) (lf 999907981678657598) (lf 14564384921) (lf 14564384921)) (lf 1711436586065690716) (lf 9371729702649489375262)))) (node (node (node (node (lf 286739) (lf 139648580960286) (lf 286739) (lf 286739)) (node (lf 8781505959783715651750) (lf 7010591491709087449108) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 140202699612375) (lf 140753059430504) (lf 140202699612375) (lf 140202699612375)) (lf 9445881521099734106334)) (node (node (lf 1253525) (lf 117660227125306) (lf 1253525) (lf 1253525)) (node (lf 11511308765289616048152) (lf 6493974574551758274586) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1117020816129425576) (lf 3391803)) (node (node (lf 18144022454287) (lf 139653412798566) (lf 18144022454287) (lf 18144022454287)) (node (lf 1613893) (lf 999907979665391648) (lf 1613893) (lf 1613893)) (lf 132507192074417) (lf 3424627)) (node (node (lf 15503532199) (lf 6493974567954688507918) (lf 15503532199) (lf 15503532199)) (node (lf 14698602707) (lf 122057602498608) (lf 14698602707) (lf 14698602707)) (lf 16577781975) (lf 638981))) (node (node (node (lf 581639) (lf 11677581358) (lf 581639) (lf 581639)) (node (lf 1482931) (lf 6789095455934860443670) (lf 1482931) (lf 1482931)) (lf 1876069) (lf 3514795)) (node (node (lf 3825410071) (lf 15301640268) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150620029098) (lf 1153025968546758682) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1941731) (lf 3375437)) (node (node (lf 105014166282383) (lf 1022424877485293588) (lf 105014166282383) (lf 105014166282383)) (node (lf 4899528773) (lf 7231952429390097743908) (lf 4899528773) (lf 4899528773)) (lf 974899) (lf 3539325)) (node (node (lf 11342766245) (lf 828740402130911246) (lf 11342766245) (lf 11342766245)) (node (lf 134154915709076) (lf 999907981276004408) (lf 134154915709076) (lf 134154915709076)) (lf 141303956283625) (lf 15301927012))) (node (node (node (lf 2885804043) (lf 9298194936729743179822) (lf 2885804043) (lf 2885804043)) (node (lf 101716973740197) (lf 6789140491931134230550) (lf 101716973740197) (lf 101716973740197)) (lf 131407277777063) (lf 3293461)) (node (node (lf 14563942553) (lf 16643981390) (lf 14563942553) (lf 14563942553)) (node (lf 8523341871) (lf 8560036935707285307424) (lf 8523341871) (lf 8523341871)) (lf 7315693645) (lf 3342681)) (node (node (lf 1318945) (lf 17181925564) (lf 1318945) (lf 1318945)) (node (lf 5302214667) (lf 8560118003799113007142) (lf 5302214667) (lf 5302214667)) (lf 1728691) (lf 1026907585519583262)) (node (node (lf 10994520702000933650442) (lf 999907978457432078) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 122609976533143) (lf 14899707984) (lf 122609976533143) (lf 122609976533143)) (lf 1024123) (lf 1117019160485757030))) (node (node (node (lf 1812111379) (lf 9298122882434240004148) (lf 1812111379) (lf 1812111379)) (node (lf 12819259559) (lf 103364159995926) (lf 12819259559) (lf 12819259559)) (lf 66528037642341) (lf 3260709)) (node (node (lf 102815008776339) (lf 125358956118106) (lf 102815008776339) (lf 102815008776339)) (node (lf 1144019321196232862) (lf 855787294031331360) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 8523735119) (lf 3457383)) (node (node (lf 11342749859) (lf 5682272792713718054926) (lf 11342749859) (lf 11342749859)) (node (lf 62127843434573) (lf 855787295105073200) (lf 62127843434573) (lf 62127843434573)) (lf 16443547829) (lf 12080021511)) (node (node (lf 1433647) (lf 846764700808249364) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 140750239694910) (lf 1794139) (lf 1794139)) (lf 1153060609606910140) (lf 8855274911780210950174)))) (node (node (node (node (lf 1597575) (lf 9372026940224896368670) (lf 1597575) (lf 1597575)) (node (lf 8781505959233624260750) (lf 855787293226024980) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 139652943790294) (lf 9408965512754617893054)) (node (node (lf 47830836387863) (lf 125356808634426) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622825) (lf 1153009475872096282) (lf 16711622825) (lf 16711622825)) (lf 893027) (lf 3522875)) (node (node (lf 34636831121423) (lf 138555109113976) (lf 34636831121423) (lf 34636831121423)) (node (lf 15369543875) (lf 87967104892960) (lf 15369543875) (lf 15369543875)) (lf 1153054011731837160) (lf 3375481)) (node (node (lf 8486285992611741450374) (lf 720654011073822734) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698569875) (lf 140749300269104) (lf 14698569875) (lf 14698569875)) (lf 66527500640313) (lf 136348502523982))) (node (node (node (lf 1630343) (lf 1144009971320078382) (lf 1630343) (lf 1630343)) (node (lf 1532083) (lf 1153006177068728342) (lf 1532083) (lf 1532083)) (lf 107598678076771388835266596) (lf 3211529)) (node (node (lf 5972893717) (lf 16912449612) (lf 5972893717) (lf 5972893717)) (node (lf 9224227823600260169882) (lf 1153049058291286042) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1958115) (lf 3440975)) (node (node (lf 122606218076311) (lf 1022408385615937568) (lf 122606218076311) (lf 122606218076311)) (node (lf 5436416069) (lf 1044938478649671716) (lf 5436416069) (lf 5436416069)) (lf 111830139851395718072385586) (lf 3441023)) (node (node (lf 11879653541) (lf 855787292823371790) (lf 11879653541) (lf 11879653541)) (node (lf 65426780905495) (lf 1044936275599786040) (lf 65426780905495) (lf 65426780905495)) (lf 136905641238713) (lf 16644104312))) (node (node (node (lf 81604190059559036492267526) (lf 8043618184630142189620) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9002857885867424759972) (lf 6789194535126662774806) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9076870068535266394310) (lf 3227927)) (node (node (lf 32437673615379) (lf 1144052852273938510) (lf 32437673615379) (lf 32437673615379)) (node (lf 69823216705567) (lf 792721500716531744) (lf 69823216705567) (lf 69823216705567)) (lf 1974509) (lf 3473755)) (node (node (lf 10805829785) (lf 1044959921408114758) (lf 10805829785) (lf 10805829785)) (node (lf 100344827939109294114947140) (lf 7305766428382346068006) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8121131109) (lf 1144001175831429150)) (node (node (lf 12550791339) (lf 1153040261392826382) (lf 12550791339) (lf 12550791339)) (node (lf 9076798002144061571222) (lf 140751985410136) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2072827) (lf 1144046255204073479))) (node (node (node (lf 10403111059) (lf 9298140896832749518900) (lf 10403111059) (lf 10403111059)) (node (lf 16577257623) (lf 855766397941694486) (lf 16577257623) (lf 16577257623)) (lf 66528037642281) (lf 3260711)) (node (node (lf 1319067) (lf 138553095848026) (lf 1319067) (lf 1319067)) (node (lf 3825606689) (lf 122058408460320) (lf 3825606689) (lf 3825606689)) (lf 17114734831) (lf 3457387)) (node (node (lf 15369314469) (lf 7010438366023221690382) (lf 15369314469) (lf 15369314469)) (node (lf 62127843418129) (lf 122058408591408) (lf 62127843418129) (lf 62127843418129)) (lf 8121147495) (lf 1116991671687872519)) (node (node (lf 25841409253391) (lf 1153009475469443092) (lf 25841409253391) (lf 25841409253391)) (node (lf 12765696388745191309338) (lf 1153030369411907652) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 14093884496544902529086) (lf 1080950779504328734)))) (node (node (node (node (lf 106663500726406) (lf 98967723868206) (lf 106663500726406) (lf 106663500726406)) (node (lf 7583703057) (lf 140750106034196) (lf 7583703057) (lf 7583703057)) (lf 139652943757470) (lf 141304291885304)) (node (node (lf 10256777027746147745798) (lf 138550948364346) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638576050203) (lf 792718202181648410) (lf 34638576050203) (lf 34638576050203)) (lf 909411) (lf 3522881)) (node (node (lf 34636696838159) (lf 9372026978707803340900) (lf 34636696838159) (lf 34636696838159)) (node (lf 56630687948871) (lf 8560262115688654241824) (lf 56630687948871) (lf 56630687948871)) (lf 1153054011731804336) (lf 3187075)) (node (node (lf 3825541159) (lf 6789140487533087719438) (lf 3825541159) (lf 3825541159)) (node (lf 16443449541) (lf 882808893406216248) (lf 16443449541) (lf 16443449541)) (lf 13872496543862660726840) (lf 14362402902))) (node (node (node (lf 598033) (lf 119858445107246) (lf 598033) (lf 598033)) (node (lf 12550824083) (lf 6789122477532624715798) (lf 12550824083) (lf 12550824083)) (lf 9003074085041039229092) (lf 3326217)) (node (node (lf 10268893333) (lf 1144046255204073548) (lf 10268893333) (lf 10268893333)) (node (lf 1548469) (lf 7010501426313609642016) (lf 1548469) (lf 1548469)) (lf 1859755) (lf 3244369)) (node (node (lf 105014031999119) (lf 124805710577702) (lf 105014031999119) (lf 105014031999119)) (node (lf 7047094345) (lf 1153030367264423972) (lf 7047094345) (lf 7047094345)) (lf 2007219) (lf 98965106622469)) (node (node (lf 15637815465) (lf 140750105985038) (lf 15637815465) (lf 15637815465)) (node (lf 119311441748119) (lf 104466221858878) (lf 119311441748119) (lf 119311441748119)) (lf 141303956054201) (lf 17046683653))) (node (node (node (lf 11678113926) (lf 12080218164) (lf 11678113926) (lf 11678113926)) (node (lf 9002857885867424645268) (lf 1153018271696814102) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 9076870067985174806694) (lf 3408159)) (node (node (lf 50031738707987) (lf 126458199326806) (lf 50031738707987) (lf 50031738707987)) (node (lf 17114325179) (lf 846777895753285664) (lf 17114325179) (lf 17114325179)) (lf 1957999) (lf 3318163)) (node (node (lf 11208532131) (lf 17181925598) (lf 11208532131) (lf 11208532131)) (node (lf 44535523139599) (lf 140748629082150) (lf 44535523139599) (lf 44535523139599)) (lf 7852564533) (lf 963865986829303854)) (node (node (lf 1548459) (lf 5903633724897170210836) (lf 1548459) (lf 1548459)) (node (lf 1549287205854838808) (lf 140753059151976) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 2072701) (lf 6862972508620426952734))) (node (node (node (lf 14161240211) (lf 138550545711156) (lf 14161240211) (lf 14161240211)) (node (lf 1107986675349635222) (lf 1153030366324899862) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 136905372803303) (lf 3457327)) (node (node (lf 1548443) (lf 126459138850916) (lf 1548443) (lf 1548443)) (node (lf 1441185969377509408) (lf 7305766425083811184672) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 17114718383) (lf 3408241)) (node (node (lf 56628003266595) (lf 1153003977508569102) (lf 56628003266595) (lf 56628003266595)) (node (lf 1728595) (lf 855780691592855600) (lf 1728595) (lf 1728595)) (lf 7986798679) (lf 12482723847)) (node (node (lf 91277957943850287122169870) (lf 8560027921910960783380) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122610245001371) (lf 140752388145222) (lf 122610245001371) (lf 122610245001371)) (lf 141304358953183) (lf 117658348077086))))) (node (node (node (node (node (lf 548871) (lf 131951999451166) (lf 548871) (lf 548871)) (node (lf 105015240155279) (lf 8560081965106489327636) (lf 105015240155279) (lf 105015240155279)) (node (lf 9224371956382669815962) (lf 140753058463824) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 140204310388959)) (node (node (lf 1243022086067363844) (lf 1080966172667117626) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 3825639449) (lf 140752387751958) (lf 3825639449) (lf 3825639449)) (lf 136905372803241) (lf 3277113)) (node (node (lf 103364831690900) (lf 131956831289446) (lf 103364831690900) (lf 103364831690900)) (node (lf 14161600707) (lf 882793493264105504) (lf 14161600707) (lf 14161600707)) (lf 13577312605488510795824) (lf 3539313)) (node (node (lf 11342766243) (lf 1153006176531857422) (lf 11342766243) (lf 11342766243)) (node (lf 1794259) (lf 891809488611885104) (lf 1794259) (lf 1794259)) (lf 17114783975) (lf 1105996))) (node (node (node (lf 122887) (lf 9297996778346138517550) (lf 122887) (lf 122887)) (node (lf 131953275027624) (lf 1153049057888632852) (lf 131953275027624) (lf 131953275027624)) (lf 1892579) (lf 3195139)) (node (node (lf 1253401) (lf 639052) (lf 1253401) (lf 1253401)) (node (lf 94905178124557991190806554) (lf 103364428529690) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 614443) (lf 3293509)) (node (node (lf 88521357582479) (lf 140747018625038) (lf 88521357582479) (lf 88521357582479)) (node (lf 1035945575395639430) (lf 846773497975144484) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 958515) (lf 3441021)) (node (node (lf 3825606697) (lf 1153018271159943182) (lf 3825606697) (lf 3825606697)) (node (lf 118761350267028) (lf 855785089639366712) (lf 118761350267028) (lf 118761350267028)) (lf 136905775456473) (lf 14630469637))) (node (node (node (lf 1384601) (lf 136351119769646) (lf 1384601) (lf 1384601)) (node (lf 11363716797751741530132) (lf 8560009908611962896406) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 108203214782563847118798918) (lf 3195157)) (node (node (lf 12416393365) (lf 15301640270) (lf 12416393365) (lf 12416393365)) (node (lf 4228341791) (lf 6789149504627947126816) (lf 4228341791) (lf 4228341791)) (lf 8389533805) (lf 3211609)) (node (node (lf 8191075032088930599054) (lf 12617277520) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 6107537483) (lf 8560081975002093977638) (lf 6107537483) (lf 6107537483)) (lf 2056371) (lf 10603446277)) (node (node (lf 3959808043) (lf 1153029266276384782) (lf 3959808043) (lf 3959808043)) (node (lf 135804250415255) (lf 1044943977818423366) (lf 135804250415255) (lf 135804250415255)) (lf 9187586568371679461560) (lf 1117018060974129252))) (node (node (node (lf 5436088337) (lf 1135006070466002996) (lf 5436088337) (lf 5436088337)) (node (lf 16577454265) (lf 1153022669743390742) (lf 16577454265) (lf 16577454265)) (lf 62129454243913) (lf 3277089)) (node (node (lf 12550627475) (lf 8855473100950141190230) (lf 12550627475) (lf 12550627475)) (node (lf 17114325167) (lf 999900283083882528) (lf 17114325167) (lf 17114325167)) (lf 8523735143) (lf 3359079)) (node (node (lf 10773348921001831055364) (lf 6789068429939049660430) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12322920481182758551566) (lf 999900284157624368) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 2072821) (lf 1144009971924451374)) (node (node (lf 1548453) (lf 6051252713483388846100) (lf 1548453) (lf 1548453)) (node (lf 136903762043033) (lf 1153030369009254462) (lf 136903762043033) (lf 136903762043033)) (lf 14020088513050675347548) (lf 98966650126366)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855464062964560855070) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781442908838841073806) (lf 828743700665794580) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 122610245099679) (lf 9445881521099734106302)) (node (node (lf 12147957909) (lf 9298122885732774887482) (lf 12147957909) (lf 12147957909)) (node (lf 12416622761) (lf 846764701210902554) (lf 12416622761) (lf 12416622761)) (lf 1117024664621465768) (lf 3440955)) (node (node (lf 34636831121435) (lf 136355548954736) (lf 34636831121435) (lf 34636831121435)) (node (lf 55530505150531) (lf 8560181050895361425440) (lf 55530505150531) (lf 55530505150531)) (lf 141303419363505) (lf 3473779)) (node (node (lf 11745419427) (lf 846764700405596174) (lf 11745419427) (lf 11745419427)) (node (lf 14430134467) (lf 1044931877553176624) (lf 14430134467) (lf 14430134467)) (lf 2023655) (lf 638983))) (node (node (node (lf 1171591) (lf 1026916379263615022) (lf 1171591) (lf 1171591)) (node (lf 12550840499) (lf 846761402407534614) (lf 12550840499) (lf 12550840499)) (lf 57731139018789) (lf 3547567)) (node (node (lf 5972893719) (lf 15435874380) (lf 5972893719) (lf 5972893719)) (node (lf 9224227824150620029082) (lf 891797394789285914) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 2056429) (lf 3457357)) (node (node (lf 122606352326799) (lf 140754333892628) (lf 122606352326799) (lf 122606352326799)) (node (lf 5436416071) (lf 828752497564123172) (lf 5436416071) (lf 5436416071)) (lf 811091) (lf 3359103)) (node (node (lf 11879653543) (lf 828740402936217614) (lf 11879653543) (lf 11879653543)) (node (lf 1761367) (lf 1153030368606601272) (lf 1761367) (lf 1761367)) (lf 141303956283609) (lf 15436144742))) (node (node (node (lf 1171471) (lf 9372026949020989390894) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 846766899965755414) (lf 103916265447589) (lf 103916265447589)) (lf 128108608413863) (lf 3326229)) (node (node (lf 14564139161) (lf 16912449614) (lf 14564139161) (lf 14564139161)) (node (lf 8523341855) (lf 6789194540624220913696) (lf 8523341855) (lf 8523341855)) (lf 8389501005) (lf 3359067)) (node (node (lf 2214846489) (lf 140754334236734) (lf 2214846489) (lf 2214846489)) (node (lf 14698504387) (lf 1153022670817132582) (lf 14698504387) (lf 14698504387)) (lf 9224480056518695862450) (lf 1080950781048127518)) (node (node (lf 1433771) (lf 1153030365788028942) (lf 1433771) (lf 1433771)) (node (lf 135804653068439) (lf 127555966140496) (lf 135804653068439) (lf 135804653068439)) (lf 1040507) (lf 1135033558995271782))) (node (node (node (lf 5570207763) (lf 119858847760436) (lf 5570207763) (lf 5570207763)) (node (lf 12819259543) (lf 103364160094230) (lf 12819259543) (lf 12819259543)) (lf 62129454227529) (lf 3309861)) (node (node (lf 120409073901723) (lf 126458467762266) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228325425) (lf 882808891795603488) (lf 4228325425) (lf 4228325425)) (lf 8523735087) (lf 3506535)) (node (node (lf 12148056227) (lf 5903633721598635327502) (lf 12148056227) (lf 12148056227)) (node (lf 62127843434569) (lf 882808892869345328) (lf 62127843434569) (lf 62127843434569)) (lf 2007221) (lf 12080701492)) (node (node (lf 34637904994343) (lf 7010483405318030360596) (lf 34637904994343) (lf 34637904994343)) (node (lf 51133398278171) (lf 1153040264614051902) (lf 51133398278171) (lf 51133398278171)) (lf 1139548161054703804) (lf 9297996769550045495326)))) (node (node (node (node (lf 1335443) (lf 810743595539005486) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 103364025778196) (lf 1450033) (lf 1450033)) (lf 122610177982622) (lf 141304359002361)) (node (node (lf 47830836371475) (lf 126456320278586) (lf 47830836371475) (lf 47830836371475)) (node (lf 16711622809) (lf 8560027925209495666714) (lf 16711622809) (lf 16711622809)) (lf 1007725) (lf 3350935)) (node (node (lf 17044242358287) (lf 139654620758136) (lf 17044242358287) (lf 17044242358287)) (node (lf 15302435010) (lf 122056528756768) (lf 15302435010) (lf 15302435010)) (lf 9445818464107210014896) (lf 3408249)) (node (node (lf 1384489) (lf 720654011879129102) (lf 1384489) (lf 1384489)) (node (lf 14564352197) (lf 140752387964976) (lf 14564352197) (lf 14564352197)) (lf 13872496543863466164312) (lf 138547525812302))) (node (node (node (lf 139271) (lf 117659421818926) (lf 139271) (lf 139271)) (node (lf 1466531) (lf 6051252714582900473878) (lf 1466531) (lf 1466531)) (lf 134705812644005) (lf 3227913)) (node (node (lf 3825475609) (lf 17046683724) (lf 3825475609) (lf 3825475609)) (node (lf 12685107381) (lf 6493992592248802672672) (lf 12685107381) (lf 12685107381)) (lf 1958091) (lf 3457359)) (node (node (lf 105014032031887) (lf 124807187529760) (lf 105014032031887) (lf 105014032031887)) (node (lf 5973286981) (lf 140750106165284) (lf 5973286981) (lf 5973286981)) (lf 2023669) (lf 3473791)) (node (node (lf 12416524453) (lf 103363623125006) (lf 12416524453) (lf 12416524453)) (node (lf 12618104419557713788998) (lf 1044957171689521208) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 136905641107641) (lf 16912449541))) (node (node (node (lf 81605370651179753903570950) (lf 102266661453876) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 9002857885867424759956) (lf 846773497035620374) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9076870068535266394278) (lf 3277079)) (node (node (lf 50029859659795) (lf 119861129461846) (lf 50029859659795) (lf 50029859659795)) (node (lf 69823216607263) (lf 999895885037305888) (lf 69823216607263) (lf 69823216607263)) (lf 16980484325) (lf 3490139)) (node (node (lf 10805821592) (lf 17180680272) (lf 10805821592) (lf 10805821592)) (node (lf 12249124497688531386436) (lf 855775194034716710) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 8121131061) (lf 810743599498428462)) (node (node (lf 12550758563) (lf 140747018567694) (lf 12550758563) (lf 12550758563)) (node (lf 9076770979996205891734) (lf 14899707996) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2089211) (lf 1135043454599921784))) (node (node (node (lf 12013723795) (lf 126455917625396) (lf 12013723795) (lf 12013723795)) (node (lf 855785096216887446) (lf 1153025968278323222) (lf 855785096216887446) (lf 855785096216887446)) (lf 132506789404901) (lf 3309863)) (node (node (lf 12684894363) (lf 139652607492186) (lf 12684894363) (lf 12684894363)) (node (lf 175926021652528) (lf 1044938478381236256) (lf 175926021652528) (lf 175926021652528)) (lf 16175194287) (lf 3506539)) (node (node (lf 15369412773) (lf 675618014800035854) (lf 15369412773) (lf 15369412773)) (node (lf 101553901283135817486237712) (lf 1044938479454978096) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 8121147479) (lf 1135006071204577332)) (node (node (lf 34637770711055) (lf 6493992585651732906004) (lf 34637770711055) (lf 34637770711055)) (node (lf 104576584816600607743361050) (lf 108857825820742) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1720444884832141374) (lf 10603839518)))) (node (node (node (node (lf 172037) (lf 8412526041208705155118) (lf 172037) (lf 172037)) (node (lf 11216124826914795094032) (lf 855765298430066708) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 827491) (lf 141304291885296)) (node (node (lf 10671562903) (lf 139650460008506) (lf 10671562903) (lf 10671562903)) (node (lf 11585104751532957909034) (lf 8560081968405024210970) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 909387) (lf 3547567)) (node (node (lf 10551816850933027127310) (lf 9372026979807314968678) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 98531217821732469624815622) (lf 140752387833888) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1153054011597586608) (lf 3219847)) (node (node (lf 7046766631) (lf 1153011674090078222) (lf 7046766631) (lf 7046766631)) (node (lf 14564237461) (lf 103366441697336) (lf 14564237461) (lf 14564237461)) (lf 13872496542763149099064) (lf 1035945571099918422))) (node (node (node (lf 598057) (lf 9298140893534214635566) (lf 598057) (lf 598057)) (node (lf 1482805) (lf 846764700942467094) (lf 1482805) (lf 1482805)) (lf 9003056068993060733092) (lf 3162383)) (node (node (lf 10805780631) (lf 14362001486) (lf 10805780631) (lf 10805780631)) (node (lf 16980091061) (lf 7231862355198526914592) (lf 16980091061) (lf 16980091061)) (lf 2056395) (lf 3424599)) (node (node (lf 122606218043535) (lf 124807187660848) (lf 122606218043535) (lf 122606218043535)) (node (lf 7047159881) (lf 122056797192228) (lf 7047159881) (lf 7047159881)) (lf 2056439) (lf 125353386082309)) (node (node (lf 15637881001) (lf 855761999895183374) (lf 15637881001) (lf 15637881001)) (node (lf 122610110881991) (lf 122058542907454) (lf 122610110881991) (lf 122610110881991)) (lf 136904835801273) (lf 17046683655))) (node (node (node (lf 2214731791) (lf 1080962874132234292) (lf 2214731791) (lf 2214731791)) (node (lf 12819308723) (lf 846777895082197014) (lf 12819308723) (lf 12819308723)) (lf 1908841) (lf 3490079)) (node (node (lf 10404368998033136959498) (lf 131955757547606) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105015911243935) (lf 7010591498306157215776) (lf 105015911243935) (lf 105015911243935)) (lf 7584211047) (lf 3514795)) (node (node (lf 12013838499) (lf 140753059471464) (lf 12013838499) (lf 12013838499)) (node (lf 44535523106831) (lf 7010591507102250238000) (lf 44535523106831) (lf 44535523106831)) (lf 16980582645) (lf 11678048302)) (node (node (lf 1450149) (lf 6493929535256949604372) (lf 1450149) (lf 1450149)) (node (lf 12691900403601495359512) (lf 1153029269497610302) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 14020088513050675347548) (lf 95668115193886))) (node (node (node (lf 1220629) (lf 139650057355316) (lf 1220629) (lf 1220629)) (node (lf 1107989974287171734) (lf 122055857668118) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 132506789404841) (lf 3260721)) (node (node (lf 1319061) (lf 131956697071716) (lf 1319061) (lf 1319061)) (node (lf 4765294659) (lf 855771895499833376) (lf 4765294659) (lf 4765294659)) (lf 1974385) (lf 3441009)) (node (node (lf 10846892702916925472774) (lf 5903651735997144842254) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6107619411) (lf 999903582692556848) (lf 6107619411) (lf 6107619411)) (lf 17114800375) (lf 12483354682)) (node (node (lf 91277957943850287122137102) (lf 6789194534027151147028) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1126021967331868874) (lf 1153049061244076102) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 141304358953151) (lf 9150548917749667250206))))) (node (node (node (node (node (lf 155659) (lf 136350046027806) (lf 155659) (lf 155659)) (node (lf 105015105872015) (lf 1153018271562596372) (lf 105015105872015) (lf 105015105872015)) (node (lf 68725718605901) (lf 17181687900) (lf 68725718605901) (lf 68725718605901)) (lf 140204310257855)) (node (node (lf 1220755) (lf 12482887738) (lf 1220755) (lf 1220755)) (node (lf 8120639541) (lf 1153049058022850582) (lf 8120639541) (lf 8120639541)) (lf 1117024664621465828) (lf 3309881)) (node (node (lf 1302559) (lf 136354877866086) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 8560172043696106668064) (lf 14161633475) (lf 14161633475)) (lf 13577312605488242360368) (lf 3359091)) (node (node (lf 11745435815) (lf 6051252710184853962766) (lf 11745435815) (lf 11745435815)) (node (lf 1728707) (lf 999907980739133488) (lf 1728707) (lf 1728707)) (lf 17114783959) (lf 136348502523980))) (node (node (node (lf 188423) (lf 9371783754641110941742) (lf 188423) (lf 188423)) (node (lf 1466419) (lf 5903651740395191353366) (lf 1466419) (lf 1466419)) (lf 1859779) (lf 3260675)) (node (node (lf 1677910037) (lf 14362001484) (lf 1677910037) (lf 1677910037)) (node (lf 105016045559963) (lf 140750106083354) (lf 105016045559963) (lf 105016045559963)) (lf 109412288176133264657432618) (lf 3342661)) (node (node (lf 105014166282391) (lf 140752723230734) (lf 105014166282391) (lf 105014166282391)) (node (lf 126458200121478) (lf 8560081973902582349860) (lf 126458200121478) (lf 126458200121478)) (lf 974947) (lf 3473789)) (node (node (lf 7046832169) (lf 846777894545326094) (lf 7046832169) (lf 7046832169)) (node (lf 134154915823764) (lf 999903583229427768) (lf 134154915823764) (lf 134154915823764)) (lf 136905775456441) (lf 14630469639))) (node (node (node (lf 11275534470) (lf 138550143057966) (lf 11275534470) (lf 11275534470)) (node (lf 11363716796102272647188) (lf 1153009475603660822) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 108203214782563847118798886) (lf 3227925)) (node (node (lf 14563877013) (lf 15435874382) (lf 14563877013) (lf 14563877013)) (node (lf 8523341883) (lf 846768000148488224) (lf 8523341883) (lf 8523341883)) (lf 7584194637) (lf 3227993)) (node (node (lf 8191210140627843104910) (lf 15235252304) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5302214723) (lf 1153018272770555942) (lf 5302214723) (lf 5302214723)) (lf 1859795) (lf 10603446279)) (node (node (lf 3959775267) (lf 891790796914212878) (lf 3959775267) (lf 3959775267)) (node (lf 122609976631447) (lf 140750777450566) (lf 122609976631447) (lf 122609976631447)) (lf 9445854497302006923448) (lf 1135032459483644004))) (node (node (node (lf 5436219409) (lf 8043744285419708792884) (lf 5436219409) (lf 5436219409)) (node (lf 12416508055) (lf 855787293360242710) (lf 12416508055) (lf 12416508055)) (lf 66527500755017) (lf 3178789)) (node (node (lf 14698111123) (lf 9298194958719975735382) (lf 14698111123) (lf 14698111123)) (node (lf 17114325151) (lf 8560118000500578123808) (lf 17114325151) (lf 17114325151)) (lf 7449927759) (lf 3408231)) (node (node (lf 88255274414891845003001860) (lf 846758103335731214) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12322920481182758518798) (lf 8560118009296671146032) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 16980549813) (lf 98961147199493)) (node (node (lf 1941693) (lf 6493974571253223391252) (lf 1941693) (lf 1941693)) (node (lf 16711884953) (lf 104459779309630) (lf 16711884953) (lf 16711884953)) (lf 1153060609606975724) (lf 8855247890182446678046)))) (node (node (node (node (lf 1204359) (lf 8855473070163815612446) (lf 1204359) (lf 1204359)) (node (lf 8781505959783715651726) (lf 8560117993903508357140) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 140202699612319) (lf 9445881521099733975230)) (node (node (lf 1482901) (lf 119859250413626) (lf 1482901) (lf 1482901)) (node (lf 12416622745) (lf 7010483408616565243930) (lf 12416622745) (lf 12416622745)) (lf 1117024664621449384) (lf 3473723)) (node (node (lf 18144022421519) (lf 138554572243056) (lf 18144022421519) (lf 18144022421519)) (node (lf 11953832472922519257092) (lf 1153030366995988512) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 132507057856689) (lf 3539315)) (node (node (lf 15503515811) (lf 7010483402019495477262) (lf 15503515811) (lf 15503515811)) (node (lf 14430134419) (lf 140749300170800) (lf 14430134419) (lf 14430134419)) (lf 2023639) (lf 1105998))) (node (node (node (lf 1237127) (lf 1035923578652573742) (lf 1237127) (lf 1237127)) (node (lf 12148170915) (lf 7010456384819777716246) (lf 12148170915) (lf 12148170915)) (lf 107598678076773038304280644) (lf 3383707)) (node (node (lf 2214797333) (lf 16107044940) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150619963546) (lf 1153030366593335322) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1941707) (lf 3359055)) (node (node (lf 122608365609119) (lf 124804636835862) (lf 122608365609119) (lf 122608365609119)) (node (lf 5973286983) (lf 855787294299766820) (lf 5973286983) (lf 5973286983)) (lf 811059) (lf 3383707)) (node (node (lf 12416524455) (lf 999900281875922958) (lf 12416524455) (lf 12416524455)) (node (lf 48934106488855) (lf 122058139369528) (lf 48934106488855) (lf 48934106488855)) (lf 141303956283577) (lf 16107233392))) (node (node (node (lf 43433863553039) (lf 9298276001523035996206) (lf 43433863553039) (lf 43433863553039)) (node (lf 101716973625493) (lf 8560027923010472411158) (lf 101716973625493) (lf 101716973625493)) (lf 131407143297191) (lf 3162391)) (node (node (lf 7969822190145161576596) (lf 17046683726) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638576082975) (lf 846773497706709024) (lf 34638576082975) (lf 34638576082975)) (lf 16175177957) (lf 3391835)) (node (node (lf 2214846481) (lf 124807858061382) (lf 2214846481) (lf 2214846481)) (node (lf 14631395522) (lf 103365233737766) (lf 14631395522) (lf 14631395522)) (lf 2007157) (lf 1116979578067157022)) (node (node (lf 1400995) (lf 1044913185855504398) (lf 1400995) (lf 1400995)) (node (lf 135804116066455) (lf 17181409360) (lf 135804116066455) (lf 135804116066455)) (lf 1007707) (lf 1144040758250029158))) (node (node (node (lf 1812127763) (lf 8412697181293080428596) (lf 1812127763) (lf 1812127763)) (node (lf 12013854871) (lf 122058408378390) (lf 12013854871) (lf 12013854871)) (lf 62129454227497) (lf 3162407)) (node (node (lf 981886983952621714) (lf 131956025983066) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4228325409) (lf 103364831084576) (lf 4228325409) (lf 4228325409)) (lf 7449731119) (lf 3359083)) (node (node (lf 15369281699) (lf 6789077437138304417806) (lf 15369281699) (lf 15369281699)) (node (lf 62127843434513) (lf 103365904826416) (lf 62127843434513) (lf 62127843434513)) (lf 2023543) (lf 1026919677798285319)) (node (node (lf 26941189316623) (lf 720657309608706068) (lf 26941189316623) (lf 26941189316623)) (node (lf 12765696388745191374922) (lf 140750239793214) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 2089087) (lf 9371783745845017919518)))) (node (node (node (node (lf 1597587) (lf 810743595673223214) (lf 1597587) (lf 1597587)) (node (lf 7583703087) (lf 103364025876500) (lf 7583703087) (lf 7583703087)) (lf 1144036915530088606) (lf 141304358969585)) (node (node (lf 10256524826167014998022) (lf 131953878499386) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1116994424494424216) (lf 6789194537325686030362) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 893003) (lf 3375425)) (node (node (lf 34636696870935) (lf 139654889193596) (lf 34636696870935) (lf 34636696870935)) (node (lf 1630279) (lf 1044923081460154400) (lf 1630279) (lf 1630279)) (lf 1085498367919587504) (lf 3424633)) (node (node (lf 2751782949) (lf 999887087736193038) (lf 2751782949) (lf 2751782949)) (node (lf 14564352149) (lf 1153049059767681072) (lf 14564352149) (lf 14564352149)) (lf 13872496543863466164280) (lf 139647037456462))) (node (node (node (lf 204817) (lf 8855401021365870575662) (lf 204817) (lf 204817)) (node (lf 1466515) (lf 6125039690877872898070) (lf 1466515) (lf 1466515)) (lf 128108474179749) (lf 3260681)) (node (node (lf 5972959257) (lf 1080989262411497548) (lf 5972959257) (lf 5972959257)) (node (lf 12685107381) (lf 6789140497428692369440) (lf 12685107381) (lf 12685107381)) (lf 1958059) (lf 3490127)) (node (node (lf 122606218076303) (lf 1022425977802244128) (lf 122606218076303) (lf 122606218076303)) (node (lf 7047028805) (lf 7231979450987862016036) (lf 7047028805) (lf 7047028805)) (lf 2007267) (lf 3506559)) (node (node (lf 15637749925) (lf 103363623223310) (lf 15637749925) (lf 15637749925)) (node (lf 12618104419007622332438) (lf 882809993186279486) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 141303956185305) (lf 16912449543))) (node (node (node (lf 95668115988614) (lf 8855274923874838855732) (lf 95668115988614) (lf 95668115988614)) (node (lf 9002839869819446395028) (lf 792716003158392854) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 8781695141208057757862) (lf 3195163)) (node (node (lf 32437673615371) (lf 9298140915524447191126) (lf 32437673615371) (lf 32437673615371)) (node (lf 12819325103) (lf 8560081971703559094304) (lf 12819325103) (lf 12819325103)) (lf 1941733) (lf 3539291)) (node (node (lf 2617548835) (lf 124809066020952) (lf 2617548835) (lf 2617548835)) (node (lf 12249124504285802504266) (lf 891803991859052582) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 8389566565) (lf 837765197262700590)) (node (node (lf 12685025451) (lf 140752387686414) (lf 12685025451) (lf 12685025451)) (node (lf 9076798001593970114710) (lf 17181409372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056411) (lf 1144050653250650119))) (node (node (node (lf 14161207443) (lf 131953475846196) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974287270054) (lf 891795195766030358) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 136904835916005) (lf 3244331)) (node (node (lf 1269909) (lf 9298194960918998990938) (lf 1269909) (lf 1269909)) (node (lf 175926021652512) (lf 140750106132512) (lf 175926021652512) (lf 175926021652512)) (lf 17114718439) (lf 3285391)) (node (node (lf 1026919682362613922) (lf 675618015605342222) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 12396716465226540187664) (lf 140750106263600) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 8523800679) (lf 102263641718842)) (node (node (lf 91276186993368266130636814) (lf 6789140490831622602772) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12765696388194831515674) (lf 122059078893638) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1720444884832075838) (lf 1080950779504345118)))) (node (node (node (node (lf 303109) (lf 8486313017503677579310) (lf 303109) (lf 303109)) (node (lf 11879702697) (lf 1153025968144105492) (lf 11879702697) (lf 11879702697)) (lf 843875) (lf 141304291852528)) (node (node (lf 14429659287) (lf 9372026955618059157562) (lf 14429659287) (lf 14429659287)) (node (lf 11585104751532957909018) (lf 1153018271965249562) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 909355) (lf 3178821)) (node (node (lf 10551816850382935736334) (lf 9298276032309361573990) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 127008023044291) (lf 1153049058693939232) (lf 127008023044291) (lf 127008023044291)) (lf 974965) (lf 3375485)) (node (node (lf 3288670245) (lf 7305658328797149446158) (lf 3288670245) (lf 3288670245)) (node (lf 16443449493) (lf 122058408656952) (lf 16443449493) (lf 16443449493)) (lf 141303956300009) (lf 1117010364392734806))) (node (node (node (lf 79791760605869320014184452) (lf 125356003328046) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 31339638464533) (lf 7010483406417541988374) (lf 31339638464533) (lf 31339638464533)) (lf 9003074083391570215076) (lf 3244303)) (node (node (lf 12416393367) (lf 1135024762163740750) (lf 12416393367) (lf 12416393367)) (node (lf 2072765) (lf 7305649331493499338784) (lf 2072765) (lf 2072765)) (lf 1663147) (lf 3473751)) (node (node (lf 122608365592727) (lf 140754334122032) (lf 122608365592727) (lf 122608365592727)) (node (lf 1663051) (lf 140748494864420) (lf 1663051) (lf 1663051)) (lf 2023651) (lf 783713205641134110)) (node (node (lf 8560118009301034123428) (lf 855762000700489742) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 135804653084887) (lf 1044939579771912254) (lf 135804653084887) (lf 135804653084887)) (lf 9445854497302812360920) (lf 17046757502))) (node (node (node (lf 3288473615) (lf 1135006070465986612) (lf 3288473615) (lf 3288473615)) (node (lf 12416606375) (lf 7231952421693516349462) (lf 12416606375) (lf 12416606375)) (lf 62129454243941) (lf 3178785)) (node (node (lf 10671579283) (lf 136353804124246) (lf 10671579283) (lf 10671579283)) (node (lf 140200551866543) (lf 7231952427191074488352) (lf 140200551866543) (lf 140200551866543)) (lf 8523751535) (lf 3375461)) (node (node (lf 8338730055520019054755) (lf 140754334580840) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 43435743043599) (lf 7231952435987167510576) (lf 43435743043599) (lf 43435743043599)) (lf 16712114405) (lf 1035923580867362862)) (node (node (lf 1548465) (lf 6789077440436839301140) (lf 1548465) (lf 1548465)) (node (lf 1549304248486395928) (lf 891817185193279550) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 1711436586065756268) (lf 8855220868584682405918))) (node (node (node (lf 1243006692703223812) (lf 9298194940028278063156) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1107989973884518550) (lf 140747555340310) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 136904835915945) (lf 3375413)) (node (node (lf 12684894357) (lf 136354743648356) (lf 12684894357) (lf 12684894357)) (node (lf 13356277955) (lf 7969849211738563002400) (lf 13356277955) (lf 13356277955)) (lf 62129454063665) (lf 3457393)) (node (node (lf 88859811084653856798556166) (lf 7010456380421731205134) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839151171) (lf 1153025970023153712) (lf 5839151171) (lf 5839151171)) (lf 16712130791) (lf 1116994971229945914)) (node (node (lf 91277957943849737030778894) (lf 846773496901402644) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1126021967331868826) (lf 140751984590928) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 141304358887647) (lf 119857371365406))))) (node (node (node (node (node (lf 286731) (lf 138549069316126) (lf 286731) (lf 286731)) (node (lf 7010555477762724118670) (lf 846777894947979284) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 191323345494092) (lf 140753058463836) (lf 191323345494092) (lf 191323345494092)) (lf 140203773386943)) (node (node (lf 12147957909) (lf 1135009369000886330) (lf 12147957909) (lf 12147957909)) (node (lf 8120639513) (lf 6051252716781923729434) (lf 8120639513) (lf 8120639513)) (lf 1080992019110461608) (lf 3359035)) (node (node (lf 18144022454295) (lf 138553901154406) (lf 18144022454295) (lf 18144022454295)) (node (lf 8338874188302428700867) (lf 891800692518862880) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 13577312604388730732592) (lf 3391859)) (node (node (lf 127005338443943) (lf 6125039686479826386958) (lf 127005338443943) (lf 127005338443943)) (node (lf 1728659) (lf 1153030368069730352) (lf 1728659) (lf 1728659)) (lf 2089207) (lf 117656804573262))) (node (node (node (lf 319495) (lf 11677564974) (lf 319495) (lf 319495)) (node (lf 3959857203) (lf 6493947550754970746902) (lf 3959857203) (lf 3959857203)) (lf 1859747) (lf 3416479)) (node (node (lf 2214797335) (lf 14630469708) (lf 2214797335) (lf 2214797335)) (node (lf 105015911276699) (lf 855768596964950042) (lf 105015911276699) (lf 105015911276699)) (lf 1958125) (lf 3162439)) (node (node (lf 122606352326807) (lf 140754333843470) (lf 122606352326807) (lf 122606352326807)) (node (lf 1035945575395639430) (lf 1153018272636338212) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 974931) (lf 3506557)) (node (node (lf 7046897705) (lf 7010591488410552565774) (lf 7046897705) (lf 7046897705)) (node (lf 134154513055892) (lf 1153025970560024632) (lf 134154513055892) (lf 134154513055892)) (lf 136905775325369) (lf 14630838362))) (node (node (node (lf 1812062219) (lf 139649654702126) (lf 1812062219) (lf 1812062219)) (node (lf 11363716797751741415444) (lf 6493992586751244533782) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 108203214782563297027211302) (lf 3277077)) (node (node (lf 12416458905) (lf 16107044942) (lf 12416458905) (lf 12416458905)) (node (lf 4228243487) (lf 747685504442744864) (lf 4228243487) (lf 4228243487)) (lf 8389501029) (lf 3277145)) (node (node (lf 8191210140077751713934) (lf 17181728956) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 6107553867) (lf 828753597075750950) (lf 6107553867) (lf 6107553867)) (lf 1859763) (lf 10604306462)) (node (node (lf 3959775243) (lf 891790797719519246) (lf 3959775243) (lf 3959775243)) (node (lf 118211661586583) (lf 118759872987216) (lf 118211661586583) (lf 118211661586583)) (lf 9445854496202495295672) (lf 1144039658738401380))) (node (node (node (lf 1543675923) (lf 117659824472116) (lf 1543675923) (lf 1543675923)) (node (lf 16577405079) (lf 882808891124514838) (lf 16577405079) (lf 16577405079)) (lf 66527500754985) (lf 3195173)) (node (node (lf 14698373275) (lf 9298276023513268551766) (lf 14698373275) (lf 14698373275)) (node (lf 140200551768223) (lf 1153022670414479392) (lf 140200551768223) (lf 140200551768223)) (lf 7449927727) (lf 3424615)) (node (node (lf 10773348927599102173188) (lf 1153002877996924942) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12322920480632667160590) (lf 1153022671488221232) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 2007269) (lf 98961147199495)) (node (node (lf 1062952877965000868) (lf 6789122476433113088020) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 136354006220952) (lf 122058542022718) (lf 136354006220952) (lf 136354006220952)) (lf 9445872513900345131196) (lf 102265185058846)))) (node (node (node (node (lf 1335431) (lf 9150620975343705309214) (lf 1335431) (lf 1335431)) (node (lf 8781505959783715618958) (lf 1153022669609173012) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 140202699579551) (lf 9445881521099197104318)) (node (node (lf 1237015) (lf 9298140900131284402234) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 720660608948895770) (lf 16711622837) (lf 16711622837)) (lf 909421) (lf 3506491)) (node (node (lf 34636831121431) (lf 139654083887216) (lf 34636831121431) (lf 34636831121431)) (node (lf 11953940561512800755716) (lf 972865486348484640) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 141303419314353) (lf 3252619)) (node (node (lf 15503581351) (lf 7305631307199385174030) (lf 15503581351) (lf 15503581351)) (node (lf 14698569923) (lf 1153040263674527792) (lf 14698569923) (lf 14698569923)) (lf 2039929) (lf 126452897726542))) (node (node (node (lf 1368199) (lf 1135002771931119662) (lf 1368199) (lf 1368199)) (node (lf 12148170899) (lf 693636812161368086) (lf 12148170899) (lf 12148170899)) (lf 107598678076773038304280612) (lf 3178761)) (node (node (lf 3825410069) (lf 16643981388) (lf 3825410069) (lf 3825410069)) (node (lf 9224218816401005428890) (lf 140747823775770) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1941675) (lf 3408207)) (node (node (lf 87421577519247) (lf 140754333909014) (lf 87421577519247) (lf 87421577519247)) (node (lf 7047028807) (lf 103365099520036) (lf 7047028807) (lf 7047028807)) (lf 679987) (lf 3408255)) (node (node (lf 15637749927) (lf 1153022669206519822) (lf 15637749927) (lf 15637749927)) (node (lf 47834326425623) (lf 140749837041720) (lf 47834326425623) (lf 47834326425623)) (lf 136905641238745) (lf 16643981317))) (node (node (node (lf 43433863667727) (lf 9372080992216517935150) (lf 43433863667727) (lf 43433863667727)) (node (lf 6936804533563976614036) (lf 1153012774138593302) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 135805189808295) (lf 3211543)) (node (node (lf 1269787) (lf 1135043453861691470) (lf 1269787) (lf 1269787)) (node (lf 69823216705583) (lf 7010555469509138186272) (lf 69823216705583) (lf 69823216705583)) (lf 16980517101) (lf 3440987)) (node (node (lf 1297054836638023696) (lf 124809469542470) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 51132727140421) (lf 140750106181670) (lf 51132727140421) (lf 51132727140421)) (lf 8389599349) (lf 1134993976576671774)) (node (node (lf 1532075) (lf 140747018469390) (lf 1532075) (lf 1532075)) (node (lf 9076798002144061571270) (lf 122060287737944) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1007675) (lf 1144046255204073477))) (node (node (node (lf 10134659219) (lf 8486484157588052852788) (lf 10134659219) (lf 10134659219)) (node (lf 12819161239) (lf 140750106050582) (lf 12819161239) (lf 12819161239)) (lf 66528037642313) (lf 3227943)) (node (node (lf 10805797013) (lf 136354072559706) (lf 10805797013) (lf 10805797013)) (node (lf 4228259873) (lf 103364831182880) (lf 4228259873) (lf 4228259873)) (lf 16175194343) (lf 3391851)) (node (node (lf 12148088997) (lf 846759202847375374) (lf 12148088997) (lf 12148088997)) (node (lf 62127843418185) (lf 103365904924720) (lf 62127843418185) (lf 62127843418185)) (lf 8523817079) (lf 1035926879402246196)) (node (node (lf 34637904994319) (lf 8560009907512451268628) (lf 34637904994319) (lf 34637904994319)) (node (lf 12765696388745191374874) (lf 140752388079678) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 1720444884832141422) (lf 10603823134)))) (node (node (node (node (lf 1597603) (lf 8043591159733843034158) (lf 1597603) (lf 1597603)) (node (lf 7583703081) (lf 1044938477575929876) (lf 7583703081) (lf 7583703081)) (lf 139652943790238) (lf 1157564759124410608)) (node (node (lf 84023517438318590189256710) (lf 136351925076026) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1531963) (lf 846773497304055834) (lf 1531963) (lf 1531963)) (lf 892971) (lf 3408193)) (node (node (lf 34636696870927) (lf 9298194966416557129828) (lf 34636696870927) (lf 34636696870927)) (node (lf 56630151028807) (lf 140748226428960) (lf 56630151028807) (lf 56630151028807)) (lf 1153054011731837104) (lf 3449251)) (node (node (lf 3288670247) (lf 1153009475066789902) (lf 3288670247) (lf 3288670247)) (node (lf 14161584277) (lf 855787295641944120) (lf 14161584277) (lf 14161584277)) (lf 13872496543863466033208) (lf 981902375571374166))) (node (node (node (lf 335889) (lf 9298122879135705120814) (lf 335889) (lf 335889)) (node (lf 12550824099) (lf 6493974572352735019030) (lf 12550824099) (lf 12550824099)) (lf 9003074085041039229124) (lf 3293449)) (node (node (lf 5973155865) (lf 1135032458745249868) (lf 5973155865) (lf 5973155865)) (node (lf 1548475) (lf 846766900636844064) (lf 1548475) (lf 1548475)) (lf 1859787) (lf 3178833)) (node (node (lf 122608365592731) (lf 1044959918857977888) (lf 122608365592731) (lf 122608365592731)) (node (lf 5973352521) (lf 8560145024297365651492) (lf 5973352521) (lf 5973352521)) (lf 2007251) (lf 3539327)) (node (node (lf 12416589993) (lf 122058408312846) (lf 12416589993) (lf 12416589993)) (node (lf 122610110882003) (lf 104466221760574) (lf 122610110882003) (lf 122610110882003)) (lf 141303956185273) (lf 16912539772))) (node (node (node (lf 10604372102) (lf 9297996781644673400884) (lf 10604372102) (lf 10604372102)) (node (lf 9002857884217955877012) (lf 8560081966206000955414) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 9076843046387410583718) (lf 3277083)) (node (node (lf 50031738740763) (lf 125358687682646) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 1153018272367902752) (lf 12819325087) (lf 12819325087)) (lf 2072813) (lf 3277149)) (node (node (lf 2886000675) (lf 127558583386204) (lf 2886000675) (lf 2886000675)) (node (lf 12249124504285601153092) (lf 1153030367398641702) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 8389566517) (lf 95666571952174)) (node (node (lf 1450155) (lf 1153049057485979662) (lf 1450155) (lf 1450155)) (node (lf 1777753) (lf 17181687996) (lf 1777753) (lf 1777753)) (lf 2056379) (lf 1144052852877934716))) (node (node (node (lf 12013756563) (lf 136351522422836) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974287270038) (lf 999907978994302998) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 128108608659625) (lf 3359023)) (node (node (lf 12684845205) (lf 9372081016405773746266) (lf 12684845205) (lf 12684845205)) (node (lf 175926021586976) (lf 7231979448788838760480) (lf 175926021586976) (lf 175926021586976)) (lf 16040911023) (lf 3375473)) (node (node (lf 1368103) (lf 999881590177972238) (lf 1368103) (lf 1368103)) (node (lf 12396716465226405969936) (lf 7231979457584931782704) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 8523800663) (lf 12482723845)) (node (node (lf 91277957943850287122169894) (lf 846766899831537684) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122610245066907) (lf 140750776565830) (lf 122610245066907) (lf 122610245066907)) (lf 14093884496544902529086) (lf 1116979577060179998)))) (node (node (node (node (lf 565253) (lf 9297969756748374245422) (lf 565253) (lf 565253)) (node (lf 16174686383) (lf 1153030366190682132) (lf 16174686383) (lf 16174686383)) (lf 811075) (lf 141304157634800)) (node (node (lf 14429708439) (lf 9298276008120105762874) (lf 14429708439) (lf 14429708439)) (node (lf 11585104751532957843482) (lf 8560117997202043240474) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 811083) (lf 3195205)) (node (node (lf 88521357615255) (lf 9372063008604333998182) (lf 88521357615255) (lf 88521357615255)) (node (lf 117661100425350) (lf 1153012775078117412) (lf 117661100425350) (lf 117661100425350)) (lf 958563) (lf 3391869)) (node (node (lf 3825541157) (lf 1153012773601722382) (lf 3825541157) (lf 3825541157)) (node (lf 16443285653) (lf 1044938479991849016) (lf 16443285653) (lf 16443285653)) (lf 141303956299993) (lf 1135024762902249558))) (node (node (node (lf 1253511) (lf 126455514972206) (lf 1253511) (lf 1253511)) (node (lf 64325255864357) (lf 720658409120333846) (lf 64325255864357) (lf 64325255864357)) (lf 1892455) (lf 3260687)) (node (node (lf 14563877015) (lf 14630469710) (lf 14563877015) (lf 14563877015)) (node (lf 1564735) (lf 738678305187987488) (lf 1564735) (lf 1564735)) (lf 9224444023323630321834) (lf 3490135)) (node (node (lf 122608365592719) (lf 124807187726392) (lf 122608365592719) (lf 122608365592719)) (node (lf 5302231115) (lf 1153049058962374692) (lf 5302231115) (lf 5302231115)) (lf 2023635) (lf 810734803405406238)) (node (node (lf 1400875) (lf 999903580410855438) (lf 1400875) (lf 1400875)) (node (lf 122610110881943) (lf 140750240579646) (lf 122610110881943) (lf 122610110881943)) (lf 9445854497302812360888) (lf 1035953267681312868))) (node (node (node (lf 5435957263) (lf 981883680853704756) (lf 5435957263) (lf 5435957263)) (node (lf 12416606359) (lf 828744800177422358) (lf 12416606359) (lf 12416606359)) (lf 66527500755045) (lf 3211553)) (node (node (lf 12550660251) (lf 138552827412566) (lf 12550660251) (lf 12550660251)) (node (lf 140200551866527) (lf 828750297735561248) (lf 140200551866527) (lf 140200551866527)) (lf 7584211023) (lf 3424613)) (node (node (lf 1351717) (lf 5534689832924518449166) (lf 1351717) (lf 1351717)) (node (lf 12322920481182758551622) (lf 828759093828583472) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 2040053) (lf 1116988373152940039)) (node (node (lf 15906349233) (lf 846759203250028564) (lf 15906349233) (lf 15906349233)) (node (lf 16711885015) (lf 891817185998585918) (lf 16711885015) (lf 16711885015)) (lf 1711436586065756252) (lf 9297942726354516951070))) (node (node (node (lf 10182836929063844724740) (lf 9372026952319524274228) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1515577) (lf 8560262110191096102934) (lf 1515577) (lf 1515577)) (lf 136905372803301) (lf 3424565)) (node (node (lf 1548449) (lf 138553766936676) (lf 1548449) (lf 1548449)) (node (lf 13624713411) (lf 999903581618815008) (lf 13624713411) (lf 13624713411)) (lf 13577312605488510992464) (lf 3482023)) (node (node (lf 10847144904496058220550) (lf 693632414114856974) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6107586579) (lf 8560172052492199690288) (lf 6107586579) (lf 6107586579)) (lf 16712130775) (lf 622597)) (node (node (lf 97318524510375) (lf 7010555462912068419604) (lf 97318524510375) (lf 97318524510375)) (node (lf 1126021967331803290) (lf 17180622928) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 141304358887615) (lf 125354929586206))))))
set_option maxRecDepth 524288 in
private def p20632 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31fa695c5cd0b9e223a67cc23105ae32e247bc5cd0b9623da48bc41b083a245a5f3c55f19f123962ba857711c929061498a408b8f15fc2af83df0b8117162e285330b8d2a3e2af83830a9529061488044937f26fc5f3835b17c1264e5478a410226264a316c5c90c5934a60e182cf09d617c62e485f09a4f155426385dd8b921772692c57b1a3532ce2bd8cb2929f0c644a745df8b92177a614c1c3185131fe23c857d1a312ef616c8d1a976b157c2df45f18bba31fc2f846878d0e2ef2359c6ff0d651a1e2158bb48c5b18b43434d238e5218ac1794cb78b9232dc2ee4d21844e090268fc4b50a2d347633c868c8cef1cb433b4d1b89e2182a68cc4ef08a5345e2078cd29a2b311c34a44378842157423f84369a270f7c1e746e18dfe1b82688c4e3088518ce3878633007933d601e8cf502c134262aa84c7083609540af8d09085d1b7e36f87170e45343e05e80448d831b04326c7190c99031e06380448e0f1c8438385308c6b18d401e4cff829e33fc3284d0d8d86190e38d86429a1710144594d098dbe1c5c39185dc9a0f019c04b4cfd858a33f2682c02d005e09f2681c5590e131c5c38485309a03197431dc7190c751b163628cff8e1e19822fbc57509c60f4c18a85f71952110a35ec57907661af42214cfd8582213a67dc13d04f133e61f285c099ef00f40b18cf58cce18c231ac63500fa1bd43234cf387ba31f601e8c7d0d8d0dde19b80b507ba0ddc678c6c50e1e1ae260ccc1905e533be065804499db087c279820c982b174460a4691853e1a441fa43a987120c0c18f43a3874614dc1d44ceb86060bf41d042ad856e0ab2659c5d309f232ca348c6910d361b52674c5d30b0613d43054c858ba2321235dc7170d751bbe26f8369094a1bbc1af46b58db61ad2395c69b0d211ba637f86e88be31cac34385cb0be214a414d4ce7988e1c72672c50104260822255c4ab094e0b946054c4f8b9e0b0c06b8ce1053a128c6274ce38b9e035c1f84ce18586306a356c72d0d59322620e8c8899bf15d427185ee99bb12dc2a2840099b70c642214c13836e0a52608c5d718220abc6098237047232aa66ccc7d007930462eb84bd03a6304266bc1b509151bbe37787210d5d1a1636c868499ab13742f746f18de21292669c4f10c1133461c183fa9877039c61d4ccf8b0a1822666c5c90aee17ca38fc5d70a9208dc11c8cab0805189e313871e99970da42814c3b8bae30ea664c2311921308e2eb8c22993717341a184cb193518b6316871d0bb9331e0e884be998b14e42a483a48d971cb436545f58b9617d2661c4e90be9330602789be997f0e041e84ca785ae175c6534cbd8bae08c416b82aa99770e141c380189973163404f827c996f323c65ac5cb0aea138c2f84447883a111a659c2dd0c1532c6171860a8ddb18b437684a48da7129438e872d0dd918a631486d28bb7132c20285cb195e176c34cc71d0c5a1b2c3958698995f0d1c27485cb0a3a14842f78c4507d932b639086cc99570d2c00c4c45988a1b32182c30500f20062654c6e70e61329e11882b0994b10942138018994715dc2f746ab8dfe1aaa650c71f0e421be264fcc170ded32761c083d299371cbc31386cd0e5618b438e84050bb614841f64c9989ba325e2e585f0990708c42eb82d703a2320a64ac2d71927073c11885d7190532462c6809f04ed323e63f872a991b15241ea46e78e2e1b9a645c1c303ed308661084a499130c6422346bd8dd21bfc35e4c8787121634205809f07a917be2e585ee990b158c2f24c8381be0ac2640c6cb18ff1cb438e46798dfe19e263ec6f50c6931ee11a854b00ea09da63cc2fd064109660d4815902e9093e127853904b131de321871b0cbd31d61c483fc98e708ac1544c718b1a0282637c22904ed30362c58c0c98db31b456581a715a931b60d181a515c931ae6358b1906722c3a635c33b066e2c52634c0c30089319e211844d097d31962b5825298c700c46314c6198be12fc2ea80ec960b318458283311629318e180831e98c30ce419a8b0298bf175c0e784be98bb065c0d28ac898b700bc0d6804498b303d407c89e898af00c40224c55963a13f458b46678e36199a629c0c702a51a9e38c86a698a317241f783f1053a1b2c291862d0e3a178a1f7c5c90d0e1a3c31686290e3a1b4c1f783f10a4212542f1411b859a013c08d4c4f8a5e0fca626cc4b0bc61c7431686870e0a0a6c25085309897124424b853105361c2438b868a98930e242ea840306960c82623c72d0d0d3116313872e981f303c2014c438ac6310a2f5c5d10bd5310e26b8c418ba20af42f54c3f884210da61ec58d0a9530ee1c183fc9873023408146998b9613a41a385ef0a4e0fb2315c62b0d3130de2f08497053530d62eb81cf055d30ce0e78c318bae08c41544c2b8b9630c2344c5cb185618b438e8c270d12189c3978c318be617d428e848f0bb9309e14e8523184d30be3978c2d8e421a22615c5cb0d0e1cac14e85290be530a6113829a8bcf135c2b185e6984f0a7c24b85dc984b172c36586cd0c5a189c38e872f0bb6123c2f742ad839e0ab2611c1cf056e08c41574c218e421bba60fc54f0996177260ec553050a165a60dc5cd01ae0a7a60cc695182f1cb43954c158ac617aa609c4010a920aba608c401181f0e3c1c8c3910031303621184f7031e1162605c5870c21) (ReplayFast.packedGroup 6 0x55401a80370ce61a14335817f0512117c0b24af987260e642a54af795ee2be41958afa95ef374c57e8afb1b9e2bda6f4c07d0c8a18f203bc0770a95379e00a831e9bcb019c03e4de382b605d26f0c4350919377e33481629bbb099c12f854a9bb709b42a54dd982aa058a6ebc06900f937561e4831e9ba70cdc57d46f38de6193c321807c9ba305fc33686649b5301fc6d4809695ef0cac1988af91a822bda6ddcdbb0c79373e1dd8afe9b9b151c29e82789b9714942968dc9992e371e617829a9b8b06c40ba4dc38b0209d236fc6df085914a6294829a9b8301b404a4dbf80ba016c5684dbd808e014a4c4c06300be26226ddc651012936e60e5820a9b6f162c22c4db58aea32d465486f09b67070c0fc4db18aea32d46998daf8d4a1cc20b0c15502c136b62eb8231187936761188d9c9b5701fc6d4c6430c9d369e2758c969b4b044c4c64da38cfe090a6d0c1a119b1367e2a785de855708c416c82aa9b3b0b540e882b09b3715bc2f94d878b02361a6ccc18f04f9365e26585e09b2b01c40504cdb851e336a6c9c7350e4e17d42f9848f0a3a178a670c1c319c13646118854a9b0f15846c34d8f8ad6152a6c6c4a30545362e16984eb0be9336e1148cda8dfb161c27c86fc9b1308cc0c84d87851e17026c2c1cb0419360e0b982569aeb0ad46ba4d81811a31926bfc34709da0d9a684c5691a1116262c4854a9afb132c4564d7b8af618326bcc173049d309e2658c269aef05cc21c4d7584560aaa6b9c04f09da07e26b8c6370e3935be319863c9adb0d1c02784ed06c535ae2b5808d074935a61d283a30ace0c4a6b3c4a307e90fc664083f09acb08ac1294d638596330a61ac2b718693586321862e9abf05cc6aec4d50879356e0738c109ab31a9434542a9839e0aa26abc2c31a7d355626385550bc5354e0e78c729aa3074c65d4c258aae3092304c58309ea1822612cc2507da125424d85e3191e17ba6a7c2cb0be5353660b83ed093617ba6a5c45b0b79352622d831508a1351e1c183a09a8b323c2ee4d43844e34fa6a0c2fd063d34fe2ee8ce7053934f627a858308b211440d7848c9a770e041d04d39962e2c341ad89969a6f32b41f64d358c4e1c4a699c55108be1652698c55f0b7934960e882a89a2f309c1f84d11844e0a72684c17304a1341e0d381990889336e2b0825299630264326862498b313e4626c57b0c11312e27c860e9893132c2f14c378a9e30a62658405177a309e64085e2981f0eec1f34bbd86f61014547c34307d91cb64cb810f12f11c861a383ec8d63070c15143b38372122a1c6c6b10d760eca049c2fd064d02460488093071a18922fbc5cb0bed1c6e2e48d088d23173c34846ef867e1bba38cc5c918991c5e2e48c368d7b107435e47158baa303a249c49318951c3e2e48c2686ef018c1bb470d8af2336a385c0311891111620e84448e0b175454746ff8ba62ef237ec5d319611bd62e78c288de7009468346f1883a3442371c5d31a2d031e0db80c68db703c462c429f8b9e0a7a216c41b0859110e20e844282c700740b14165803a05920b0c01d02c10c3600f830c8133009404c4097804a025a04ac025012901fe00d807e80a3008c02840538046014a0bec02702f905fe013817e82f7009c0bd4181804e0602041c01b01050c3e00f830e82cf00740b340818036020203ec01b00f90c6e014831a8be7172c2f946378e5a18da350c72d0dc5002e37a800a8ce31bd433846698dea19a233dc6f50cf518fe37a863e8d371c3c350466f8e1e19ba328c70f0ca1191638786448d031a6c34046bf8db61afa32dc6db0cb51b6637f86f08d931bfc37e46a58e2e1c5233fc7170cfd1a4e34986a48d3f1a4c36446738db219ca335c6d90cd5188e38d86228ceb1c6c34f46558e3619521c6c719071919b638c866c8a631c3429846398e1614c231bc7050a61129637984a4839319d40e4403d8c7200f2318c637007918be318803c8c4b18bc01e400b8c4a002a311c62300151b3616880d7053a14bc2e5829f094614a424e8c970e5e1c8436683f49987172c661429b8b9e0a6a151c5cf05450a762e7829c8543173c15045e38b92178a2f0c5c90bc1307e2e48c1e87e317341f843f58b9a0fd21f6c5cd07d90fce2e683f2885f106c2174431883610c2180c0310601346e2e98d249a33174c68d4ced884634621d4c03107510ab62eb82ac99a7072c6764ccf8ba6334a638c5d3199d179e0168c708ba317442f34c79806231e2695c4e9194531d62ea8c7498e7175c6394191805e0642193c031064d0c860188320863f00c418f432580620c92306c5d30c19182e2e9860a8c1f174c30746098ba61822308c5d30c21302e2e98c0a87ff17541ff43fd8baa0ff2158c5d70561100e2ea840287f717541fd44018baa1002668c5d519a10576213815c860f109418340598056016222cc42308b1028601680a080ab00ac02a40578056015a21cc421087110ee210843a88af108c22b445588461152229c42308a5114621184508553175c15442ab8bae0aaa157c5d7055d10f6210843c8bd317442f445e58ba2179266ec5c91a5523de2e488f6886f133421b46218baa33721c6c62100150c8e5ca8b8f0b222d9a181c323084a0c0c2a5438b87160e3400c4cfb99f609d2697caf51a5b2e841788b74888b138c222430186020c8263fc423031e)) (q (ReplayFast.packedGroup 6 0xe7e2b3843a872f0e5c1cf854a9d7b066c2158dd89d77157421c4eb988960c820bac43502e91a6e2688514861b02dc2c883dc8007007c34d863300060c3275bc23d010534f669e84849d6b042449f4eb3894e12d40f34eb180220c4a757c5671d1d3ab611680188cfb089c72b867d04850d462658343080a0d42667c615199d3aae27c82e70c153aa61428d271a6a34ca753c33f06a1328665085029d4b08542804dbb899e3212107ce5b00da36ea103c20f096a081a0fcc4e103f13a8e23a85649d431fcc20788ba9d3f1cdc2fa4d258462349270bc4c11c2d3a767268e5308013a6e1c4840907f53a6629c82769d2f153c28d4e95894e1842749c4ef08a13a46206860c99eb019c67a4de5814a37921edccd90d8e0f6a747c4cd087101e62af8e0a80ef01e403b4e8d82aa05ea745c01f06623362744c04700a53a1e09d80569d0b04ac02b4e8399b23a06331814e8917041c0a7444988920644279848a9cff032c7344e7d81960f9a73dce4902e910ce2b584329cf30d3c5b74e77819239da379c067014a0eac3794e778256054a67fc067014a191403e4097814e041c67f80969ceb0e0c2004e738192054a67ac0a519e9365608f8d949ce3382c0504cf580fa19043268cf49a37185468d4e6f80ce390a736c26304b6152a735c38307f91d463a880449cd306ec14a4e67872a0e746ee4cb9805232e2732c00d008939660988e589cc70bfc18947078e0e1b942234249849205d2730c8a911d2101447f4dd7815a375a72cc3bf1cb1397e21a83129cbb07cc028405386b6014a72dc1131b7918d600d8634826704cc02a4e59817e365272bc2c10de939562a785dc9ca704c46ca4e518086112c245430188960c02362c14f0d8a0f62219c43304b119ce05f83bf014105fe013832f088218c4339817e9c9f029c036810719fe0252686c0b100fa34341ec4e4d878a01d40504e47837606cc21c4e43829e31dc03e4ddb803e0ccc66c493f808e014249dc93b05e224fa6e6c02d005e37326e2c02b0422088a620c4d70a6a31026bbc0a519eb019c04a4c7d8c8e01f24a7c421084e3712492c12b04211f060aa8cf48ee318bc32180828d83025c36083d88edb1db447c846912051db622f846111f519f6623867c8ebf00f4349830e8b4f1cbc616829c8993108421187ab0f5211743d643578a7a1514211802d00621eac1ea8799129e1e321a0c21f0a250c2e264830b06820d5a227c6d50e560a72226c0e500310f3626e856f192d0c0e2b48d7681270094049897884e331f41ec40938052009c4e5899f0126112c226844f060609c42de85a70b7d09c64928927004e267c01489cb0126113c181844b04e20f344e8826d15f239221e6c027133e09944d7809304de270467483cc84e3390c013899f04ca26bc49289270052272c049844f0606112c4eb8259133609c44e887c10b221dc411e8967072e376a138c027133e390c12c899b124a249c01489cb0126113c181844b13ae09b42a58af9072a09c2181c0291396009c4cf80930896275c2278e43124e249429c856704ca09644d7899b1c8e274457c839d04e3270c3af89668127390c013899f0052272c0168927124a09c41368265135e024c1e083c70b8e27442b382591c9a266c72389d6812726bc013899f0052272c04989c30606157c2b38259133639344eb8e47085627443b6839d1c8939360d78488860700a44e589270605392e12c8e4989aa30fa3e0c9d71386266c21d87c09c8f159c2af87c10b22270c3b8839f1c8b08f44b34e43804e267c01489cb124e24942b58e4304da0f1a721c56b004e267c01489cb124e2494138826d0a961f561c2831e8f83164421587c08ebf08f4215876c879b009c4cf80291396112c0c789d70b221f54164875e878f0f1c1e6854a8bcf179c6ed4e418aae155440d4e3f8b4216b42a54715897a074c38a4e1186f60fd2388ce110e21195e31f86569b1f0e046c7451b9a8a17ba28cc51b094e1462386c41d0e1938f664083f29c77178c640872082fb06840be4e3995a22bec1758ade9c6f1c9436484fe9c6b16046c84e3388d2164a6c8c5d71b2138c639886a50b2538be64b849d053538b61428d209c5711cc27785109c530a1411387070e261652713c3191a561ccc359835e9c4b035c68846bd86321af2711cd1505e538862e985871c3f08a42a54e1d86960c4a0b9c17309aa079a70dc3831ad53866046824e9c2f11742164e158a7e170a709c581051e31ba708cc170bdd383e0468cda9aef13546bb4e0d85ca0282241c4830089168e03980750b5e168c2a545a78b76169c13284529c1701d4039854a9c1313dc1044e07817e0f040504e0580ce01fa701c23703a60aba700c4d5087137fe0318661029e37f608280568cdb1934336809502f604140f480548ccb1334244446389ea18420bec027003a0554231817d0cda1994312846b02c537ee2458df980860f9a6fbc58705ca18326fac0430445002604a800902f537ce11181b7037217126f8c38301c20ff26f7c5330a7e0e92307c4f905ce183a6f6c0c907cd37ae0588dd69ba7311c6e7c69505e933de27e8c0888c70074231845d19ed32e61978632991b130c57ec5570bb91a162c6809f191a32e22b2c58b09ee063c229427b8aca17aa139c19f003a00940548cd882cb09ec2a08272806f06ec2dd848c806b) (q (ReplayFast.packedGroup 6 0x1b3e26b8c8488a3160c22844a18d9e1b54384872b09420a827d0c49115f936a60338da89f3f070c14d471f898a1c7a7cec33b04e135e60468d789f370bf41894d8d985a32b46c64f1f8ace3922492c12d12490d0626884f306811b0605586c086a713fc78f83529b1b36341fa4dbd899636f21f5c3eb0e113e662e784eb03861b62719c5511c653e5e18483a69da30ae440f46cd8d9a30bc7684f95839613cc10f82089f271cac39b868f0c520dec64b849b07e93e462748c9688ab13bc22a47f589ba13a43fa4d7f809e35fa7c7cec31a893e360e18f888b13108c2c44f8b988e1bd27c4c29b19ce178a7c3c369117d3e1676087e29f07137427488c69f0300b401581409b47368c3914589871216226a4c33f09fe35241af46ed83861bb2651c56f19a931166228ca29eff108c242895a9efb089c2b78dc9859e13ac0e18dc89ef7012c10846ed89da0cfc3764d6f868e35ba306c4130c1930fe2668c3e9ef31524783834b080538be60b8c471c5d3dde27485ee9c8f1074723444789c6111a7bac2cf1b4d23e623488f89ae3089c6b88afc9ee7161c7ac4f7181da040a7b7c2cd1d813db645888cb06d224327aecf5d10b13dae1188f6981ce30d27b3c58d0712027c20583d09ecb102445b4f6382b6152a783c2331e0d3d6e0708f5a9ec30b143444e9b9d3612cc6384f5f97a22f642c88ba09ebb21d41b488609eb7102c63a4f598c1a1844278861e9db702e476d4f5789963b0224cc5cb09313b761708edc9eab162c6764f5381ce36727a8c1a903213d3e26e84c31a89126624c85310e121cac3988e2e8933128424c4f4b9e96226c7a6c2c910413b1e76386f4998f13cc6634ed389e63b4a7a5c2c50582211a7a4c9b91e8f016c7274f3f881a3cfa7a2c58705ca3a427a1c0df08253b261428ec898e310246384f418b0e0b9468c4e258586389279fc2e518153cf626588a89e77050430081429e2b019c0528f1484a7073c61840878452021c146825288a313d42284ef1842a3bc279ac2c1050a374c72b47038b0a13e479a467785821be437b8703185a19dc3158db29aeb08546ba4ecb850a3b2a79ac40f1e6935d6270850285bf0b7c6ba4f3985be324a79bc4f91e6b0b9c308470789ca0c6438347e185860b043f04d0984523422799c0571b093cc6239856481d314f411882d7194e34140748ca49aeb037c6ba4f2f834a3a0a796cc471e4d3cae25b854a87b70cec1ed422f85c23392116c22d045d342615c8d089e533ab42a54f27894214b414d4f25811e05dc13e45618b02158414785c29e470ce47414e158a6e3852790c3390c653c7e22d8309187d15f62be84509e3b14e42a085c29b7b0cfc36c4d6f89da1b62338cdbd016635ba22cc02f006211620bdc17b0ce2194a6d9c21509c23c346d9810905ed3c6e1a183549e3304340a74f179a02053a78acdab012931de63b814e9e271184788c5710b2935be19c8d6e8d431a842804f0f89be140277cc41d1df13a9e1b48ea69b330b846cc4c9185c23242786c2c1053f070c14f4f0b883a139436c4f098712152a723c4e50dd915a615c85691b0634247238c689e0f08d400c44578b16115a782c3f309460a7a781c4df1df93c062c5818f04f13b8e77185649dff0bc45794efd86d213fa24fc49f0e113bee1608b689df315e43844ef788b60c0a76cc22d1db1114e27a858308a53bd60b681e69de718cc6ff4ed9839a3b6245bc4f905c6302a411c661029d1fae26284c1116d1f7e41187eb05821f7a411c2c3058e208a6c1c5691b0526b602789ac85ff0bfc1a64a6d94da354e08689b699970acc6a9471f89be332a38ac7150e3e0aba778c4e10a013bbe2be84529ddb26d4577810d14d5349616a8d249dd706b40c84ee98966100a350c6a10ded38260c78e089b33162c6cc4ccd8316082a16dc2cb199907460e882db05613b9e16585f49a6f328c1bd8d370e5d3b9637686f69dc706ec2464ee189a2145a76fc0bd01413b760c7858b0aca09d422d827f0b293b6e03780a0875330341d48c6308013a5e24e8c96885f131c2aa842e845f15241178cab08050fee2708e9687230e3c226839107f90e3e1c7834b07f50fc61a1840507e2355276cc16b02b93b5e1158c349dab073c0f34ce589ee15940c7845b19c93b1638e849d1d893b4e0e584d1097d3b4606b85f50be6127424d85270d213b3e18f8c0c9a2f0d0c2028d169a8b351464b4ec195fa339c37a4091804a0242383c41d0e0d17de20e85f6897712ec7664ea5816a1b12737c0a71cdd05fe0cd817e9b8b01046e24e43815a390a377c4c50ddd3a5e2618ea4841f044c107409780da025a713c56f1d2d122e053848a9b9713a471344998932372a75bc5851d810c3619d830c9d1302bc75b4d3380be3a22029c05f00a511260d78448857715c46994175836a05d213dc2bb04f509260d982489bc306d46f04161832a0582386c4e50e1938ae2668e2a9b7f017c6df498980ca2622683c5751a0d11162ba84448de315d437846e38b0a1b8a37fc5870dfd024e011809288c7160c2314d5f8ad2357a766c07701d93b2e10a8e229d9308546918c8c98630b646184ead845e3ab2716c5531c59388e1608e231cad3b1e39587290bbd333e2bd8cce82a305440224ec5988e0a6a761c48f092e3722760c4f508c60f2422c4cef836e33ba75fc1b90919) (ReplayFast.packedGroup 6 0xc820e8c381088906b667c82d7199206b42c682311a0a027c06f81d102a201640a045e39b46178a44bc3df0b79210e7838c3c8be314cc29b85f0900b30045fc835b13a91d063aa804f0e811ec62c283890be11ebe2c283810be11c2e2b78e310bdf13a42f746d38632224a22cc4f50b0611622bec4790af91b3e268821f0a2d17c6016803107a912e62c682330a9511162af8dac88071604382440185de2efa1e3c1771ef50d9605e8e52869330346758ece83f7073c15b8c3083eb07ec24e81f4868b13ac2b442a3880a312214fc37b1f263634151872f1d2d094e3858f79097108de65a8ca9088908b62bb8c96823715e464440918da623bc1c18c431222094c44b8091115e132c08d887715fa1c746238557044e0f1c36988ef046e1ad4464833f1dd220147b788431eca0b8c16188dd1a7e0a6c067849d0752187c4828cd30632012c1b3411b82361ec436988ef01ca32942b58c43122217c41e3411b8da623bc1c186d311de046c1a5840082371b4c4778091188624441e3811b0bf21ec420081798ad6175425b8f288237310c48883c70b0e1ec436988ef045a15ac1c185d51e56100a048c6cf078e34744218c71019e23f44028913046e196c464804f023a1b4c47788c904a6225c68e8843046e196c47e880518e2033c74d88dd023613b402781c3122605e434686790dd202440fe417984a60a7c44b409182ee13b447e8805009e094c44b81c3122608dc35a87af1ae6065c0308d63120a0c64386817906ce0d941a48345067202426b1c4ed11fa201402782370d6a13d46db831506ce0cfc4574d1d8dfa0f1a638c6d311de34742598d6310ee0ae41e38c711c3602346f681029ac7094c44b88af099623f44028913078e1bf476088429a3b1b4c73a88ee9227094c44b82d11fba244a671c6210baa0ff4200834b08323c1c2c3854a91fb1b4c47788fd1e8a244a47ec5ed078e1b3e36789108e33070c6b98d1d18351b4e7f283c711fa22ba316c5cf0bba1c9438e8f2d1f8d14b620d84c70da6349a295c62d05411496295851f0a4a14b438c48fd880a0d0c11b862904a6225c47e8ce3100923f66b185570aaa21dc7f488fc9ac710142658253112e17642f1871d188e358c297837b11ba103c2c287031eb2210c15f8f9e9ac710141a182370c520fb2694ce571f223bc2574c42308421222485c4cb080a3c6a2f8c3831c410f1e7f3891304a6225c1628913078e13a446443c7878e242c48985d904a6225c2b481c31086134410f84f30c32145a2b4c5f10ad2148c6e34569992e14742f843c79226130c1298897078e21dc64685570e4a1c7469486c9182e210c0e584dd0986094c44b82c5196a241467282e11192358c40243c78f6208a41e384d50ad10f1e26189130bb213ec30b8ae90e3a305c114856b09ba0ae447e855504a6225c1628efd1292251c6948cb50aee210c48288dd1dc630341e38f0095d33fa457442379886244439382371216349c47e8c8d10ee3fa63d88f328e6b130c2ee42379fca1a3c3938253112e1cd469388fd1fd2210c0b98877044e155c14d82bf058a3e5411b89129fd3094c44b87270d1e0b047cf85230bba3f9e26588ae8e6b094c44b81c310861c9c39a887702e62ba669388fc8e6b125c3938afc8dab18a439a86d50e563f32158cc430c3d08de3d8818b0396094c44b8567084222dc27c85870ba632ec2a58f0709aa12fc1a588af11de132c68b8c2901ae2374207880483a708dc0e982b094cb26c4574810d14c93e9653686011dcf29bc08689b8934b26940868a5a99970c441d34c8989ca322212bc1af02c9094e7f28c95100a08c415b8d2504a6210c48984eb1ed223bc7738c9b115d038e76b80e3194a0acc665822b0ad6175c7d2808d04ae05ac65d8e6c9fcb310c4884f098baa3c227f1c52f0a4e14847f0c2c51d8b3b0c7c78ec50bb93f7e38e85dc9fbb0b3437e88429ba3339c7cf416182aa37440b047c1804e1f027edc45f0e193f661bd80d707e91ac629783f48cb3035c1a3811b0cb232b461683f50a5e1ac2719c4df1c651bb62e786ec9faf3c041744fd5970210ac5934c8780aa2652385c70b190d1bc622f86f09dfb0b146a24c8b82ee322a719c4691df935363658d4c9b5f063c7ca4ca38ade328c6d78e329fa7159441b4fd18ade353a7e7cc171f9b0b142944fcb89d60b242fa4c8f991e17d2294c5f50be612742944f259e4a0ed27e4c40d1e6d3f1e0e18d6e9f8b122428c4fc380c63a0a343c687165936ae03380a51b553cfe26e85f49dd33cfc20680e11dd1143628684be9917084c645483189be138441843fb8e4a1b241fd4fc18abe17027dfc4f11f753bd60e68ef49f7b085438f4fbb899a11fc2884fb987be104a7dbc0fd07493ed61ad8a7c98730ae461c4a8393aa04345414fb3850a154c2ca4fb18b02170a7b9c2e51ee517be2b785ee9f5f310c30c4fad842a0bda7d5c38107be0f427d4c57b0c211f060ca87c0801319443378008974f0bbc5d34fa78ad6095a7d2c2b5011a35962b58d648e430dec3904351866a0d427d1c333066e0d427c8c6c90d193dfe033863482e7072c10f82b902e5133e2678c148d9b0b443664cc788423dfa3f5c5d7198d16262bb8f90897317542c444478aea111a074c4b901d1092626187ea82b7056c1244f33857202346af8d8306223ab2642c21f1e65)))) (q (q (ReplayFast.packedGroup 6 0x136c41646a190820da441444438d42110a7c8c89517f33e444404ab1953a2abc27e8ab095b712bc2538bf895732b6c55c823d13d53e362b78fb29eab08f45084dd39ba63442722ce4513353c362068df09de3038473a4ee3844e0a6a0bcc34b02f13b5e2bd8fc89ab330746ac8d10890f15ec68c8ce9090e16fa12ac1b5037609522f8c2d70be13b1e2398c3e9d6b23c454788b09c7b0ae46c04d1588222f5a617c2c5192e30bc68846ef87be02420bdc41d06321bba06dc06d0226036a004c4d51d75001e0cb80090c7a0144002800702f532a6297829c967f0234269462d858218b236cc3430546101471e46719886237a292c5230e6911ee04f83598b1a3eaa0c4c18908f63d52159c2f71a2a1bd20fcc2b31dae08ac07a8d8283ef14940e185c90986138410a85e10e4a1c7439486790d921b64623862b03f207dc6ba8ef11e1a35bc17b82f300be0d640cd8670963f2cfc59c8441163d11fe23f83028e2f0b1464b872f185a189c2ef85230e2d17de3868ca91a550e361c085f686bf15e418c84e5068e0dec1c6835e9d4f15147cb84249d1b046c6548588991f323c39a419189f213d40c8472d8e5a04640888a44812b02a404a49b7805226da726c2271f1914b62e4852c853f15dc14f4719859a1c6232cc2cd0cb11f0600e87c09c6713047194e2180523f92702c3691f2534860118ee28973155c6904427884e12e20b0c19502c137160528e049b7b06547464db380b63ad2418c4dd1061021e2b580869b5315ac71042518ad609423d8c4090f6135be1668db2990b13cc642471b8ad61c6a660c5c91b790b4e1698cc0997f155c76344bb8b9a35ba25bc4b70975328e0178dc494f713147534a779c9a179a4dbc0631b51265658d8bef022227524bbcaf505da2e824bac627185a089c57e849705351f1e17184f91b091ea62bb8fe08e17161c04f83df081e32fa2f8c55f01d2037c0e9ce3503a632ea03ac27d04ea01d476f45eb8ab617aa2cbc10912e9134e1c083df1fb90f4e018802d0afe0f7c64e435788fe1f1a006c00d0f7909ee0888119147d0036006878d06ae10641c489770f520f4c048856f1eee1cc435285f107ae165c3db827b183a1daa13dc4d304f5165e1eb856f1eee1cc4352854f0e16165c22d828506061daa2f8c389006200b42f843d3806200b41ef857f07a5260605a80b30b2d25de0088429062625dc1eb83df0122154465187ad0e1600c4017845b08be11543d54977871200c40168d470a660f4a2f8c58d07a50d5e3a38357175226521abc02b005a17c44bb8107130203e44db400d882e1ef43a387a70f1a0d5c1a38ba9132a3fbc661872f195a00342f8c031005a043453b835b14f500363d38747001a00ac0168977020e26041fa80ed06f20dec3cc85f11b593fbe015802d0222043c4bb4ba9807e054a4cac03100562c4c4ca835b16112e165c28b0905e22ea27f6c26b0a953fae09e80a084ab15ac12a4fe9816a053a7f3c0bd1c9a3772380c6b50e01363e114858d1b1d3f961978da09b8f016c6e34d6180b635826e1c331003e018c059862e9b130a140414d138522370a5f2c3810afe344a1e7c58d079e0f4c04f841697bf05946c48276937b2f7c4de835b17c93f762af83a49f8f02fc1dc83e69a93137c36486b306d235226d7c2e31b5d3e4e19f84df06bd2e9e621861a909f310c42748978afe157c44b4ae7974e2c041758ae6974f0bc45d34da1803a36827c8c3691109313e3658c47189d2a2e07a80fb151533be0228cef037216fa687c02d1a1d0fee1fd8c8c9f1b155c7c64f8f88b6114a499c933173d37261138dc89d3f1cac74f4345859e0d122bec4ef0af90d160e183449eff311c60b82d10a51306660c85f49ef713742804f798b021594606818f0b7609e46e182e11c0d25560128954996300946584f458ac60e9a681c41b1a053cb626185e09a2f132c68b4f2b8a920e9a794c5330a7e0e9a6d2c4c30aae350a51eca8d1b4a28f2581cabf162a10ac5814f098b1a15ac1148f089e370b441138f8e9e2f00bc01685490a7e09f2780c02f005612f425982109dd3045c49f482585960b0c4124ee380be3a2a754c395073a152a499c23d142d2486490890501f6040449948dd884a0c2446e4905884a0c24482492180c624840ee89449d2f04e4638417b82f60252490c9210056329665284250612151429a8e31810a0e9a6e3c0690212390a6d4c32b19b136561978cd89b1b01a431a47fb8ff625326b1c683051135860848f171d691b0603686c098d306ec63443d598f20f52691c0a51b5125560528f7e8ff725541d6892c884b10943fd4d1d834218d2212c421084a0c4a685c601082d33e62638555196d250605d8d94925314f42a2880f805a00c41e9476d8eda02423fdccf9125204044a040c5818a0f9a3fbc80f0ff60c643fb476d8842108c3b64133840604ca03fc06900fd33e603d89049993048c0a94c8980c6053a638c20300a930f6013819b0c5d01fe056807e9243016c030892097f300ac0178210926f020c014832f1ac124d626184c7123124c649a8931088224da49dc8ef12290a4e1498482922715c47544911835e0642482c5450a6a0e9a47ecd231a4d23be68588f291bb151429a83a09193186c2df48af927624ca367c4f30d9d111e21083810ace36b2222ccdf1952111a0c6c017031a) (q (ReplayFast.packedGroup 6 0x76c0ee810305ba064c0d589610db623e419c893313f123e64ee88f912c6277c4fb827312ca198c78c496192c20ce450b496192c2277447c896f12c72f1c4b18a0d13ea053c0118da10cc525be4fb89df04e6358a4b0c8f913b2279c4f789e3130e02a419c8da11ac523e602f806312c111d61f2859f0b7216d427d88f9036e076c0ee810315922bec16e819312de0ce44998b3085bb076c2af8ea70ba6088c02281d703c2002427c8ca3097e11d417382dd070612da4b7c9551496255400d896f0c6619844d2c9a5029d292e11e8a4a92df008c4b74afb816228ec4aa833912662b02564c05f00c6262a47cc5b90c260f941ef85b5036e020c323801b006e0dc447c844384261dac3b4887910ce01142618193035633644db8453067221cc26d8579088523e60db8037016223e40b7c36f10b102c60c980b102dd0dc601b837110b128e605d8cc893c327944f0810713b525f656b89a3021a29624b5cad7020e2962396c72d13822c040868a7292d3093c5ec48f992aa1dc4011896a8ee3006c3b84507822a35da236c46d061d093e47c80908497018c63541b7815e02b40528a3882df2ecc56440b1805e0112040cc6308a101fe4b8897d0222043c4b44037806e0c0c0db808d00fe00dc058824f140a092c0b780c9047603c4558806901020114320802b0c762bea127c24b006e0c0c15c808d03b6093a125c2b91b0505be01b830302de06de0468d6b07460e14189416f8572023401b830309f636046e382b9006e01fc046823b02de141c0db8f2115ae2e345938b87140a2e5405680630495371e12781db057201fc5ba424f8ad63e9c1278549019611d26c0c2b9188602342b5861f1fe20f946c0824f0a9205bc23a4dc59b8a300c1978bf69b8b0ce41958bfa9b7f3fc47384d838452141a0dbc1b1036e093a5c5c37106da228a57dc0c918ae054c0828b8d134634cc5c3499195f626424ffc9ff13f52e0e5af82ed16f12a46548899702262912235cb8b08d62e0a56acad115aa28dc19c895495f709ec57d49ff85da27fa68ec067067234726bcc9cf021a29f24eec0b3014e27726afc1071cdd31ee015804498ef174c05085fb0b0e31ea635c05b139d2f0e6df8989134123e623088f88a0f02345e18d808497020c7108646806f00dc15c808d0ad6092c2dd83e51af2093c6c081b50a9211d60228eb1074d092e0468d6b074615241c28e5f1f4d00de04684fb0572092c23a80370452360a282c507091e141261ccb6715ae0bb45be4a7f93462b5c5028dc7153911d6046856b1b02093c2a48a7e80ff38f4147807e86430bf47cd8475064101fe03f8e3d09f630e463580370726357a635c07f09f60ae41254c39845201fc046856b09f60e9c6f08dc48dbf349c2aa86de981308543508a0a978f27744f3810d12c52c3e5578b17020e29f253fcde1074d282e5d782f1162d25767f68a0a8d4313ec3508826926f01744c8424b811a35ac1d185491bc23e9a03fc24b09fa02c403f80ff1799092e058807f01fe2f62058c4fb1c7a310c49b407f8162084c5878ab118aa018471e808d0476257427e81a5144201fc323866914fe092c59e8bc714fa059c4aa4bc785de09845f44a7f81622c3c0468e3d14fe25761098ab118aa01842b5823b1446256c03f86430cbe122c63b810512ba2a147f38c08961f02c407c8b0e8bf7174c70685fb1c152f0e0d98fa6816302c471e85b9163313ec1584b0f97b229fe27e8bcc816302c461c4937851e187a058c08d047603e46b583a3070a0e1c1c08c5d1a8202c427e8a7f18aa288449b8bf694ff02c427e8d6b070202346f783a31a8238f427d8b19161e284a49bc01b034a0184056893681632f6453f8d6b070202346f783a31a8238f411d84fb01622c661308365051e3a52587cb0f034a01845e38ead14d12c3e51f8b0718d62c3c03383ad1a1902c658c8a17003602c40568647042e2f2c4db8bc298bb00bc62e4dc585723e9a53fc06100ca2c52058c0831b8a02c453f409980ce026263bc0ad18ee020a7f9cf3700b13fc62dc861e9fdf2a1408689d69d5b0cec4aa4c5d9d5a00640ac8fa69633317458c8b0b065a290a6cac21305de2e8c3008a2c88d700a46ca416788d6059a7f6c2eb143539c6753861f0c3615ec2e183e509a6174c7384e958c3e187474a8c149e4300c42a4808d0ad60e9c17e8eac9c7b08a471e4a4393de255452146f38de60f9a1e0c3c1169302fc1f34b4381fa0e9a4c3c0270046261a5a0cb43168206940cb8b4896832d0c5a0819b16c92d0e0cc81a703462d0a5a5cb4b032e2d9a5d9c19b034e2b0a564cac903322b925d6c4bf07f23b32546c1a71e41257e4b7810112bd28b65b18bad09fa2eca4beca2d151a04344be497192e2045c085811512d525c651e8109020e25c2003c1ed000d3f961dc8fec825304a402a4fb99cea3ee27e4c0af0c6917960898cf48ab7184c2ad84d70bc93b960cf81a3164d359e2e781c309c23b946ba46bd89ca1af260dc0d70d96311c6b38c1a9f7f18547df4edf8ad6108c2c58e1e9b97072c210c42109aa12fa6b8c5390a920e8265cc1a7003602bc65c4a8780e23b7a519c5c91ae11ea611385570f510ace16082b292ff372c27e85f6811f023c4c98107021a25fa107c9851466083c5434fab805a00bc0b24f9788ba22aa7c9c02f035e0112416c4e109be) (ReplayFast.packedGroup 6 0x38342a28e3082c3184c2cf83df0b6a157c00180bf0ba613ec184839b072610946df854b0bf609b471a81608d47224c445888706be223a34ec81b103e390470b881c8d0f2fe43508e2301662a3441141619e6e00dc16e814501f20584343869383b238e2343c0f90cd3141c3508bf90cbf0854334416188c631e407c80370d0e05840ecc65f173505860ec8ac7162a2afc583844102c11a1e10980f90a0e1a843348bf88ceb00a40138023133919a671182c11eaa2cb232fc2ed176d1926087810d1375141e27d8f5c891b123469e8043181d07963f785070ff901fe03f81e48bff076c6ae45858a723caa283c405100d122e1c383831ee111b650d8cf514e10f562c38bde86e30dbc3f7432f8b0e0b720ecc0f903b10c3e0308e4285bb3fcc02b42ab9e3e09620b7c16f173509ee221816484e725cc13d8a70841f01845e141e5947a25c44bd8119144905560aa89ec806b00d45e141d992c21b6a0dbc2f105de28220d0c58508c60f520b3c309084a078c0f281d90872398c25f403d833a068c55a403580ca24da001c4fb056200d42dc85b5007a0e6c07a810102ce000c0d08273173506865288b5d16ca2d8454a8025014e041c5af8335003e018c1a7814f0cbe198433a846d0c65000e2da85b9006a00f4080816705e2157c2da85b9006a00f41cd80f50202059c01b81a1041e2db40db8002841f392c5a041b786620ce45bf400381662dac0318a9716de294c083834f0006208a0d0c1b703422db20dbc19f034e2c920d0c30f00c602cc5b58b231cf2083c0128a5282cf059c0588ade82cf2b341558aec82ab279427e89ee807b00d42dc85b5007a05545af8d9515bd0556058816702aa09cc0318a5100ce390c516810f0c022d6a0aac1e302ce06dc058806302aa03e40d0827389fa2e7a0d0ca5116422d940128d1c82cf27ec27e8a0c82ab02c403181b702aa13f45308d5f153d05560318a5116422d9454a802503420ce46c640b1959613f4572403d807a02c40aa81e302dd05560f18aec816302c40f18155061e13f44fe4155861e018c27e8339034e0552058c1e305562b3201ec03d02ce02c20b7c2f116d9059e17682f116f218045c440b195a231b451f89ed162a2afc11e8e890c8e0864334816704e500f601e80f90162018c16e816f061d0b7616e830f9dfe2dca16ec06309fa0ce44fe819f02ab255452940b1816231b40aa82ab89fa3bfa0aac9e5047a0dc456a403d806e00f4031815502de27e45268d5f152505be27e8339034e27cc4aa8a4682ab05540b782f114ad05be0b782f1140505be0318e890c860bc432f848b153505560cf80b300c613f419c815513b6289c11e87691b1905560cf895513c202cc1398e80807b31b401e80b1956613f4560403d806e00f403284fd13de290c11e816e807b27945448a371d121904326850715a618045674035807a076c01a85b9016104ce221855f074e040c2a482dd008204ca058c1dd173500d62da80b107360e7c01a803d0c260f942dc80f502022cbc5348bcb128a07840eb8443061e174c0aa84bf05560cf4197805904923cec4d9810d0166250c5a687e71ace05f2197c05b00b226ca187c1d7088613e410e8c7b05c60842107c01d08560cd43af41558bfe0592058c3e50b3e16d42af84fb0886077408182dd008202c41d38549026732ec0e6815c816316d427d855f03ba00242cf83e502060b7475385d3006a00f473181d703c212fc2fe8b3b14d2174c73181d703c2087425f85fd00b2284c6a9823d1e2900d601e81db006a0404576403587ca110c2da85b90162167c1ef855f006a0e9c2a48278806b35045838a3f13da2b7c58a8abf158e0cbc6f28955047a00d4324403d87ca167c2dc83df0b6a157c2e9803702660e541cd820f007a055418744759f2e22a20aac44318f6064c07a810102aa296c0318025014e2e6400f83310d0e18c45958bb108ea2d1a0aacc7b032602cc0aa8a6714d61a1e1988063069e000c6ff4155816631ec0c98063004a055400f83311de519b61a788a8861f00f401b85d3041e01ec27d80f51e760c3c0c98223008a075c27c82e319450c3e0ee839f061e1a1c4cc8a491652008c053866c8d0f1a1c4b68a6114ba28a421581090ffd1a1e01280a7173219b60318e8b0cc62692187c0b303ba018c187895f1456299c69081091d010c3e0598063004a05546e18e8b0cea198c329830f15463bb40368094861f0cc40598063069e053c18782ed1f4a1a1a0aac0631c9e2a8201ec0370ba6083c01e80b108862c14080815515c22b9455a8ac315ba10ac1a7830f0d4611d63358ebc82ab28ec0548a3b156e2c145458af3158a2bbc575806d02aa10ac1a7866d0d3a0c3a107c94f03623d8c73d403d81ea076c0ee80b10886114c51d8ad9130e2c14054898b00be083c00e803d15e62bbc575869308560d3c1874443805e06ac022420f841e26141ad8325157904ce30983e50b720f7c2da8475088623e40ee81030266281c1768a1091f307744f4444398f606ac0d88193006e06dc47c844303ba018c0db8103026625946f289550c860ce432f814f1266043c59b49659496296a221c0630036020c221864691f3258c0db81dd12c223e24b1cb0506720cac6a08b0a92c32b6411e8ab691f3006c041864306e225545218c3d146911d61f2859f0b7216d423a858f09f6))) (q (ReplayFast.packedGroup 6 0xd7e6f6814786be157c1ca8621028e000c091839900ae09041cfc1b117990e661af8e72872b0d7c20943938f061edc20287a686bf0f942af857b0246000c27d8eab02ce000c5e686a1042a2dd20b3ccef0082088a0aac1d91562041c587815509fa2a12091c123018a059a175c6fd07a90af601f83e685670acc50242ab80c63a2c1a786d7080d059e09181671bda15120b3c12309f60aac2998f290b06180c2e98dfb02cd0ace51184fd14410aae1558123000639cc73e805714fe0ab45a48240855b06c450542ab80063aac1558059024639f4172800315ce29fa155c1231bd909ee5ff8b9109fa301a091c1010245090654882411306043451842759faa2e52136cb8d042a1f6a120c109020e25e20efca7d144237144aa419193e20bc4507415592d62a72091c12307ca157c2098383074e3ee40aa81530a89055600184b3097a174c07f805702ce16ec7c9820b181229fa047c191011e165c4c9412385ca000c2bd82bd1e7200dc75583e50abe03fc7c0804519de0a442df845b1f2612046898549074e0c2402982490d422fe428381550582048a0eccc5515ad001e054800683ab039c7a141bd83ae078463341b98c0201fa0dbc16b003106c63f783690fe506460478a2e82b305640c84147817e051a0d5c1b918f505be0b78aec8343075c0f084be82ab230c1b488a8828f174c05085871c1503b665d80ec8267072c02a412f8b3214742cd4005800a0bac1788afe800b2dec1768ad2800713ec00180050b723fc462980731bda161c17285630702103c0d08b431d29047e1ef8b1881db159c66580188193399407640b18ace3802057ca6913662edc08c80ae800b000c064800502a502be5098cf514d1001600180c9000a17f4300812b024204140578149006e3ce408f80fb04f602c4097846d12ba0bac67a8a5e816302c45008a991342179452a411f825636140e584431249001600280030b3e02bc172811e824b085435040b189f602c208fc0f105ba051a058c50701623e42002c4fb0c3e001408f8381000613ec30f80af0ac603f41d382e50341048e2ac842d1f161b7208fcded000502be05784fb1632157c2da83df0ab63b6c73840af800603240938125015e16d41f38f9307821a12057c003024e04942318123023e00b458c855f07be167c2ad8fa902a23cdc2f880fb09b212cc25a84a707ae0ffc05780ff0306079c0d48275044a1614184815f064a00dc5b68171049208543438e410e6a1c9439186e10cfe1a74218824110560bac4df412f89f6141c7c886a1042a0aca057c037042606c421c824901fe19a434985030df2189c1af400589563052001c003017e00142dc80af077e0f9a057c005000613ec05785d304be161c1308c0b09623aa42dc8ff11f8e3d12057c5d306120e4c1cc84251bb901ce05f809f07cd001600180bf006e00143008e590bf217f41df80af026604bc15581550ce601cc13a4155806e000c00283bf025e2d242af80bf026639642fe80af0c020aac30981db08a6041409d8e4902a9060e27d8f910d42085477d4155817e04cc01b83250556081c15681551c72078c0ec41558d4213ec7c88215058217ec00f8b76825f000c05f8005077e04bc099c5b507cd04be01b8003000a39642fc85fd077e02bc30080bf005a174c1cf812f1db62c6430985f10266060c754826d02a9060e08088ae82ab06f40224133877e3b6c20680bf005a174c0aa8453064a04ca0aac0bf088504ce08283d719f6151c0228133042608742fd815503b220b410982490a061be43138cdd03be07541af84bf191a0cf448b86a30d0e070c610415596222c0c7304133803e00745948b3505da2aea097c003000a39642fc85fd077e02bc27d8b190abe184c6df855f017e00b40978045005a06f40c18cbb074d04be05f802d008a06ac2c28cfa81630acc35040af817e174c1cd839902060f9c2da8166800b000c05f84fb000a02c404280af1c1902c627d80af0266000c00280bf1c1a01c4058400589f60014057c3df0561001601b84fb0266118c057800507360aac1ca8003005a161c605827509660c9432f40539c72014c5c140af8b6a335a002c4630266000c016803709f6001415582b107be167c7d484b3064a09d42a4865e80a70bc41778ba2800b000c27d8399000a310c7384005800600141888309084a02ba002c1330162000c0978133006e09640828587013e09d46a08de3032606c40298b13041e06dc056801b1c86053c002865d0cc2198c31d846b02aa27344d48cb91389055602881ed03de2d4a029c053036e262400d80ad029e198c4db8b848163078c08140af805a174c2c38f0715f1014e4c48675168205540588963003602bc7e486330c7a014c07c898a80a700140298b088d272e6c509823d165d15160ee81028267310c09941b7836e27fa099c4fb0266187a0b0c4c31c6e3232099c003017e00b42e9855f0b6a0f7c2cf81610a8a118c7d484b309620c9463b8133072a3aa432fc3071e0d0d7e124835f0bc2349c73045fb8a0e2fe435082b30cbe0b04014802716a104ce05f85fb02650d7e431887d10e20d7c4344687905e20dc424835f107504ce27d82dd028a03e409986928bf700b42f885fa8cbf2fe43508b8b04921a1c69445fb97f23ea427c86a1006e141c16e814501f2197a2a2c16107be157c00180bf0bf6) (q (ReplayFast.packedGroup 6 0xf060b8841907220f046428055080e226c44287e705a62082203c40710120b145dd440785862eea1e0c1cd05d213cc10f83c087ab0ddc04843c180ae33321d9c65701b50e661c1839588320ff21bbc3831fba175404480e11cea12cc268855f0906145410f805906ee0e166ee8fb086ef05047368fb082e30e641ca83770c3605c21bbc39506ee05c60b88bd686ef24ec1c283950c32163c1bb88d3114e15dc26588bf09d2146c2ab80e310d50dde202817109f62bc45e7837717910e161ca88f711be23c448a837b0aee22c41a181b710f2232c7bb87310e5e32b41fa80cf0206380c61a8085044a35c400c8d03062223fa0b8c41502e232f20dbcd6b011a15241c38385036e3e9a1ccc41117a50e561cc8e0f07290e661d983991112226c44c8853111a15dc1bd8c2487332bbc1ca88f717aa186c1cc88df11e224541bd86d51d690e661cc83c111c221ec1bd82270aae177c391871d1df2311c4848e5718fe211a1e0c2c517722f4c3448415027a04fc5358f4713690ece1ca80790766237c43c88f1122a15dc1bd8227058a126414f8559019e23fc0818009011201121d9c399080a24ec45287a910b10e661cc886a873f04f409f8f4914dd0e6646987a911e50e5630c8d1486370c6c688435f89de3f121a9c09f05c2059203cc07911010cd644a82c5121d0cbe53c8a850882293a104c1cb068213cc1044329884a0cd4194895086371a2c33f8e2c85d7027c0c2816485bb138c77e42b384420112156c2c505921f62153c2c11f3d093e65786990bbd07660158cee83530a143f1407383ba01ca08cc4c319423cb208bc1a90232045408b89788233260c08c8a308353270453981131551047e353831a80e701cc08f83df09f61db4663415595062c6a039c15500e60efc08f83df078203fc0ec84fb078603e401b81a90202015c53f82ad12b226547f28567090a34f460682b705d1076608f824f02ab03fc08f807302aa00dc0d480f902020764148c0570481076615681d882ab0f7c08f835f07c2055213dcde50c82193404c415581f204040aa86f30565095e26e8c8e80eb152403a42538816094a0efca6d15e106f626386de8133029404c41a98b7639fa0cac1951bb10026240800882b306a40ac4191898a0d4a0a3c5571e3505162ab85e2827323341b488b2824b105c4ac40dd858e2092039c101024a032c1ef81df006e01cc73483df020a03740a34125820203fc09240dd856606f437983bf01b9049607c811f07be0f84082812503b20414573819102721bcc52282f114c5049607c811f020a05140ec8a0b05c20492127c3bf037905160a083bf028908267c98208841f04dc0f0cae71871077e27d80030c39036e02380da83b32e3454e8ad7140a01a40318e42837b300467b8b92807b00f4559819f159500160028b63174a0bbc57141b19932327c7bd4183843a01120b8c0df01ce10520b3ccab1ce902c66c88d51194d02be2bb8dc8801305c40044079911a101444c407780ee2d240574077815e02fc00180770ba615ec6bd8c4d1c1a12c403c40af800601dc05781830362059c0ef860909f637ec0ed80b10379059e00180770af631640c184fb1bea157c0b34183800601dc0f081df0306182427d8dfb065e07620c1c0af000601dc0c141e180ee000c2bd82dd03be078412081d901f2075a0f0c00300ee15ec16e8609064a02bc40287f283bf02bc739406580be01944d141d78b7634ba0d8cc71189601520c1c1b11801048e2618ca10e6902be03b80031bed01de09180f500ed02067738af480ef000c1ca890509f6000c09180af0102060c2e980770766075c75f8ce909ea160c210856707f212dc2ff82a715f101de0578081024613ec07c89050ba60af42468dfb0ace13542c180771dea03b20c1c13719d237ea06ec20f1509020648280dd0246396407c80f103be181c04083f901ca060c00181d9073d060e0eb8182837b07841278fef0362300a040c12301e2000c07c85d101ba39642e9827b0102114422981bd04ad09ee05781df0ba6048c15e860504f6000c07c896884f724142b3807704f5077e057812301e203e406e8e59000633a41928af50496077a06ec0af0006048c09b8ce9057a03e406e896904f702c40b680ec84d3159c76641df8e5a06c45fb8c0303be11c43fb425784f607640f241e1849e2c720ecc1d91fde25f427e83fe82df211441c8405104d051e52c8cf5140902be27d80030246051c05782910c0e0f942d7857b0ba624140b7816703c2075c6598bac82df15ec0a38123120a000c05784fb052203e430380f10b763964175870500ae09a46dc825702dd0bae057841285230f942d785bb0af6183430583f709f2059c1d380f91d6606d41cc426d81f234ba12bc1b10d4208544be41d599d2095c175418383c231820a3c0030af6157c09180af01f20f542e9890503060b642458146830715ec2af8123000602bc2df83e507aa396427d8ce90c1613e402b816703aa060c14883e50089060e3bd872d0b9e060c13643ff9af22c5a0c1c6a10f56070c3c1878d02f61e62057c123000615ec09b81351d56396427d855f07ca059c06f80f9030602ba1eac0f102450e6621a8486872b1bf402c435f950a2964107c4fd14f900d61078034800f2e345ac8baf14fa273c02e8006828f39b42df4123828e048c1af80c50205) (ReplayFast.packedGroup 6 0x31e41b384370d5e160c48042eb85422cfc04842a1988619a433086750ade0a844658861044e3f82150c6750ade19841c086690b1e102c20784e90bde1cc439786a5185a189c30c86890542072c1f5821f068213cc22d83370b2609fc1eb82eb06a6027c1708e09079e122418084311b950fae2c786190bde1cbc3138c2d0e621a94274856f075604141f588f110f2243404f8347096a0b1460e8fb308de1b041708a7287d70a5c39a851b066a21d424b8ee28543173c422881910722bf4113824f092e12441f582a08d1317bc39786270ade372443c8c1f10b11a1e2628f028ceb1984334840b081e19d2342c15f097119d648a887b0b1e041430c809f0cea33d44778a808ceb0a14113867d0486211c33f87230e6a1b3c48746618b1e103c1d58105013e183c30c892f04761982334c58f081e0eac082854f0aa6310c43c809f0c1e1864332c92f0cc3348c046892a8cb7153c2b78f4e8cb30b447bf89750e3a1cbc61545258452100a0fecc2d0c4e1494153411d868e13b40278ce103860b3406b87190cb21a34347869100c219e4359865b06fe07f46bf8d6d023a065c19580a71961197e2bf855f070212a2289c4ef19da322c289465786f6306a304cce9027a1822320c0d71ec1082e257820a8c67133431944a5883a139c2524633837e12c22f5c0d718a1047e08f85ea8a13047c284447d823e11f2221c11f088511b608f846c8843047c21041a1823e06821e0c11f0781189608f8e3e84d3047c1344621823e2eb230ec11f14ed184e08f8fe68c1f047c6c74607823e3772302c11f1e11180e08f8e668807047c20145fd823e210a2fdc11f0fd5179e08f8ed2872f047c1cb45b1823e39b22d1c11f0bcd152e08f8d908a7f047c6d4453d823e38d229dc11f0b4514e608f8af88a6b047c6d644f7823e1c12264c11f18bd12fe08f8c608963047c25f44a9823e152a212c04b06c5074608f81d0819b247418c88e68117022c066442398ba3b621c2c11f07090fb629c853a8653047c2d88fe6859f13ac16742eb85c20baa128c0a904a101d629f8074830f13dc0c342fb880a326c66a851d0686149c61383ec851302b46c4425183320a2208fc4a904a2108c652802f006217ec08f89310f55047e652811f120a03d462086210725047e65282510962047c1d582bc823f09442fd8031065200b4490802f0042109400f892d127225344ab80a703360bec220811f0c4912c649482510bf600c4017802d0846255c49c894d0ff617f2128c251095303ec482425184a23734652425191ba16e42dd84a911ba16e429a80cb04a214f467744a9896212a428884c912b5094646e860304a216e44574603928e09460808904836b06d412845ff98de38640b2858b1ea117f6220879a8bf7010457445f1827a3b6a2f5c58d07820f14637450d90120b143f345098a1214321d2ccbb0749122e2458b4a83a7074c13b45e98a7239240ad45178a32199428b435f86be145a2f2c4ef0911178e03980768bbf163413c442b885623ea0c6c18d0ba112be2578d1e8ba3112c48845b587b233c41ba45af9f220b141cf43e387c601122d4c3830749169e206860f1dae187a2d2c56f050a089c1628e2f1b9d167e020803f052a3eaa2cec55f1a950b3e1678e9f1f3d040e1bd8102864f005c193459b8af215cc48f459989ca0f1e18c86b30dd20d9c1e3811a883f0c64392841f0e4511f62af8cbb1c69061e0c3847d1ddd165e2a78592896b1b5435884b48a871c3c64085428b131a3415345838c4e35522b1c55d0b79156e62382c11e4e1bb220fc6e90d76107a2a8c5531c51151e2b38c3e8a8732a4782441f9e4a046a1bec41f06fa1c222a0c3191c0907de16081f68a7715042e044a189420fd213ec6290e4e365a0e9ceeb04f903a616b823101d2074c2c08d048a2b13146a4429f844e0a7a250c5cf09410826170821f0411135e1848376899f17541c18ede896f155c51940b181d202c225ac2c50b4e17d2255c977177d12365788b9d05e22dc2245c19903462d1202ec1a300ba3f220e9c55f03a5121e7288f92890b3c5c52044818abe0e82236c581078111ae1148c6488a7130c6be44438b6216942a540238052008c4c7440188022dd221ac4c71e7910c629d854304ed10862d4859d0a95101e1c18fdc87ab063c0b243c18ad6387a19bc56f0e2216520b8c5510b2901ee46e807a8207137462283f481d703ac608407b80f6040c26b8170836f0b143f441718bd217ac30e4103899e01ee0b88d5b00f605c4081861b036e2bd45e880b5020a2f3419b80630d8a0e7c5e68f910f52386c7ae41b791be226448a890d11960b1469587330d662f445eb8bbf027a29bc45883ad1c09040e03d817102060e6470d80cf036d0e7e09c890e836f06dc3f38f61101106de0db889b121e21ec1618da4836f0b2c7b0889510a6155c12b41038c36226448a890d058a3cfc3978c2d036e201c44c887915ea3444067810702063b6c537407b82e2356c03d43778abe351a03dc171078237c41e0817100f622644448885113634ac39786271102307c1ea407b880e0e7c1e0817101c2040c459807b06ee386c048887b0a9e307c11382851b450e7e2038f61058a0f040b883770c322efc1cf8af4880f0f040b880e1020601ec46f8915058a232c2c487310cfe0ddc70d809110f2089c14285530485))))) (q (q (q (ReplayFast.packedGroup 6 0x3cca04cc4cb0fdd01c64018807098601ac3f380370fc6323439286b30d921c7460b8c47013202f43fe8e5700e21fbc0f2810101c61432080c7ef191a1ca4315871d188e1c8c33f87250d5601ac3f3822700e2130c3a287431f120a7424e81c7038a0364080810305e60bdc08c828105063f0a081c219042e040c1218245050618bc33386230616058a081ce431f920bd2080c37106a20582071c7db100e200c64687250d5630a406d8ea1116d036e1b4890a817b01ac3f38e6b0fde1fcc7e68e051e06202418a845b081211443fc83191001026640180370fc601ac3f38807191a1c746238e570fb61c9436486e1044e01c426180cf0a5634fc0df849d057e143467285d30b0e1bf445b84f91002187c001855f0c4213543ff83e309ae385a035cc43056e01ac4018099186501ae05e87e31886201c61180e70e8e07943f782b70ffa033c1f080f101ea155c50a8aef16de0184721806b0db103261a18102817b1d1c0714099900e01c415f809905b2202204ccf4f0cb615dc04881d10ff101c62ab80370fc5003e4dc80bd001e01c44dc802d0132090439682a50ef5003e00789af18a60414064407180e2036c0828ba881b701c4064c9b9005a25e407e8cf512cd01c64dc8071013202f60808966813300b467a897880e300b44bc8997014e0a5c4dc803f0082041412081550e5a053406480f707ee259c00d800f135e00c44e5802f133e00b44bc803f0082249c049826304b616c41e082950b1e110c2d989d713a2066c1d683da801f00b44bc800f017a02640388966817b02f44cd81e3137102f611e8967013304044dc400f817a08ec01689790062272c1d689d1075609fc00782bd0b1e16045da809913860e6c0ba8e44817b00b44bc803113960eb44e883ab007e273c1f38031139600b4017827f02ca25e44ea899f033202a42c7858104a209e434182290e7202f204cc9cf005a00bc13f816512f200c44e589d5133e0664054801f0132094434180bd936e265c050c12d175102664e7802d04fe00bc13c82310ef6059415f8225137202640f1899a813326e401689790062272c1d783b1005e267c0cc80a91246024c11e823f12ce124c07e84b713a60aac4cb40978446009a038cdab013101b62dd83e6809703040a9404399d20c92013cb75004e03fc56b4027804e01b40258a9d00861002025c04b01ea2812021c04304c2393c52c404b8086012c0138400809701c40368261009501b60138d2c809739bc52c40278202009c0a480f914fd009e01380568087009c02d83f0804f2e340258a5900862814033802715ae018c0828e428087009c56b804313462e4c09f825e809709d4021c043153a02f40218a9d009629640988b928097010c54e802715ae01b42004043804e2b5c02180db14b2033c0258143012e041417280a100c9025e01380db14b22b5c1d5805b012d036e06d80438086033c025802716fa0ee40a04043804e2b5c6d981050c7a19440328a590c761974322805b03660afc0f08043004e2b5c082893d0c063fa45c741b3820a009c56b8db30c7a19440328a5916fa036e09e8b9280cb029c6e04027820a0fac52c80270c7a19446bb83c51409009e0828b930256048454e812d16fa009c5a289a303e624fc0328b8c804f00bc01381508143193c32a841107d2036a04ac5d108960c9a036c0f70141010e6eb8a04804f2e4c013828915ae02cc021827f032604145c680631912198c10780931d162e047cd8d4118f2171c1dd847706460242021cb93004e2e1c0d98ad700862a741f58a5900da0254329863f020a04ac4d18d33171902561f58a59020a02520d9c043004e02cc54e8b87020a0bb44d181b317190bb601382ed172604fc5be41b3991234046994043808606ca13ac4311345083e09f81e08367009c13f820f1725010e0908b92804f04145b3828915ae2e3403181bb067206cc593801d0086316c5a2802703262e4474180b5015a2e3c502839b073a2e0413a843b0cd90ce65ca8339171910c609d8b9287d70fac0938b9287d702ec0a943c581fa2dd21dcc1f3168a09940f0428981fe2dd212fc101080102f609b8b928143281467a807180e205246fe897c813b0eec6a04071972604142188b8f01420eac1e48b87086e2a741448a05003602741968029077201c4138409d80b63a1c4d14071820a02841e28071127a02f45b3848b034e3b945ca8433013a168a05ec0a1078a041449e80bd0c26099412f856b168a066c5ca84431cd10a260a480f707d509b666c8647051233ca050c10500e2028405e814900ae268c084826d153901c60388a9d086f04246fe89a2886304145c98e59153a04241f8c05713450ee649e80b50166029c0568b8f16ce29645028edb04ce097c1ce83b909510fae697826108010f860e782b71846039c06f8c31082e308c15b83eb17ad0f4604e858d07c20f421f5c1cf056e30c407384d11886142c30c84c908fa005c1a643e38fde1ff43ff83f1100d0f3e0318f22876f13e4305428793020a1c17a4317862e11946da438b876e01da1a9c1c30c5a147c29184bb0b110d0662188fe860300dc43042eb9886103c175887b08160a8448a88ef122a1ef404883010c3629042e34301852e0c047a588471c9a132c4594301919a23cc1a387bd05c231fc7ca8cd31212062c0c2804b09ca0f8c1c583cf062a) (q (ReplayFast.packedGroup 6 0x4600381410056003c01f8041021a004402687948023043400881410056003c15f84f10af63eec3c680a9025e04dc3a484c70aaa065447e827f0dfa0afc017802d0e7a09e41128098832b00bc015821303da082c39e4137807e054c010412f8d9e00ac00786ff0e8104360a08f410022001c3ca82e1028202a40158031100a04b469c824b026e003c016876303e2043453c8e4f15590436018857d0f9a1394015800f005e0d6c1ae820f0a5a0d5c60140a98056003c018802f16ae0d6c5ac404d8ea2013c36787628023001c3de814100221e3401f8031005620142068153009900460a0803f00221b8c0a9878d009b01ac010c02b006234e4007802d07fe04341ad8a788023116427885d30b9200441a680210f3a1e1c45287970f36153c19f84cb05461c9478581bf09a212c2010c78300220d343d384f108b2174c61b8c29177a1e443e4851f0aaa1b442728cc10c661f0a003c1411b76001a006c1411b75001e00681410056003c15f80410f1a330c399872f0dd2001c026812f00421f140d9848903ca1f2a010c2bf0082008405481b3091102a63138031005e115469387be80431ba40a0802b001e00c40178021005a010421f83171a0e122419780a903ca1cec0f0820f17ee017c318866b028200c40178b570a3206540ed8b1e841f0d6c2208b5883c307846da41e588be1bc40f0c35b180504be0068007057e330c39786270fa6349c3e1404d857e330c39b862b0e621a94274804d0fa6083c3e18555098e00ac00782bf006200bc0168041087e15d42448519065e084c77e82f90efa043416b874c809b0afc2b7804d0a9e0cdc22d851904263062026c031005e1f140b882bb08b611543e54007857e330c39886a5001a050400387d303ca01342a98773006200ac00781e10fa638ac3e582bf04c63bdc016812f0bee0f5c1c6879e83cb09fc1428d090ee5001e0a08e2b001a001c3e4854f009a09fc1428d090edd0136274802b001e00fc018833703c2116c28c83031825001e00681410056003c00386cf0ec2013c3a682d70efa0d142658784800f0afc66187310d4a00340a0802b001e00fc01880410d9e001c22d8303052a078402682850ea507865d7835b17550136015800f009a013c018802d005e116c1978467057e0c5c402802101520a1439f8739025a0b5c66c8d390ef6194c0328f60800f050436783170a9e15d4015800f0b2a17dc6da8597046e09fc05b835b07ae07847d9800683c300bc01681e50eb1001e0a0802b001e00bc016804f009a001c3e081db167900360a0803100560034402878c801b05040068dbb0f6d00362f6800c8283078410b85d90282186c30c8211001b0904018857d07a6003409b8e75067a0afc2e487bd0f561e0c3cc878d083a138c66f84cb06323a34399872f18421acc1b381f105c21d6a108c2170bb2050430c861b03c208fc12283930f7a00fc0a980310afa172420587ab0f061e643c6841d09c6337c265833f06321ccc3978c21088a1acc0df8367042207c43ad424583c2085c0a085d90c320914120425184623412122c2170282176430d8619047e00fc0a980310afa0914128878f0aea138c38b8c930ee90946018802b137a0b14164802f19263e543aa424583c200fc10b8141047e054c20583e90bb2186c30c8121006215f4017802b005a1f343d08795063226f45aa8a75138e2fcc55581f300be0ecc774424187a6104211fc7bd047e01ac7c080cf01be3d843bd423f820a00320a0c1e10c020904206823f0f5a1e34035814106d21e0a11fc5f90c02174c30a823e84830784120824507a6104a122c24103c2085c3008615081e3eac2d685f90f4e11643d58799083a00b42bc837b0f5a130c70984850a961dac25b877a848307842fc86010ba608fe7d5803f00820a5478b83c0842300bc01584f3042108f611382ce828300fc015802d020a054c0a0421798861eda107c1b30f9107962ef858d0a92203a0f0c78d03c2079422c803100561e9c3d587b10f320c64786806b1392013c45b875a83cb310c0f0845900621edc3d587af0f320c645fa8783186e0da404886150f590786621878d03c21edc3de85db0f0507863d38e6b01c200320d9c031005e13bc6db409789f601040f48215012d06a620483890baa0f7c2af835917ca0e14190837680c30a142a7857312ea1a5c389828705e60bd47d98c1d00c20cec797419b88be0aec13f871a82e719dc6ba4165809e3ef4380816389be0cfc1b4836282c32ef4202827c82ab1a3439985288287033c7b041419322192413941318ab210b2081c2c31a2104060d181a70a01038e1c1853e817b0f7c03b40999ba21772038c40900ed01ae621806b0fce02f440480710fb6201c04c834480e302f44048071100e01ac3f387ef0996038c3ff85550a1a33e42ee88010e4631fc2b286a50122116c2b78fb31d8a05c43f1822504fe023438d40e3900e1fbc2658071017a20240718091020231fc40041018aea107403587e71fc612dc0b987e281c71fbc265806b0fce153c2b78f3105ba200205ec80700e202f43ff84c700d61f9c3f780e30fb60b047c285550ba614fc30783830ff230a43fe40e380e20b8c64240bd80d61f9c2b38fbf0122153c05e87e30352038c04c8afc81c71c8c38e867f0d4a311c7168e5702be1f6c7478f3108b63c4440040bd8e8e) (ReplayFast.packedGroup 6 0x12aa00acaf5174202cc0858bc5000202fc72c8aa5022226e46b081e9064a0c7c00a8e071fd632f43048f4b177d044609d8de70ce5042e57a81a71cb22a940888ba1038e042408589b9177e3a5c1788026838f069c72c8aa5038e28640348af500b6390a088c1a71cb22a940e38a1900d22bd402d8110838f00044a485f1177e180c4bb41a780022bd45e880b5034e02e476d85f11ca604ec5df8aa5137235840f98b4f04ca25da0d3cbd1065a2bd4014800100b6286400d8365154a01a4088ce43003f042c1308bbe803728645e88af500362e8405a826d174206645a7826f09550006088801f077e0f245e28af500b62e8450c8bd1065a2bd405a83ab000104461df8bd107922f141968af50756016c04f8261177e3a94088806f80ae26e200fc3cb15ea016c1d583bf17a20f245e2832d003e01bc13080f5177e2a940858ea4803f252400f8bc1072e03d45528ea5021609ac5df405b80b63a1c4dc406f97420efc5e883c9178a0cb40148af5016a0eac0e38271017201bc4a48199034e067c5a78bd9166610cc30e41c7827a12aa041c0831ba9047e1328b4e81070cb41998bc505fa2f02000c01b07b2343436186c70002190c66c8281010504662af86130b8d0226147811e80a3310c10f81c7011222b4100887500a20464050855511f50146044821f040221d415c8c430c360142100c21f011222b464188c7038e114c621855715fa1c7460b8119121e0cd466141198e06169c46d8c2911d90226109821f038e114c04488a309be080439286c90232140a100cc8d02cf00dc42c411988a6228c787845b17160dac26f8c8311021dfc3c08105039608bc455847508c20c0c26a80911eba16042ae8ebb15fa057c39187290cfe18ac25c821d04fe16bc2e1870300ed0226109821f1906071c2298c43020a02243c4878b02321c9438e87290d921b2c315816717160dbc101821d040216ba10ec2f305ee02cc0808e82840713741cf82018e06169c45d8bbd117d059e282850308b6136c2b288c4823332341804089843a084c26f83690e3e046437c84050c4e323401b886b01c2059c08680890a89071e621821f042622c44868f6d11961c7c37b86ad038e2434458861b0e06237c70283150632303448341c783ba2f32028cc83188604145e6821f03d23e441cf85af1eda3e0c2298569177e071c1008203169e26e402f805103b618f4599866f1b79091669d8c791939060e6068183063a02a2120c57f119108fe76f8c0d03061f5211cc3c30b020f9a11bcfb31a6a307a005c00b18f908661c38239095107d65b4860116e1051610588b703ea22242ec86fd0ba61024442888d00f20e040a280910dde185444a82190aae084210ccc490e4a1aac53d83090901051644484cb0a9e312471d87230a4e1a940a28c1d0c1e214a0a2c54f18921c9435584cb1c760dfc29788891f4634343078853050a051210bcc37111907d60b081f51119084601b8852841f153c04841f583ea082e621889883eb0e0c29f888503ea3d9444441f5867e07d426585c909f20244429857305c6307c39287230d4a3ecc22d85651126081e2728f0b037e0f1a0fac4cb09f206a42bd8889110a07d442985570bba1c9435986fd0c2a225428a86d31c0907d61c185d308d907c62998e9883cb0b0c17a41e38aca16dc1ea41b7859606da0f0c2e90bfd07062c683c082ff35cc6bf804f06da07040bf81f4839301544e741b382be09647c7842e832b035c113844f1c21060e04f8d988303155c2658d4480330c4400c4007800e0e920bec00708f903ae00380ea80f7001c03d4179800e0aca0b3c0070305055e00381668163001c05840ed800e03b20a8c00718d105060038292826f001c241412f800e05e2086c00702a103a600385fc81bf001c12940c7800e338a055c0070e2902a60038f068143001c7994099800e0e4204bc0070899013600383048093001c5204045800e031a020c007197500660038018807f001c022403199ea287a017ce371ca900b627884b08057366c04840118ade3b12007c57b1a61001e00887bd0f061e340a080070f5a131404b802b001e00c401780a9067e0da44a98bf7007e1c7c781802d08b6110422b875c807f13742e586f90dee308460b804902ae3cfc66f8181058a19bc0e4402d8282001c018802b100a1eb41b480a90082131404b802f0426086410382bf01423cfc69c8733014e1b245e68f0303c605f459e402181be03a2008c78d028200b401f80310056003c01088050142004201fc141000e00b4018802b001e004401f806b012e0b9c3ad403f85ca1d2a016c2bf005a00fc78b853f0b3d00fe15f857b04a100b6016875b05821dea016c2bf0ba63c0456d84f9039612c2003c141000e00fc016804d0f2a0b243ab8f0115b617ec1628774809b161c68c402d800e05045f4803f009a28740188be3065600ac007805f09f600b435c8374805b00b467f8a72809b001c0a08be900622f8c195802b001e017c0168a73007e13ec04c804d17b60e6c5f583ad015616d204cc05f06e61adc31d8e5b01ea2aa2026c34f17d90106015800f006200b4020403f800e050401f40419f6a29e201fc0a90056003c018801103e61b3c3ad401197d20d6c5f1400d880a17aa003c1410022001c6dd8792800f001c008803f028200347a081370e9d00fe0a08dbb0fad))) (q (ReplayFast.packedGroup 6 0x88a13dc0cf023d09d61608f5682fb2164202886a82db134c03d40099a4a00240b6817c810f386c11480870c0a100c1f342738abe14f2111c9750e5e14a46738c2a8013135400482231da909c615c825884db3b2437e882084d7170c02685bc835306a415842679a8e0c4404b4263856e09620c6c57f013e1584114828f193a177c648818c84bf04dc7d7425b90b20a1404842599f5e0002090c581024102ae15a80aa8027004c211425580fe03e4532408198860202031cc4300c509066218240819b310c06642539886169a128cc4319f909366218f6c80f3310c03c416f988605ba125cc43127509266218f72848b310c7e9423f98863b4211ccc431eb108ae6218248843b310c3ef421998862392102cc4319b9080e62186168403310c41d41ff9886207a0fccc43106d0786621888683af310c45e41d39886218a0e3cc43119d06d6621889e8367310c48641af988623c20d5cc430f69069e62187b28347310c445419f9886215a0cccc4311a9065e62188f48327310c43c41799886241a0b5cc43122905a6621884c82b7310c45841579886232a0a7cc43108904ee62188a08227310c46840fb98862302054cc4310d101f6621887c80d3310c42e405b84660262026c5b906ee16b42dc85a9009a16b42db80f51cea398c2568438809b16dc02d815b009a17a202dc5a109ed013618880a880970d2c0894039826e04ec15c804b0832016c2358c5318861864279804d05d200e45f7405b82d6012c279813b057204dc1268edb0bfe03ec174804d98861864034404b98860ae409d816b026e1344114807d0bae073c15482af0992186402680690096016a03ecc43057204ec0b581370c3201f42358edb0d9e078203ecc43029e04ec09b861902d608ec12686cf05d200e40ab8a1d04ce29cc629805500fa3c520abc2290ad60ba401c8eeb03a6252c03a8606829f04ec15c814f051a05e462181370c323b820a7c58b045211ac76d8fd718dd04ee29f816b008104de1478e3c826b089c2e487310e5e1c243138fa0825301544d341278b022f9c09b8120814b0294440412180922ed2032c0e1023d00e601c8064823f100c11a823302ad045602a872c822702a42014111813e060c12240c7870616a407b80c6821f0b0c6e9410b858a3d32083c519089606bc75c8517002e112206ec2b9000102ee0678c7481730adc00040b785a2035c14f40b58ae60dec24f8fd8815b079c0b4803e814f2e743008b96814b0514410409d8142202a04ac0d70cae1c7472a8497092a1a42017c4c3005d024e27084df102901b6065806c81171ccc64c408385963cfa040c61f19d101be2af86250b0210842e140698126020c04084af00de01a404540838456020428c8095010614640fc85e51dc1025604a8254812702340494095807e05440da4093810208ac28c8c6504aa032c01f4083810214640eb8d868103023411581db1f4d01f630c872c80df31cc13080b91ac901a6145828d007d019e1c0853480cb03743f087ec805b174c01640638c2e000202fc57706f6353438e85e1091e125469b405d8af6158a02dc56b0b6211aa006c4cb06860032023c429036500ee114823e80730b2c15640338bae0862014c38107a100962bc841e803f173c2a8401b87ca00fa00ac3df0ba6197c30a8d1b04b60fb2000c001002a006c57a401597ae005474289b8802b000402f8bcc800300540008a6f003e09ec50c401580662f440008a6f003e286403380a5004a0eac1d68bc500fa191c00a8ddb005100560008a6f003e286403380a500fa192c34f803317a20eb45e283ab129200ec1ee858f002a2bd467a803917423d7c0d1819916ea2d3c6318095090e07fc2844039820a314a00ac00114de007c50c80671c8605240008a6f020a02040878bbf002a0152019cbd7007203c4019800100ba041402a808080730004537801f14322a9401c804715e900e6552803300ba00045378113022a26e40948bbe806707a400f8a19000229bc01c8af500662a94023c10719e900ce0f48047006600e457a800114de04d402d805c806700e4019405d803e28640008cf514dd00e601c800114de007c50c8067014a39dc4dc8e73020a04845528de9127d016e0878015177d011e01c8bcd000229bc00f8a1900ce0294012863506560cc45e2809d178100e65e6806315ea2f3402f8e73025626e2019c00114de007c50c808119e900566388205002a009a00fc0fb15ea007c0008a6f014e006c0a7865d0c9a03d40328aa4803f2bd40008a6f020e007a014cd411781007e07a8aa48037018c5e6400180022f5a00ac197169d00064a48001024e02ec00d80150ce60efc1f382390a762ed200ac001024e006c5d08015003e03ec5528a1900d22f440148b751bd6192c34f80bb179a017c18689b903562f62014ca19006600e402e806e803f2f4400080fb002a2a9450c806900362e8405b801f178a00a419686350346067c5ba81db1665007e00a8aa500d2000400d8ba1016e02ec7428083012618d40c98c56803700040938c52802b03c4000c00115ea25240858bc5002a0d941308aa5177e006c08889b9003e02b43018a18803f35840f9811e80372bd4000801506ca2a9400f8261177e016c5e880b5029e197431d8e871372011c72e811e802b3a1c0858bc5002a2f440418af50002016c049801b0be2) (q (ReplayFast.packedGroup 6 0x1fa03dcedb052201aa037c0c11e1a054a033cfaf17dd006e15b8249023203c407a816d003603c40738249023216e403384150919019e1ef82488037030c124801b00de09242d680f10232019c03d406f8bae092408b8e151e3a01ba124c1cf056e30c413142479fa201aa001c0030285090e0a1800084832c6400040119efa00440a741b18c020002080cb17139e29f455783b31b6502ce26e8ec305ee0bcc0d88503016604041e7412f8706386c7358e7507320ef409741f182a20c0a043c053147207c2008c2270aae0b1400840858572021a025c5d500960632018c27b185d00662c08030800f001c020808500320e820afc4fb048d00260af800884773abc004403980720022093c1270011041e083800884430d7c004402d805a0022040c4fb0101005600a8008843f13ec120421b8a260022104c5470011080e27d825283e73a4c00441ef841200220f5c4fb0499078e23f800883b33b840044189831200220eacec7001107066d780088283050400441bb8a2200220dbcfbf001106ce7ca800883533cc4004419b9e8200220c6c5e70011062e6678008830f1a6c00441599a3200220a8c4730011050e27d8ba6826b11e400441198c2a002208bc50f00110456279800881df13c400440eb89de002206ec4d100110356266800881a3087c00440c384420022055c05505a5027e2a7855710ed01d61ef818c80db155c09a400d8586003202cc2e3031500ce0be81928057039c055400b87de150a004c00b001200ac44e8ba7017100ae00581fb1129002e005802b10e9002e02c82270366155c005806d01ae355a015c08d0572000466d82b0801301b400581b30596002464d85f30a4e027a004c06d0012002c3668880801300ac39786270366002c64d8d27056e000445a8009056100ae118806d020a06cc6c58cdf0596353c16d802b0ada07442af853d006620d44718f7900e9027e2028d930c522a3a04dc575030101b6036806b01360276207870b0491026e04e809b012206cc02c890f10ea2bf42b7871d182e3ddc463409d80da0e0411d809b040601ac1d5809f0cca070204dc06d01360f7c2af8d3a813701b403583df0afe2e9c44b809f06423272036c1b3001622b420288db06f62a3c31487270366002c20280590bc1018e07383988017002c4768f5b00c606a474d406380da3dac302806280db18140d987e500da204404d81d1088e024440584c70fea389a04dc1b30fd206dc111406d836618143f28409116e07ec3ee87e904ea1fc2031c1b3121e21d432c889480bb395c16182851c5a03dc0f282f3033a191c0a6867b0435002e47688db001600f478681b300ca018c15c8875121e1ea444a400b80ba3dac036889d03660e0c2ea800b123224d469387230d4a026c43f8229099e11b4046891b0336024204dc1b31a4e1c74623881105863dbc688884b019e047c1d480911226246a005c81105861f443e781b30b9222e426580a110fe155c1138f6f15fa25d469f884b0e461c7434b8713019e034406a867f188e047c1d4829b0122166c0e28285050e0df4005824280db06cc0db806d0fd21ea43f284cf101a33e404e406d83660b6c397862700da06cc1c185d50996307c2ee80910aae11b408f814310a901b60d986271a4e220c45a87a90142216a02ec06b03f622541618059070614fc43a82270366155c7b78d3f1082033c37e811f0561016622981b2807f078c0c3809b007d011612f80dc807b0adc075402395ee27ac55c8023007a1dc2007c57b076e346c02280271be6346c007811700ee236a022c00f1a36045c46d800f022e15ec1db8215106500c611884f6801f33a40078d1b1206045c03b857b0b3a003c08c811719d2346c481807702f2361c1fd8872801f046408b857b0c1613641db8d1b001e06cc0ab8077063200c45f1805d08b61c3437286eb0dce32b435a86fb00b2009c2808505092a13041b683670682013c0f9855d00d62d5c2e080451d22099458681af14f2393c708405983de01644e5405d97f60174021c45d068100c608b8042801f045c6748325001e046468d8031118e00dc1444031822e15ec036800f02b203bc30681050abe16f42bc81190ba60c643868be30dd61afc0618379076a054401840c38376110c7ee825d01862d5c0f98c7b139503be2bd855f0b7a182c25983b71af6174c20684071cea01ac19480ef022905662bd8fc080db003c08b857b0c1612cc6bd8d1b07ae01dc46383190d7a2fec1bd806d11da2f9c2068e9d03a9003e08c81170af6182c68d8ce908b60a0c18c832517c6003c5da80770ba615ec19284a70b66032c0ec8b5704ba056429c843d167210ac5f841d983d607cc01381d91395003e22d800e85130fec430428388b6231c03b845d00ba230a08cc117023201dc2bd83b719d220fc41482830e1a0c6437586b51c0a209a141c45b08ba017441e41198af60edc68d8840822f35ec207806b023235ec207857b076e045402a811701de134a08ccd7b081e174c08c425184160b140b5417782ee1c1a09dc25110420b2409d42478562009a0d2c4cb0ab63f7a063c55f018d063e27d8ba71801062e37e818f1d6e078a07bc227050a344417a8dd7048501d66ce82d51a4a03dc03a818b000d057e7d98c1d050a116c19d82f505e63abc0a681a502be18d412342818e521cdc615427d858a) (ReplayFast.packedGroup 6 0x14c422d86810d0a08ea00ec04d006a0244003809d114a15cc01188a706f6153c45185c90e4a1c8c38e86e90d4a1b2c3908057086a22a420d8fdb0c6e22ac1128edd02de0d4c00e4057806a008c453800711460d1c04e88a501de1c743658e11019e311c392858705ca159c058888100ae209c0d481cb0b3222aa02bc2c10dea028442c404d806a011e08c819b000d00d600388a31e1a00d402687350e3a311c0fd8881006e011c72b8826809b07ec4408557006e011e409817d0ece1d940fb4035806a155c0b340358e0601dc45282e709f2080c26185c90e6a1c944538347040e22ac0408c0d1d9e157c6754001806a013402382b71846006c000404d992a00d2023c0350bda010e0a180b8806b22041628034807315741c485d5084e0f7c133811e806b22040ad85ed044600d41388858806b056c4408223026e2162019c1eb17d100be0e88248803b09244404017825604b41064013802e004a00ac09f0bb9003e054831900f9002e1618d42801308a40044007800e174c3078229006e002604682b900723e9a003c00f00d6002416185cf000e024400581af0326055c0d581a701ae389411382850aa60d1c18d868b0d1e311c35286290d2a02d41fa8527021e0bcc6ac8fb3050e05340ce8f9c801700240038091001e01ac161809f0016005401780d71a860c6c24a84cb003a0654413811d114500be45f8839034a229a00ac007012201ac00482c3001e002c4ba8697050a0bcc10980570f8d002e161886b01ae00cc005400f800e00d400480e300d6003c04880230002178c161801517fa2fa40218baf050a16441718193012600ba021c06b04c203046bc40158046141c76586fd0d41003e01180350002178c03582c30122003c58b850703d60a144ba869703c9003e1c180f301fa3edc73a83a30ace3872004c0070012008c0fd80350002029410a81dd02bd00260218007001e02442e98249111a005417180090c1e22240b08880801301ac4428821009e13b415f888d0ef2153c429828500aa011c44880791102367c2658d170e461ca471d80d30cfe1a9431585270012260417a404781ba214c14282bf110a22341a3806b1a4e244c47e852d0e4a224c10981bf0dc2011c0f3807901f203fc0478261135500561248059012209242e985870472104c3078853050a0e040ac888500d62084163804f002a052402a89a7009a22442b382690c0e01fa026c9131126062468782548087001c124820a802b01ac02782c703d20a1400a812918a601544c6401580d6013c0f48d0b002a01544d6401598a6321a007c1fb0416024458c81fb0422130c72a87230d4a153c0fd82851e26224c67482bf04d9001e0078043000e005426181fb00d6013464687250e5219e435986c90c5601bc16382151d820fec6ba8fad029622143bb817f111901be0fd80a5009a323438e8c4700d638940378f87114d01be0268c8d0e3a311c03582c31dc6128c24e8e250e4a1acc2ab812300a7084c41c88bf084a1f1a026c1fb00d6013443580a5001a2162026c4c310a6141c0b9400f8086001c00a81fb001e214c28384c300d60b0c0b9881905c622dc7b28071018e2eda007c015000e323438e8c470e4a1b242ab81fb098601ac007804d00f62fe2026c1fb1aea140c052849d00dd003e044845b042613f4043806b03f6085405282c30986155c6a18213191a1ca4315800f009a01dc03880ba809b01ac161857b04d614dc02686010b8a072413f810905e9013606783fc801f003c5db804d01fe014a043c6fd05c622dc3e3804d00e2021c7d8408987f6155c0fd84c300d6029403dc2c304f6350a037c2c31dc5010e01b8014800f010c00a806b00de0b0c2bd80bd0abe09ac22d84f7044a0e0c29f8233023e0ddc0678309053a001c346822b0dc2064c098834080df07ec1054043802a07ec03d804300b30514440404380f622dc209805900de0b8c0fd857b0ba601ac16181af01ae010c0f58269154d01ee0358157035e01ec10a814e80f707ec1058719029d01be20985d30a7e02241c58d0b1b0d0056011818b002a104a021c193035e055c021806f0d1a3892021c04302f101be364868702b5016e1bd80948083010429f40359f5e2c64011c5870046174c1c18567095200d40db8567046a08cc00380c501d900d62e983830046159c254840900b5008e07780e300f610340378099015a039c04b85d307f206840c680dd01ca12fc0e68133081200d422d830900d600d4011821d037a20f41668890806b03bc0c340239a8201ac077817503b218040118a8704a9008e01a860100d6095472980a3004603e40fa82f1014d025e03d80ef00de026405683f90ba6068403d806f074610241c183a70abe02640568e590b0a0fe404b830707ce032c13b82790c02041a04bc09701ba073401640ad881a01ac20483831cea12b41a580570a8a0c4c1d383a30abe37e45a481b90441026603d840d00de02647398406813301ec206840900de37b466283a30132314c056894104ed02b670e8e74813301bc03d84091bda0e0c04c8e75069635a204cc0f3036201ee73580f101de1844735838f01323344037838300f635a41898585097a09bc0ae80bf095a03e40ed80ac80f73c3473580f900f50306171805480f701ac02b81de80df03d4786806f1cd6102476d80c10c0201ea060c06b00ae)))) (q (q (ReplayFast.packedGroup 6 0xc3c79a4031803e000c01181af06f617342b981c1036605dc0bc401f803e00cc00180230ce2234c433853f06f2000420280308067007c0198015111100ce00f80330aa622ec0138833003e00cc00180230ba606340e088d90ae2244c00082ff11ae08dc22d82088067007c33840319b2e32045474027834a0002010c4cb000100760a881d51a8207ca00dc2171111005e1728006802b000c1248c95046230d400d812702820482001c027006e0074001801700d6005416582570502148c2ab809f0e56214c13d8052803b00dc00a8003002e01ac1658257002a005c035800300020bec16584dd0a42147429185550aae027c64b886d10a21cbc0fe88171d4621bc0388003002a137400b806b0596325c3978c2d00a6130c2b484a30e6e18ac39986c90d660bec2f683690e3e058c4bf8109003a2192001c037002a005c01881930042005c03587330e5e1acc616810300060424000816302ad000e00b806b00421cdc3158003002a17b40a182cb05ea169413f85c701210086010820a805f1b341054021805e000e00b806b002a0b2c0108003056e08c46928f69186a0004067803302ca03ec26e85f50e5e32b42c0834307ea0de42af854a806707e406482008007005400b806b0006116c00084dd059617d439986c90d0e055a007c1931dc6082a001c021002e01ac00a82cb001e085401887370c560bcc13f855f0b02000c2df4031810601aa007c017002a00dc010800f00d60b2c26e8033043200c404540338aca091441085770d9a30bc13d82008063005c00a80370042003c03584dd0062086444986cd185e09ec0cb4031802e01ac00a80370042003c10c84dd0062068c3668c2f04f60662018c20b002e01ac00a80370042003c10c80310d9a06ba001c0031f6100c63598001006215040f0403189ba00c2007c06b059613740cf80a9045a055439787370cf21acc616862b1ade07fc2b281d3001e38140344021806e005c0358015059617b413182410042116c01983cd08c21ccc39787370cf230b43158035033e01f46b78565047d00d616583cd0e6e18ac3978c2d0e6219fc23884690416154c7168ee301ee07146ef864680670b2c43b81b5044e0b3c0aa81690d66159400081c7019a3812010c2cb01220f3439987310d921a947c680010d0e074a00ac037002e001c0b58021002e01ac00a88f3049600ca00ac4c300d617541c180010016047c73a8399002a0d2c07487250ace1b2404888cd1c662402005c0cf10f6226c2ab800a8067130c2f0871d189e226a010c021098607ec15b8249039e3dac00088f3080a0d0c2f0871d0d9608c415780cf07e60de41394021802e01ac00081fb056e349442781650225007626e8ec309320bd427f854d04fe116c10f4017802e055c01a8037002e041400e81a70356064c0b581790aea008411382c51c5e090c6e486950dee053c05980330ce2010c4bf403380e600fc01940438936128c11382c51d3e0a6a019cb1919060b8400e801704a200ca01fc55f0afe044201ac0570086007401f801703d6050c0e58051006a063c019804d0821015e0c18043802e053c01fc043013a010c01b8017035a00840f4813b09c205ac2fa872f185a395c01f81d2808700740108037002e010c0e981d7015e044a021c01d00420b0400b816b198600fe39986c91f7a0002010c017192a082a00ec01703f6007200bc0210e6a1c94364804309be130c00b803f00f601bc12b403f8e6a1c7460b8c9519be311c60b8fcd1125005e00b803f11e6015c03b407b839608ba03bc001002e00fc479804300421cd41a387250d56130c1b483548043010c010803f006e155c00085db10f500862ab8043007e005c4798037041e01dc010885080ef15542ab803710da148c28e854d09be130c16285691c5e128c35486f709aa00041b4819080e3155c01b885e80df32540854053858a0a72021c043007e014a02ccc951041014e12182b71109010e01b8861191a089c38e8c47054e20a401f81cb05c2323439286c90aae130c46684dd058a339465b88c4807f005c2e481fb006e010c45f8861110a155c64682270e461c7462382a710520b9c38188bb06f63be446286fd007e0202021c037002e010c02c805300010166646886a80a70da419f84df0e4a1acc364871f1f7a014a021c0431e5a015e202800080871c9400086ab01b5005e01b8017004f07ec02140179e1a005c00083691eb62fe409c85070f5222ea00bcf0d0286009c10a8213028603847358e75097a12cc0268be905de3d2c00b8b16809b03841f4813f027a04b408040278986009c02681230a06155c37c86f710a621ec6168fce809b01444184035857e382200ec0070b0e007c00082e503d600d4206820502ae082c338801d029e070c0bd817909ea145434680371cae064a00ec1af0ce20dec000801d03d6161c03b84f9009a1b441fa80370326089c02b854d0abe159c04883410ae6106c31c4057869219c40bc832502f60c6414c8bdc809b1314103851502f100d61728c0b116e13640ab8463067e13141058671029e05e42e781c3083a0c642528e4718421ad437b86e506c21c7c0f6811a803f0274003401d867e0d0c07d400182b6007400088b2803b013401a80230b92001c4538091013a153c452837b0ae6007472a8d9f092210d412480a1110205f412d8227003e) (q (ReplayFast.packedGroup 5 0x440098f5b00223dac0038011001e01ac16384e705d20054000812f0032015402780168033001c466809b10c1005e08f80071f5e270200ac00705d2003c03582c7019e015400a804f01f226c200ac007119a3d844424013800e0044009806b08320b1c00a801700560ba415c8bba802f001c0358419001e004400b82e90156221445d87a910c1005e0038062802b001c009806b058e106421f801111c2233418c801500c60ba200ac32517c1004e003800f0022041401e8f4b010a004c3dd87b91136238443d806100ca0242009c03d01c2139c20e8575192e1ccc73a8001067a132c0c08f9910a5003e007820b0492004400780190415003e0038011029e05ac00780910a4a0072007c00703860a5c0b582c90ade369c3978c2d010a003a008c0070006004c7d78091002a3d2c008816b0416053c2b784eb1eea070c39987310e5e19e43528c2d01ba003c15c80a1011a11ac1a0827f1b6205c40bc845b0b16086a008c007002a3d2c00982590022211c44d82b910f6092c65f4011800e004c12c8091002a3d2c2b7854f057200846a284eb1042004440c4013800e005c14b8f4b0026163c006801b029e163c006800702d601d400ec23d0325006e00d82eb08f5006e00f858f07021bbc1118d6b1031005e2c7800d00b2005c44680070416226c7e58c9b0001005e009858f035a0032009c01300360054444888d002e082a00dc0130036007400fc02106890076419883902de017a00dc671029e15dc6e4801c8027001c0b588e111e604dc43d8557006100360488013002a01ac006801b035e19c410580b7003b04dc0c9401b801a01ac00d88d3111a0b6c3d4872f10d6189c69380a111d1006e3208889002f01e402f400d800e01ac0b588f3113600340004013800e01ac04881d1026e004c44d816b11e621ec71285570e561ca41518000802701ac0e88017002600bc0d7401790d61b34429401380d60744009865900f1004e03581d100261b341278884802709f444640078006001c0238090800f001c00f80030046174c009854f0b0e005c00e853f04520de400d8035004222fc72a8027004a20e401d88ea8037007416f8003003e0eac00980230036000200ec01f0026153c00e80310006008c00a888c803b004c0018105003e008c01a87a30f4a21ac03082c1107200744748913038223aa00ec003004622fc077801f0756005c2c3801301aa159c00e81cb11d600b4000833d183e16643924035803e004c019c54f006330a4000401382ae00c404682b900260102018c003004606bc00f83470b1e0924105837b020a15cc0c98553050a089c25080d9002e00c40a7867d1c46) (ReplayFast.packedGroup 4 0x3c7a980158122000c105860f0326154c02e4013800e02440018011002601ac1658fd10e5e32b461680150706018c1ca820b019e040c0048192802b001c33881af082a019c00a834702ad0056035800f1fb20b541054013800e0044048800f190609441708d9b00ce1ccc208800f05c219c4001811501c23bc41d48157067a12f42cc8178802302440008c1f0e3a311c60b800f048e320c2f78fcd1109003e0088017007a001c0018011001e004c00a801700363d2c00e889b003224040008555034a233200ec4eb01ba007c00084cb003a06046a288530aaa07c4448401d81d603842b785770122222409a8f6701be16ac0dd401b800e242401e801f1125005e00a8013001e004400b801b1ed6224a00dc007003e242200bc007002a01ac163800f0022005c7b5889b0032001c02280071202131c7b7887a8033001c00181f110f63d5c000401780d60b1c00184eb003e3dac00b889103e2214c00081810ade15dc04880391111005e693871d182e330c4424015800e003c00a8f4b1042005c0228818802f001c1118846802b3dac00840138022004c00a8f6b104100560038013001e211c00b806b059633e441e857509c6000c0a38014802f001c00988470aea003c0018c9500b23d2c7f18cf9196a20f4036801590320ae40f182588027))) (q (ReplayFast.packedGroup 3 0x30dc4794009800e00440b58091002623840048063006623ca004c0070022004c470806b02d60244001889b0586016c4798383072a000426580090015004e0038013082e01ac0078f53000e0244008816b0006000460f87290c561c7462387230cfe153c44d860500ba21ea009c001000e01ac0088faf0026092c6024013800e00440b584cb187639ac302800a8023092400380910026004400c806b1fa21cdc315872f185a1cc433f80171f5e049400a4019800e02440078c830416094415082e100cd005e00980911eb601ac7e8872f0c4e005c60f8000802f02440098f5b00d63f4439b862b0e5e30b4398867f0baa) (q (ReplayFast.packedGroup 2 0x240328007001e0b84000800301a206cc02481850822043400240098b02157c1ef81108003001c00780031f5e024400880091906226c00082a1005207ba000c0070012003c048801100060b840b585c9022a238400084cb183e1c9400580e11de20ea4466833d040e2422005c00701220044470800102d6) (ReplayFast.packedGroup 0 0x10b1e000c002800d0096003a002c00f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20632 : (runProg 6 (evenMask 217) (s20632,get4 s20632 0) p20632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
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
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h47 h48 h64 h70 h78 h86 h91 h96 h100 h103 h106 h110 h112
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u6 := (R u70 Z228 70)
  have u69 := (R u86 (R u78 (R u70 Z262 70) 78) 86)
  have u72 := (R u86 (R u78 (R u70 Z268 70) 78) 86)
  have u102 := (R u86 (R u78 (R u70 Z274 70) 78) 86)
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u104 := (R (R (R (R (R Z2078 u72 72) u100 100) u102 102) u103 103) u112 112)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have good : Claims4 f s20632 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5037 u48 48) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1160,(R Z7112 u104 104),Z1160,Z1160⟩,⟨(R Z2346 u110 110),(R (R (R Z7841 u47 47) u64 64) u104 104),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3247⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R (R Z5525 u48 48) u102 102) u112 112),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u32 Z1405 32),(R (R Z7289 u64 64) u110 110),(R u32 Z1405 32),(R u32 Z1405 32)⟩,Z2707,Z3570⟩,⟨⟨(R u78 (R u70 Z695 70) 78),(R (R Z5842 u48 48) u112 112),(R u78 (R u70 Z695 70) 78),(R u78 (R u70 Z695 70) 78)⟩,⟨(R u65 Z1698 65),(R Z7460 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2881 u64 64),Z3831⟩,⟨⟨(R Z943 u27 27),(R Z6929 u47 47),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7666 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 (R u91 Z3029 91) 121),(R (R (R Z4487 u48 48) u102 102) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z5228 u48 48) u112 112),Z88,Z88⟩,⟨(R u86 Z1221 86),(R (R Z7162 u64 64) u104 104),(R u86 Z1221 86),(R u86 Z1221 86)⟩,(R u121 (R u117 Z2538 117) 121),Z3317⟩,⟨⟨Z541,Z5586,Z541,Z541⟩,⟨(R Z1472 u30 30),(R Z7354 u30 30),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u53 Z2732 53),Z3635⟩,⟨⟨Z735,Z6054,Z735,Z735⟩,⟨(R (R Z1814 u100 100) u103 103),Z7501,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u57 Z2917 57),Z3875⟩,⟨⟨(R u4 Z986 4),(R Z6976 u104 104),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z7696 u30 30) u64 64),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,Z3085,Z4620⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5294 u48 48) u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1310 u30 30),(R Z7198 u110 110),(R Z1310 u30 30),(R Z1310 u30 30)⟩,Z2623,Z3412⟩,⟨⟨(R u68 Z583 68),(R Z5730 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1555 32),Z7409,(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u53 Z2754 53),Z3725⟩,⟨⟨Z752,(R Z6538 u30 30),Z752,Z752⟩,⟨(R u53 Z1877 53),Z7567,(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u121 Z2938 121),Z4068⟩,⟨⟨(R u53 Z1036 53),(R Z7008 u64 64),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2224,(R (R Z7747 u30 30) u64 64),Z2224,Z2224⟩,Z3101,Z4683⟩⟩,⟨⟨⟨(R u4 Z351 4),(R (R (R Z5366 u48 48) u103 103) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1373 91),Z7246,(R u91 Z1373 91),(R u91 Z1373 91)⟩,Z2671,Z3471⟩,⟨⟨(R u78 Z629 78),(R (R Z5801 u48 48) u112 112),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u91 Z1596 91),(R Z7440 u110 110),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u53 Z2810 53),Z3780⟩,⟨⟨(R Z885 u22 22),Z6886,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2000,(R Z7639 u110 110),Z2000,Z2000⟩,(R u121 Z2976 121),Z4244⟩,⟨⟨(R u86 (R u70 Z1118 70) 86),Z7056,(R u86 (R u70 Z1118 70) 86),(R u86 (R u70 Z1118 70) 86)⟩,⟨(R u106 Z2272 106),(R Z7779 u47 47),(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R (R Z3182 u30 30) u64 64),Z4936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5041 u48 48) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1177,Z7119,Z1177,Z1177⟩,⟨Z2439,(R (R Z7852 u47 47) u64 64),Z2439,Z2439⟩,Z3258⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R (R Z5552 u48 48) u112 112),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R Z1418 u27 27),Z7295,(R Z1418 u27 27),(R Z1418 u27 27)⟩,(R Z2716 u100 100),Z3591⟩,⟨⟨Z707,(R (R Z5846 u48 48) u112 112),Z707,Z707⟩,⟨Z1712,(R Z7471 u47 47),Z1712,Z1712⟩,Z2892,Z3837⟩,⟨⟨(R u91 Z952 91),Z6934,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u121 Z2121 121),(R (R Z7675 u47 47) u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3039 121),(R (R (R Z4525 u48 48) u103 103) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z5261 u48 48) u103 103) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z7177,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2560,Z3337⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5687 u48 48) u102 102) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1495,(R Z7369 u64 64),Z1495,Z1495⟩,(R u117 Z2738 117),Z3671⟩,⟨⟨Z739,Z6138,Z739,Z739⟩,⟨(R u4 Z1822 4),Z7514,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z2922 57),Z3879⟩,⟨⟨(R u68 Z999 68),(R Z6986 u104 104),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z7715 u47 47),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,Z3089,(R (R Z4652 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z187 1),Z5305,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1316,Z7204,Z1316,Z1316⟩,Z2646,Z3418⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5735 u48 48) u103 103) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1562 32),Z7421,(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u53 Z2759 53),Z3732⟩,⟨⟨Z758,(R (R Z6568 u30 30) u64 64),Z758,Z758⟩,⟨(R u53 Z1887 53),Z7586,(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u121 Z2944 121),Z4100⟩,⟨⟨(R Z1044 u22 22),(R Z7019 u47 47),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2233,(R (R (R Z7756 u30 30) u47 47) u104 104),Z2233,Z2233⟩,(R u57 (R u53 Z3110 53) 57),Z4700⟩⟩,⟨⟨⟨(R u1 Z392 1),Z5388,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1378 91),(R (R Z7251 u30 30) u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2677,Z3493⟩,⟨⟨Z637,(R (R Z5817 u48 48) u112 112),Z637,Z637⟩,⟨(R Z1603 u96 96),(R Z7444 u30 30),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u53 Z2820 53),Z3789⟩,⟨⟨(R u86 Z891 86),Z6901,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z2033,(R Z7643 u30 30),Z2033,Z2033⟩,(R u121 Z2981 121),(R (R Z4287 u48 48) u112 112)⟩,⟨⟨Z1129,(R Z7072 u30 30),Z1129,Z1129⟩,⟨Z2295,(R (R Z7786 u64 64) u104 104),Z2295,Z2295⟩,(R Z3208 u110 110),Z4975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5053,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1181,(R Z7128 u30 30),Z1181,Z1181⟩,(R (R Z2448 u103 103) u112 112),Z3263⟩,⟨⟨Z500,(R (R Z5566 u48 48) u112 112),Z500,Z500⟩,⟨(R u91 Z1429 91),(R Z7306 u64 64),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u53 Z2722 53),Z3596⟩,⟨⟨Z713,(R (R Z5850 u48 48) u112 112),Z713,Z713⟩,⟨(R u106 Z1746 106),(R (R Z7475 u104 104) u110 110),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R Z2906 u104 104),Z3858⟩,⟨⟨Z966,(R Z6940 u104 104),Z966,Z966⟩,⟨(R u121 Z2128 121),(R (R Z7684 u64 64) u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3072,(R Z4544 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5267 u103 103),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z7187 u64 64),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2585,Z3352⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5691 u48 48) u102 102) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1499,(R Z7397 u64 64),Z1499,Z1499⟩,(R u117 Z2742 117),Z3683⟩,⟨⟨Z744,Z6298,Z744,Z744⟩,⟨(R u4 Z1831 4),(R Z7529 u30 30),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2929 57),Z3883⟩,⟨⟨(R u68 Z1008 68),(R Z6992 u30 30),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2209,(R Z7728 u110 110),Z2209,Z2209⟩,Z3093,(R (R Z4664 u48 48) u112 112)⟩⟩,⟨⟨⟨Z302,Z5332,Z302,Z302⟩,⟨Z1336,Z7227,Z1336,Z1336⟩,Z2660,Z3425⟩,⟨⟨Z611,(R Z5752 u103 103),Z611,Z611⟩,⟨Z1569,(R Z7428 u104 104),Z1569,Z1569⟩,(R u117 (R u86 Z2783 86) 117),Z3738⟩,⟨⟨(R u78 Z785 78),Z6646,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1945,Z7598,Z1945,Z1945⟩,(R u57 Z2948 57),Z4120⟩,⟨⟨(R u117 Z1064 117),(R Z7030 u64 64),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2238,(R (R Z7762 u30 30) u64 64),Z2238,Z2238⟩,(R u121 (R u117 Z3136 117) 121),Z4719⟩⟩,⟨⟨⟨(R u65 Z424 65),Z5395,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1387 91),(R Z7259 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2684,Z3503⟩,⟨⟨(R u78 (R u70 Z680 70) 78),(R (R Z5821 u48 48) u112 112),(R u78 (R u70 Z680 70) 78),(R u78 (R u70 Z680 70) 78)⟩,⟨(R u32 Z1623 32),(R (R Z7450 u30 30) u47 47),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u117 Z2834 117),Z3806⟩,⟨⟨(R u86 Z903 86),Z6908,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z2046,(R (R Z7649 u30 30) u47 47),Z2046,Z2046⟩,(R u57 Z3001 57),Z4303⟩,⟨⟨Z1141,(R Z7081 u64 64),Z1141,Z1141⟩,⟨(R Z2319 u47 47),(R Z7802 u64 64),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R Z3233 u64 64),(R Z4998 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R Z5201 u48 48) u112 112),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u32 Z1202 32),(R (R Z7136 u30 30) u64 64),(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R (R Z2452 u103 103) u112 112),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R Z517 u27 27),(R (R Z5570 u48 48) u112 112),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1461,(R Z7337 u104 104),Z1461,Z1461⟩,(R u53 Z2726 53),Z3619⟩,⟨⟨Z722,Z5859,Z722,Z722⟩,⟨Z1782,Z7481,Z1782,Z1782⟩,(R Z2910 u104 104),Z3866⟩,⟨⟨(R u4 Z978 4),Z6948,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u106 Z2176 106),(R Z7689 u30 30),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R Z3077 u64 64),(R (R Z4596 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5285 u48 48) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 Z1280 121),Z7191,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2608,Z3359⟩,⟨⟨(R u68 Z574 68),(R Z5704 u102 102),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z7402,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,(R u117 Z2748 117),Z3691⟩,⟨⟨Z748,(R Z6434 u110 110),Z748,Z748⟩,⟨(R u4 Z1837 4),(R Z7551 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u121 Z2934 121),Z3910⟩,⟨⟨(R u68 Z1015 68),(R (R Z7000 u30 30) u64 64),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2219,(R (R Z7737 u30 30) u110 110),Z2219,Z2219⟩,Z3097,(R (R Z4669 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z330 u69 69) u72 72) u103 103),(R (R (R Z5356 u48 48) u102 102) u112 112),(R (R (R Z330 u69 69) u72 72) u103 103),(R (R (R Z330 u69 69) u72 72) u103 103)⟩,⟨Z1340,(R Z7237 u64 64),Z1340,Z1340⟩,Z2665,Z3462⟩,⟨⟨Z618,(R (R Z5797 u48 48) u112 112),Z618,Z618⟩,⟨(R u91 Z1592 91),(R Z7434 u30 30),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2806,Z3756⟩,⟨⟨(R u65 Z840 65),(R (R Z6708 u47 47) u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1981,(R (R Z7622 u64 64) u104 104),Z1981,Z1981⟩,(R u57 Z2955 57),Z4220⟩,⟨⟨(R u86 (R u70 Z1110 70) 86),Z7038,(R u86 (R u70 Z1110 70) 86),(R u86 (R u70 Z1110 70) 86)⟩,⟨(R (R Z2264 u42 42) u48 48),(R (R Z7768 u30 30) u64 64),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3158,Z4923⟩⟩,⟨⟨⟨(R u65 Z431 65),(R (R Z5401 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1391 91),(R Z7277 u64 64),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2697,Z3540⟩,⟨⟨(R u78 (R u70 Z686 70) 78),(R (R Z5838 u48 48) u112 112),(R u78 (R u70 Z686 70) 78),(R u78 (R u70 Z686 70) 78)⟩,⟨(R (R u32 Z1631 32) u64 64),Z7454,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,(R u117 Z2847 117),Z3827⟩,⟨⟨Z930,(R Z6916 u64 64),Z930,Z930⟩,⟨Z2083,(R Z7654 u104 104),Z2083,Z2083⟩,(R u57 Z3013 57),(R (R Z4395 u48 48) u112 112)⟩,⟨⟨Z1153,Z7093,Z1153,Z1153⟩,⟨Z2336,(R (R Z7831 u47 47) u64 64),Z2336,Z2336⟩,Z3243,(R (R Z5022 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5038 u48 48) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1163,Z7116,Z1163,Z1163⟩,⟨Z2347,(R (R Z7842 u64 64) u104 104),Z2347,Z2347⟩,Z3254⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z5528 u102 102),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u32 Z1406 32),(R (R Z7291 u47 47) u64 64),(R u32 Z1406 32),(R u32 Z1406 32)⟩,Z2710,Z3585⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z5843 u48 48) u112 112),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u65 Z1700 65),(R Z7462 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2883 u64 64),Z3832⟩,⟨⟨(R u91 Z945 91),(R Z6931 u64 64),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7667 u104 104),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u121 Z3036 121),(R (R (R Z4488 u48 48) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5233,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z1233 u72 72) u96 96),(R Z7172 u64 64),(R (R Z1233 u72 72) u96 96),(R (R Z1233 u72 72) u96 96)⟩,(R u121 (R u117 Z2544 117) 121),Z3319⟩,⟨⟨Z546,(R (R (R (R Z5656 u48 48) u102 102) u103 103) u112 112),Z546,Z546⟩,⟨Z1473,(R (R Z7358 u30 30) u110 110),Z1473,Z1473⟩,(R u53 Z2735 53),Z3639⟩,⟨⟨Z736,(R Z6097 u64 64),Z736,Z736⟩,⟨(R Z1815 u100 100),(R Z7502 u30 30),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u57 Z2918 57),Z3876⟩,⟨⟨(R u4 Z987 4),(R Z6981 u64 64),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z7699 u104 104),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,Z3086,(R (R Z4621 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5295 u48 48) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1311 u30 30),Z7200,(R Z1311 u30 30),(R Z1311 u30 30)⟩,Z2634,Z3413⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5732 u48 48) u103 103) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1556 32),Z7412,(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R u53 Z2755 53),Z3726⟩,⟨⟨Z753,(R (R Z6545 u30 30) u104 104),Z753,Z753⟩,⟨(R u53 Z1879 53),Z7576,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2941 121),(R (R Z4093 u48 48) u112 112)⟩,⟨⟨(R u53 Z1038 53),(R Z7015 u64 64),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2225,(R Z7752 u30 30),Z2225,Z2225⟩,Z3102,Z4684⟩⟩,⟨⟨⟨(R u4 Z352 4),(R Z5371 u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1374 91),(R Z7247 u64 64),(R u91 Z1374 91),(R u91 Z1374 91)⟩,Z2672,Z3472⟩,⟨⟨(R u78 Z631 78),Z5807,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u91 Z1597 91),(R Z7441 u47 47),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u53 Z2817 53),Z3784⟩,⟨⟨(R Z887 u22 22),Z6890,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2001 u47 47),(R Z7640 u47 47),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u121 (R u106 Z2978 106) 121),Z4252⟩,⟨⟨(R u86 (R u70 Z1119 70) 86),Z7068,(R u86 (R u70 Z1119 70) 86),(R u86 (R u70 Z1119 70) 86)⟩,⟨Z2278,(R Z7781 u64 64),Z2278,Z2278⟩,(R Z3183 u30 30),(R (R Z4945 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5043,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1178,(R Z7122 u104 104),Z1178,Z1178⟩,Z2440,Z3259⟩,⟨⟨(R u106 Z482 106),Z5557,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1422 91),(R Z7297 u30 30),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R Z2717 u100 100),Z3593⟩,⟨⟨Z708,(R (R Z5847 u48 48) u112 112),Z708,Z708⟩,⟨Z1718,Z7472,Z1718,Z1718⟩,Z2894,Z3839⟩,⟨⟨(R u91 Z954 91),(R Z6936 u30 30),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u121 Z2123 121),(R Z7676 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 (R u91 Z3040 91) 121),(R (R (R Z4527 u48 48) u103 103) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5262 u103 103),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 Z1268 121),(R Z7178 u30 30),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2576,Z3339⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5688 u48 48) u102 102) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1496,(R Z7379 u110 110),Z1496,Z1496⟩,(R u117 Z2739 117),Z3675⟩,⟨⟨Z740,(R Z6168 u64 64),Z740,Z740⟩,⟨(R u4 Z1825 4),(R Z7518 u110 110),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z2926 57),Z3880⟩,⟨⟨(R u68 Z1002 68),(R Z6988 u110 110),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2189,(R Z7717 u64 64),Z2189,Z2189⟩,Z3090,(R (R Z4656 u48 48) u112 112)⟩⟩,⟨⟨⟨Z281,Z5309,Z281,Z281⟩,⟨Z1325,(R Z7205 u30 30),Z1325,Z1325⟩,Z2649,Z3420⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5736 u48 48) u103 103) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1563 32),Z7423,(R u32 Z1563 32),(R u32 Z1563 32)⟩,(R u53 Z2761 53),Z3733⟩,⟨⟨(R u32 Z764 32),(R Z6600 u64 64),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u117 Z1914 117),(R Z7587 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2945 121),Z4108⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R Z7021 u64 64),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2234,(R (R Z7757 u30 30) u104 104),Z2234,Z2234⟩,(R u57 (R u53 Z3116 53) 57),Z4704⟩⟩,⟨⟨⟨(R u1 Z396 1),(R (R Z5390 u48 48) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u91 Z1379 91),(R (R Z7253 u30 30) u110 110),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2678,Z3495⟩,⟨⟨Z641,(R (R Z5818 u48 48) u112 112),Z641,Z641⟩,⟨(R u32 Z1611 32),(R Z7445 u30 30),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u53 Z2821 53),Z3791⟩,⟨⟨(R u86 Z895 86),Z6902,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z2036,(R Z7644 u30 30),Z2036,Z2036⟩,(R u121 (R u106 Z2982 106) 121),(R (R Z4288 u48 48) u112 112)⟩,⟨⟨Z1134,Z7073,Z1134,Z1134⟩,⟨Z2302,(R Z7790 u64 64),Z2302,Z2302⟩,(R Z3209 u110 110),Z4977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5196 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1182,(R (R Z7131 u30 30) u104 104),Z1182,Z1182⟩,(R (R Z2449 u103 103) u112 112),Z3291⟩,⟨⟨Z506,(R (R Z5567 u48 48) u112 112),Z506,Z506⟩,⟨(R u91 Z1430 91),Z7318,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u53 Z2723 53),Z3613⟩,⟨⟨Z716,(R (R Z5851 u48 48) u112 112),Z716,Z716⟩,⟨(R (R (R Z1761 u66 66) u100 100) u102 102),(R (R Z7476 u47 47) u104 104),(R (R (R Z1761 u66 66) u100 100) u102 102),(R (R (R Z1761 u66 66) u100 100) u102 102)⟩,Z2907,Z3859⟩,⟨⟨Z970,(R Z6942 u110 110),Z970,Z970⟩,⟨(R u106 Z2164 106),(R (R Z7686 u47 47) u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R Z3073 u64 64),(R Z4548 u103 103)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z5278 u48 48) u112 112),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z7188,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2601,Z3353⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5692 u48 48) u102 102) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u86 Z1531 86),Z7399,(R u86 Z1531 86),(R u86 Z1531 86)⟩,(R u117 Z2744 117),Z3684⟩,⟨⟨Z745,(R Z6310 u30 30),Z745,Z745⟩,⟨(R u4 Z1833 4),(R (R Z7530 u30 30) u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u121 Z2930 121),Z3884⟩,⟨⟨(R u68 Z1010 68),(R (R Z6995 u30 30) u104 104),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2210 u47 47),(R Z7730 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3094,(R (R Z4665 u48 48) u112 112)⟩⟩,⟨⟨⟨Z303,(R (R Z5333 u48 48) u112 112),Z303,Z303⟩,⟨Z1337,(R Z7228 u30 30),Z1337,Z1337⟩,Z2661,Z3427⟩,⟨⟨Z612,(R (R Z5789 u48 48) u112 112),Z612,Z612⟩,⟨Z1573,(R Z7431 u47 47),Z1573,Z1573⟩,(R u117 Z2784 117),Z3739⟩,⟨⟨(R (R (R Z809 u72 72) u96 96) u112 112),(R (R Z6669 u64 64) u104 104),(R (R (R Z809 u72 72) u96 96) u112 112),(R (R (R Z809 u72 72) u96 96) u112 112)⟩,⟨(R Z1947 u6 6),(R Z7599 u104 104),(R Z1947 u6 6),(R Z1947 u6 6)⟩,(R u57 Z2950 57),Z4192⟩,⟨⟨(R u117 Z1067 117),(R (R Z7033 u64 64) u110 110),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2239,(R (R (R Z7763 u30 30) u47 47) u110 110),Z2239,Z2239⟩,(R u121 (R u117 Z3142 117) 121),Z4724⟩⟩,⟨⟨⟨(R u65 Z427 65),(R (R Z5398 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1388 91),(R Z7264 u64 64),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2693,Z3505⟩,⟨⟨(R u78 Z681 78),(R (R Z5822 u48 48) u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z7451 u30 30),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,(R u117 Z2836 117),Z3808⟩,⟨⟨(R u86 Z908 86),(R Z6911 u104 104),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z2053,(R Z7650 u30 30),Z2053,Z2053⟩,(R u57 Z3002 57),Z4308⟩,⟨⟨Z1146,Z7083,Z1146,Z1146⟩,⟨Z2320,(R (R Z7819 u104 104) u110 110),Z2320,Z2320⟩,(R (R Z3234 u47 47) u64 64),(R (R (R Z5005 u48 48) u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5202,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1205 u22 22),(R Z7139 u104 104),(R Z1205 u22 22),(R Z1205 u22 22)⟩,(R u57 (R u53 Z2512 53) 57),(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u91 Z525 91),(R (R Z5571 u48 48) u112 112),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R Z1469 u30 30),Z7341,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u53 Z2728 53),Z3620⟩,⟨⟨(R Z729 u47 47),Z5865,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1789,(R (R Z7487 u47 47) u64 64),Z1789,Z1789⟩,(R Z2911 u104 104),Z3868⟩,⟨⟨(R u4 Z980 4),(R Z6958 u64 64),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u106 Z2177 106),(R (R Z7691 u30 30) u104 104),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R Z3078 u64 64),Z4604⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5290,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1288,(R Z7192 u30 30),Z1288,Z1288⟩,Z2610,Z3382⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5718 u48 48) u103 103) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u78 Z1545 78),Z7403,(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u117 Z2749 117),Z3719⟩,⟨⟨Z749,(R Z6454 u30 30),Z749,Z749⟩,⟨(R u4 Z1838 4),(R (R Z7554 u47 47) u104 104),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u121 Z2935 121),Z3950⟩,⟨⟨(R u68 Z1016 68),(R Z7003 u104 104),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2220,(R (R Z7738 u30 30) u47 47),Z2220,Z2220⟩,Z3098,(R (R Z4671 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z339 4),(R Z5359 u102 102),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1368 91),(R Z7238 u30 30),(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z2666,Z3465⟩,⟨⟨(R Z621 u14 14),(R (R Z5798 u48 48) u112 112),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1593,Z7435,Z1593,Z1593⟩,(R u53 Z2807 53),Z3763⟩,⟨⟨(R u65 Z845 65),(R Z6710 u64 64),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1984,Z7634,Z1984,Z1984⟩,(R u121 Z2973 121),(R (R Z4228 u48 48) u112 112)⟩,⟨⟨(R u86 (R u70 Z1114 70) 86),Z7041,(R u86 (R u70 Z1114 70) 86),(R u86 (R u70 Z1114 70) 86)⟩,⟨(R Z2267 u48 48),(R Z7775 u64 64),(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R Z3179 u64 64),(R (R Z4930 u48 48) u112 112)⟩⟩,⟨⟨⟨Z440,(R (R Z5402 u48 48) u112 112),Z440,Z440⟩,⟨(R u91 Z1392 91),(R (R Z7280 u47 47) u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2699,Z3548⟩,⟨⟨(R u78 (R u70 Z689 70) 78),(R (R Z5839 u48 48) u112 112),(R u78 (R u70 Z689 70) 78),(R u78 (R u70 Z689 70) 78)⟩,⟨(R u1 Z1663 1),(R Z7455 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2859,Z3828⟩,⟨⟨(R Z938 u27 27),Z6917,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u57 Z2095 57),(R Z7657 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3026 121),(R (R Z4396 u48 48) u112 112)⟩,⟨⟨Z1154,Z7107,Z1154,Z1154⟩,⟨(R Z2342 u110 110),(R Z7832 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3244,Z5026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5039 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1172,(R Z7117 u64 64),Z1172,Z1172⟩,⟨Z2356,(R (R (R Z7850 u47 47) u64 64) u110 110),Z2356,Z2356⟩,Z3256⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R (R Z5535 u48 48) u103 103) u112 112),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u32 Z1407 32),(R Z7292 u64 64),(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R Z2713 u100 100),Z3586⟩,⟨⟨Z705,(R (R Z5844 u48 48) u112 112),Z705,Z705⟩,⟨(R u65 Z1703 65),Z7466,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2884 u64 64),Z3833⟩,⟨⟨(R u91 Z948 91),Z6932,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7670 u47 47),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 Z3037 121),(R Z4504 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5234,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1235,Z7173,Z1235,Z1235⟩,(R u121 (R u117 Z2550 117) 121),Z3323⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5673 u48 48) u102 102) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1476,(R (R Z7361 u30 30) u64 64),Z1476,Z1476⟩,(R u53 Z2736 53),Z3641⟩,⟨⟨Z737,(R Z6098 u64 64),Z737,Z737⟩,⟨(R (R Z1816 u100 100) u103 103),Z7510,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,(R u57 Z2920 57),Z3877⟩,⟨⟨(R u4 Z989 4),(R Z6982 u30 30),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z7702 u47 47),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,Z3087,(R (R Z4623 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z174 u66 66) 68) u72 72) u100 100),(R (R Z5296 u48 48) u112 112),(R (R (R u68 (R Z174 u66 66) 68) u72 72) u100 100),(R (R (R u68 (R Z174 u66 66) 68) u72 72) u100 100)⟩,⟨(R Z1313 u30 30),(R Z7201 u64 64),(R Z1313 u30 30),(R Z1313 u30 30)⟩,Z2635,Z3415⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5733 u48 48) u103 103) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1557 32),(R Z7413 u30 30),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u53 Z2756 53),Z3727⟩,⟨⟨Z755,(R (R Z6546 u30 30) u104 104),Z755,Z755⟩,⟨(R u53 Z1883 53),(R Z7577 u64 64),(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R u121 Z2942 121),(R (R Z4095 u48 48) u112 112)⟩,⟨⟨(R u53 Z1041 53),(R Z7016 u104 104),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2228,(R (R Z7753 u30 30) u64 64),Z2228,Z2228⟩,Z3103,Z4688⟩⟩,⟨⟨⟨(R u4 Z353 4),Z5382,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1375 91),(R Z7248 u30 30),(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2674,Z3488⟩,⟨⟨(R u78 Z632 78),Z5809,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u91 Z1598 91),Z7442,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u53 Z2818 53),Z3786⟩,⟨⟨Z888,(R Z6891 u30 30),Z888,Z888⟩,⟨(R Z2002 u47 47),Z7641,(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u121 Z2979 121),(R Z4265 u102 102)⟩,⟨⟨(R u86 (R u70 Z1122 70) 86),Z7070,(R u86 (R u70 Z1122 70) 86),(R u86 (R u70 Z1122 70) 86)⟩,⟨(R u106 Z2284 106),(R (R Z7783 u104 104) u110 110),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R Z3205 u110 110),Z4948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5047,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1179,Z7126,Z1179,Z1179⟩,Z2443,Z3260⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R (R Z5559 u48 48) u112 112),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u91 Z1423 91),Z7298,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2718 u100 100),Z3594⟩,⟨⟨Z710,(R (R Z5848 u48 48) u112 112),Z710,Z710⟩,⟨(R Z1734 u42 42),(R Z7473 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2898,Z3841⟩,⟨⟨(R u91 Z958 91),Z6937,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u121 Z2125 121),(R (R Z7677 u64 64) u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u91 Z3041 91) 121),(R (R (R Z4528 u48 48) u103 103) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5263 u103 103),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 Z1270 121),Z7179,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2581,Z3341⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5689 u48 48) u102 102) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1497,(R Z7382 u64 64),Z1497,Z1497⟩,(R u117 Z2740 117),Z3680⟩,⟨⟨Z741,(R Z6218 u110 110),Z741,Z741⟩,⟨(R u4 Z1827 4),(R Z7522 u30 30),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2927 57),Z3881⟩,⟨⟨(R u68 Z1004 68),(R Z6989 u47 47),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2198,(R (R Z7720 u47 47) u104 104),Z2198,Z2198⟩,Z3091,(R (R Z4660 u48 48) u112 112)⟩⟩,⟨⟨⟨Z291,Z5310,Z291,Z291⟩,⟨Z1328,Z7213,Z1328,Z1328⟩,Z2658,Z3422⟩,⟨⟨Z595,(R (R (R Z5737 u48 48) u103 103) u112 112),Z595,Z595⟩,⟨Z1567,(R Z7424 u30 30),Z1567,Z1567⟩,(R u117 Z2780 117),Z3735⟩,⟨⟨(R u32 Z766 32),(R Z6638 u110 110),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R Z7591 u30 30) u104 104),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,Z2946,Z4112⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R Z7025 u104 104),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2235,(R (R (R Z7758 u30 30) u64 64) u104 104),Z2235,Z2235⟩,(R u57 (R u53 Z3122 53) 57),Z4708⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5391,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1381 91),(R (R Z7254 u30 30) u47 47),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2679,Z3498⟩,⟨⟨(R Z651 u69 69),(R (R Z5819 u48 48) u112 112),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u32 Z1612 32),(R (R Z7447 u30 30) u104 104),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u53 Z2822 53),Z3801⟩,⟨⟨(R u86 Z897 86),Z6906,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z2040,(R (R Z7646 u30 30) u104 104),Z2040,Z2040⟩,Z2999,Z4291⟩,⟨⟨Z1135,(R Z7076 u104 104),Z1135,Z1135⟩,⟨(R Z2316 u47 47),(R (R Z7793 u64 64) u110 110),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3211,Z4978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5197 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1191 32),(R (R Z7133 u30 30) u110 110),(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R Z2450 u112 112),Z3295⟩,⟨⟨(R Z514 u27 27),(R (R Z5568 u48 48) u112 112),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1446 u96 96),Z7332,(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R u53 Z2724 53),Z3614⟩,⟨⟨Z717,(R (R Z5852 u48 48) u112 112),Z717,Z717⟩,⟨Z1765,(R Z7477 u104 104),Z1765,Z1765⟩,(R Z2908 u104 104),Z3860⟩,⟨⟨(R u4 Z973 4),(R Z6943 u47 47),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z2166 106),(R Z7687 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R Z3074 u64 64),(R Z4552 u103 103)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5281,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z7189,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2602,Z3355⟩,⟨⟨(R u4 Z564 4),(R Z5694 u102 102),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u78 Z1532 78),Z7400,(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u117 Z2745 117),Z3686⟩,⟨⟨Z746,Z6322,Z746,Z746⟩,⟨(R u4 Z1834 4),Z7531,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u121 Z2932 121),Z3885⟩,⟨⟨(R u68 Z1012 68),(R (R Z6997 u30 30) u110 110),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2215 u47 47),(R Z7733 u30 30),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3095,(R (R Z4667 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z328 u69 69) u72 72),Z5336,(R (R Z328 u69 69) u72 72),(R (R Z328 u69 69) u72 72)⟩,⟨Z1338,(R Z7232 u104 104),Z1338,Z1338⟩,Z2662,Z3443⟩,⟨⟨Z613,Z5794,Z613,Z613⟩,⟨(R u91 Z1590 91),Z7432,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u117 (R u86 Z2786 86) 117),Z3741⟩,⟨⟨(R u1 Z814 1),(R Z6674 u110 110),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1948 u6 6),(R Z7614 u110 110),(R Z1948 u6 6),(R Z1948 u6 6)⟩,(R u57 Z2951 57),Z4200⟩,⟨⟨(R u86 Z1104 86),(R (R Z7035 u47 47) u64 64),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2241,(R (R (R Z7765 u30 30) u64 64) u110 110),Z2241,Z2241⟩,(R u121 (R u117 Z3148 117) 121),Z4727⟩⟩,⟨⟨⟨(R u65 Z428 65),(R (R Z5399 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1389 91),(R Z7274 u110 110),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2694,Z3521⟩,⟨⟨(R u78 (R u70 Z683 70) 78),Z5830,(R u78 (R u70 Z683 70) 78),(R u78 (R u70 Z683 70) 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z7452 u30 30) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,(R u117 Z2843 117),Z3823⟩,⟨⟨(R Z914 u66 66),(R Z6913 u110 110),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R Z2055 u48 48),(R (R Z7651 u30 30) u64 64),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u57 Z3010 57),(R Z4380 u103 103)⟩,⟨⟨Z1150,Z7084,Z1150,Z1150⟩,⟨(R Z2321 u47 47),(R (R Z7820 u47 47) u104 104),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R (R Z3235 u47 47) u64 64),(R Z5008 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5203,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1209 86),(R Z7144 u64 64),(R u86 Z1209 86),(R u86 Z1209 86)⟩,(R u57 (R u53 Z2518 53) 57),(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R u91 Z529 91),Z5583,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1470 u30 30),(R Z7342 u64 64),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u53 Z2729 53),Z3632⟩,⟨⟨(R Z731 u47 47),Z5866,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1805,(R Z7488 u64 64),Z1805,Z1805⟩,(R u57 Z2914 57),Z3873⟩,⟨⟨(R u4 Z982 4),Z6964,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 Z2178 106),(R (R Z7694 u30 30) u47 47),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3083,Z4612⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5292 u48 48) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1302,Z7193,Z1302,Z1302⟩,Z2611,Z3385⟩,⟨⟨(R u68 Z580 68),(R Z5723 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z7404,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,(R u117 Z2751 117),Z3721⟩,⟨⟨Z750,(R Z6492 u64 64),Z750,Z750⟩,⟨Z1871,(R (R Z7556 u64 64) u104 104),Z1871,Z1871⟩,(R u121 Z2936 121),Z4056⟩,⟨⟨Z1018,(R Z7005 u110 110),Z1018,Z1018⟩,⟨Z2221,(R Z7739 u30 30),Z2221,Z2221⟩,Z3099,(R (R Z4672 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z340 4),(R Z5361 u102 102),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1369 91),Z7240,(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z2667,Z3469⟩,⟨⟨(R u78 Z626 78),(R (R Z5799 u48 48) u112 112),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1594,Z7436,Z1594,Z1594⟩,(R u53 Z2808 53),Z3775⟩,⟨⟨Z859,(R Z6712 u64 64),Z859,Z859⟩,⟨Z1990,Z7635,Z1990,Z1990⟩,(R u121 Z2974 121),Z4236⟩,⟨⟨(R u86 (R u70 Z1116 70) 86),Z7042,(R u86 (R u70 Z1116 70) 86),(R u86 (R u70 Z1116 70) 86)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z7776 u104 104),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,(R (R Z3180 u30 30) u64 64),Z4933⟩⟩,⟨⟨⟨(R (R Z462 u14 14) u42 42),Z5410,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 Z1393 91),(R (R Z7282 u64 64) u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2701,Z3563⟩,⟨⟨(R u78 Z690 78),(R (R Z5840 u48 48) u112 112),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u65 Z1689 65),Z7456,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2878,Z3829⟩,⟨⟨Z940,Z6923,Z940,Z940⟩,⟨(R u57 Z2097 57),(R Z7659 u64 64),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z3027 121),Z4412⟩,⟨⟨Z1155,(R Z7108 u30 30),Z1155,Z1155⟩,⟨(R Z2344 u110 110),(R (R Z7836 u64 64) u104 104),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3245,(R (R Z5029 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5040 u48 48) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1176,(R Z7118 u30 30),Z1176,Z1176⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R Z7851 u64 64) u110 110),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,Z3257⟩,⟨⟨(R u78 Z478 78),(R Z5540 u103 103),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u32 Z1413 32),Z7293,(R u32 Z1413 32),(R u32 Z1413 32)⟩,(R Z2715 u100 100),Z3589⟩,⟨⟨Z706,(R (R Z5845 u48 48) u112 112),Z706,Z706⟩,⟨Z1706,(R Z7468 u104 104),Z1706,Z1706⟩,(R Z2885 u64 64),Z3835⟩,⟨⟨Z950,Z6933,Z950,Z950⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7672 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4520 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z5251 u48 48) u102 102) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u57 Z1242 57),Z7176,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 (R u117 Z2551 117) 121),Z3331⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5680 u48 48) u102 102) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1485,(R Z7364 u104 104),Z1485,Z1485⟩,(R u117 Z2737 117),Z3642⟩,⟨⟨Z738,(R Z6100 u64 64),Z738,Z738⟩,⟨(R Z1817 u103 103),(R Z7511 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u57 Z2921 57),Z3878⟩,⟨⟨(R u4 Z990 4),Z6983,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z7704 u64 64),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,Z3088,(R (R Z4624 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5297 u48 48) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1314 u30 30),Z7203,(R Z1314 u30 30),(R Z1314 u30 30)⟩,Z2639,Z3417⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5734 u48 48) u103 103) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1561 32),(R Z7417 u104 104),(R u32 Z1561 32),(R u32 Z1561 32)⟩,(R u53 Z2758 53),Z3729⟩,⟨⟨Z757,(R (R Z6566 u30 30) u64 64),Z757,Z757⟩,⟨(R u53 Z1885 53),(R Z7584 u110 110),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2943 121),(R (R Z4096 u48 48) u112 112)⟩,⟨⟨(R u53 Z1043 53),(R Z7018 u110 110),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2230,(R (R Z7754 u30 30) u104 104),Z2230,Z2230⟩,Z3104,Z4692⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R Z5383 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1377 91),(R Z7249 u30 30),(R u91 Z1377 91),(R u91 Z1377 91)⟩,Z2675,Z3489⟩,⟨⟨(R u78 Z635 78),Z5814,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1599,(R Z7443 u64 64),Z1599,Z1599⟩,(R u53 Z2819 53),Z3787⟩,⟨⟨(R Z890 u22 22),(R Z6900 u64 64),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R Z2003 u47 47),(R Z7642 u64 64),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u121 (R u106 Z2980 106) 121),(R Z4267 u102 102)⟩,⟨⟨(R u86 Z1124 86),Z7071,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R (R Z2293 u100 100) u112 112),(R (R Z7784 u47 47) u104 104),(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,Z3206,(R (R Z4972 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5048,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1180,(R Z7127 u64 64),Z1180,Z1180⟩,Z2446,Z3261⟩,⟨⟨Z493,Z5564,Z493,Z493⟩,⟨(R u91 Z1424 91),(R Z7303 u110 110),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u53 Z2721 53),Z3595⟩,⟨⟨Z711,(R (R Z5849 u48 48) u112 112),Z711,Z711⟩,⟨(R Z1738 u42 42),(R Z7474 u104 104),(R Z1738 u42 42),(R Z1738 u42 42)⟩,Z2903,Z3854⟩,⟨⟨(R u91 Z961 91),Z6939,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u121 Z2126 121),(R Z7681 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3052,(R Z4536 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5266 u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 Z1271 121),(R Z7184 u110 110),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2582,Z3351⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5690 u48 48) u102 102) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1498,(R (R Z7387 u64 64) u104 104),Z1498,Z1498⟩,(R u117 Z2741 117),Z3682⟩,⟨⟨Z742,(R Z6232 u64 64),Z742,Z742⟩,⟨(R u4 Z1828 4),(R (R Z7525 u30 30) u104 104),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 Z2928 57),Z3882⟩,⟨⟨(R u68 Z1006 68),(R Z6991 u64 64),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2204,(R (R Z7722 u64 64) u104 104),Z2204,Z2204⟩,Z3092,(R (R Z4661 u48 48) u112 112)⟩⟩,⟨⟨⟨Z301,Z5312,Z301,Z301⟩,⟨Z1335,(R Z7226 u64 64),Z1335,Z1335⟩,Z2659,Z3424⟩,⟨⟨Z599,(R Z5750 u103 103),Z599,Z599⟩,⟨Z1568,Z7425,Z1568,Z1568⟩,(R u117 Z2781 117),Z3737⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z6642 u47 47),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1935,(R (R Z7596 u30 30) u64 64),Z1935,Z1935⟩,(R u57 Z2947 57),Z4116⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R (R Z7026 u64 64) u104 104),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2236,(R (R Z7760 u30 30) u47 47),Z2236,Z2236⟩,(R u57 (R u53 Z3123 53) 57),Z4717⟩⟩,⟨⟨⟨(R u65 Z415 65),Z5392,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1384 91),(R (R Z7256 u30 30) u64 64),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2683,Z3501⟩,⟨⟨(R u78 Z679 78),(R (R Z5820 u48 48) u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1614 32),(R (R Z7449 u30 30) u110 110),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u117 Z2833 117),Z3803⟩,⟨⟨(R u86 Z901 86),(R Z6907 u30 30),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z2042,(R (R Z7648 u30 30) u110 110),Z2042,Z2042⟩,(R u57 Z3000 57),Z4296⟩,⟨⟨Z1137,Z7080,Z1137,Z1137⟩,⟨(R Z2318 u47 47),(R (R Z7795 u47 47) u64 64),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R (R Z3232 u47 47) u64 64),(R (R (R Z4995 u48 48) u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5200,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u32 Z1200 32),(R Z7135 u30 30),(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R (R Z2451 u103 103) u112 112),(R Z3311 u112 112)⟩,⟨⟨Z515,(R (R Z5569 u48 48) u112 112),Z515,Z515⟩,⟨Z1447,(R Z7333 u30 30),Z1447,Z1447⟩,(R u53 Z2725 53),Z3615⟩,⟨⟨Z719,Z5855,Z719,Z719⟩,⟨Z1771,(R (R Z7478 u64 64) u104 104),Z1771,Z1771⟩,(R Z2909 u104 104),Z3861⟩,⟨⟨(R u4 Z976 4),(R Z6945 u64 64),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u106 Z2171 106),(R Z7688 u30 30),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R Z3075 u64 64),Z4592⟩⟩,⟨⟨⟨(R u4 Z153 4),Z5283,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 Z1279 121),Z7190,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2607,Z3357⟩,⟨⟨(R u4 Z566 4),(R Z5696 u102 102),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z7401 u30 30),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,(R u117 Z2747 117),Z3689⟩,⟨⟨Z747,Z6342,Z747,Z747⟩,⟨(R u4 Z1836 4),Z7537,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u121 Z2933 121),Z3886⟩,⟨⟨(R u68 Z1013 68),(R (R Z6998 u30 30) u47 47),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2216,(R (R Z7735 u30 30) u104 104),Z2216,Z2216⟩,Z3096,(R (R Z4668 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z329 u69 69) u72 72) u103 103),Z5338,(R (R (R Z329 u69 69) u72 72) u103 103),(R (R (R Z329 u69 69) u72 72) u103 103)⟩,⟨Z1339,Z7236,Z1339,Z1339⟩,Z2663,Z3446⟩,⟨⟨Z615,(R (R Z5796 u48 48) u112 112),Z615,Z615⟩,⟨(R u91 Z1591 91),(R Z7433 u64 64),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u117 (R u86 Z2788 86) 117),Z3746⟩,⟨⟨(R u1 Z823 1),(R Z6694 u110 110),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1949 u6 6),(R Z7617 u64 64),(R Z1949 u6 6),(R Z1949 u6 6)⟩,(R u57 Z2953 57),(R Z4212 u103 103)⟩,⟨⟨(R u86 (R u70 Z1105 70) 86),(R Z7036 u64 64),(R u86 (R u70 Z1105 70) 86),(R u86 (R u70 Z1105 70) 86)⟩,⟨Z2242,(R (R (R Z7767 u30 30) u47 47) u64 64),Z2242,Z2242⟩,(R u121 (R u117 Z3149 117) 121),Z4732⟩⟩,⟨⟨⟨(R u65 Z430 65),(R (R Z5400 u48 48) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1390 91),(R Z7275 u47 47),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2696,Z3536⟩,⟨⟨(R u78 Z684 78),Z5837,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z7453,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u117 Z2845 117),Z3826⟩,⟨⟨Z917,(R Z6914 u47 47),Z917,Z917⟩,⟨(R Z2056 u48 48),Z7652,(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u57 Z3011 57),(R (R Z4393 u48 48) u112 112)⟩,⟨⟨Z1151,(R Z7085 u30 30),Z1151,Z1151⟩,⟨Z2334,(R (R Z7822 u64 64) u104 104),Z2334,Z2334⟩,(R Z3237 u47 47),(R Z5009 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5206,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1212 86),(R Z7157 u64 64),(R u86 Z1212 86),(R u86 Z1212 86)⟩,(R u57 (R u53 Z2524 53) 57),(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u91 Z538 91),Z5584,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R Z1471 u30 30),Z7351,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u53 Z2731 53),Z3633⟩,⟨⟨Z732,Z5867,Z732,Z732⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z7500 u64 64),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u57 Z2916 57),Z3874⟩,⟨⟨(R u4 Z984 4),(R Z6970 u64 64),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 Z2182 106),(R Z7695 u30 30),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3084,Z4616⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5293 u48 48) u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1303,(R Z7196 u104 104),Z1303,Z1303⟩,Z2613,Z3386⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5725 u48 48) u103 103) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1553,(R Z7405 u104 104),Z1553,Z1553⟩,(R u117 Z2752 117),Z3722⟩,⟨⟨Z751,(R Z6494 u30 30),Z751,Z751⟩,⟨(R u53 Z1874 53),(R Z7566 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2937 121),Z4060⟩,⟨⟨Z1023,(R Z7006 u47 47),Z1023,Z1023⟩,⟨Z2222,(R (R Z7740 u30 30) u64 64),Z2222,Z2222⟩,Z3100,Z4676⟩⟩,⟨⟨⟨(R u4 Z341 4),(R Z5365 u103 103),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1370 91),(R Z7242 u104 104),(R u91 Z1370 91),(R u91 Z1370 91)⟩,Z2668,Z3470⟩,⟨⟨(R u78 Z628 78),(R (R Z5800 u48 48) u112 112),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1595,(R Z7438 u104 104),Z1595,Z1595⟩,(R u53 Z2809 53),Z3778⟩,⟨⟨Z864,Z6884,Z864,Z864⟩,⟨(R Z1998 u47 47),(R Z7637 u104 104),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u121 (R u106 Z2975 106) 121),Z4243⟩,⟨⟨(R u86 Z1117 86),(R Z7043 u30 30),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u106 Z2271 106),(R Z7778 u110 110),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R (R Z3181 u30 30) u64 64),Z4935⟩⟩,⟨⟨⟨(R Z464 u42 42),Z5414,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1394,Z7285,Z1394,Z1394⟩,Z2703,Z3566⟩,⟨⟨(R u78 (R u70 Z692 70) 78),(R (R Z5841 u48 48) u112 112),(R u78 (R u70 Z692 70) 78),(R u78 (R u70 Z692 70) 78)⟩,⟨(R u65 Z1692 65),(R Z7458 u47 47),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2880 u64 64),Z3830⟩,⟨⟨(R Z941 u27 27),(R Z6928 u110 110),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u57 Z2102 57),Z7665,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z3028 121),(R (R (R Z4485 u48 48) u102 102) u112 112)⟩,⟨⟨Z1156,Z7109,Z1156,Z1156⟩,⟨(R Z2345 u110 110),(R (R (R Z7839 u64 64) u104 104) u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3246,(R (R Z5036 u48 48) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20632 ok20632)
