import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s39454 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260709) (lf 90117) (lf 90117)) (node (lf 88859811120682653817520134) (lf 139648580960284) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687899719) (lf 123159664394326) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076773038304280644) (lf 8117288049742616723476) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7379454317793767374980) (lf 3424599) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1433647) (lf 11678236718) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 1022431474555158548) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052578913616040) (lf 10067099670) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 12013707411) (lf 3539327) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 8855274920576303972398) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353681) (lf 1022431477373730878) (lf 132506252353681) (lf 132506252353681)) (node (lf 132506789224625) (lf 11140841510) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 33537319477261) (lf 1144026464464650316) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685107371) (lf 1080987063388209206) (lf 12685107371) (lf 12685107371)) (node (lf 8120901657) (lf 103363488743436) (lf 8120901657) (lf 8120901657)) (node (lf 136905775325369) (lf 118760007204926) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1597575) (lf 3391797) (lf 1597575) (lf 1597575)) (node (lf 3825541157) (lf 112155286749212) (lf 3825541157) (lf 3825541157)) (node (lf 8486430125394151096454) (lf 136354475212896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 101165002326036) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000833945388945089052676) (lf 3490145) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403519221903) (lf 918836589168787514) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 124804636852246) (lf 1695823) (lf 1695823)) (node (lf 1859787) (lf 8560136014899087638560) (lf 1859787) (lf 1859787))) (node (node (lf 98966248267908) (lf 1294469) (lf 98966248267908) (lf 98966248267908)) (node (lf 101716973625493) (lf 9371972905825460846638) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973368853) (lf 1044959922079203408) (lf 5973368853) (lf 5973368853)) (node (lf 2023669) (lf 118759067680816) (lf 2023669) (lf 2023669))) (node (node (lf 12819095695) (lf 14362402902) (lf 12819095695) (lf 12819095695)) (node (lf 12819325087) (lf 8265069188806141919290) (lf 12819325087) (lf 12819325087)) (node (lf 1810635) (lf 666610816484802574) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902398014) (lf 127556503011396) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1613957) (lf 3440955) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 1008919572671741980) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 139654083887216) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243941) (lf 108861583835156) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 113811198828687) (lf 3457387) (lf 113811198828687) (lf 113811198828687)) (node (lf 1369121227842846736) (lf 1144027565653999694) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 936862535504150670) (lf 1022418281489170468) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8523751535) (lf 120957017227296) (lf 8523751535) (lf 8523751535))) (node (node (lf 1677910037) (lf 1026919677798285319) (lf 1677910037) (lf 1677910037)) (node (lf 34638307680279) (lf 8265105214304626065460) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232775721031) (lf 7674485122781442850828) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852564533) (lf 127555697705016) (lf 7852564533) (lf 7852564533))) (node (node (lf 15100813465) (lf 1117019160351539302) (lf 15100813465) (lf 15100813465)) (node (lf 12685090993) (lf 139650460008506) (lf 12685090993) (lf 12685090993)) (node (lf 53332690051161) (lf 8560081961807954444302) (lf 53332690051161) (lf 53332690051161)) (node (lf 3195149) (lf 1044953867785846872) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598057) (lf 3440973) (lf 598057) (lf 598057)) (node (lf 12685025445) (lf 15301640220) (lf 12685025445) (lf 12685025445)) (node (lf 13893198019) (lf 15234859020) (lf 13893198019) (lf 13893198019)) (node (lf 136905372803303) (lf 101165136543766) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5436219409) (lf 3375481) (lf 5436219409) (lf 5436219409)) (node (lf 16174686353) (lf 1144046257351671920) (lf 16174686353) (lf 16174686353)) (node (lf 101553901350691461298454544) (lf 1022435874480783408) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718415) (lf 8560081975002093977638) (lf 17114718415) (lf 17114718415))) (node (node (lf 14563877013) (lf 1105974) (lf 14563877013) (lf 14563877013)) (node (lf 16711622837) (lf 139650057355316) (lf 16711622837) (lf 16711622837)) (node (lf 118211661586583) (lf 6936696424625011425292) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 118759872987196) (lf 7986667575) (lf 7986667575))) (node (node (lf 88255274414891845003001860) (lf 17046683653) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161600707) (lf 136353133035596) (lf 14161600707) (lf 14161600707)) (node (lf 123709890896033) (lf 108861181181966) (lf 123709890896033) (lf 123709890896033)) (lf 3227927)))) (node (node (node (node (lf 155655) (lf 3260711) (lf 155655) (lf 155655)) (node (lf 127005338427555) (lf 963865983540641820) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821732469624815622) (lf 131955757547606) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076771388835266596) (lf 7231862348601457147924) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1155211) (lf 3211609) (lf 1155211) (lf 1155211)) (node (lf 26941189316623) (lf 918833290633904180) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 124804502634516) (lf 114912724033677) (lf 114912724033677)) (node (lf 909411) (lf 7305658338692754096160) (lf 909411) (lf 909411))) (node (node (lf 14161207443) (lf 112159246352412) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 8265060175009817395246) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8855446076609906966672) (lf 15235268670) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085498367919390896) (lf 846773493277622320) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 51129237020685) (lf 13825064965) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548349) (lf 15435874358) (lf 1548349) (lf 1548349)) (node (lf 123709622509721) (lf 7305793435686459179020) (lf 123709622509721) (lf 123709622509721)) (node (lf 136904835801273) (lf 127556100358206) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1335443) (lf 3522869) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 442396) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 9371981942711529554020) (lf 1646665) (lf 1646665)) (node (lf 131407277777095) (lf 7969840197942238478356) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 13758505101) (lf 3391845) (lf 13758505101) (lf 13758505101)) (node (lf 105015105872015) (lf 12483543098) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232104501263) (lf 1022418281220735008) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941613) (lf 104464342564896) (lf 1941613) (lf 1941613))) (node (node (lf 10256777027746147745798) (lf 810743599364210734) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 134702322458773) (lf 9372026949020989390894) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241853509) (lf 118753900347480) (lf 6241853509) (lf 6241853509)) (node (lf 2023651) (lf 103366441533496) (lf 2023651) (lf 2023651))) (node (node (lf 53328528777233) (lf 1117015860944044039) (lf 53328528777233) (lf 53328528777233)) (node (lf 17114325151) (lf 8855401027962940342330) (lf 17114325151) (lf 17114325151)) (node (lf 6510321693) (lf 6124994650483552600078) (lf 6510321693) (lf 6510321693)) (node (lf 140204243271870) (lf 118760544075846) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 581639) (lf 3350935) (lf 581639) (lf 581639)) (node (lf 1532075) (lf 1008923970718318620) (lf 1532075) (lf 1532075)) (node (lf 14564270277) (lf 1022399588180606988) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243881) (lf 118757188632596) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7600842271574581174406) (lf 3408241) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1450159) (lf 1117010365936238678) (lf 1450159) (lf 1450159)) (node (lf 1071970524325265550) (lf 1022413883576811558) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7449927759) (lf 8560081973902582349860) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214797333) (lf 1116991671687872519) (lf 2214797333) (lf 2214797333)) (node (lf 93696104730988573316399126) (lf 8486529193584326639668) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232641470487) (lf 5903624713299868942348) (lf 52232641470487) (lf 52232641470487)) (node (lf 16443547829) (lf 7674728343549600366652) (lf 16443547829) (lf 16443547829))) (node (node (lf 2617548835) (lf 15436144742) (lf 2617548835) (lf 2617548835)) (node (lf 855787295642878112) (lf 113263388508236) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 53332690018337) (lf 101164599672846) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211535) (lf 127558113624156) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1384583) (lf 3490127) (lf 1384583) (lf 1384583)) (node (lf 15906349233) (lf 1117024657037197340) (lf 15906349233) (lf 15906349233)) (node (lf 1663115) (lf 1022431474152505358) (lf 1663115) (lf 1663115)) (node (lf 136904835915945) (lf 7969840199041750106134) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14026940559) (lf 3473785) (lf 14026940559) (lf 14026940559)) (node (lf 3959857203) (lf 6862999539014284247086) (lf 3959857203) (lf 3959857203)) (node (lf 114912858316945) (lf 11812167728) (lf 114912858316945) (lf 114912858316945)) (node (lf 1974385) (lf 101166210285606) (lf 1974385) (lf 1974385))) (node (node (lf 7969822190145161576596) (lf 1026922978548154426) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711622809) (lf 13690830902) (lf 16711622809) (lf 16711622809)) (node (lf 1108004270019068054) (lf 720652912501719052) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17114783975) (lf 1044938474623057980) (lf 17114783975) (lf 17114783975))) (node (node (lf 125906229436579) (lf 95668115193884) (lf 125906229436579) (lf 125906229436579)) (node (lf 6778593349) (lf 8855446074954330406990) (lf 6778593349) (lf 6778593349)) (node (lf 123709823844512) (lf 120955809267726) (lf 123709823844512) (lf 123709823844512)) (lf 3375389)))) (node (node (node (node (lf 286739) (lf 3457327) (lf 286739) (lf 286739)) (node (lf 1035923583082487942) (lf 98959670804508) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 118211393167559) (lf 8486529217773582450784) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108474179749) (lf 8117315071340380995604) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11476787339) (lf 3162463) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 102265185058870) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121509793800333) (lf 1022408384944848918) (lf 121509793800333) (lf 121509793800333)) (node (lf 109412288176133264657432618) (lf 7674638256163890004000) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1946361877) (lf 229381) (lf 1946361877) (lf 1946361877)) (node (lf 103916265447603) (lf 113261375242286) (lf 103916265447603) (lf 103916265447603)) (node (lf 712787) (lf 15235317828) (lf 712787) (lf 712787)) (node (lf 958547) (lf 7674728336952530599984) (lf 958547) (lf 958547))) (node (node (lf 10478164998020239958028) (lf 1008923970718318599) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685107381) (lf 16643981366) (lf 12685107381) (lf 12685107381)) (node (lf 136904298930329) (lf 118756651761676) (lf 136904298930329) (lf 136904298930329)) (node (lf 9187586568371679461560) (lf 7969930296323065118788) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1089541) (lf 3522871) (lf 1089541) (lf 1089541)) (node (lf 15637749927) (lf 12482723868) (lf 15637749927) (lf 15637749927)) (node (lf 7047028807) (lf 9372063007504822370404) (lf 7047028807) (lf 7047028807)) (node (lf 128108608413863) (lf 103364025614356) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9961593089371192508422) (lf 3539301) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8781505959783715651750) (lf 1117004868378099788) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858300615) (lf 1022431475360464928) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175177957) (lf 7674737335355692335136) (lf 16175177957) (lf 16175177957))) (node (node (lf 118208171548823) (lf 1116988374025961518) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002839869819446395028) (lf 837768490630168628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6241689621) (lf 15235481688) (lf 6241689621) (lf 6241689621)) (node (lf 1859763) (lf 107764488110136) (lf 1859763) (lf 1859763))) (node (node (lf 1297089471455658000) (lf 1035953267547095140) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 140200551768223) (lf 123157785346106) (lf 140200551768223) (lf 140200551768223)) (node (lf 15034196172) (lf 7674566188674247294990) (lf 15034196172) (lf 15034196172)) (node (lf 3514795) (lf 972891875030270032) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 3227973) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 1026943867054456860) (lf 12550758563) (lf 12550758563)) (node (lf 15638143177) (lf 1022418279878557708) (lf 15638143177) (lf 15638143177)) (node (lf 66527500738601) (lf 127553281785876) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2214731791) (lf 3506545) (lf 2214731791) (lf 2214731791)) (node (lf 132503030849705) (lf 1144037461258649696) (lf 132503030849705) (lf 132503030849705)) (node (lf 62128917192783) (lf 1022425978204897318) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449731119) (lf 103365099356196) (lf 7449731119) (lf 7449731119))) (node (node (lf 5972959257) (lf 1144013269854748677) (lf 5972959257) (lf 5972959257)) (node (lf 66524279136297) (lf 9371972909123995729972) (lf 66524279136297) (lf 66524279136297)) (node (lf 103367511432038939215151174) (lf 7231790286609372577804) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147495) (lf 7674737350748855124028) (lf 8121147495) (lf 8121147495))) (node (node (lf 11476983971) (lf 16107217008) (lf 11476983971) (lf 11476983971)) (node (lf 104465954111648) (lf 123158993305676) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332555735073) (lf 103363622961166) (lf 53332555735073) (lf 53332555735073)) (lf 3326223))) (node (node (node (lf 1384581) (lf 3260753) (lf 1384581) (lf 1384581)) (node (lf 15906152589) (lf 1144050653250650140) (lf 15906152589) (lf 15906152589)) (node (lf 51132727140365) (lf 1022405086275698708) (lf 51132727140365) (lf 51132727140365)) (node (lf 136904835899561) (lf 104463671476246) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11879587985) (lf 3219847) (lf 11879587985) (lf 11879587985)) (node (lf 12148170899) (lf 963865983540707374) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573265) (lf 12348842040) (lf 123709085573265) (lf 123709085573265)) (node (lf 111225344864161882050265136) (lf 855775194974240806) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1302667) (lf 12483338298) (lf 1302667) (lf 1302667)) (node (lf 33539064487979) (lf 1035941170838618166) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777753) (lf 91268860657676) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 107764890763326) (lf 2039929) (lf 2039929))) (node (node (lf 15369412773) (lf 113260301500444) (lf 15369412773) (lf 15369412773)) (node (lf 125907840344261) (lf 9150621001731984375886) (lf 125907840344261) (lf 125907840344261)) (node (lf 827491) (lf 6789077440436839301140) (lf 827491) (lf 827491)) (lf 3522845)))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 1335429) (lf 1335429)) (node (lf 3288670247) (lf 1116991671687872540) (lf 3288670247) (lf 3288670247)) (node (lf 127007486173379) (lf 126458870415456) (lf 127007486173379) (lf 127007486173379)) (node (lf 8707908163813707907236) (lf 8560081965106489327636) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1155085) (lf 3342687) (lf 1155085) (lf 1155085)) (node (lf 105015240155303) (lf 126454441230390) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707800064226900869260) (lf 1022425977131155478) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941675) (lf 101165807632416) (lf 1941675) (lf 1941675))) (node (node (lf 810731505810817156) (lf 98966650789940) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 99517816152213) (lf 8855446057362144362542) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728707) (lf 15235334214) (lf 1728707) (lf 1728707)) (node (lf 974899) (lf 108863462883376) (lf 974899) (lf 974899))) (node (node (lf 12819112095) (lf 1035945571099918422) (lf 12819112095) (lf 12819112095)) (node (lf 69823216705591) (lf 8265060181606887161914) (lf 69823216705591) (lf 69823216705591)) (node (lf 1117012018962432152) (lf 127552744914956) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1007675) (lf 8560262135479863541828) (lf 1007675) (lf 1007675)))) (node (node (node (lf 565253) (lf 3277113) (lf 565253) (lf 565253)) (node (lf 12416589993) (lf 1080976068271767580) (lf 12416589993) (lf 12416589993)) (node (lf 5973352521) (lf 136354877866086) (lf 5973352521) (lf 5973352521)) (node (lf 8781695141208057757862) (lf 104463537258516) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 96217938927759) (lf 3457383) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959233624260750) (lf 1008919576832639054) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405666967695) (lf 1044959918857977888) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941733) (lf 114359947362336) (lf 1941733) (lf 1941733))) (node (node (lf 963853893275631750) (lf 11678048302) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638441930791) (lf 102266661453876) (lf 34638441930791) (lf 34638441930791)) (node (lf 12544308436063285182484) (lf 1859678) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 8121131109) (lf 972878680890736696) (lf 8121131109) (lf 8121131109))) (node (node (lf 123705863954585) (lf 15301910628) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819341473) (lf 131953878499386) (lf 12819341473) (lf 12819341473)) (node (lf 69825364418639) (lf 90169483231246) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227913) (lf 120960238452816) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598023) (lf 3260743) (lf 598023) (lf 598023)) (node (lf 11879669901) (lf 1144037459110920220) (lf 11879669901) (lf 11879669901)) (node (lf 13893214411) (lf 1022438071088152588) (lf 13893214411) (lf 13893214411)) (node (lf 108807751456828358694338600) (lf 7674593214670058078230) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3288473613) (lf 3473779) (lf 3288473613) (lf 3288473613)) (node (lf 1450153) (lf 1080990365010231398) (lf 1450153) (lf 1450153)) (node (lf 62128917192777) (lf 1022418282294476848) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194287) (lf 118758262374436) (lf 16175194287) (lf 16175194287))) (node (node (lf 12416393367) (lf 136347495350279) (lf 12416393367) (lf 12416393367)) (node (lf 11511308765289750265880) (lf 9371981916323250487348) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 119311441748119) (lf 666609716973174796) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800663) (lf 936852082894962748) (lf 8523800663) (lf 8523800663))) (node (node (lf 1351717) (lf 16644087928) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 9150621000632472748108) (lf 13356277955) (lf 13356277955)) (node (lf 12986944728738600452128) (lf 7305793436785970806798) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3277077))) (node (node (node (lf 1646737) (lf 3424597) (lf 1646737) (lf 1646737)) (node (lf 1062946280492531852) (lf 837765198806204462) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 100344827939109294114947084) (lf 1022418280415428628) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579048063144) (lf 972859989193064470) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 11677384750) (lf 1482805) (lf 1482805)) (node (lf 132506252353741) (lf 1044959920737026108) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074449) (lf 114360350015526) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 102265185779850) (lf 13690830853) (lf 102265185779850) (lf 102265185779850)) (node (lf 11585104750433446281258) (lf 1008923970718318646) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 66526963769431) (lf 101164465455116) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466033208) (lf 936853182406590526) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 30239724199971) (lf 126454441230364) (lf 30239724199971) (lf 30239724199971)) (node (lf 1026932878448541828) (lf 9372026966613175435342) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859779) (lf 6936696429023057936404) (lf 1859779) (lf 1859779)) (lf 3277089))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 155653) (lf 155653)) (node (lf 96218610196643) (lf 810743593928343580) (lf 96218610196643) (lf 96218610196643)) (node (lf 56630687948871) (lf 8486529212276024311894) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280612) (lf 720657310548230164) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1138699) (lf 3473751) (lf 1138699) (lf 1138699)) (node (lf 26941189349415) (lf 1144009973467955246) (lf 26941189349415) (lf 26941189349415)) (node (lf 121509793849485) (lf 972858890016981012) (lf 121509793849485) (lf 121509793849485)) (node (lf 909421) (lf 127553416003606) (lf 909421) (lf 909421))) (node (node (lf 14161191059) (lf 1105925) (lf 14161191059) (lf 14161191059)) (node (lf 33538661720085) (lf 9150422825756193669166) (lf 33538661720085) (lf 33538661720085)) (node (lf 8855446076609906966728) (lf 104460249186366) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085498367919587536) (lf 127554489745446) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 51129505521677) (lf 963883579015348302) (lf 51129505521677) (lf 51129505521677)) (node (lf 12819325107) (lf 15033172022) (lf 12819325107) (lf 12819325107)) (node (lf 103972048137830297584074776) (lf 8117423153333391573004) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905641238745) (lf 990896377935134782) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1204363) (lf 3424565) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 123151745204252) (lf 7046766629) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 139653010145376) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798918) (lf 7010609506107596963860) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9887797105876965343236) (lf 3514795) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015105904807) (lf 927843788423544890) (lf 105015105904807) (lf 105015105904807)) (node (lf 52232238784583) (lf 15234940950) (lf 52232238784583) (lf 52232238784583)) (node (lf 1859755) (lf 103364830920736) (lf 1859755) (lf 1859755))) (node (node (lf 1237015) (lf 1294343) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 126455514972206) (lf 134702591025317) (lf 134702591025317)) (node (lf 6241804357) (lf 13959454800) (lf 6241804357) (lf 6241804357)) (node (lf 2007267) (lf 120958090969136) (lf 2007267) (lf 2007267))) (node (node (lf 855771900802154638) (lf 1144031962157006934) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 17114325179) (lf 8855364999165921312826) (lf 17114325179) (lf 17114325179)) (node (lf 14765670602) (lf 8559955861018387841038) (lf 14765670602) (lf 14765670602)) (node (lf 14093884496544365527102) (lf 114362497499206) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 122887) (lf 3473723) (lf 122887) (lf 122887)) (node (lf 3959808043) (lf 1026933971449659420) (lf 3959808043) (lf 3959808043)) (node (lf 14564270279) (lf 139654620758136) (lf 14564270279) (lf 14564270279)) (node (lf 66527500755045) (lf 936830092662407188) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 6420178585566483398790) (lf 3506539) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11216124826914795094032) (lf 1008923974879150166) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8781587041621250719886) (lf 1022420480512458788) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584211023) (lf 10738188320) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214797335) (lf 1035926879268028468) (lf 2214797335) (lf 2214797335)) (node (lf 34638307581975) (lf 9150548929844295155764) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775720983) (lf 7969633027961332547596) (lf 52232775720983) (lf 52232775720983)) (node (lf 958517) (lf 7305766440476973973564) (lf 958517) (lf 958517))) (node (node (lf 15100813457) (lf 15435874309) (lf 15100813457) (lf 15100813457)) (node (lf 12685090977) (lf 8412643151291691417676) (lf 12685090977) (lf 12685090977)) (node (lf 53332690051153) (lf 96766553096206) (lf 53332690051153) (lf 53332690051153)) (node (lf 3244301) (lf 14496284760) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79791760605869320014184452) (lf 3457357) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879620749) (lf 1080990361923141660) (lf 11879620749) (lf 11879620749)) (node (lf 1695947) (lf 1022405085873045518) (lf 1695947) (lf 1695947)) (node (lf 132506789404873) (lf 7010609507207108591638) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731956877) (lf 3408249) (lf 9731956877) (lf 9731956877)) (node (lf 16174686377) (lf 16644292728) (lf 16174686377) (lf 16174686377)) (node (lf 114912858317001) (lf 1022438073504071728) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718383) (lf 96768163708966) (lf 17114718383) (lf 17114718383))) (node (node (lf 12416458905) (lf 139646903238710) (lf 12416458905) (lf 12416458905)) (node (lf 136901614280873) (lf 1008908577555300406) (lf 136901614280873) (lf 136901614280873)) (node (lf 135804116066455) (lf 7010483400919983849484) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114800375) (lf 990895278423507004) (lf 17114800375) (lf 17114800375))) (node (node (lf 11342749859) (lf 17046741118) (lf 11342749859) (lf 11342749859)) (node (lf 8338874188302428700867) (lf 139651667968076) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709622460577) (lf 114358739402766) (lf 123709622460577) (lf 123709622460577)) (lf 3277079)))) (node (node (node (node (lf 155659) (lf 3309863) (lf 155659) (lf 155659)) (node (lf 783718705347707014) (lf 1008901980485435420) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 98531217821735768226848774) (lf 136353804124246) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130307766132933) (lf 8117306064141126238228) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 11476770955) (lf 3227993) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994319) (lf 1116991674238566452) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306960662733) (lf 9932922900) (lf 130306960662733) (lf 130306960662733)) (node (lf 909355) (lf 8117315077937450762272) (lf 909355) (lf 909355))) (node (node (lf 1466515) (lf 117656804573212) (lf 1466515) (lf 1466515)) (node (lf 93091568025198314593337364) (lf 112161863598126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8855446076609906933904) (lf 1022431477776384068) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1085498367650955440) (lf 103365904662576) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 51131384569877) (lf 13825515598) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064504349) (lf 1144040757645852726) (lf 33539064504349) (lf 33539064504349)) (node (lf 136903762043081) (lf 107761535320076) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121531563521933528) (lf 7674737355146901635140) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1597587) (lf 3408183) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 139646432886812) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 131956697071716) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777063) (lf 8117414150532183326740) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 918813498284261508) (lf 3424613) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131404458746023) (lf 1144016570537721914) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929465414) (lf 1022420480244023328) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194661) (lf 7305793446681575456800) (lf 7584194661) (lf 7584194661))) (node (node (lf 84023517546404981246148614) (lf 95666571755566) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 6936804533563976614036) (lf 136351119769646) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6241853461) (lf 124809066037336) (lf 6241853461) (lf 6241853461)) (node (lf 2023635) (lf 7231979461982978293816) (lf 2023635) (lf 2023635))) (node (node (lf 1297054836503805968) (lf 15033475168) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 105015911243935) (lf 117660227125306) (lf 105015911243935) (lf 105015911243935)) (node (lf 53332555702301) (lf 7305586271203111387150) (lf 53332555702301) (lf 53332555702301)) (node (lf 17114775742) (lf 120959567364166) (lf 17114775742) (lf 17114775742)))) (node (node (node (lf 1171591) (lf 3547567) (lf 1171591) (lf 1171591)) (node (lf 1400971) (lf 1080981565829988380) (lf 1400971) (lf 1400971)) (node (lf 15638012101) (lf 1022405085738827788) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642341) (lf 8560280123490093989908) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7600842271574514024582) (lf 3441009) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879702673) (lf 14362591318) (lf 11879702673) (lf 11879702673)) (node (lf 1712209) (lf 1022418281623388198) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 96768029491236) (lf 7449927727) (lf 7449927727))) (node (node (lf 3825410069) (lf 12080021509) (lf 3825410069) (lf 3825410069)) (node (lf 1515577) (lf 8855464075059188760628) (lf 1515577) (lf 1515577)) (node (lf 47834326425623) (lf 6051198665889813790732) (lf 47834326425623) (lf 47834326425623)) (node (lf 136355885383860) (lf 7969876248729490063420) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 11208532131) (lf 1144040758115811430) (lf 11208532131) (lf 11208532131)) (node (lf 104466222612656) (lf 9371873843126332932172) (lf 104466222612656) (lf 104466222612656)) (node (lf 53332689952801) (lf 7010609502809062080526) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244303) (lf 15570108510) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646727) (lf 3178833) (lf 1646727) (lf 1646727)) (node (lf 15906250893) (lf 16107044892) (lf 15906250893) (lf 15906250893)) (node (lf 1679437) (lf 1022435872199081998) (lf 1679437) (lf 1679437)) (node (lf 136905372803301) (lf 846759199626461206) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10805715085) (lf 3506553) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 98967723868206) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573321) (lf 1022420481854636088) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129454063665) (lf 7305757421183091310630) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12550660243) (lf 1116994971095728186) (lf 12550660243) (lf 12550660243)) (node (lf 1116994424494424216) (lf 1144026463994478646) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9076770979996205891734) (lf 87970325725196) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783959) (lf 12617236540) (lf 17114783959) (lf 17114783959))) (node (node (lf 12148088997) (lf 98966650126364) (lf 12148088997) (lf 12148088997)) (node (lf 6778626117) (lf 123159127523406) (lf 6778626117) (lf 6778626117)) (node (lf 123709823778976) (lf 9530228750) (lf 123709823778976) (lf 123709823778976)) (lf 3440925)))) (node (node (node (node (lf 548883) (lf 3522863) (lf 548883) (lf 548883)) (node (lf 1035923583015338118) (lf 837768490630152220) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127007486189767) (lf 8855464099248444571744) (lf 127007486189767) (lf 127007486189767)) (node (lf 134705543946405) (lf 747678908312502292) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 13624270987) (lf 3244383) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 112160789856310) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306960629901) (lf 1022413882503069718) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958125) (lf 96767761055776) (lf 1958125) (lf 1958125))) (node (node (lf 3556974613) (lf 1089564) (lf 3556974613) (lf 3556974613)) (node (lf 101716973740197) (lf 9371873826633658515502) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761491) (lf 1022435875957178438) (lf 1761491) (lf 1761491)) (node (lf 958515) (lf 8560172052492199690288) (lf 958515) (lf 958515))) (node (node (lf 10478164998020038557708) (lf 1008923973335646294) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1548469) (lf 1144050653250650166) (lf 1548469) (lf 1548469)) (node (lf 1117015867454570696) (lf 990868890144440332) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1121531562716496056) (lf 936856480941473860) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 106501) (lf 3178809) (lf 106501) (lf 106501)) (node (lf 11879653541) (lf 1144016568389681180) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 139653278580836) (lf 5436416069) (lf 5436416069)) (node (lf 135805189808295) (lf 7231979442191768993812) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9961593105863934074886) (lf 3359079) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8781442908838841073806) (lf 13691502668) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858300559) (lf 1022435873407041568) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177933) (lf 8560181050895361425440) (lf 16175177933) (lf 16175177933))) (node (node (lf 118208171532435) (lf 1116988373152940039) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857884217955877012) (lf 927840484519755828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308438262711205956) (lf 14764761180) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 1728691) (lf 891813887597920312) (lf 1728691) (lf 1728691))) (node (node (lf 1297089471455625232) (lf 1117018060839911524) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1144019321196232862) (lf 9371954898024021098554) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 53332690001999) (lf 7969714093854136991758) (lf 53332690001999) (lf 53332690001999)) (node (lf 3547567) (lf 8560262142076933308496) (lf 3547567) (lf 3547567)))) (node (node (node (lf 139271) (lf 3293509) (lf 139271) (lf 139271)) (node (lf 12550758539) (lf 1035951066443415580) (lf 12550758539) (lf 12550758539)) (node (lf 1663051) (lf 1022420478901846028) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 6789122477532624715798) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3288473615) (lf 3359091) (lf 3288473615) (lf 3288473615)) (node (lf 11879702673) (lf 1035953269224816740) (lf 11879702673) (lf 11879702673)) (node (lf 62127843434513) (lf 1022431475763118118) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194343) (lf 104464611000356) (lf 16175194343) (lf 16175194343))) (node (node (lf 5973155865) (lf 1144013270325116980) (lf 5973155865) (lf 5973155865)) (node (lf 11511025036863824265240) (lf 8855473082258443518004) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103367511432038939215151126) (lf 7305577262904345001996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147479) (lf 7969885255928744820796) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013854883) (lf 16107044871) (lf 12013854883) (lf 12013854883)) (node (lf 103366442483872) (lf 8486529206778466173004) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332287299617) (lf 855762000834707470) (lf 53332287299617) (lf 53332287299617)) (lf 3178773))) (node (node (node (lf 1646725) (lf 3342673) (lf 1646725) (lf 1646725)) (node (lf 15906349197) (lf 17046683676) (lf 15906349197) (lf 15906349197)) (node (lf 51132458639373) (lf 1022407285298987028) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905372803273) (lf 107762206408726) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14027071633) (lf 3416479) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 1008901980485500974) (lf 12550824099) (lf 12550824099)) (node (lf 132505178595473) (lf 15235219512) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510795824) (lf 104464745218086) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1532063) (lf 12482723847) (lf 1532063) (lf 1532063)) (node (lf 94905178124558541550665770) (lf 1080977167783411766) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510288983) (lf 7674638245168773726220) (lf 6510288983) (lf 6510288983)) (node (lf 66527500640313) (lf 891817186132803646) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8412526037914533249156) (lf 117658348077084) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 918844288368394372) (lf 126457662455886) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 843875) (lf 675621314274443284) (lf 843875) (lf 843875)) (lf 3178785)))) (node (node (node (node (lf 1138823) (lf 3260721) (lf 1138823) (lf 1138823)) (node (lf 3825541159) (lf 12080021532) (lf 3825541159) (lf 3825541159)) (node (lf 127008023044291) (lf 9371981940512506298464) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003056068993060733092) (lf 96766955749396) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 42333143932939) (lf 3375457) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318524477583) (lf 131951999451190) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132620) (lf 1022431474689376278) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958115) (lf 7010609512704666730528) (lf 1958115) (lf 1958115))) (node (node (lf 83572884127876) (lf 113260301967438) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916265447589) (lf 123156980039726) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728659) (lf 1022435876628267088) (lf 1728659) (lf 1728659)) (node (lf 811059) (lf 8560226095687728234544) (lf 811059) (lf 811059))) (node (node (lf 105014166282391) (lf 1117010363385823239) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216705583) (lf 112162668904506) (lf 69823216705583) (lf 69823216705583)) (node (lf 9150593986187843141784) (lf 5903624714399380570126) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2089087) (lf 118760409858116) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1155205) (lf 3309881) (lf 1155205) (lf 1155205)) (node (lf 15637815465) (lf 1117004865827602460) (lf 15637815465) (lf 15637815465)) (node (lf 7047094345) (lf 9372063008604333998182) (lf 7047094345) (lf 7047094345)) (node (lf 9076843046387410583718) (lf 8117450179329202356244) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 113810124972175) (lf 3539303) (lf 113810124972175) (lf 113810124972175)) (node (lf 1450033) (lf 1080977170870698062) (lf 1450033) (lf 1450033)) (node (lf 113813078204559) (lf 15235022880) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941709) (lf 118757993938976) (lf 1941709) (lf 1941709))) (node (node (lf 963857191877664902) (lf 1144009971790233646) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 34638441930775) (lf 9371783757939645825076) (lf 34638441930775) (lf 34638441930775)) (node (lf 12544308438262308438036) (lf 15571116136) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 991349) (lf 118759604551736) (lf 991349) (lf 991349))) (node (node (lf 10805829777) (lf 15301927012) (lf 10805829777) (lf 10805829777)) (node (lf 12819308721) (lf 9372026955618059157562) (lf 12819308721) (lf 12819308721)) (node (lf 1576312652513853518) (lf 8560036925811680657422) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3260681) (lf 13959413840) (lf 3260681) (lf 3260681)))) (node (node (node (lf 204817) (lf 3293511) (lf 204817) (lf 204817)) (node (lf 12684976293) (lf 1035953265466703900) (lf 12684976293) (lf 12684976293)) (node (lf 13758980291) (lf 124803965763596) (lf 13758980291) (lf 13758980291)) (node (lf 132506789404901) (lf 91269531746326) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5435957261) (lf 3506547) (lf 5435957261) (lf 5435957261)) (node (lf 16174686377) (lf 1117019162029260902) (lf 16174686377) (lf 16174686377)) (node (lf 62128917192721) (lf 1022420481317765168) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718439) (lf 11006623780) (lf 17114718439) (lf 17114718439))) (node (node (lf 14563877015) (lf 442373) (lf 14563877015) (lf 14563877015)) (node (lf 11511308765289616048152) (lf 9150666023434607001652) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804250415303) (lf 81373255860236) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800631) (lf 114361826410556) (lf 8523800631) (lf 8523800631))) (node (node (lf 55528894308389) (lf 16644104312) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624713411) (lf 126457528238156) (lf 13624713411) (lf 13624713411)) (node (lf 12986944727638820388896) (lf 7674728318260832927758) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3293461))) (node (node (node (lf 1384601) (lf 3473749) (lf 1384601) (lf 1384601)) (node (lf 1062952877965000844) (lf 1008901984646594606) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 100344827939109294114897932) (lf 846758100450377748) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8855486620552901755048) (lf 8560262110191096102934) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (node (lf 33538661834773) (lf 1144009971319881774) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709085556881) (lf 12617277500) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507191877809) (lf 8117540261217354580006) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 18143888187405) (lf 13691297868) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104751532957909034) (lf 1117010363385823286) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510288969) (lf 7010609501709550452748) (lf 6510288969) (lf 6510288969)) (node (lf 113643491687329514818043960) (lf 114361960628286) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 56628540203047) (lf 131951999451164) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026932878649892996) (lf 136353267253326) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859747) (lf 7010483405318030360596) (lf 1859747) (lf 1859747)) (lf 3326241))))) (node (node (node (node (node (lf 548869) (lf 3162407) (lf 548869) (lf 548869)) (node (lf 127004935774371) (lf 95661135872028) (lf 127004935774371) (lf 127004935774371)) (node (lf 98530627489893313900199942) (lf 125358687682646) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598382910851810972958756) (lf 8560009907512451268628) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 1006739467) (lf 3490135) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349391) (lf 98966650142772) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510062301381) (lf 1022438071625023508) (lf 121510062301381) (lf 121510062301381)) (node (lf 893003) (lf 90170691190816) (lf 893003) (lf 893003))) (node (node (lf 1237139) (lf 1089543) (lf 1237139) (lf 1237139)) (node (lf 64325524299797) (lf 102266258800686) (lf 64325524299797) (lf 64325524299797)) (node (lf 8265082710607389065360) (lf 1044959920871243838) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1085498367919587504) (lf 8560118009296671146032) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 51131384602653) (lf 1008919575289135182) (lf 51131384602653) (lf 51131384602653)) (node (lf 12819325099) (lf 1144037459110920246) (lf 12819325099) (lf 12819325099)) (node (lf 123709622509769) (lf 855760901323079692) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641238713) (lf 120959030493246) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1335435) (lf 3473717) (lf 1335435) (lf 1335435)) (node (lf 3825606697) (lf 131948911968284) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489772093574) (lf 9150621013826612281444) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798886) (lf 7231970434992514236436) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9887797112474236461060) (lf 3539297) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 96218744414351) (lf 963872585442574394) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523106831) (lf 1022408385615937568) (lf 44535523106831) (lf 44535523106831)) (node (lf 1663147) (lf 8117423164328507850784) (lf 1663147) (lf 1663147))) (node (node (lf 47832447000599) (lf 1294471) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702591025301) (lf 9371981913024715604014) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241804309) (lf 15235416144) (lf 6241804309) (lf 6241804309)) (node (lf 2007251) (lf 11811930160) (lf 2007251) (lf 2007251))) (node (node (lf 1318945) (lf 1026943867054456839) (lf 1318945) (lf 1318945)) (node (lf 12819226783) (lf 113262180548666) (lf 12819226783) (lf 12819226783)) (node (lf 1810525) (lf 81373390077966) (lf 1810525) (lf 1810525)) (node (lf 115457101795695841518534718) (lf 972886377472131142) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 188423) (lf 3506491) (lf 188423) (lf 188423)) (node (lf 1433771) (lf 1080977167783411740) (lf 1433771) (lf 1433771)) (node (lf 15638012103) (lf 1022395190134030348) (lf 15638012103) (lf 15638012103)) (node (lf 57731273498697) (lf 114359142055956) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7600770206283894702214) (lf 3285391) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1369155862660448272) (lf 1026938373388664918) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1071971074416656526) (lf 1022431475628900388) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7584210991) (lf 127554087092256) (lf 7584210991) (lf 7584210991))) (node (node (lf 3825410071) (lf 1080962875541815348) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730989123407855654) (lf 117659824472116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 78074720927756) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114405) (lf 855787289602146364) (lf 16712114405) (lf 16712114405))) (node (node (lf 1008894837821472912) (lf 15436128358) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12685025441) (lf 8486430127586663841868) (lf 12685025441) (lf 12685025441)) (node (lf 53332690051105) (lf 7674674275065304383502) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260685) (lf 127557845188696) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1187975) (lf 3490125) (lf 1187975) (lf 1187975)) (node (lf 15906250917) (lf 1117019159478976540) (lf 15906250917) (lf 15906250917)) (node (lf 13893197963) (lf 1022413881966198798) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404841) (lf 7305757412386998288406) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10805715087) (lf 3424633) (lf 10805715087) (lf 10805715087)) (node (lf 16174686353) (lf 1144050655398183032) (lf 16174686353) (lf 16174686353)) (node (lf 123709085573325) (lf 11811971120) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040714415) (lf 7674674288259443916838) (lf 16040714415) (lf 16040714415))) (node (node (lf 14563942553) (lf 139647037456438) (lf 14563942553) (lf 14563942553)) (node (lf 136901614280857) (lf 1116994970222805046) (lf 136901614280857) (lf 136901614280857)) (node (lf 1108004270019068102) (lf 7674566187574735667212) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16712130791) (lf 8560280145480326545468) (lf 16712130791) (lf 16712130791))) (node (node (lf 12148056227) (lf 17046683655) (lf 12148056227) (lf 12148056227)) (node (lf 1613893) (lf 9150548944137946316878) (lf 1613893) (lf 1613893)) (node (lf 123709823844560) (lf 972855591146553358) (lf 123709823844560) (lf 123709823844560)) (lf 3293463)))) (node (node (node (node (lf 286731) (lf 3408175) (lf 286731) (lf 286731)) (node (lf 8486285992611741450374) (lf 11677319196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 113812943986883) (lf 9372062999808240975958) (lf 113812943986883) (lf 113812943986883)) (node (lf 134705812644037) (lf 90169885884436) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 13624254603) (lf 3277145) (lf 13624254603) (lf 13624254603)) (node (lf 34637770711055) (lf 12080889908) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510062301325) (lf 15234924564) (lf 121510062301325) (lf 121510062301325)) (node (lf 811051) (lf 8560036935707285307424) (lf 811051) (lf 811051))) (node (node (lf 1728659) (lf 125353386082332) (lf 1728659) (lf 1728659)) (node (lf 93091568007182266614972436) (lf 8265069182209072152622) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8855446076609772716176) (lf 1044959921273897028) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085497268139327664) (lf 855780692532379696) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 51131384569869) (lf 13825531982) (lf 51131384569869) (lf 51131384569869)) (node (lf 12685107381) (lf 16107044918) (lf 12685107381) (lf 12685107381)) (node (lf 136903762043033) (lf 108861046964236) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121531563521933496) (lf 891820484667686980) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1597603) (lf 3424567) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 918836583665713180) (lf 11879653543) (lf 11879653543)) (node (lf 5436416071) (lf 9372026978707803340900) (lf 5436416071) (lf 5436416071)) (node (lf 135805324288199) (lf 846758100114833428) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1171471) (lf 3457381) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 963882481047224396) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364581849158054887438) (lf 1022421579755667488) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584194637) (lf 8560172043696106668064) (lf 7584194637) (lf 7584194637))) (node (node (lf 10256777044238889312262) (lf 963865986829303854) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9002857885867424759972) (lf 9372062977818008420398) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973254165) (lf 1044959922616074328) (lf 5973254165) (lf 5973254165)) (node (lf 2023603) (lf 7674701319752812838968) (lf 2023603) (lf 2023603))) (node (node (lf 10625756950164750401552) (lf 15033491552) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 140200551866543) (lf 9371909862027747311674) (lf 140200551866543) (lf 140200551866543)) (node (lf 6241755165) (lf 82472901722126) (lf 6241755165) (lf 6241755165)) (node (lf 17114710206) (lf 13288325190) (lf 17114710206) (lf 17114710206)))) (node (node (node (lf 1237127) (lf 3178821) (lf 1237127) (lf 1237127)) (node (lf 11745452195) (lf 14362001436) (lf 11745452195) (lf 11745452195)) (node (lf 14564335817) (lf 1022407284762116108) (lf 14564335817) (lf 14564335817)) (node (lf 62129454227497) (lf 120956211920916) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1187857) (lf 3457393) (lf 1187857) (lf 1187857)) (node (lf 16174686383) (lf 1080987066475348064) (lf 16174686383) (lf 16174686383)) (node (lf 53331750412365) (lf 1022420480646676518) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735119) (lf 8560118002699601379364) (lf 8523735119) (lf 8523735119))) (node (node (lf 5972893717) (lf 12080685108) (lf 5972893717) (lf 5972893717)) (node (lf 31339772813353) (lf 9150611980239078457396) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232641372183) (lf 6936642381429482881036) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023543) (lf 8117450201319434911804) (lf 2023543) (lf 2023543))) (node (node (lf 11476967587) (lf 1144040758250029158) (lf 11476967587) (lf 11476967587)) (node (lf 104466222612640) (lf 8486466156383682871372) (lf 104466222612640) (lf 104466222612640)) (node (lf 53332555800657) (lf 7674692289463813898254) (lf 53332555800657) (lf 53332555800657)) (lf 3260687))) (node (node (node (lf 1187973) (lf 3211601) (lf 1187973) (lf 1187973)) (node (lf 12684927117) (lf 1144046255204073500) (lf 12684927117) (lf 12684927117)) (node (lf 51132727140421) (lf 1044959917650018318) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789388489) (lf 103364159832086) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11879456909) (lf 3539321) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 9371756733043346669614) (lf 12550840499) (lf 12550840499)) (node (lf 132505178595529) (lf 1022421581366280248) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510992464) (lf 103365233573926) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1302675) (lf 1116994970222804999) (lf 1302675) (lf 1302675)) (node (lf 1531963) (lf 963883575726948406) (lf 1531963) (lf 1531963)) (node (lf 1108004270018969750) (lf 6936714439023520940044) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16577781975) (lf 127555966140476) (lf 16577781975) (lf 16577781975))) (node (node (lf 15369314469) (lf 10603642908) (lf 15369314469) (lf 15369314469)) (node (lf 97926681079912863791333380) (lf 9371954909019137376334) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709555343520) (lf 127552879132686) (lf 123709555343520) (lf 123709555343520)) (lf 3473693)))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 1008905279020367900) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 125359358771296) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041039229124) (lf 91269397528596) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1400971) (lf 3277151) (lf 1400971) (lf 1400971)) (node (lf 97318524510375) (lf 113260301500470) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132676) (lf 1022418280549646358) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941731) (lf 7969822190140798730272) (lf 1941731) (lf 1941731))) (node (node (lf 3557007381) (lf 1105948) (lf 3557007381) (lf 3557007381)) (node (lf 101716973740181) (lf 8855401021365870575662) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134467) (lf 1022438074980466758) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 107763951239216) (lf 974947) (lf 974947))) (node (node (lf 10805829783) (lf 1026938369496236039) (lf 10805829783) (lf 10805829783)) (node (lf 1564735) (lf 17046683702) (lf 1564735) (lf 1564735)) (node (lf 1008925627905540248) (lf 120955675049996) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1121530463204868280) (lf 8560226106682844512324) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 172037) (lf 3211577) (lf 172037) (lf 172037)) (node (lf 12416524453) (lf 927853678659469340) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 131956831289446) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394310) (lf 8117423157731438084116) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9961593105863866925062) (lf 3408231) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8781505959783715651726) (lf 1144026466142371916) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131405666967751) (lf 1022438072430329888) (lf 131405666967751) (lf 131405666967751)) (node (lf 1974509) (lf 108862389141536) (lf 1974509) (lf 1974509))) (node (node (lf 711652314142883974) (lf 11677319173) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9002857885867424645268) (lf 12080037940) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544200349672228290580) (lf 15235514460) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 1108019663920054450) (lf 108863999754296) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10625756950164750401552) (lf 1117018059967332359) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12819341497) (lf 125356808634426) (lf 12819341497) (lf 12819341497)) (node (lf 69825498701911) (lf 87970459942926) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178761) (lf 118761215164496) (lf 3178761) (lf 3178761)))) (node (node (node (lf 204807) (lf 3162439) (lf 204807) (lf 204807)) (node (lf 11879669925) (lf 1080987063388209180) (lf 11879669925) (lf 11879669925)) (node (lf 5302231115) (lf 1022425976460066828) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642281) (lf 87970996813846) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5435957263) (lf 3391859) (lf 5435957263) (lf 5435957263)) (node (lf 16174686383) (lf 1117018062517633124) (lf 16174686383) (lf 16174686383)) (node (lf 62128917192781) (lf 1022435873809694758) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114734831) (lf 108862657576996) (lf 17114734831) (lf 17114734831))) (node (node (lf 10268893333) (lf 123154362794038) (lf 10268893333) (lf 10268893333)) (node (lf 11511308765289750364184) (lf 9150620987438333214772) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 103367511432038389123694614) (lf 7674512144379207122956) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147447) (lf 891816086621175868) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013887651) (lf 16107233392) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 9150611993433217990732) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 8560145012202737745934) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195157))) (node (node (node (lf 1253521) (lf 3375445) (lf 1253521) (lf 1253521)) (node (lf 846773498378748044) (lf 810743601041932334) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 100344827939109294114947140) (lf 1022408384810631188) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803241) (lf 108861718052886) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14027202705) (lf 3359103) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 1080959575597170734) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556937) (lf 1022421581634715708) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488242360368) (lf 108862791794726) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1532051) (lf 12483354682) (lf 1532051) (lf 1532051)) (node (lf 11585104751533025091634) (lf 13825065014) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8120901719) (lf 96766418878476) (lf 8120901719) (lf 8120901719)) (node (lf 13872496543863466164312) (lf 108864402407486) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1368103) (lf 123155906297884) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 9371981930616901648462) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876195) (lf 82473304375316) (lf 1876195) (lf 1876195)) (lf 3211553)))) (node (node (node (node (lf 1204359) (lf 3309873) (lf 1204359) (lf 1204359)) (node (lf 7046766631) (lf 1144013269854748700) (lf 7046766631) (lf 7046766631)) (node (lf 127008023109831) (lf 131956428636256) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074083391570215076) (lf 6936804515414115024916) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 42333143965709) (lf 3408225) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403519221927) (lf 1294390) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854107422429315212) (lf 1022435872735952918) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958091) (lf 8117414157129253093408) (lf 1958091) (lf 1958091))) (node (node (lf 810731505810817156) (lf 117658348478550) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447573) (lf 9371954891426951331886) (lf 103916265447573) (lf 103916265447573)) (node (lf 6241853523) (lf 990906273875329104) (lf 6241853523) (lf 6241853523)) (node (lf 679987) (lf 114361021104176) (lf 679987) (lf 679987))) (node (node (lf 10671546511) (lf 1117010364392734806) (lf 10671546511) (lf 10671546511)) (node (lf 69823216672815) (lf 9371864826031473524794) (lf 69823216672815) (lf 69823216672815)) (node (lf 1117015867454455960) (lf 7969660050658608447502) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 14093884496544902529118) (lf 120959433146436) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1220741) (lf 3359035) (lf 1220741) (lf 1220741)) (node (lf 15637881001) (lf 13690830876) (lf 15637881001) (lf 15637881001)) (node (lf 7047159881) (lf 139653412798566) (lf 7047159881) (lf 7047159881)) (node (lf 9076870067985174806694) (lf 107762072190996) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 113811198713999) (lf 3211625) (lf 113811198713999) (lf 113811198713999)) (node (lf 62125695688745) (lf 1117005967889727566) (lf 62125695688745) (lf 62125695688745)) (node (lf 131405532684431) (lf 1022408385884373028) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 990879885260718112) (lf 1957999) (lf 1957999))) (node (node (lf 963857191810515078) (lf 1144009971924451374) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 31339772698647) (lf 112162266251316) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308438262711091220) (lf 5903597691702104670220) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 8121131061) (lf 120958627840056) (lf 8121131061) (lf 8121131061))) (node (node (lf 123705863954577) (lf 1144039658604183652) (lf 123705863954577) (lf 123705863954577)) (node (lf 12819308705) (lf 136351925076026) (lf 12819308705) (lf 12819308705)) (node (lf 1576329145255452750) (lf 91268994875406) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 3293449) (lf 127557308317776) (lf 3293449) (lf 3293449)))) (node (node (node (lf 335889) (lf 3342663) (lf 335889) (lf 335889)) (node (lf 11476967565) (lf 1080989262411497500) (lf 11476967565) (lf 11476967565)) (node (lf 1679563) (lf 1044959917515800588) (lf 1679563) (lf 1679563)) (node (lf 136904835916005) (lf 96767089967126) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3288604689) (lf 3539315) (lf 3288604689) (lf 3288604689)) (node (lf 1450129) (lf 15436333158) (lf 1450129) (lf 1450129)) (node (lf 101553310987325458780586000) (lf 1022424879364341808) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911055) (lf 127554355527716) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805780629) (lf 1089590) (lf 10805780629) (lf 10805780629)) (node (lf 12416622761) (lf 131953475846196) (lf 12416622761) (lf 12416622761)) (node (lf 119311441649815) (lf 82472767504396) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 8117540273311982485564) (lf 7986798679) (lf 7986798679))) (node (node (lf 10773132748219717271556) (lf 1144050653720461432) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14161584323) (lf 131955086458956) (lf 14161584323) (lf 14161584323)) (node (lf 123709890961617) (lf 882783598598979598) (lf 123709890961617) (lf 123709890961617)) (lf 3162391))) (node (node (node (lf 1646745) (lf 3490133) (lf 1646745) (lf 1646745)) (node (lf 1062952877562298508) (lf 1080959578684653614) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 114912724082885) (lf 1022420479438716948) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150634525732254580904) (lf 118757322850326) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10134659219) (lf 3473791) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286629) (lf 7600896323561772761134) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178579089) (lf 15235252284) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856721) (lf 118758396592166) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 33537319477269) (lf 13690830855) (lf 33537319477269) (lf 33537319477269)) (node (lf 12819341499) (lf 14362001462) (lf 12819341499) (lf 12819341499)) (node (lf 8120967257) (lf 8117414146134136815628) (lf 8120967257) (lf 8120967257)) (node (lf 136905775456473) (lf 8117540274411494113342) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 88858040197222780681601030) (lf 136350046027804) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 9372062995410194464846) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 7305631310497920057364) (lf 1876069) (lf 1876069)) (lf 3178789))))) (node (node (node (node (node (lf 90119) (lf 3227943) (lf 90119) (lf 90119)) (node (lf 127005338443943) (lf 837765192095219740) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217785703672605851654) (lf 126458199326806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678058756990325784612) (lf 87970862596116) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 9597722763) (lf 3178841) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994343) (lf 837768497341087796) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306155323589) (lf 81370505003028) (lf 130306155323589) (lf 130306155323589)) (node (lf 892971) (lf 6789149504627947126816) (lf 892971) (lf 892971))) (node (node (lf 12013723795) (lf 98965106622492) (lf 12013723795) (lf 12013723795)) (node (lf 93089501971846011145191444) (lf 7600977388355065577518) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8855378520966094717072) (lf 12751495230) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8892402629997261095088) (lf 101166881374256) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 33537050976269) (lf 1117005965339246599) (lf 33537050976269) (lf 33537050976269)) (node (lf 855787295844221098) (lf 15301640246) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 136904298930391) (lf 104463000387596) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641107641) (lf 12751454270) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1597579) (lf 3506485) (lf 1597579) (lf 1597579)) (node (lf 7046832169) (lf 136347495350300) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489704943750) (lf 126459138850916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563297027211302) (lf 7674692292762348781588) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13758472331) (lf 3375461) (lf 13758472331) (lf 13758472331)) (node (lf 105015105904783) (lf 1080966175754420282) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232238784527) (lf 1022413883174158368) (lf 52232238784527) (lf 52232238784527)) (node (lf 1071986468854513834) (lf 855771896439357472) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 10256632912558071889926) (lf 139648581017726) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 103915996881045) (lf 131953073193006) (lf 103915996881045) (lf 103915996881045)) (node (lf 5570600981) (lf 1022438076188426328) (lf 5570600981) (lf 5570600981)) (node (lf 2007219) (lf 127555160834096) (lf 2007219) (lf 2007219))) (node (node (lf 53328528777241) (lf 1035951068658057312) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114325167) (lf 9371873833230728282170) (lf 17114325167) (lf 17114325167)) (node (lf 6510321741) (lf 5903633721598635327502) (lf 6510321741) (lf 6510321741)) (node (lf 17114775790) (lf 8560262136579375169606) (lf 17114775790) (lf 17114775790)))) (node (node (node (lf 319495) (lf 3522875) (lf 319495) (lf 319495)) (node (lf 1400995) (lf 13825064988) (lf 1400995) (lf 1400995)) (node (lf 14027399365) (lf 1022398488668962828) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642343) (lf 972858889681436692) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7600842263877932630150) (lf 3375473) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11879702697) (lf 1080981568917209174) (lf 11879702697) (lf 11879702697)) (node (lf 1071971074416623758) (lf 15235055652) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8523735143) (lf 91270471270436) (lf 8523735143) (lf 8523735143))) (node (node (lf 5972893719) (lf 1116991672560844852) (lf 5972893719) (lf 5972893719)) (node (lf 93696104730989123407855638) (lf 123157382692916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232641470535) (lf 5534689831825006821388) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712114357) (lf 104466221613116) (lf 16712114357) (lf 16712114357))) (node (node (lf 1335331) (lf 15435874311) (lf 1335331) (lf 1335331)) (node (lf 12416589985) (lf 9150512914241415659596) (lf 12416589985) (lf 12416589985)) (node (lf 53332690018385) (lf 8560117990604973473806) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162383) (lf 14764720220) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253511) (lf 3457359) (lf 1253511) (lf 1253511)) (node (lf 12685025421) (lf 15435874332) (lf 12685025421) (lf 12685025421)) (node (lf 1663171) (lf 1022420479036063758) (lf 1663171) (lf 1663171)) (node (lf 136904835915977) (lf 7674692293861860409366) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11879456911) (lf 3449251) (lf 11879456911) (lf 11879456911)) (node (lf 3691421747) (lf 17046945918) (lf 3691421747) (lf 3691421747)) (node (lf 132505178595533) (lf 15235153968) (lf 132505178595533) (lf 132505178595533)) (node (lf 9372026984762097385646) (lf 8560118003799113007142) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14564139161) (lf 1008908580172857402) (lf 14564139161) (lf 14564139161)) (node (lf 16711622825) (lf 12482723894) (lf 16711622825) (lf 16711622825)) (node (lf 972895731106496662) (lf 8117288045344570212364) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16712130775) (lf 120958896275516) (lf 16712130775) (lf 16712130775))) (node (node (lf 15369281699) (lf 17046757502) (lf 15369281699) (lf 15369281699)) (node (lf 5167980613) (lf 117661569302606) (lf 5167980613) (lf 5167980613)) (node (lf 1013430876934635680) (lf 118756785979406) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3326231)))) (node (node (node (node (lf 548875) (lf 3440943) (lf 548875) (lf 548875)) (node (lf 1035920284480454790) (lf 1144009971319816220) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127007083520195) (lf 139652339056726) (lf 127007083520195) (lf 127007083520195)) (node (lf 134705812644005) (lf 6936723450620822208532) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1171595) (lf 3342681) (lf 1171595) (lf 1171595)) (node (lf 91277957943850287122169894) (lf 1144013272002838580) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323533) (lf 1022405086409916438) (lf 130306155323533) (lf 130306155323533)) (node (lf 614443) (lf 91270202834976) (lf 614443) (lf 614443))) (node (node (lf 1220629) (lf 126452897726492) (lf 1220629) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 9150512897748741242926) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728595) (lf 13154148420) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 104465416306736) (lf 974965) (lf 974965))) (node (node (lf 10478164998020239958036) (lf 1144027564110495822) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1548475) (lf 1144046255204073526) (lf 1548475) (lf 1548475)) (node (lf 136904298930377) (lf 114358605185036) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121531563521802424) (lf 108864805060676) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 7158066364012550996100) (lf 3473719) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 1080966172666970140) (lf 12416524455) (lf 12416524455)) (node (lf 5973286983) (lf 136354743648356) (lf 5973286983) (lf 5973286983)) (node (lf 135805324288167) (lf 8560136008302017871892) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 9961448974183116652550) (lf 3506533) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7010555477762724118670) (lf 1035940075085283404) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929465358) (lf 1022425977802244128) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315693645) (lf 107762877497376) (lf 7315693645) (lf 7315693645))) (node (node (lf 118207768879251) (lf 1008901983103090734) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759956) (lf 139649654702126) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7852466197) (lf 14496325720) (lf 7852466197) (lf 7852466197)) (node (lf 1859795) (lf 104465953177656) (lf 1859795) (lf 1859795))) (node (node (lf 1297089471455658008) (lf 1144037459715145824) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 140200551866527) (lf 8855446063959214129210) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305037) (lf 6493974567954688507918) (lf 15101305037) (lf 15101305037)) (node (lf 140204243271870) (lf 127556637229126) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1368199) (lf 3195205) (lf 1368199) (lf 1368199)) (node (lf 12550791339) (lf 1144031961552699420) (lf 12550791339) (lf 12550791339)) (node (lf 15638077641) (lf 1022408384273760268) (lf 15638077641) (lf 15638077641)) (node (lf 66527500738633) (lf 9932881940) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1140973581) (lf 3482023) (lf 1140973581) (lf 1140973581)) (node (lf 11879702697) (lf 15033679968) (lf 11879702697) (lf 11879702697)) (node (lf 62127843434573) (lf 1022421580158320678) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735087) (lf 101166076067876) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825475609) (lf 12080701492) (lf 3825475609) (lf 3825475609)) (node (lf 66524279136309) (lf 125356405981236) (lf 66524279136309) (lf 66524279136309)) (node (lf 65427317907479) (lf 7010429357724455305228) (lf 65427317907479) (lf 65427317907479)) (node (lf 8523817079) (lf 107764756545596) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013838499) (lf 16107044869) (lf 12013838499) (lf 12013838499)) (node (lf 104466222547104) (lf 117661435084876) (lf 104466222547104) (lf 104466222547104)) (node (lf 53332555800609) (lf 8560136005003482988558) (lf 53332555800609) (lf 53332555800609)) (lf 3293455))) (node (node (node (lf 1253509) (lf 3244369) (lf 1253509) (lf 1253509)) (node (lf 15906349221) (lf 16643981340) (lf 15906349221) (lf 15906349221)) (node (lf 44535388872717) (lf 15234875406) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899593) (lf 7674701301061115166742) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14026940557) (lf 3187075) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 927837185984872494) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353743) (lf 1022431476971077688) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510992432) (lf 7674701309857208188966) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12550660235) (lf 12482723845) (lf 12550660235) (lf 12550660235)) (node (lf 34638710399027) (lf 1008919572671742006) (lf 34638710399027) (lf 34638710399027)) (node (lf 1108003719927611542) (lf 8117315066942334484492) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1144050661371723990) (lf 8117450202418946539582) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 125906229469349) (lf 102265185058844) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840311491) (lf 125358150811726) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013430876934635680) (lf 5903633724897170210836) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3490077)))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 1035926877187244060) (lf 2751782949) (lf 2751782949)) (node (lf 118211393151171) (lf 8855473106447699329120) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074085041039229092) (lf 8117360107336654782484) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1663115) (lf 3318163) (lf 1663115) (lf 1663115)) (node (lf 97318524510351) (lf 117658348077110) (lf 97318524510351) (lf 97318524510351)) (node (lf 8117504253868195217548) (lf 1022420479572934678) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941707) (lf 8560118000500578123808) (lf 1941707) (lf 1941707))) (node (node (lf 83417800140907063963435012) (lf 139646903238684) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915996995749) (lf 117659421818926) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430134419) (lf 124807858077766) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 8560181059691454447664) (lf 974931) (lf 974931))) (node (node (lf 10805829775) (lf 1026938371845161046) (lf 10805829775) (lf 10805829775)) (node (lf 34638576148527) (lf 7600977394952135344186) (lf 34638576148527) (lf 34638576148527)) (node (lf 1117015867454570648) (lf 9396011020) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1040507) (lf 114362363281476) (lf 1040507) (lf 1040507)))) (node (node (node (lf 303109) (lf 3227961) (lf 303109) (lf 303109)) (node (lf 15637749925) (lf 1008918473160097820) (lf 15637749925) (lf 15637749925)) (node (lf 7047028805) (lf 9372026979807314968678) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394278) (lf 855765299369590804) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 113809185431691) (lf 3424615) (lf 113809185431691) (lf 113809185431691)) (node (lf 8781505959783715618958) (lf 963883580558852174) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858267791) (lf 124805307940896) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906676941) (lf 936836689732173856) (lf 15906676941) (lf 15906676941))) (node (node (lf 7895918115861830975622) (lf 11678031918) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772796951) (lf 1144013269854765108) (lf 31339772796951) (lf 31339772796951)) (node (lf 12544308438262711205908) (lf 127558583386206) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 2007157) (lf 114361557975096) (lf 2007157) (lf 2007157))) (node (node (lf 10805829785) (lf 15301640197) (lf 10805829785) (lf 10805829785)) (node (lf 12819341489) (lf 126456320278586) (lf 12819341489) (lf 12819341489)) (node (lf 69825498701903) (lf 8560027918612425900046) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211529) (lf 990906273539784784) (lf 3211529) (lf 3211529)))) (node (node (node (lf 335879) (lf 3227975) (lf 335879) (lf 335879)) (node (lf 12685025451) (lf 15033171996) (lf 12685025451) (lf 12685025451)) (node (lf 5167996939) (lf 1022431474018287628) (lf 5167996939) (lf 5167996939)) (node (lf 108807456308923179341512744) (lf 90170020102166) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2214731789) (lf 3424627) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849681) (lf 15302115428) (lf 132503030849681) (lf 132503030849681)) (node (lf 62127843418129) (lf 15235072038) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194319) (lf 114360215797796) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805780631) (lf 125353251864630) (lf 10805780631) (lf 10805780631)) (node (lf 94300641405253634983526424) (lf 126455917625396) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 119311441748167) (lf 8117234002149041668108) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800679) (lf 108864268189756) (lf 8523800679) (lf 8523800679))) (node (node (lf 8338730055520019054755) (lf 16643981317) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 125358016593996) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738600517664) (lf 104463134605326) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3227925))) (node (node (node (lf 1384593) (lf 3391829) (lf 1384593) (lf 1384593)) (node (lf 1062952877965000868) (lf 95668115259438) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 100344237589254090412032012) (lf 1022413882368851988) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052579048063176) (lf 114359276273686) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7674638256168252850316) (lf 3383707) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 837768498751226002) (lf 1116988373153005614) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 132505178579145) (lf 1022431477239513148) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312604388730732592) (lf 8117504232420335550502) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1532043) (lf 1144016568860000314) (lf 1532043) (lf 1532043)) (node (lf 11585104751533025091626) (lf 1144027563506122806) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 53332287348809) (lf 7969822179145682452492) (lf 53332287348809) (lf 53332287348809)) (node (lf 13872496543863466164280) (lf 8117504245614475083838) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 56628540153895) (lf 125354929586204) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026930679425286276) (lf 131955220676686) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892579) (lf 6789122476433113088020) (lf 1892579) (lf 1892579)) (lf 3244321)))) (node (node (node (node (lf 1335431) (lf 3375413) (lf 1335431) (lf 1335431)) (node (lf 3288670245) (lf 102258474139676) (lf 3288670245) (lf 3288670245)) (node (lf 7896134315035445444742) (lf 9372026976508780085344) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 7969822183543728963604) (lf 1892455) (lf 1892455))) (node (node (lf 9887580933094851559428) (lf 3440993) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 105015240155279) (lf 139648580960310) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898083468) (lf 1022438071759241238) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958059) (lf 846764697184600096) (lf 1958059) (lf 1958059))) (node (node (lf 98966046916740) (lf 1294341) (lf 98966046916740) (lf 98966046916740)) (node (lf 134702859493557) (lf 125356003328046) (lf 134702859493557) (lf 134702859493557)) (node (lf 5973368901) (lf 124808529166416) (lf 5973368901) (lf 5973368901)) (node (lf 111830139851395718072385586) (lf 972874282844225584) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12819095703) (lf 14362001413) (lf 12819095703) (lf 12819095703)) (node (lf 12819325103) (lf 7896134307331279798330) (lf 12819325103) (lf 12819325103)) (node (lf 1810643) (lf 8117234003248553295886) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529086) (lf 13154107460) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1351813) (lf 3391803) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123428) (lf 1144026463994478620) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13490512069) (lf 136355548954736) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 891794096388620308) (lf 1908841) (lf 1908841))) (node (node (lf 113810124955787) (lf 3228009) (lf 113810124955787) (lf 113810124955787)) (node (lf 62125695688721) (lf 13825720398) (lf 62125695688721) (lf 62125695688721)) (node (lf 1071971074416656582) (lf 1022413883442593828) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7584211047) (lf 8560280130087163756576) (lf 7584211047) (lf 7584211047))) (node (node (lf 1253401) (lf 98964972421172) (lf 1253401) (lf 1253401)) (node (lf 34638307680295) (lf 113261777895476) (lf 34638307680295) (lf 34638307680295)) (node (lf 1761367) (lf 6493893502061884063756) (lf 1761367) (lf 1761367)) (node (lf 958565) (lf 12348801080) (lf 958565) (lf 958565))) (node (node (lf 15100813471) (lf 1080990363332509798) (lf 15100813471) (lf 15100813471)) (node (lf 12819243169) (lf 9372062984415078187066) (lf 12819243169) (lf 12819243169)) (node (lf 1843297) (lf 7674638246268285353998) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 120960775323736) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598033) (lf 3391821) (lf 598033) (lf 598033)) (node (lf 12684976269) (lf 1117018059967332380) (lf 12684976269) (lf 12684976269)) (node (lf 13758980235) (lf 9396051980) (lf 13758980235) (lf 13758980235)) (node (lf 128108608659657) (lf 7674674279463350894614) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5436088337) (lf 3252619) (lf 5436088337) (lf 5436088337)) (node (lf 1974449) (lf 16107421808) (lf 1974449) (lf 1974449)) (node (lf 101553901283135817486237712) (lf 1022431476434206768) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040911023) (lf 6789194543922755797030) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416393365) (lf 442375) (lf 12416393365) (lf 12416393365)) (node (lf 12416622745) (lf 136351522422836) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415255) (lf 6493974566855176880140) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798647) (lf 972880879913992252) (lf 7986798647) (lf 7986798647))) (node (node (lf 10773348921001831055364) (lf 1144050653250650119) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13624729795) (lf 9372026965513663807564) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961569) (lf 107761669537806) (lf 123709890961569) (lf 123709890961569)) (lf 3211543))) (node (node (node (lf 1646761) (lf 3408215) (lf 1646761) (lf 1646761)) (node (lf 1062952877964951692) (lf 1116988375703683118) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 121510062301387) (lf 1022425976996937748) (lf 121510062301387) (lf 121510062301387)) (node (lf 9150666052579047833768) (lf 120956346138646) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1220755) (lf 3506559) (lf 1220755) (lf 1220755)) (node (lf 33538930286613) (lf 8264979110216524578862) (lf 33538930286613) (lf 33538930286613)) (node (lf 132506252353737) (lf 12617474108) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057660081) (lf 120957419880486) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 51129505521685) (lf 13691314252) (lf 51129505521685) (lf 51129505521685)) (node (lf 12685107379) (lf 1144031961552699446) (lf 12685107379) (lf 12685107379)) (node (lf 8120901705) (lf 846753702068322316) (lf 8120901705) (lf 8120901705)) (node (lf 136905775456441) (lf 972881979425620030) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88859811084653856798556166) (lf 1294364) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834058006599) (lf 139651802185806) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731139018789) (lf 7674566191972782178324) (lf 57731139018789) (lf 57731139018789)) (lf 3195173))))))
set_option maxRecDepth 524288 in
private def p39454 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9e2416c84111ce20b41a3516385761c128b0ced11c620c047944fdb84863f6a8afc6610eca44ca8aec2570d4d456e8ab81f505760a3a8acc6d709de1c228abc66122ab1b4c3824867919e219a8a9c5570e69454617b8734a29f1e64121839706e5452e4809092a25b452c896514d874a24828a5c03b007e0b341228278a293207c184512d926e00f401f912d129a44de1b08393065544b689b8661138a1b2c31f8041225a26e42f8803b007e0b7c13c827f048209241c489710f320ba44ae875f03f60e5c312910506e5451e34f8708a28b2044421500ba0161c7a8a1c5ff1a75450636b84ef0e0544fe08a8912a27b1b543d4513b807600fc382869f04f144de89b913985be1c1289bc03b007e1a7c16f8278a26b1b541d487a8a2671b4c31b4fef8b4e3fba898c7670b0e1e2a897c6d905aa1c12896c5f50e8a19ac30a48ad919e22b2058c043016144ae3fc81b2a2531b1c31147b991be1ee4031512790e606b442487faa1df43bc03150f380c643cc0ee51258aba068a884c1b32212160a891c8870fbb23bc3ee51218b22020287fc16321fd235647988d50e3d441e88387e08fab23c43ea41b58fee06d23e7c81d112e1f3a88fc0fb0251413e0ad81348f83413c3e0511d8846132288dc59122331404040511796ce43ec5ca51158eae1d7c5ca511385d20bac59a511191ce20b2887c74111af239c46b871e904323cc410488b91be222a886c7f30f8f23bc3e3510b835a4426445910791be1fda882c8b9108541ae3ae855120d6188a881c8f10f8144060b290ff81e2020287ec39921f70e6c57c50f9889a1e2a87bc0f3010143d643a8536a1e71ffc3db50efa1de1ee2878c88b21df237c43750ed87821c12875c04b057143a60748080a1cf059c04050e58b0e15a2871c2e505c60202870c2cd0db20ad286fc51307c2107a86ec72b0b45436e123802ea1b31da486bc6db0f5143563cc8399114122064738880a1a703d404050d19096211a867c2c90561433641788b9919e22e2834c5a50b451e7e3cc839920d11c663cb879f0e320dca865d0850d4d217e42f88f3113943262018d18a0db17cc83650c78eae1b1c3ce50c581ce0312861c4030c45430622c8494a17f112c04050bd8ff21eee3dd8062a1771fdc41bc8df106d20ee44b883a875b0eb43d650b98c6219f285bc6b30e0542d6360879c91831b64384469191821a42859c6d50f4d42c635a8463212d42be3b587a6a15b14ac7bf50ab899e1bca854c24f0d4d429e06084c4a14b0e1c851c72d0f5d1e8e3cb87a2a14301e403e81c4a13f1b343d1509d8daa1eb284dc6d7207d22863ad87a08f631ec4450505780c6415c1ad413d820a04f22cbc5730aa5164e2c9807d0b2d15b63b583a30f55080e10182b88acf15b43958566a1331b3c3cb875b073a1e7a84bc6d70d4d42562328461005d424e3cb87570d8e1e7a313c5f30c4d4246118822b0c2d423e2fb85fb0419423616a83cea117117c22d802ea11319043125087916e23ea842c5f90bf600ba841c7590b721e72431c8cf10c5420647a88c6a0ff1aec81f507d8d8241ee3cb879ea0f33aa471c817b1b0d41de0e98212a0eb030412783ab056941ce12782b4902717d435c903e8f671ecc4095071901e22de47388b6a0df090c147506d8806189a835c8b9119e220a834c2eb06e5419e12182eb06f541962888550a0c7144c2d1479d8f2e1e72830c4cb0dd9417e289856e9023233c408505d84161b7c107505b809e082c36f901ca0b30d64031905790721eee46287baa0ab0f642105053809e18ac14e820c866b00fc11581cb03e50cae195872706690a66027822d0532082a828c7d5209f23c43fa410381ae06aa080c10302021cd2826c2ed070d412e01e87470241412622084b50a0d411e39687330ac9411601e815f010140c631884452061410e02883df08b2107a759c5f50bf20fd2756c22d045609da755ceab1d6610ac7564eab886210dc7555041887e110424a503f84921a9a81ec6dd08b21a9a817c245205d40c60279030a077013c1178080a07308941a9411981fe057c08c5037815640d612286bb206711743535031841e00b4211502f8dbe0aca816c051088a0202815cec50dd63ae2814c03b2049409e2fb87690e69409607f83210231408e05586bb04ed40861be8178a03f0ef41e38f0e8fff23c43ff5019809e406280ec22b009e072c107501b8532405a80cc20f0032020280bc04f045a0842000c00f000e000403184050f6a21564778854a02b1d8c808501389ea0202808c6e3074e1ea2807c36706d20202806c44f0101402e46b88e71081402607e811ea00f01d42ca48c390ca1a443d888c2a00b14442b98550a0071b94264500182da05c40174fff88ce108241ec8f710793ff63cb82eb0eb60dec7ee879e9ff706ec07b4ff98b6e3eea284cfe50ba9140e28180790a113fde266845508f13fd626685d89fe71e5c1cd86cf04861e8c7ee83769fe30bb41994fef8ae617527f6c5f50c293fae3f088df0f953fa61b0832e9fcf11243c54fe591ea226a7f1c3ef005d3f862898fdf88c6168a7eec8f9107f23cc41f4fdb85d20dca7ecc4cd0ba93f5e225867e90d71f1c477886a9fab0ea43d64fd385d60de27e8c3d9087e1d141fb48f591ee23d27e7c7b111fd3f361ef84268cf316cc22a8403095519de33b807f0cf1) (q (ReplayFast.packedGroup 6 0x3fb28fdc8d511f147e61a5832ca3ef023c06151f5820a47ce0ac8134a3e313c42f651ef82ce16728f6c1c3201d47ae11e867aa3d31ce43218776a3cf08f433f51e5856a0adc126820e903b20743de51e382be04728f0c24f070d477e17b802502f1032e04780caa3bb3b1475d87731d310b0e3de881d0585476e32191918d5e46428ecc1f10659475e114821b11e5475609591d38fba1ed28cec76700f616343c9919d0f1d431604790c4a3a3023c06251cf820a05e28e6c4e508b212fa8e5c7630f4d471e3ae88fd238e23ea8e4c2d3059e02028e3c8b91102237c2a891c58c7e15c43c951c3874e470637187aca37f1804299887d115d19e62668678a37b1b8485751bb81e607128dcc5af0b4546de0d283d0a36b08ec33d51b385ba0b6404051b1820a04d28d4c73b0afa1dd28d0c7bd103a0b128cec7450cf546461f58600a31f15e43ba518384860dea8b6c23b0cfd45a63b1911ca2cb039c06451298d3a130288fc3d90845447637087a6a237053c82c50ff8aea1dd2861c04b235141ae165919ca0cf17d48c7503780ce460a812c01b2239408e2f9906aa04313fc88d4ffd807640da7edc03b204518562fa86149fa71d7486148f787323ff233cc6c90cf123ce2f991a091e31e5c8c848ef8e5645a2473c7991fb52396022911e91bf17cc89448dd8d6a45b246dc6b522c9233e11c90fe8407093410148cd872e419a450c797114123160af9024917f022481043778f320dda300c5f10c01045e01a81168c4717cc31141df806e077a0f0c03703c1077601b81dc87db00e41f640a38066028a04fc033013d028601980a0814b00cc052412b808a04aa094c045025104b6022812c824f011409340af808602ba05ac043016902ce02180b283ff011c0ff4201808e08020fec04703f922ce3cc8fd2880f0124203440980921022202c0490809102e024840a8f431e5c3d046258be6189243bc8f310ed22a647988a88f7f23dc3df48a391ee22ca404c8c51011200646288008f8b23143e2481b918a206a3e6c8c50f9921c6462887090b3231442c485791be22fa428c8df10a1201e46f88068fc3237c3f047d791be1f5a425c8df10ad20c642588309053212c41447f190961fc2442c8a3110921f6451887c90cb228c43247ef91461fba348c8cf0d2122ae46788cc9133239c472482391ce208a43cc8e710f1225e47388aa9093212444c488f9092223a439c84910e52176424885c903b225c40e480b912e202a401c8971005213e478884e912323bc448480591de201238fc8dd0e3d236646d871e91a7236438f47bf91a61c7a031c7bf00c51ef63de80628f6f1edc03147b58f6a018a423c847109624043d250898d7e17cc844509f8f2e427a1b9c79906e50dee3cc837a86eb1e641ba43798f320de23d2c7970f49180e2f886028c0f17c430346058be21812304c5f10c113ffe0288ffe89630144258519b8096466a890c5f92241413e026904ea18b012c86251338bee44ca6ffc4e71bfd45fe359917ea1bf014486f51af848a43828d6c6e3075941de0279076a0a708b4829505b8456416a82ec04f20b942462fa9090a0ab014482a50758dca41d209ec04d0279420e3669082823300f408c5031846240c2814c15f2051082e027820a841b013c106420f809e083a109c04f0425108e0288422884f0144213442180a2108220fc051083d109602884249f9b01447e64211809e0842055c03b0155075e2fd81d687c717e41f1411f807a047a08dc03d0235031e02580c68197012c065463d8bee18f2804c03d201104de02681368273013409c413b809a04ea064c04b0191030e02580c2818b012c062411d807a047209ac04d0269048601e81208c2f17d430b461b8bea186a31dc5f70c7518e62fb86388c6f17dc31b46358bee18d20f9c03f03e50fd602083f487e701041f943f980820fe21fbc04107ed0fee02083fa8c3317d430c461d8bea18728cfc04b233d007e01f801ea11f013c8474eb380823aca7e8c0411fa146ae23186a6a353030c048809381261a9a8d3cf030dd63be28d2c1fb0c8e3c0a1f0c4230bf20f8439a42538d46094c12887350a2f145428b802ea3473a8c7ad85d31ec1468636386249f9f1e5c36684af0f4a21a67e78868a33f03a4259919aa33b091407480ef0566407413c44b189623ffa8cdc09301894666025804f0565465e55f85b9159546563a2866b0f151e563ca919380a2159a8c8c6cb0eae1e928c7c5fb0d4607cc13c518d8be217cc613518b8eae1d6460351899bae0a247794fe79fce16dc2da8be69fcf2fac2dc8c008c2b1d147f38614a30f1d9c2b487250f1d460e098858d2305461636786c716454476013846522391e563b385670f2a15a28c1c7670ace15a4220879587c210823c9c7930e421e528c0c7850f0605a271acd831c6a05ec7525121888611241f14f798b1e4482721c5910bd937fe36b8dfd88b213126cdcdff1b3612946fe401f80d2007c0f94e3f9ac637ec0c48ea49b43390c6d084a51c7d374e6e98f79094a3dca8bfc6d709ce1c228bec6d709e61c228bdc6d70ce613b4381517986c20caa8a5c8471096452a8bbc8f5114d45c62f986cb0ebe45c28bac1bf07a145ce31f8704a2e307ec312516f8ec642ca8b6c2df04fd45ae0a59058a2d31c942ac878ea2cf41c4147515f8bee457a8b2c2df0492) (ReplayFast.packedGroup 6 0x4e5c3ba53cf8eea480431153cd9042238a9e5d07b0d160dca9e4c8231132235c18585210ef14f1e44c88caa78b1db431a53c38da61c0a9e0c1b90b1217b29dfc6d5215d4ef63b98532a3e306f48f853bb8c0211d49dcc865115d4ede22583faa76b0b9c3df53b38cba1e429d8c403210616e447e886709554ebe8888123068d4eb626685031f714eae36086ad09aa1bb29d4c63f05761bba9c5c6c10e9e192c9c5907aa74f09dc13e82dd0155430627290c0a74b119c1fa53a3846e19ea8fcc8fd11f622b444c86030eee07648fc53a18e5a0cb29c8d39111f94e76176939ca73f05d49cecff1065a057c08d539b83e21ae413b48c991522322973d2e711f54e663258600a72f22a447152a9915a4aa29cac8f520f54e4e13f827b03ca092c017539191561bba9c7c72b0f214e362898734a4db1ae4936538ba1021bb29c4d17103f622ec4188348a70f19d48968080a70b140c28680e909914e0e285866108494e0607985e303894b663c1877d0e6904be0148023025e4b629bfc10126d94df614681fca6f7108c20f904325754de609c93778212041c39a5375810e038c05592fb01864a7622c86e525391f4642e87d0a6e7056c2ae8136a6e31a4c34e8498a4ff19ec93f8680893f127c34b8496a6df124c24186a6a24f037c89384dc8fb7045c1a9883b0fb54db60ae811a855b0ab494e536b8c4207fa9b4c6b90c2d4d9e0ac9365845e0daa305c7dd024d121e305848707e94d8e0b180e5217d4d860bd80a4a6bf1bf437c86a6a6bb0c8408e535b8f12114433e861d26b31e2499a93578d6219f29aac5dd0e114d4e3a4861ca25321743f344c7a252131a9a8c5d31f854d3e33f807b0b354d3607a850ca69701d42cd5349891a14329a3c0ef0a154d16093801103f94d0e22284249bfb1b846fe53418dc60ec43d6533f8d261a7424d529d8d764a7273ec54d1cf94cf60b2859aa6771bac7e5533980fe01dc28553378c820fb299ac7890cfd4cce082904ea6634b2c08d859d0e8e0402997cf250b963c72996c4310f714cae34b86a504ed4ca6240848f0d4d4c9e1108037008a05143dd5325847a11443c48680a647053407d854502554c8625b80c6a63f0084040531d9172234a98dc61107ed4c660858734a62f073c0f953158bba1652989c22b04154c4608b800b013d4c3e2ae8138a61b14fc2ca530b81fe046a984c78906d54c1e2c38138a60b02240555303900a1ff2980c3d9223e19741fb52ff810a02c405092fda2061f2295ec117257a04a297dc08701c6031238cc8f5107a1c6297cc7990e2a1a4442188fd0e311c5638a871b25ef41ec7ee8372a5eb022c979c0ef01554bc611981f2a5df425495d50bf808242fa009c7bb00c61f8c42e812b00261012976c61107f54bae2898568a5d321dc47152e791321dda972d00b11cd4b8e3aa875316f94b863df88e0a5bf034c0688e90a5bb037c06a8daea5b7344c66a86211a594b6628b8568a5af1d5c849908711bd4b5639687330ad10a461218290a23f10fc88f52d3848e1a9a968c89911f54b3e0e481dca59b010401d8498a597058409052c982ca165403c81c4a3f717c48fd52c78ae60454962c5110a6d4b0e0ab813aa583039406452bf822e4af63ea87dea5771b7435352b98d9e1e9295bc11506154ad61739262a567088c3dd52b18d3e1ea2957c6af25354ab608a853aa5570b9c1a3521d8ae24872954c1d90c054a9e36e876d083a18d2952c38f24714a8e07881c4a543091413d529f848a0ad294ec2450d4d4a6e1f58608a53307c4199425385da094c826529786fe1cd294ad0950d4d4a4e40c883706b547663a491d8a52309f4248861ca51f21dc47c528d85920eca945c58724f1432e3d587ad0e5a432a944c76d0e694a1e22c922d8dba48b2909c745242521fe43b887ea50b07ec1a252838ec61eaa940c087005d49fe3b2863ca42b1d1490a527d8eca49c292fc39f24bd49ee1cf82c9079d49e63b39270a4ef1d8c93852758aea154a939c5750a6549c63a383610f1d49be0aa8134a4db07c430b526ba10e45c2934c76d0c6d499e3af926583f645c4866d0cd0689498e2f9875f11ad498619b88d6a4bf093c91550bda17a06aa92ec07f00f616722cbc5110b2d3fa63a38fe8a4b71a9413d525985d60dd292bc15b027549560758498a4a72d741c58bb8a4a308bc108524f80ee01ec0e2524d8e421c9c3d490cb8d3e0e1a1c2c17702ea0e14865524b80ea1432924c2ed065d09be13786a6a48f055c09a52078a22481a922c1f124871ae430e5241874648da91fc6b707ed48f63ac85730f4248ee7f285d6a47309241c350ef85da1cd226fd0ef09bd48de124922aa46b079413b523382c602028dcc45d237148c6272922f8b5e17aa909c765242548b620e84bea4570e3482652298cba1e2a913c3dd07e548963b492238db61e9a8f0c39f23c148861b0878ca43f212c437521d8c7e1e2a90dc63f07fa18d2909c65d0c6a18ec34986df2122484c10552198ae21dd290bc6df0c6948563b2865d0f161e342b883670aa20ff431a863b0d264174909c1cb0c2d48461ec841e90f71abc2b9873f0a22169c1f5853308ea218c43d520f84621a02906c58f0cce1e2a905c231041548262968e4ea40f15d42a852059fa6480e3ba9201914623828ffcebb1d6a151472a46158cde18528fec6b707e2))) (q (ReplayFast.packedGroup 6 0x342e6858d0d08663482a33c01103b9519618192cea8c7038c04380c298a333ac0c08c50a8c300fc01d827c98fb1a8c39885f50bf61c8c13d8277130e31f2a2fc7bb0ee620e41ad52f18bea17ec978545d82c21672661c0e101a631a263ec32f03e52d6e0aa80fd02352d565ad8b5498e7330c63e82fd18e5330e17f83011985515624680aa9a1710ec21b8d0aa1e707248794c5781ae037c62b53118f721edc3e187d52621314ea2a8c5302f631f2a2ac17d28a950f60d3943ca8b7006c03280aaa8b30c8460b5457810e031aa2ac181188d514e0b384430b3951463f18128a89f1c048f54a6994d234ea9c5c6ab271529a62fa85f714d151360ae8120a8970dd4a24c18f0fde2112a1bc0ff023d29a65349437288f191c3258a5a96b719045ad54458f8e02ba60bc5f50bf62652609cc131822192c60b4c138c86191c6095443907a207aa20c143025150fe0248045193150f606e91a0a8771ca43978568a87334ec698877319e550de2fa85f7286b298c3218a5ca86702ec26254318bee17ec107542f8bea17ec11b81f2a85b08dc13c51bf8d5e0fac8df542b9a2214b469842e185c21c22a14c5f50bf20fdaa13c06d00ee03bc07a9066a84b440c04f54239a6234942e98cbaa843111c1fa541985b608f43825349867a323a4c3c03d130d29a62fa85f714bf297c534864114c94c3e22383f6a4db111c07784890a19452e41f8374a1f317d42fb806b00d219ea642c39b2296239a62cd0f918b205ec64250f982fe060c62350b994a6190452a507581de4d22695c7b90211345e40e82c099430cd415849df81de14124dac7290e46113c87c49a988861e2a4d2c5b91571266e0b8816d2109265611a81f29323345c69585451941261e07f8089210925b62fa85f712b301f403d867a9293113c380894181ea142a499c6c10e9e41ea42bc74924d9002602280091b5918ce34986990569184e0e982f686530cd40cdc6b91fd9041e0ad930e80af056c2ae805388861662004c00900923784029855d1bce015c0cd8da50652377c7e883d900b21d2430681071bd90ca60cd8da500923784029855d0a5a379a0cdc05700923784029855d1bce00240238dbd20120ca419287470e9236e46e480591bbe066c6f682312171066e3b985ff136901661ec83f680af01246f080530aba379c6f58009008e36f403f8415088a110421f901d041e37b46f18ddf1b7200a42e385ff0a5a3694804936d0e9217b44d24053809237840298de700ae01f421f81391bbe03f42968da480af014c6f380491bc2011c6de90311bda015c09c815702aa05646d28dc90f261dcc4cd852d0a5615cc6ef8de913520f641f984850bd9015e004802b01fa369402c81070e920fdc02b41078012011c6de93671b921dcc4a4852d0602377c6dc861307ed01660248de11fa2015e2968dde80a701246f080471b7a40c46f6800902b6110c09c859901fa1d1c7e887870e8a36946ef8dc9066a36e418085ff128100260238dbd00923784637800902b61574221813900564ddc31984228013011c6de8057045e08c43c98dc91bce37b43b9822d18de01246f080091b6a014c6eb815712b201642b193771bd61eac09a89df037e0e641ce89a912da24cc2db9075130d01660238dbd00ae08bc11887931b92379c6f68773001236d40ab813b133606fc2b9899080af31bc0248de1008e36f40048db502ae015c09c802926ee18cc107405782ae01246f08c6f0ac64ddc0ca813480a7055c0cd813b026a041c029405588c61312029c5610ac61cd2004c1a5008e36f40248de118de015c2b085630e6a4ddc0e98009041e084c03d822d045e04d41d283d0801301246f08c6f0ac6158439a853f1bce50640238dbd0012014c02a8631283637b402c87731b924d9c17c8311062a37446d281b302fa1fd43ea811680b3014c02a805922111966445810880af379c0238dbd009237844ca861f0c6218cca0d80571bd904263fb81b280af31bc9bb9419008e36f40248de100a6015402c8057021237243b9813900fa05546d281b30a5a1fdc6ef885707b219642fe83f6821305649b3813905e2042439a49959bce011c6de80491bc2447c6ef9421203a40c46dc861b1bda17fc4ca857513695086818942102b21e4aa10c139206200a43c9941f845e083a4c8cde7008e36f40248de1132215d44d4941b223e377c2968da5283b03f40aa8138a83718c4319878aa83317246f5541785e609441c354158c7a482c31a54138c3a08dc7f64b0789aa134458354118d6e0fbc30e540f8d7609f29ccc7392731503607980f5079d502e07680f5093149560799254a81303948fb540782e627a2a02c3a32139500e2f681c103864ffc33994018e160f1c3c953ffa01e020433a8792a7fb1d6c83d53fb88b2139c91653f98eda094a9fbc02903e54fd636986610e054f6636a93d88e1b438c385c70d0d261c2a9f9c6b309f21c0a7e9c5f31fa54fc617387610f7d4fbe3b587aaa7db107495393e10ade18f482782310052082a9f5d3c70dd9481636185f30c8e48129f4c15902754f9e03a8134a7cb0e8c94153e38a2615929cec1e527394f8620e876d0ac906d63dc81b4a7bf0aec1e953dd8d7209ea9edc64b0ee940f62fb903ca4133e7c9048fc2a7b30e8c3d453d7a1a2240483d53d588c612fa9e9c0d90582027c8818816a7a3) (q (ReplayFast.packedGroup 6 0x4f5e1cc93d70f3d55561789554a5430b3495050a587464292acac6830d0e4bdaac9c4510b39564622e9062ab1f2e345dc8397164d439e11c90e6ab1b157c09c558b91aa20ac1a2547182be51c2a8dc3f32a360fdaac4c44d0b3122f642788bcab0f438c33f54f7889653daa38d4710645561604392fb0dca030aac0c19d2b02560e37291f6ab0306748e840138026001400187e3025555fe02281470f7155f610e85ff2af707240ef54778e8a185a049c0e7018e51dc04955798d2e1312abbc6e509854bb622592ecaaeb18440f9531f89f2140498f83f2aae7171c25384dcaae3054c3dc556f8d6a1c1aab6c0e723ed21ae0678085094e172ca4a886b09b955ae34f86a50991555e4a4841d2aad4e0e03a858d270555a6077848d2609559e349869f04ed5596162956390361fe2ab0c7670add557e07480c6a01b08ec806555d812e0254353555b81e61432aacc629096a1082aabc70122d954260779508aaab0bbc017531383964c4aaa9c3d928e555460748504aa9f1b5c22c954d8d661a9aaa5d443061555260ba802ea1ef055c87b43b18dc60ec43d4554785de0bc484a5545852e039c861447588aa11d2aa1c7250e561e3a477c5670ece23bc2b255418bf217dc39787290aca54fe220842082130344084553d846a0f0c13a534b8f8e1f74058800b024d0ade03c934a855f0adc34f82aeaa770914164863304f554e648087a2aa6f23e441f9258a1af435c2608aceaa6b0b241e5553385da0e347f455318cc21e4aa96c6bb09294dfe28d85a2a47f079c0eb513da47e126a24bc49709361adc02c50dda10a3f441ec873505e600ba86bc4c11f6316a44ff4e7b81ca47424d5c027005605e2260d0dd09811ebe3ae8575240913062d281bf14ae16b45e8845d0b461cbc395872526fe146428d9063180206644d689ab036e06ec0b98197032a05c45d8802f2a5a13040408b830ec239ec60e8fb1227a308c3d7928321ae2fac6108c190aea1cec902513d97060e648568fe72a62131273dd13d1cf6308c1cc90ada15a38da7d8cb83183a142c3d78c232a621b041018fb0aa631af43728fb196363e9e12188f69cf744f46ff8de59fce308a260c725037e300452b85ad17a2130422784f7088254ac8fe8c1d1842305432585751cf63f042a68fa6898301fc39581bf1802295c2d68bd1135a06dc0dd85a52a62410424a84c107e242fc5f58c152a561cfc61085750ea637947f38c2321ae44f460c9205183937966f28fb1094a3e92a98ca570b5a1aec5e850dd8b524372a96c6bb2a5954be3698634aa571cac392878aa1bb16942d38a3d08ba43740cc81bf036e1eaca958a72aa5b16542268449092954ae2d38a3d08ba169498585a30a2629342b985b51f86393c2ca853108923e7aa62c43307ae128ca62486da95e128c43655298f7622342c15527898e447ca7090430dba1312a92c3f329c20f6c25f552386ae5486a6a8126aa3f107ca4d8422a633043498c551d810a033c050551b8d6e185aa8cc3d729b9545e25194dcaa2b10dc3dd5513a65202aaa88c03908661eeaa87c443010154363c087870201542e23584dcaa13122405555078ff206b2a2ac0ef28a9541622786b90dfa1a02a81c5df2a0305942ce54ff88a253e213fc0ef091a4bd47ed427584ea1a6413f54fd85f20d4aa7dc12b225344a420454f982ca522aa7bc6110cf953d60cb9374a613059c98454f38c62083aa78d44129df441c0d954ed88960fdaa75c445084553a60cd81f2a9cf124405554e582ce1e242288598a9c703ac0555051822e41440d554e187b210fc1f954df89121412a5dc4490b2921b6437886d1096440ca5d94dd885a1012a6dc23d010153660a28229024e535e1ac94d590761f92a69c1950275534604280cf0161533e33594cd8d621c1285dc1ab21760d62a65c443083d53260828138a98f021c07180aaa98b153420254c3846e40b2a60c0fd020d52fe37087aca97b11342f1859aa977003c05054b981123f6aa5bc0ff28f14cb6024932ca96b005c00e8080a967073c17b54b1802a006c040504ba096046a191c10102350c4e19183130e6952be21684a309b952b603a80790b3952ae22680f30a0952a646a88b50c4d529e00580a0a097412c08054a589220fcaa51c7670eca108aa50c31303e50c9611e867c862b047418a83250e69527e2788f78a93b0f6488f841f29371b7431b5499863a478a046c31d0231022e045808d0d4d525e30883f4a92b129c058531b88964c6aa49c28d015d524625280b0a91f0f5c3108406a91b06848fb42e18d6a0b82a45c03b01d60202259c4b309721a9a3d7c6e10f5d52261ee83f8a2831ac48a042a1897612f43534297852e0a84353548780f601f4318867e8c1f183c19a54858f7a20ec1a9548390160802a40c07900ee0fdca3fc02d03e551f6110833b06a551ee01380c6a8f3058408d500780f2401a0f0c21703920782002c8590f7600142024d2b81ba34aaa3bc091052e031a806c0f5201951d601c84350f7551ce223848507e551c61928118a6c3180c454c8a9116934de06b93609a5b34b42e48d36a8df023c84250b9a1722942a35c6a328d533066398cc119d60c0c63c546d81a231a2a35c27d25e209eaa34c46f01b60292686c2ff0296045a5ecc14101f6049a5a6c64117b12d2e2fa85f716932d245a686471695) (ReplayFast.packedGroup 6 0x10401f861cac035804b18563b8a2258ea93ac51124e95a6e0e58278ad3318fc87f5697913257fa9ded19107d64ef2b3cc57526a743fc819d6790a6514ee0f893530a7640cab4ac65b10ad5a4e131832aac5f126cb17849caa5310f4a9456918b5e5932b47c75d21115a36aaa8734ad171444b23471b8d1a1c6c1b956898b0e5a1e3b392eaad0b01f428353a984124ea2b41c5ff07d94c1e2c89306a71f1c949c7568188761ee2b3fc3eb08e959f608a8952acf71b9426256798c7e0f947f656778eca18d2b3ac7270e5a1e42b39c7750a3e4e62b38c04f00a218f2404c6a504f107f60fe88090fc5587635f961cacdf1d5417393c8acdb1afc32387510c4959ae3b593e2acd31ae430c510da21a06b2b33c6b71fd94afe95f8126accb191c3a887768ff721243fd56478be6591ab31c101023d4546015802d22a159862678474acbf4c640bc565d88c6429ab06c73f0d5a58348c8565b88d2119caaa802f03ca0cb2b28c45d2ca15966299965790fa236287fc73b21fd57fe39d95fea4e7144493951ab8dca46aab2ac3eb2731185e9a983e50c2d594e43794ae8a770f94087853aaca31394974c6e5097d185e39d8617066218fc08792e8a1ff1d4c87f564f80f61a02974d2e90a715936aea900091931b0c32586ab07d6133c9cc88c90dd9592e11782aeac9307c4b168027274d57ae12295ed2bd6416c13b56478eba235a838c28f20e21892b22c1230add590e3238c26ac832e1cb1fc63f10ad573e17795ceac7b1b6c3b48636ac7715d429b561b8dc2586a9e4c73b279158e622483f2ac6f0534a9455cf848e573ab1ac6970d4a09f2b0dc4592c3558ce01f803b04e958c69a9962b0c2d49d63a99274ac5f13d41fb562da48a215cb15c44b07e54a6635686ab17ad40ce3a492989d3b1acc8194d7d9c5635f40bd8e9cac5322e4adb5627830e062474e56258f5e299ab11c15f261558860fd8b56ac3f29ac537864714cd42ae36190aaac3b191c377561b89ca13127f1c7491fc5586661f96179856190c61a56158c9630e2b09cadd153a07ec5405611811602aab07d3a7011209f2b06c8c90ddd582e3df88a6ac131a4c34e8494ac0f11241fb56058cba580e3b286369fc71adc7f68fe30c2d58060f4802e87b70f6c1f9487380c621cc26e4e3f8e8a197490986170c3610fc1ec86b707e538d671a8e3f02fe060c6a755ff8ea615d43bc55fd80a2106c01755fb845e0832afcc07f0b3157de3208c3cabeb228c46355f385620abc37291d0826f056c09b55f1841200baae5d5cb0b4557be3238c28abdb09eca6382aeabd709eca63929eabd3505434e83e2abcf013402581a2abcb53847f6844528254ba69748774abc7411c827856ea827504c33f8fec8f5f1cec3d748858ec217cc20194a911b20d0c44285549fc707a47f155e19172189a853c6e5214d4aa632587390d564e4449982bb11fa4aa413b55df85be577635a8708905f090c17581fb068a0a3c408882ea7431c849d05235848e48d29d4c6df05624ea431b55db8176131aaecc0fd026d0e162318384abaf11a401755d58a32119c2d155d38d761272ae8c45d20fd573e0f281d6ab9b1acc22e91b92b971cbc353501389f6404aae2d39112660af415f88fd2b8a204402380430525572617582432b8f23e441f837aab8b24cc47e88ad273223ec44c93910c961d3cade877502a651d441c9038ab871b5c26255c18d6a56fe1248276ab7b192caddd2e71265459e0fd91672b414e4636086ab1266192c9c855b98ec61ea2adbc64322e156d636c8245059a1ad4158833504ed456e8ad915eab67091435a86a6ab63111420f55af8e82192cac6509b8d6a118c84d55ad8a2646e2ad5c6930e421ea2ad4c025048e4e9aad3c64b2b494d86355864126c25682ad2c39d2b1a568e9688932a23313fc88c50cd8ebe07ec86695a0a1cb1d8c87255a18c8245c2acfc1bf074a0f3aacec34b079556361a787550eed561e11d9586a95317cca5453878ce64e1a977c5f725dd004e0228012a5231adc948531f80824c7a9c1c44d270521b606d886caa470514a91431582be0c5263ec69518f9001602480048fb7052c3ed52058eba481291ec5b524790f8602883e0a7af1d6c9eb557380ea4c2aaabc4392ae551f62209556a763050ca3e412f80de04ba937c0fd24dd4e2636693b0a6b708f49ad534f88a24d3a38ac75f27111a263448714a33b01f48ce50678d2a419a9fec6c127f943de02690f6aa7b08e4a9e549181aa5242a4ac0d52929523e21b948ea93b10fca4e5465842e5192a0cc6b528314bfe06792fea70305749c05363847a4d8a9b5c21d26d54d662289358a66b08f499a530188964c02906c765241949ee1c7927aa3d31d448f4557582b65632a7bc23729ed556611b9574890f113c24354f3888a5562a5ec1652979528611a94a0a61308f498454978896525aa55c23129e5529622494a4a8d7178ca5552cf842e4b3aa13c695284d4e663559398a80f1a54a35535d82be4d727e9c6c91fa54b7e06a92dea5bb038496e51d78eae475a479c75711e523960a088e491bf1d5c46f48cd8f322332462c03d1189281ea038a06ab0b038cac2559b82ba4c2a004c0430011016621f8058a8af038ca2b5599889250a2922c7492489484621f921089631104258505b8396416a82ac43f20a9565e37280c10571)))) (q (q (ReplayFast.packedGroup 6 0x5cb449988fd11f623e44559111113220fcbc2978106965e1c15d90ab119a2c2a855c6ad21561bbc31f864710ae309c9538beeaf0f0f4c1e581bf07655e16164978387320bacb96959f2e3a2b5abc0c6e90eaa1dc41a387792cca048c2b885690eda3f5c613577f8592567abbec23722315dee1e982990799552e08a954aaef30b7c1e957778be64c748b857758c7e44643855773a78217b42c290e2aee3198c3b686d3082a18d2bb7c4f90bd55db616a959ea7bf24cc47e88ab0d8256ec377834b27bd5dae5a2973114995a66526969914c159662f883eb2cb15da659e881514795bb628b908b2dda00babb1c6b721165d8c01754458e4a46e29eec24927b9205644c911110461d5439d834f05ce0454ad7958d2cca1de41a3830d0c7e15c409181d90ad2159c390876d29c2186c61344ad984e4a145f7409d8eda15a204dc455099e42ac3768479044e18fc04e809b278a0b041fe8815288a12b2bb3c5b917495b86289876d2eb65b842b256798d6e1d24b3c576586be0584197576387de1252b3cc73b2cf15d860d88b82a5570d3c955575f8b62168ab00c6b10e92580270ec34f022a0e2c70e554baa96239aba3c6290add582e8c885112c1506c60d89747159e0ea4611575d8be25d22badc5f725115d660f89245092209d2babc83d11cd4f1636f93c4aeab0d3caff575383e21d249cf57518d5e1a42ba3c1b12e8e0e84567574f8bee1b4c74e5747ae8e2ec4b978b1aae9b0d3cba5c11507160c2aba4c2eb0eaa1cec28888d710822332ba3c1b1074a2b3a454d5b71152476ab60c73b2d815d1635a8704aa6b1b4ca9a57438e760fac9cc57418e9234aab71c6d32dc558ee39d963a836306c4b9fc173159d4e7e176939eae7b105c1f1573b822a38e2b9cc16303895cd63699734ae6f0e74b6257358eda5a8a695c5750e7634aab99c2c92e395cc61c58688adc30bbc20d9000a513144c944566f89965972344c34f07320bac3a7879927961a24b374fd7a48a58b442b81f11fae009c03b823b2dc15cbe12186cf11ed57ae16495eaae5b59cc499572b86d608d4ab39418ae5307ec420911106895c9e47d87a4ae4b0fac7b8571b805205e2b84c6470eaa22dc44c966d06721ddaaf0c15b2b25486e22a86ed243612aa8f2c07701724792942c5132e3506c694295e1176106be0d7805b036157865c197092bc21e64175909d183a300486c8c192e3f17ccb9248858d922212b84cb830732308aaf0cb8307320e5c5678c232d3a2c6a85bc4e7216d220eaf08882addf17dc36f9034a75309349d455f18db2144c2fb93fb08365bbc2d885a30d4a11a40b695f105615bbe36c8e9d012a0934b8453fb8eda144c2b785650c6a04c4ac95285a50a4fbcb775285adde2e0c5d882eb0e76308c9fd8c19212623e441f837507124a129fdcd0905d61d549fd8c1d12661b0447c9673107e3054b938f850b62117435b971f119a1b7c58d572794ae435c754818506e95c9632396a0ae47191cb90c8cd220a45c29fdcb8305d64fec2d88fe117d61b3483d88f9107e1ad416f88cd06ea2c6c1c495eaae3f5c8435353fb8da617dc74e824111ee1b349fd8beaadfb44bc157823123c954d635896fca50b34245c187551832424c47e88fb1172444444c9285183a191cb329171069654d458d528598322e0c16f83cb2e3e0d2c9428b1aae43090447b571f8db256cc122932b203a0ac2b8ec24527355bbe3b88c010b265bba9e8c5232733192c9e89398a3b71cec8ed571b8eda10749f093330add5c661188210ae2f07ecb3657158c8e188ab89c74f21695c4643e8536ae1f0b7c8bf56a18e761444b50570d9fba24cab85c5f70cee34eab3cc5112cf1538e04494e2a6a70d2c1e84d2b8f7e21d4470935291830b5446043e787ce34aa97bc39b0d9e090c97b570982da00bab83d55d02f143d639d85110aea1efc87a56738c9617c43a787970e7623f447d88ad113259cc46b570581821b9485386a505695c0e357929b2322076431f95670e095c0634e9062adff1fcc0d956fd8cb61c12b7dc2df079d5be606081a2adef441c09656f58d3e09eab79c6b11fd95bc635a8278addf15d47c056edabfa5bae1f783e2abaf5754aeb85a2add31ad413d56e78d8e189ab72c24306f15b8e3a985750a22220444c8551243643fab70c0ab04e95b7e831869d215d5b767b08f6d0ee63ca2b6dc6af2d995b663b58734ac0358c4b0056d7862e1cd2b6acbd10b5a295ab69c5b11fc15b46289819f0ad15b3e01f803d06655b361a583eb0e76225c43c929b232207643b9832b021e14f2aecc1552bb15b2e20e876d0dba505229dc6b90a7545de49991772ca95b2605e82aead8f07ec31356bd8f2e5af2b54c799107e5aa2b62c6cf20f55a66b4c8856ad8723d449949a5934a2b0ab60c64b273214a43ba56bf8db240d29e5c84127955af6344871f11ae43449e5c8fb27951a263468688ad77068c04780c6a1531b6485456b99ec23d3c2968e30ad6f021406780a2ab671b64ad956b588921672b59c4450acd5ac62b485670a2a1082b57c17702ea4212b2fd55d2cbd5ab67608e4d02f63652b55c51b02f10e061c086a6ad531c6c46a56a788b21262b52c44707f54afe07d8141257d5a8eafe9414ac9f564c228964ea76b1d549da56a18ea64b8487f569f88920fea461c8c308e95a763b583b0ac63) (q (ReplayFast.packedGroup 6 0xe6417593cb11321dd431f96bd0a221a24aca92f70ee238745ae8b450d8224ccb96864711fa2d2c5ab886310ce22ac36f92a7143640d459f85a901362cf27e7c3931f9d42b636b90b693170e643aa877120f6435484986cd1a523f9c5f9898d13160b5455f83a52be13f3e25681b10eaa1cec2be838907320bac9e588990eea18fc70e88ed8d6a44ba40ac5b709a2175238dc6cd0b721e92256c4ad0e760e241cc875505d60e4cb5e85112ed512b62568fcf13fd12b67e78393102a56b439d838907320bac16f84ad0e362a34855881f2eae2a0238dc6d90e760e643aa82eb0f322acc35a95df0b5a44bc265863f151a0d3c8558825103e20a4431883d11da1e7c38d877b157e1a1c38f851f08e942ae39d82eb2e993f3e1c9881507123f3c70e904985be45d435a9159037e1b6485588c126aa55042d095b29f9f0e4c1c483a51c3b1d5417592f70d122baa256c6d72b5a128423184ef22b24a1438584bf0d6218fc1fe8375108622b445c88df17b646442564d298d9e5e3240ac38907320e4c40a95371265205639d82eb14d62d741a7974b103e20f492c479b833e15ba13fd76104fe205470e82df0f3531ee2d7976e8f370e643b8879b037e0704a268c7b077a0dac03f823d0b321c2c27785e1232e42b47c14c7bac421e6e1cc82eb0f2e1d5439d877107a60d2c08c879b2b3e383cbca85a50b5e132c27785dd1f9e34a41c581152e9631ec40f90f5107a239c58b4d298f2e2bac5a28b3f2e9215d42dc8d289f9f0e6417587970eaa1cec5268a0d148e28f428885750b7211547e78f1f1a520a24ac5479b87a61dc470797950b5e132c27783d306960f3c1cc82eb0f361e5c3aa873b0766465c5658abf1566144436684551f9e1e9405688fb2222591c1a28add03ea40ba7d3c245056538767d382c907320bac3aa8e1c9f4f0e6417587552ec21cec7d381bf13fe5dac28896bd07162a327d3c39905d61d541e78fa7074a387698f97310e762d7470e8b449f4f0e6417587550e762b7cbb58e1d8a225d72707d58902ce17a240ac27f2ec2205416f8e0f037e51341e390489c1f56b428983990eaa1cec3b88e1d02320d2c11c83bb13760dac03e858902b217b42b485670a0e1db425b93df260a54ec7074e1d87321e6c3aa873b079a0b241d991e71f4e0d3c70e95bb02413e9e5ae8fa715d5479e1cc8a6b141a5724499481584fe5d843b888150382479cb4c836b047a1c2c2f09769a0c65cae34b869d0e095a668f3962183821e6cbbe9786a3cf51340e081bf2b5a144c1cc87550e761dc4824834b077a0dac11a823d045e5a64b1091e71c1d588615794c704e941264ff8e1d15192056bb095ad0a2609fc1cc87550e761dc41e983cf069641241d288152a965cacaddc51305d6162409885690eda56ec42088cd06ea587e1c58aeaab770bac4119111068a5d2cb108aeaaa975cbc506481582320d2c1cc82eb0e764c7c707881516ba2c9c929954a902b0e6417587550e7624ccadd975d11fa23ec31f886311322054bb492a70ef22cfc35685ad0a3e5982707c34b24a2587c61a8b5d164e494c08a81fb1c1d4c7e5358a0d1f4f1b047d35049879e0f4c3cd83b320925df40ac931ea0931dc41e995ad20920dac11a822f048a09d4ab394c705655d963b686df0c6d5a669ef91e7aace49a2824c771137656b4289807d0b1205642b385ed0ad2538482485070e421db425b91e7260a091413a83290565587e3aa873b126656ec47d8647102a2d5a9efc77114d6587cadd531f8a2601f42c485670bda15a4277876d13561082855d0630bd21a5c984912e937701dc03a836a84ff5d843b890ab2f0209fc4dd81bf263e0b7c1cc82eb0f2e1d5439d93df0a2215d4b4c975d164e2f74ba485ad2cb217cc6158c352eca27544e888570cbe46cabb2c35f0d7258b492281f12c9200b4a7093a10d3e5052baec797126623ec47c88d7107e1a341bd569994d65cb449992d12d314f7e39d8c09179e5cb43568c052c7e4f7a98fc5af237256242f487250e665d924ddd7810f360eccbc8839905d61e5c3aa873b1266341c47d88d70a222b2a13fd7612f020e64175879b0f2e1d543b8978706960d7c1ae9783037e56242d7979304fe58ccbca84ff263e446492289a112725d744dd57958e1653942f6427f8b4a1cec6048bdd0a2215d4b2c8c2b10ae4e6c0f894e5049609d413f85ecaf271cecb9689332b7623ec31f88992bfe215c6025783aec21e6cbc0978706ba0d7c1a5879707660f3c0e1978315be2b2c49089251502446404097490e16198c336918caf070e6417587970eaa1cecb9689332b76341c47d863f11ae215c2888c04af030b24acf97832f015e2e35988c0ab1317a4ac485eaaf0b095413286a6a1575d8485597852f160b7cbc7579185be2b7abc5d0ab2b5a1e6c3aa87712f0e0d7c1ae96332f1606fcbc7979109fe4c7c88c9245009a014448a89bb12fe159c2d683eb0bba3e72bc8c6b50e16577c2f6869f0da61614b24867caf1f5cbc593578b8f365e1c1a5839905d60ecc1e78f0f03862b7c35a91590192375cbc5911111f65cdc83d978d8d9a2c42bc5c34505122a02bc4c3b3079d5e16bb082c92156567cbc0d78506be5e02bc2d59f07a60704bc0cadf2efb0914b1986b50db22304897827723325df2bbad7750eed42aead6851307320bac3cd873b0d82) (ReplayFast.packedGroup 6 0x6c42be877103fe1d5417587990cee310439d8c330c9646149cc8fc50a4e52dc728409baf1e59bcbcb97992ee607fc4128fd7013617d43a4978d25120bc47eb81bf0a26278c4f38bff2dc2575c26785dd296e3ae4722817d07263d6a7ebc51308c63f849f085dd24592096bb98825279a59bcad681ff0ee23f5c5b04825acde56b4289857124ca4f243b68565083658b404dd7972f321ab4bb981ff17fe2d84361838b2156209440f886310ce22ac41e914f01362cba9e4d2652cde5e5cbcc95ad2ee607fc3b8979b2f3a5e7c2f986bf0c8e1ab40ff875505d61e645ff8b61099e0d3c9e496ccaf3f07fc61e579d8ee256b47eb966ea4cb15c4b3797972b5a144c0ff87550ee20bac9f08c3d0c8e54ec7eb8b2f16c20e5c1a792649faf0e4c7eb579b87120e2c7eb8b60acdf59bcbc7c1ff15cd59bebcb95ad03fe1d54b3785712f1e30cab37d7972f3207fc61986ad0a2607fc32588c92caa2ffc453889727c220f44658c3d119a1afc597966f0dd95e66ad681ff17c55e5e0ff8c40af2b030480148c388aa230abc9c4cd08e95e462d38be297973f842818fb909a213545e5578fae862f8abc6c74905de4a229e3c57d0d56192c9ed93c717fd5e2e35597818c964f6c9e3d3c72e6d5dd603a8506aee707fc53947778d721cec1c98776ae9f56b4bb053eb8d7e191c9f553cd8e761d541a790ab279a1de2b9bc6c309a21bb2b6dc39715d94f4639d93d123095b3646586ecad970ea486c56498eaa191cb8b9201a40246a2b21c76b0e6a15bc823815b26ee04d2ac6cadd0c8e2b7aab7c76b2a970ea43d553eba7d646a29fdc6472eed4b86bba83d2a57b5dcc38551e98ef20d3c5b0514f85d6453a819c7bf11c621d481991a897bf1cec325965917bd46162f892e127b5435607d92bca06b090c1b94e1d8eda38727fed3fb25091dde3b881f110ae4914b248fd72b5218fca70869f048a1ddca0a834b27413fde31f84cb2add3f66123820a87eb0f641fa4bd78c7e23b24c5c0bb01ed1a262da8fc2895b1344379437b89aa1ab4379427f8d821bb20ffc1ff04fe0e643aa837b126641ec86a97370d7a34a48c285b5164e118c2fb8b170d6a5b2a1bdc27f0eaa23ec44c91a917ae12b447c883f03fe190c325868907320bacb97837b16460904ba7468983fe5e3a256c8fb113209fc3aa91a903fe12b4b978b0a895b3f6413f903503fe262c31f82eb0d121ad416f88f9107e12b41cc8ff70dae55bc279930506f6090413d4ff785d60e643578ff72e5e2c427fbc5b70b5623f44318ff7099a23fc3d888f9107e17640c083749fb307fcaa5468997ae07fc344978e97af07fc81a898bae5e2c7a344c39905d65cb20ffc24504fe16fc1cc875503fe424c34486b5131654ec8d585f715b907fe256903504fe0e643aa88fb03fe22645eb96ef1ffa46a412286bb2dde1dc47ec96429ffb2d3c5ab864323512f5e47d889903fe40d413f84ad0eaa3ff48f486a90d6a5b348d488ff0f6223f443190350c962984ac68bd6ad9b28e45ee8c2b0e765b328f4c1ff206a3ff447d889922220b2413f84ad07321d54175923523520b24122827b298e09dc3aa863f23d2590c2fb86df205e022c0fa80ab068a03ac1a5977a8d1324ccbc58688ac87585c9549642ab1b09fc81a84ad2db6192c26a97810b5616fc5f785030b6e5632b6dc27f095a5b6cbc5d53b15bd5b6e2d585bf17ee140c2db84cd2b1b3fdc7ad81810bb147a6a6386d90e0e0acc077901d015617dc04541ff8e7a0d3c81a827f07321d5417588fb222222641a2958d0ef207d410e863f0af207fc5268a612eca47a45335035a06a5e2c47d889904fe1d54b6d978d10ae18fc8d4578dae5e2baa7fac5b71fe95e2e13f83990eaa24cc83d90d52e6e2c9c69491850b6a196c9538b16adb71cf41a7827f0eaa5e3447d5035895a5ccc12286b90bea09fc1cc875523565b6c59f86cd20f623f4455978b2d7e40d45ae86df09a22d5c32386ed0d0e23dabc5d78b2bd55b6e35c82450bea46ac13f83990eaa0bac1a7873d2db65e3644c857d0ef15b6e47d93cb20f60e2c3668a46ab6b169cb6d4ffd84fe12b41cc8b4f167a3ff45ae95b52f170e945464fd985be1aec122827703d61aec16f8fd904f55b3644c96cca52b1b5c94a578785920e941e45783963e2fbcbc0d53b15ad3f6636c912f1182113c077867d0bee3f62bbac34b06ba0d7cbba576f8be21abcba6427f895a0db413f576b85be5d7635a9158aeaf1a7424e574d8f321b3c1218690ad9b15f4b668778ae631cf4ac641ff91f62264888882307321d54175834f0e7a0e2cb98830b068a0d1c97b81ff06115b2e96996caa7b71ce49ed573187321d54175834f0e7a0e2c3bc889927952f0e26884d5178528e62d385a914715a6620c84c8ac430cd4a9a901cabe301340989118a6b308f49ac52f38d6a0b7c352869d08d209ec97995deab9353dc24a55bb86be446297ac6b505be09d4ab392f4ab2b091413b52f584ee4bd4aef41ff8af207fc3f288e4aa7703041d282c90dca4a7a0ffc1c903fd4fee20e93faa7bf0b5498fc3a522e9479e12286d9059a0ac287ac4f92f1542de1d282b0a0930e9482441ff9016200c0ff91e903bd3ff626a938a9fb3022c7fe4fcf8b6e3f6270ec41d0add12b61c984ac8d1324cc83d86cd17ed12b67e784ad03621d5439d857d0712))) (q (ReplayFast.packedGroup 6 0x1b7402a451d846e0caa04dca4d0b5a2f3a049c1b101361cec3aa877105d61e6404985110aea14741a795ff11c623546788d2f02ce57e41b5451d8126185c0d88799244a470c5ab877715d5024e30b81b10126026c39d8755168a0d3c526838b022a4f3428e94372386322c175879911ae1c7c4208829229e4adc5044617a15615d40d881ff14e64f345b041b18126026c0ff87990362185c3ba85ad244a470c5e78bdb16161dde2f997488eeb07fc04981b10c2e026c39d875505d61e645268a3d0a2248948e18a67141a591cb8f9777072e090c45486cb03f6203c535863f14c20a3c36a86b122c5185e53985ad17c506c6049809b0ee2185c0d885930afa435c75d85c51f85185e22e87750126169404d873b0eaa0db4aea92252372143c395851b21661e9c3d586930dc60ea40bc80892c5e1ddc2ba86168eef1d541758799180e2c5c9fd8c088eeb024c0ff8a730b525d8404d8c0f0aea14443aa87751866185e1c986b723721ccc0f886168eeb026c0ff8c0f0aea1444049873b0eaa0bac3cc85f127a2235c620884121ea233459746178e92185cb1183328a4f12a455b41e980fa5dd2049c1e9036215f43b8809b0b26024c28887771a62149c91291c30eea301c58b8c0903f61b5474e8efd113f07441094775a44a470c6039649162d149e049851101361d543b881e90b2606c43bb8bcf0eea1b542be8755244a470c3d38c07162e1c8429381fb180a3bf4358909104211dd65e7857d0ee2164c60484d50d5a3ed49f58503180e1da488e45378e421e9a0f4c09b0eee024c288850f244a470c8dc8c07162e2f3c1cb8243115207ec3658c05119a210c40888b9051e5c5c8b882bb181218fc36a94cc8127024c2f987772386489459183971a0e0ea456e40938eee1cec3aa82eb0f3223544718c5f036215f48d48779069e34ac175873b0f321d543df887518be06c42be853711aa238c8d4863f0ee2026c2c988d7113e1ddc0f487750daa34c47df85b108d61acc89787030e0a132c273848d012617542ed8d911bce16cc5efc17b25fd1dd63aa87770f320bac39d88d50ee2026c62f8593036215f44718779235218fc3df887503d214cc1f28775245a1d24687861b0d6e2f7c80e85b12b1a3bec1d483391ef91dd62be873b0f3217f48c287752d962b7a0f4c73b0f321efc43a857d0a66235447191a90c7e1dc42c981e918121b546918d311f7e30142d885ff1d3a1acc76c82550e0907a63cc857d072607a262fc2eb0e761e643aa88d511c61ddc81996a12bfe0d3c62f8d2ba44a2d5c3238b5d0daa3f545464c5f85d61e643aa90332d421ddc6998d2b0daa3f5462f8ad69a571e6417587550eee1cec81996a10f7e21d42ba85330c7e0f9469992650e9234ac30d869317be3f54ac652658aea1d541758799245b1dd436d8fd515ad34ce31f85750e7617f4b2c8643244a2f6c6998774a3d308cc1e950338eee1cec04d87990eaa0bac46a88b515960ea47ea934121b21b5458b8c072e2e3022699c6d527e5348e3588d2298bf1ac4ba04bdf8db61da431b901126251dd639d96172e3e461461341e98e764614602874911aa1efc68788e310ea1a4c3bc87750a6e0d2c31f8647021e0cac60381ef03d21da431b901104151dde3bb851121551dde5ef8c5f0eee1cec0ff875505d61e648558a7317c634cc9e696590be62d846199695187934ce3bb81ff0e761d543cc857505d6317c5f1965918661ac446a8d2b11c61d248f44c5fa1562f7c3bb809b03fe1d543b882eb14e64f345b08c5f0362164c69786b30e761e6446b96a1113e18fc69993c3187a190cba08c329a67132c27385d50b662ffa62fc1ff0eee1e6487a8b2f0b5e34ccba44bdf8aea42aa3bbc09b03fe317c3bb8bdf036215f43b8809b0b2634ba3bbcbdf036215f439d81ff0eaa0bac3cc88d511c61de41a78c4116c2461461987770d6e348e3a48d0f8afa1cec46a903297bf026c0ff8bdf18bf14446074bdfa45a026c0ff8c0f0aea2f7c2f98d3318822f8c61e8d2f0bba348c2678bff08c61b7402a84bf298e538462f846f1a1d2f7e3cc82eb0eaa07fc04d922d181e15d439d88d52d42238c5ef95ff069e1dde619877716c148b62d78d33215615d439d81ff0eaa0bac3cc88d50f7e238c43a95ff069e31045b091852cf230ca855c09b03fe303a04dc09b277e026c91290ab01361dac8088adf15ba5c8c54050abaade026a824cadf2e862b5a04dd22d2ee6026c0ff8b61071642ac9e6881f0afa20f4bb0914f15ce4124597522d83fe279c4f1809b0e761d5435a82df07263ff4619922d17c64bccb8188ad11d22b9c39d90630b6206fc970522d81360e4c16f81ff15ce1acc91a81ff13ce278c22e90632eb205c40b6899b186656cc59788cd108622e4adb973518793ff616f8393248a07c49cd956711ba092ca8495de97f30facbc94bcb8cb61862459c0750a09149e32191db272e46a204dc1ff2ee6026c2d685a92e9e2f8a04dd78f03fe5dcc04d81b1179615f49e6817102da149c62088b30bea278c4f38be316c25e34b7648b38afa4f340ff875517c630f45b0845d0d7e191cb2491a9165e23a447188b9115620fc31183fd2f2a2ffc26897370dea1a1c15d88b307125c725e5c46b0b623f845e593ad17f1149e04d81b10ee207fc3aa8527188220949e38c32904b1b747fe45278136) (q (ReplayFast.packedGroup 6 0x15f4bb04581977207fc5c6437183fe2da21b7c77502e60824b23873724120e4c0ff82f9171a3dacb898fb12ce616041b78371272148265dc95972411248e456962e8eeb56f4b3c820912465d84b2387370eea4824b81925f25a148265dc97130c963ec4b3992e711fa23ec2ba871d115a21e45d593bd2b5a2e6a3bad679155208244919761071a1d243a382490d6a4e5416f81c32b36570413d81eb011202ac27c87750e161b4c33e94f708a24822968c20912465d84b2395c5071a23f410496470e6e1b3c45588ad15be1aac32592e70dde180c1a582bb03b20cac13a824925a1571647d889911fa22b4593864b2caa43fc58595ad162d56f6b2382092b2e59e456f95bd1551565eacb9712ab7b08244919761049216943a3838d0d6a4e5416f81c32b8209ec04480ab09f21dd4385869d0da657229c5c39d13d940e62319190907307fc514437183fe1d3c360972d2b7a4e2c1b8822520720384ae2883910360b02968d57329713ec63a7971325a24f6a491c2090e9e3ec44919703acf208243a7879d0d9e56d27d8d6791f624264adacaa924be2a027d8d67904121d3cb2387370e4623ec44c857d23524f6c3bc864315522b7c56e838d0da656d4ae88ab2924723ec47f87b111320824b2382f90e6e247c491857d23521de432786511f625a52b3cc209277307fc54e50db882e436a450c0c111412fe69dc8bf8a58b15cc96256458b5e12529cac7490e8e1c9439187210d6a0b7cb1983d306260d741af93952ace446427f87052ce219f2581d6470e6e58ba57bcaf707322c0ab17c6b505be0e4cb81560d81da4c123bbc1bf0eed317e35a82df0726317a44ec87711390c7e39093d884131d1c104831f1886282457155c7ae4606846ff431f8e8e0c7c5de81732e654f1633e870aa72b1ad4ab38708a4cb1c94390856e863f1d1c18f8b90a43f118c0ce9191114337fcb91431f8e8e0c7cb978b2a904b20fc466431f8e8e0c7c57146878a22234a18fc747243e497c5de868704122e4417588a1063e5db441248a18e8e497c5de921f17220bac1d282090d0e59e4412d5c7212630e44508c210b6a16dc605882517f5487e3a3925f0d175d645de46878e8e5dcc34586870e8e0824b23872304862cacb5f95b3059a2f845c8875b07320e4c99581d924ca4e54453480186b6200441c488386920ff4b22455591061552805c79705d6402c3cf48c3aa32487ca5747a38c822b6a26bc2bf09ae1bca104c7a32e221e5cb2385f10e8e1c9461f86ab0d825dd461091b917c20facb068bfb099e16e45718c0b14de16b4b3088c310c2225c855863f0c8230e44ec817302da05c45de824316565d9410493c4ac1b1d1c39291b917c21e5cb2385f10e6e583447e88fb115a42acba08c0b0eb2144457188d702e658bc5de560da3722f84360960d18161d6483d8ae302e62ef41cd953b1655583623186c10d565d047eb90ab2c1a30e445388970eae424c45188cb2112237c376828707fa132c9748b2aaeeb591c3a38c3f0d565c442df85b50b6e2b8c6058bfb2e925d04231817318722ef4ac088fd2eb2424aac0c6c10e4a1c8445c88ab11be1bb41fe84cb097e15bc26395db2b011e8e3a387a32ee72ef40b98ae2ae9f15cc60547a3ae225d3c3a397590d821e8abacc39917211e8e3a387a31f0e23e441f8ae3074a2e444668b2aae9f1d1c61f57498e8e2092ba0c63f0c824a9c61c57378d821e8ab9ac6411fa55c46b8897338e8e2b8ab94c0f50a0d5c8e2d88fdeae3f15cc79057118e8e1c84aa58c42a0a30524828541588325052b85c7212a955a0e32097368eef0e94b418776addb1b6474e56e7888a08dc34056cd893216c29f6c6dd27d95b0601a80390a795a8620b856ead2b175c2ea814f01be5212958c3a3256248aa926c3a3071a49323d4c6e30f515a0e18f967985aa45d2b37c751240623cab2ec83906a5591e3a48747185e591c3a4817315ad591e5c380931769565e47e88fb115a2264acb562f85d62e42973c74f25ce5c4ab13c6c30d8a2c4a840d08120f557e63238641185d56ee335870a90f7133422a887aab2f1d3cb6055958dc212fa8e7c08f239d555e25f94db8886108aa50c08f02f14fee16f96e8a7e7113ca6d53eb88c65e529e8c6e11fa93fbe26685b31fdd4f362da875921694f2616f870aa78f0ea494153c38e9e1e729d6c4ef0bd94e6e173874311a940660b280810886113426342038182118c9a286e52cba400c0d1824d0406110427881312032565a9a2c0c108c6400420b9002852b08b40e88295041543ce10b90f2900f1f844039344a733021405753978b3e1cd29b1c46b29c14cd609d81350ece4dda979c7870ab21cd2970cf211c3614b478a52af9d5e3aec2968e06a537156c2634827ae22209a3bac6b30ee94a262fa970aa4cb1cfc94d522d886e5a0a8fcc17b2c4d464627795c2a30b0354aab412f80ce04ba8b1c3932e651c6e3ac871aa1bb1cfc95750b38eae5b9a855c73f232142460259362a11b114499a41cf839e5282819d02d0102012c2634efb8e7247e276cc05121b914761ae851c84130824afe4d3385925652695c0770d01348e3598704985b190c6164d0f962e2c8c2018b109a0f133c4614cf1ad76039c0d14c8b85d65ca48a74c5f87a61c241ae95ba94130ea484e48e38e4242ca3bbc3a521191dd627c87088c2f) (ReplayFast.packedGroup 6 0x1ddc5ba8d07226a5b2c90192192f15341e0498a9c8eef481c8de82028e93080c390874925622d9a3a4c2030e424ac410187492c8e082480887472ec21ddcb658bb68e93082490382030e9244cc9df92028eef1d5432192012b6d1d2610487550e8e4824bb090110406591c35596492f024904903901105022e943bb8bb68e8f481c808828104060824b2387490e8e1c9439093bf25621e9c91286930d3e19dc9018d070c96024c5db81fb1e060e4c90fcead042148663a887551711481e10491332321341e36286ab237a17c45b38b750f32090c8dc96df16d216941f58d06a32346445be5203971a476e0498bb8a023080c104872120222be4049924d160946460498baaa1e7011c879518f8b4a418a834c75308061b248345133a49a080a87dc753231d2fe622284208b4f1abc85585a717f1436e35a92a09cf71a4c25f4203840639ec57350618d6613e4824c45d2c893f5e1c683a1079939ee1018209172a024c0b98bc096ef024c5bb4e1d8d6a44e262fc81120dd2e7678a85ff1d952dae3a9920696073d84454cebb030236423bacbc101262e52327c1971cf514de10185370412193c5ce809316d514de36d85368c9f080c3ba864e8eef1c9439093ec8eeb0e8c86c46518dba107470e819d0991193e0b98ab486df1d3c86d42038c9e080c3ba87770ca20dbc10485b90ef707fc5be46518412080c3ba86510eef0dbc0b9976717551dd610181730412591c392877b009a1dd462f91b9037e2e6c5d2897116ce23245dc8777160a22a45818fce98bf1dd4101817306de0824bb085b717491dd6101836f041207fc3ba97610b6e2dd23bac77b009a080c3ba81bf0e4a46e410481ff2c8e2dd44ae8b691192317a3bac725237208240ff81732c8e3f3c5ba8b690eea23241cd8b8d0eee2be23bdc2030412591c39b87250e4215a42b7857107fa01443bd817306de08243a796470e4a3f3c7eb8ba512e216dcbb091b9037e2e6cba18b0317713f5e1b782090e9e591c39281ff16ea25742db9761237206fc5b4974318bf2e34581c6d318bd080e104874f2c8e1d1c392872108c641240ff8b0320c23f5c5c68b8904061aac32595810ad223a42b893da84071c940ca819f009a1d1c7eb820903fe118c3a79647171a25745c486ab0c961dd4ac0839b11d22be49ed8203241141868248b03041207fc1b782090e9e591c3928b7d0aea16d4bb091b9171a5d0c5b44b03841207fc392836f20c25d84b9185b516062df2830c6d70e4a08240ff84632c8e1d248dc8777232213bc0d084bf00b22be45b4839b2e494126231817306de0824b2387470e6e1c948248bb90d561b0432590fb17563f5c5b38bb70eea0e74b848b051196418485350fb8e9e15d42da97432ec246e45cd504982e641241b782090e4a46e458197610b6a2eaa824c6d702e625d44b887252e4606fc62f4fd7a54e4f847eb95e11c39193e901864e92470e6c540464f8c9e4124104874f2c8e1cdc55990fb0d9a232483d8adf124623f287dc53f21f5193e824864f06de082439291b92ec216dcba48abea0932b2c327836f04121d2439285b52ec246e455985b52ec215d43a79049232e1b4c849c4ef2bbd193e10496470e4a44cc901874f15ba190c84988fd11f622b444c91db21fe46a43278aaca407480c1045133841244cc901ca9d03fe0e74ada513395ba1dd610496470c861d3c39b87250e421dd287dc2092c8e1c943908abf153a2b2c0ff95b5050242649f688fd2c522b7286dd5a327b51dee3a7877aa0d3190c9e748a191ea42623bdc6432406237a3bad2d721260ff447d8565113248620d4c1a9031d193e8dc976086df1dec327836f0eea08240b988a110be2c0e22e817102da1acc39287230e42487c273954f0dae01542b792cd0096436a450c2090e4a1dd41b791b9241205cc3a3859316062e9445095c71efe2c141ce8b6696071d1c392836f2372164c104920903fe2dd410481ff0e4a1dd41b791b91142571c87d8f7e8c9f1dec3ba82090e9e591c39086cd0c9e5d84904879d11f623fc44c87b1235218fc3218173160644cc0ff9068a2672eacb718bb6a0d32e24b718b7c96070dbc22e877502e6082483185a50baa132c5818fcf976e3a760ff8b8896071acc39187210da644cc74e82950e0d1dee3ba82092c8e193c9048fb102e61602327d44506df0dbc3ba864f0eee08243bd8af903fe05cc582477b84121d3cb2385f10e6e1c943678b030aea14443bd81ff07362da43d286af07d623f447d974d10f2114c83485328ef72c0c28882090aea1b3c1b787750e9e1e5cb2385f10e6e1c84973839d0f4a23f447d92d11102226446b8553240e0cdc1fe877b0c7e05cca978bb696071dd410496471f9e2c0c1ce92e782e62d9a581d64704123f3c58152d1917222b4adb91db16d12c0e3ba836f160605cc5cd4b0384121d3c36787a511fa22b45814fcf8d9e1d3c2f881ff07362da45be87a50d5e23f4456974d23b642ac22a8b890c7e4a9c5ba4b7183fe2dc2327c2092ec2193c4bec5a90b4e28f2327c7250eea5c8c0b982092ec24824b2382f90e6e193c42fcba50ca307fc5ba464f8e9e1b343ce88fb11fe21e444c87b12d8246a43bc8fcf0c9e19444be8b9b03fe5a521b7c2092c8e1c941b792d12ec248245ee86af07d6169cb918bf72f26217c7e752d186de0824b238fb12413))))) (q (q (q (ReplayFast.packedGroup 6 0x4d617285f70bf60be409a8ccd041e407403d8121198104d61728ceb05f217d42fd833d192e041409a807b02aa07cc6394135833e04d24b2c96516421cc459791e118372d845ddca7307162f024b2cb2112c92e3e34d86a3216d25962fb872305ca1cc4196901d0d361a8c4b28b2f05622ca61d28ae6964b4d246524b218bee17ec140821319ae07ec4d1493d99d632a40be8c51130e31e249dc21319ad0b9649d8d3b164224ec34d86a30d2a2c941728c1b16420d2c35187310bee0aec1dd838705be30dc5c78bbb0ebe1b2c1cb882e85cb306c5908cb902ce24ec34d87310d2a1c8c66a823916520d84b678c2d0e0644bc172844d127a0202594c2391972059c1b58cdd05922ca266ec695197224ec34d8703225e0b94896844d127a403a66ac695164224ec34d86a3164b17d42fd8705185a0d9c1b081f304ed2c8649d8d3b19a233741da83c1127643b45908cd72ea63422590c5f50bee2c945948641164132e649d87290e461e2c66a8cb899bb1a6c35183c1076a0ac266ac93b0d2a1a6c89c4cb9985a34ea618ccb9195d30b661885f50bee30fc6168c36997332943108cb898eb31d469d4cd18bee17eca0f4ccf94e616a46114c7599ae188468c4c1b8bea17dcafb4bf99a7634442ff8cc6967705ac0b79084931f3374670493b8bee263cba087890bea24ec8f5844f18360f0c2f6498f931e5d041b0942f0d461a5413b498f847a17dc2fd820f0d461cc41dd83c1070e263c66782c9139b2e5459783971781272eb6d8b3a931f2e544c789a38bee30f24c7c1fb12cb0b24597493bae821e2434a893b284e25941b482e5270d2596394869b0d421cbc2fb804d009601444e684c30ad6263c86489a292775d0460d87890bee17ec11e820f0d2a45645fc90cf127617dc0268965139a24f4a1d81fb13463354648854519a124eeba08361219e19cc60d869b0d2a1c2428085f70bf608f41079045201e258c4e5893b03f658bc63a50cf98361a6c34a97410e121404351919906d24e1a60dd7490d36306c35185f70bf608f410790cea84f17d42fb844f289d306eba087890bee17ec11e820f0bea5d241b0836918365d0c22791eb2e9a509cbac8d08a84f24eca1357598bea17dc22791eb0e025d4e1438ce6ae9b17dc2fd823d041e335a60dc7310bee306c58e8b8503f6333c1cb92a517655d26ba086a30d2a0d841dd83b5285e09daba1d74106c250bc3c486a30d2a508c1e183c704ed509e49e942727fd5d062fb85f50cee08f4b14869b2bbd5cce228972d84763d2ab92cc1704ed34de8818d36a1db1a6c34a90ecae271a8c34a82df04ed50aea158c8cae230c6c13d570b84620832b84c221044a32fab81c7290e461e3ab71c39307a55b062fb85f90aba108a16dc2cd05b6423aafbd5f718652d662fa85f716b15a563ae8624a77b08dc9de845124fd2d665a8864116b12fd635f86c317e9337663b852d19b95a366638cf306023232b41c231211d57be2fa85f7187701e403b867a97f317dc2fc8bf8986317dc618864b0c8230ea618c5f50bee57bc618567d8dd6339ab3cc78f08a246d2a37c10528dd59ce39485f50bee1c8c33b82310f1e5956228867aac8f52b4b22c44d0a1558beb3e8916ac53113c7a5560596c2045453955e38d321a7c382425383625b3c12955e181ae05240bd81aaab9338e470d828b1b495706ae08e070306356aae0c17f2b81571e22691190b3943a622690e8a18f431c84390b2ab8b5d8461055c1831235aaadecec11f72172c7e355a99d823efc2e98fb8aaf31a4cabc55a398c232340bd8cbaaa9f553c6ca51d3886e474aacec5d10b9e3ed2acbd2090ef1560633986750101553e760817b26163932a97c7210e4a2b1aa87cde309523e8aa61cfbb1f5a12946f5544580ce01ac2ca513588c644d29fec6e108b213229fcc45527114f0e36693c2a7db1aacb4153db8ee216729e7c443089a12fa9dfc6612ced4ef601f94c2a73b110c083855d0056107a9cac6b903ce56a2973c17315bd2b1e02680510add2aee56385b915754b4639695e2a59b0b2413c52b18d764302950c3eb0b5a38ea441c75703f642641ce88fd11f622e4888888321654a16b0286b90cba4c4ca3b524da10a06c439a8519273a00ba920cadf02e62ee2911c5410a8a3a0290cc0ab0d6a022a903c0512a1d3d7608a8e469e9b067c99946518a26118c32892849c573d34715852d1eb9480682a85669c77045471d4d7b82f635ea89ac6e1099141be1cb82eb20de453c1a282bb07125672899c4592cf542962208422954b1d74552446983621a84234968ca0db14443ac96bca0231d5c3d24c8b8e561e9a342c75f191511ee136861c88ef11ec34284769e9717dc2fa867c9c530e649fe4aa58d9241b2464c46707c5211e3a18777822a0c3a36ac6d521491d4e1c897528e3b022401747178e3a1c5c1cd884723051d2604781a28a6f06c417696cf27f10c7e5528093152d080e31e96e70c6d06c60d882030eee1c8488e8abe841316fc2d841b184121ddc29b831f155206c454e47479c5214c47a5431f863e080a29bc7372c8e08243a3857520d2128410187250e421d4cbb08749119246e429b47498aea488c3a44753ac8e08243a385750ea61ddcbc58ade8a6f14dc5ed4777ae16080a3a4cc3520d22fda3a3c2090e8e4824bb082032c8e1c843a4836d0126) (q (ReplayFast.packedGroup 6 0x3e2a02dc05f155a016c68285e11999017e556805b019a017c4c38d1107ca1a54a63819720925ce202fc05b019a4c1468883e50d2a412402f460b9a220f94a15405f8c161cc4391805b0bea017c1318331155a03342fb885b038a0f140cb8cc105be2ca433b82e518da0354690485b80be016c556816500ce01f4398872300761ca42fb80a7210a05b464e83e105be26445948c9928722b2202fcaad00b60334394869b0d421cc42fb872310b6017c0cb92fb131e07148508165025e0f8425f498f9a220f9434a90488c17016c556860b01fe0574398872300be047442d8263078a0cb2305caad00b6182c02f8987878e216e6618c6501aa337a305d459155a016c06686a300460f0c1e38fda80bf00ec2fd85f919a9016e630898700b603640678c6515da036468883e5131d016e63080cf0c160334590805b164a0f1c6478c63194a0d0c6168cac80b72c8463080cf0c16016c63983c718c5016e5908ac52502261ca1d8c970c16016c02f805d1a222d2c1e38cb3194a30c465783d70a8a1024a7d885b0022520a5a5cb210c160f1c6474b21958a261c3058b210e524a0439187912876325ca1c899116f52c865928b211696328c19e8cd696972c941df8b4a958b2b14630498798c2036c6928b5118c203640678c652ae22ab40b2844d130e1ca4397856f0b292d46556898718c2033c5a8957118dd2d461e39281089a1ca439787230f1a15bc99e4aad8c1632ea4c3cc6101b2033c06d860b1a220f9435086950bee261c5568ac50bc6325c2ee8c8f18c6329c6578cb5196e4a04639854d08e630c424e8bcc958b036c6924aad9a4a1ca439785e318c655c42b749878e521cbc2b48c6101b2033c3058d11155a261c5a88c03158a323c2f08529193d300e68885f7196631ac67085e1250231cc4c88d2725b611cc5e64b519a220f943508695093a178465d4ac581b2033c3058d110bea17dc5628c63194e32bc9408c730a8a30c45e683eb18052b1668885e10a5234d24c3cc61019e036c3058d1107ca1a8434a84991962326c6348d1b032e261c68f4aad98c2036c3058d1107ca1a8434a8c97093232c464d8d1b1a3e06fc4c3c5431a2217d456283eb15591ff60ae81c48c17017c06b80d128da182c62b8c45250231cc62e8c4f2ae2315431087fd18923444ab88c5507ae2bb46238c5b0a9a44a447247fd81ae182ca368c57250231740688c4518e6313cab88c550c421ff4025946e8ffb34442fa85f7007e26c42ff8c4c8c1751b406f95f716a2099c0258c7319ee334c3058263198a261ca328c808c17037cafb946d16a231cc669804b0076021c84280f900b61ff438e8c9b0c1658bc19e8d01077633bab17c05b0686182aab8c4b72ae157deab48d04aae317dc2fc953ea503113c940556387ae10120fec1fd024d51b606e8ce698ef05fc4c38c76a16f1f543fa81ae997f089c1148223197e336268cc42d0f75344e21887ba99331ca43918c98997f1a8c34a8cbf2e22305a676cfeb17b1332e0738c2c8f831f040524b55847a42fa5a9d56305812d4606f946c9697332c5a88cec85cb17dc5a58b5505ca192c5a94d119a2242dcacc87290d361a8439785f500b2159425f8d191a4a34c469c84a31a25534e1c791e096ab17dc5aa8b4a9827304c61050b7a16e3442a27c70314d14f4e10c828927a543560a090d4a8631a6c34a8b59078e1c12483ccc1120d509e63a8998a70f1ca42fa85f70e4613e42f1867723d61e3a940c5f50bee4a029a4c5e320894bf62179570a5031c048da513984620aca875d439187e433e69d967d1a49344e2a08be6993b05940974c998f1e1a6c2fa86950bee19dcb9687089323264464e85410a86326264ecd130a9a3272864c15729a51c7602681050e3942de2239428a11f31c465a8189189541160b281c49a1303ac0e24d058d421cbc2d14cf9832a071267ad2fd013d33ae22196c099bb1ca43978cdb809a01442b5492b868624aa66ac04b25013346226945c999b12342d84cc982c211342cd4c138bea17dc6094cb98b8a060c0a181ac95db012c5764c978bee17e48524c93a412160a63cc69b0d4617dc2fd9431249e06640cb82b504251c762fd85f900761c72639c22d0536423a633c7f50ffe1f540a582210602519c08b4c51872650ba61bc085013d30b614f948c96b308f43c49628951f037c0d6493b808e08743db42db8e621c8c130832f25e1055634d869505b60554b41870482ab055434a912f118208c4b1441558e521c8c668815485cb190c3208c3e82ab05543c6413585ca33cc5ca8135067217dc2fd893b026a0e541728a8f1a761a6c35185f50bee055415882d5165219da5a8c3431929268e11b8276826b2e5409a89a3076e3422594c7290bea17dc39196790f192c962fb85fb045a083a1d5cb3b009e0eaa590cb2519510eae34d86a3075643ac59d496592ca3322576c03d0bf617e404780ff005d268e4d18aed16521a6c35182b102aa3412576c9a3151f0b9439486950e4618fc897878d1859268e5908b2e92cb0cf464941558bee17ec118820e826b2c844d1896519ea0b94398872302aa325c09a832f12a3067c93746458fe606aa09ac13515da0e945474155826a0b9467587310bea17dc2fd8723008a0cf40a28ccd041e084c154901b203a08541188c6719b60cb467c80d312a22d445ac86450585) (ReplayFast.packedGroup 6 0x12dc062495782c211242ce85950f0e1e043c4950d062a4d7428a951a92a711ac1ea83f2929b035c06f8d8e928f02ac135808a928b04140cf88be928701e403b867e927f0054395878b2a8608f49194937806a00cc6a4493182c2263a494c0152d5e4e32490c5b91f61246636188ab10ce133c90d491388aa1b0c2554905811e4092471c21b067a0d661ac94d502592376164929f055e416cab348db9c6205ec6c048a183620e44196482f81d24c823bbc6bb0496029c13c476982fa343238cc0150e5a1ccc563973d005d1bce0cf91f48d0300dc959466383620bc4199453dab5a4c1229ac1470251083626a84cf174102d629e87110a6901ce00a808121ce08ec3c64071802a03d480690e70f1901be358866b28ed01b60a685431926448c4724041851a4df400680b4807f1574083802b084500f619d8bd880773ddc6c1846f1edd00c6987849c8033198c38140178d261a7c13e4015802e006400a4017802a0104922801705be274200bc015002e0aec00cc3932c65005e4dc86e900e201cc00b868100de24dc362803113c6005400c807118c625c4105895d04860e5cb1e9167138900563bb806f114201b401e803b002a24da01ec03f0082186cad58618802b01b400c807100de1ddc45090d9041a00f400a406d8eee228486c871900e201cc417867a807b3e241468f0280771ddc45090d900761c643798017138219044d9401791424a0c3bb401591420054036806f002e031c6ea801900e201bc3bb88a121b2083400a806d002e031c3b4803d007e36ec6db8da3050e0c0c1808dc11b9e0f046e348a18eee0ea4490482f807e0104038807312d21ae433f861880771c644e840178eee005c41782bb007600fc6364017a7a2005c00a8178905f20bc8b48976905f1c644e8806f126e1b1437087ad072a0e8c4ae8971105e48944e2482f8ebe20ba3b4c7690062254caa589188ed31c644a2806f125200c44a9801900e201cc3b48763041a250c4a3867f234a24fa38ccc5d18d20e3c38c8c6907122574450895700621ac4b1888e312c52286037893112d626cc8a7910517951dde01889e28e3300c44f185fd00e201cc35a82df2276489433e46f38de626c2387c1fb1549017e02f8ddb1bba128c6ec46f38c96190c4df46ef8dae13bc9ea42bd87d638ea018cc9b007a00fc0188c6312ba25c412181ff11ba31944ec4031929a00c44ec873d11b6274464d803f008232c44dc86b919661862018c031007a00fc15e86ef1c190af646d896913721d044e886ab057a00c464d86cf007600fc4ae875b2132327c47e8971115a22ac1c78c990c121bcc6b6846f12f51bbe3778031193600fc17f8ca5077625741ce8ed28ddf0af4018803f1d950af60188c9b0d9e0aecb198389071e244c4b8839b04860ba464f87190e1e207c3bb403191b627444828c9b0d9e00f401880410dde0aec15e82bf2c660e241c78393122625c44a6839b048632749eb82e9193e1c644ec870f103e25a44dc81152e9638f471c83e90772446c70346ef995a326c367803d007e1bbc4a68c6306c225744b8832b04860e249eb46ef995a236c4e88c9b00de0064038896913721aac3778241048625c41c7946104162574349909911fa22e445595a1137a271431f96028ddf236c4e88cad12d226e4355803d00821bbc45088c7137a17fc71e830306023d3c1e08f308ddf236c4e88cad12d226e43558c9b0d9e00f401f80411c3658cc5ce8303071e1bbc4b888c707361c62656ccad13b1237646e8c9a995b236c4e88c9b196a26e46569390996b236c4e88c9b007e010435c92450c3a18644a68737196718fcad2895c99631cf4ad3895c9143326c450895c995b0e744ae4ca5807a00fc76783031c41327e17492f691bb1b3c631895d27ae25c246dc03b007e237435a88db225a276246dc03b007e327446d8970993b1d3c1c48c9b25ee0ba41c9894c993701bc49b4c99807600fc124838f281d320608a963a98db0e3c13a4c6b8da64efa634c03b007e2372632c38922f12f2e01f80410d6218645e5863f22e22702631c03d007e06c41c68ff0979700fc0208bca98bb1ad4896492785ce2602037c92712e201bc4ae491791fa22ac13f406f922e0e640374bcd83624882037c06f007a00ec01f8041048a2f34164896913720e4c4898279129a045435d897b07d6453471949bd8d821bba4b4c03f008226f24abc957012625a2623c75b201501be4ec8c4724be25dc038806f06d6253401e913f1c41315e02291d498ab36647d0846f1f79313e2db93c29363191c4d849818be2443a493c38f1799245e49390151302245a4dec74524852606627824512a6045401e803b007e01041648e3d04f21ae435d89811379313e493803d007e44da4c0c3eb1301249e49391c312c531363b592ea9893100c8324c4792ba024c4b849dd8ea2191c8d44927a35a249a4bbc95d129a0d3c4ec492782e6249a4b1c96313ba024c4bb4c458e7e46fa616c4210add300e23585b0979b0b24b19491b923a16e448d4b7b87ae018c42e930d08092d2e0748b4a96a708c422286310cf52d465a981b287eb10fc1fa4b4b888212dc2834b2581d2110425b947b08412c8614482c085871bac21d82c2958b417494f820a955b0354a88498fa59606c41914987a20e06aa42dc83914dd017e02f8f93094a3e3202fc4a9094e))) (q (ReplayFast.packedGroup 6 0x1d5c3cb85f3007200d4302894b123e3f5c4b78399104222d445b887711f602d438d85a51312419c2f54821920623cc7e9917103ea2624410893490cb14443cb895b0c0a215c4a5460585ce1d0c3df88750c090c1e4eb89c3067e26dc183879306d21d144ad88af133e240c48f81bf10c226242018539126a0e9443280c5204202e431982af203a51da432c9b70bda00cc01c84470882186c6c482711fd921860df91f1114617b2183c8af133e1b1c31f866f0cd6273c183895b123e21844c48539126a0b2498f4861837e00cc01c85e90bda169426584e512f211dc356886110ca22dc46891710de224d415d931e90431b94040902109e202f415986a509890c1e481834b06c20da4062894b12b6247c1738903006e00d48f889891fa614e445a89351042408418383892b3d22be3a289030b0e1d9c9459131232a1e3c4a5866f0ce2273c1a58369018a403c4ad891f05ce18fc4818037007200d48f885e90bda26242d29013201a25e464e8861104622dc18391710712567c49a48a389d60312303c66b2281151e2c3850e8a730e74552433f867e275a287c76727c50cfe28789c3067e1d7c4ad433f92b61cfc357803700721824457887d0c0a1abc01c80370c1242244f088a7114622c441488f10f2618fc46f83fd11e61b1c457887d11ea00e401a8607126a0cfc47787a5133e15042a3853891e300dc01a834b06c247b44a546078f2e22c441488a7114623d445685f303f60e748b890b311e218fc303879306c2252a844c037202a45bc49a9361139d181601c80350ae2161c29c8511133d143e4e189d712f2256c287901513c243d44e786410d56181445388a311be0ff43ab9089116220a447a88ad0d8e1e5c2f9833f0f4a181c4a5928b133e100cb2889888c0f0ff401b80350e820b9c469830d0a8e0d2c4cf858711dd0cfe01b8035067e0e6419c896f24be252c3a0830c8a1f24d4ad6899f240e278448f8173037e25bc918850f07361c6c4c4450f91f621e447e88ad006e00e401a91b90e4a143c395873f0a7248743035207806e45bc4e7895b0e7e4d828f6c2e7061947362b885e8a39313e49e44605806e00e43208604a37f1d0430451b38d7611742d792d321dd46b616f806f0cd607b43858fe521ce0da43c951a5867a4afa874c211042601fc0168420802b00548745179802a51ba1d5c01507552cee00a8b3aa2cf0054ae35155802a56028a6c015249911a600a8468a27f0054903513b802a4af289bc01526891c3600a870ca033005480c5033802a40ca896c015252944a600a95f0a2330054b51510f802a5b82886c0152ec5400600a9000a2170054aeb5101802a5a4287bc0152cb543ce00a95fc9fc700547f150ef802a5932809c01520250e1600a8384a1cf005488c50e3802a43da869c0152a8d425600a9554a1170054aa45085802a439a834c0152b0d419e00a949e9db3005476c5065802a500a806c0152019417600a93fe933700544cd503b802a4e4a816c01525dd145e00a8516a04300548e4500f802a47b2805c01520cd3fc600a91b29ef300547bc4fef802a4402467c015119d3f9600a90209f6300548714f93802a42527c6c01521153e2e00a903a9eef0054816402f802a00ba040c01501013c0e0d8819907720efc1de959b1fd2346c195872d05e249c43c68165046e19cc35a8f031e6352c40bc4f03802a019407589ab27252a960fd8aa49df710ac5bd4b6584f6092c124817895ef2bdc1ce839b16c93b3eb988cad11c1390e0cf9688954b2a94843871a9c77161c2f24ddd8be21d0417388d49bb706e47214dd98a32144c2134dd58d9a1d642d9879d1fca3fba6e7c015089a434a6e3c145024d07be03d807f0236048401581ef07ed37063b392f298d30124634406d887201b24ecc9d92625263e0b2898e9973035c65c4dbb80924bf2129c2ed04a536de39992d099f300dc8794b218d5e59fa39cc73920d109462d48b20812b025412849b1809226c24abd59912ad244e2678912955b010c556415782ae33e26d1c44f270d1c5e36787169b071cec9394685872e1a12659c743196531b60a08c6c92bb03a44ae4d6d8856558a450c2ed114100fe221803e9a4f1454b9e4d218d82589a68fc0cf2731346e0d892489a3306c4877432d83620cb2199c1b106650cbe0d8832e8e9706c43a54d01832e502267bc7230e4a1c8418a4cef83623bea670c73f2cb1337e12295ec99ab0b34bbe4cd3805a57a2662c73d2b49330e35f9166996b06c49cf4cb385d25d2a658c743256d32b639e93b4994b16449c14c9d8d5a598264dc01508a208ec8804c99a92a172c8864c6d81f6045a307c1b10c1d31a606f8d1898cf050407d854d12ee5142036c5c700d92c863a192c689871a4c34b84c2903b086440e8b2098cb014402685130ece15aa631c051009a31762899560979746e422e90df0d7641024f1c4e5239a131cac2933e84a30054128954893b3407433088ec938b0584a2e89c513a31d9c2ca49c582c24cc24e0c10527ce47da198c1b1066126fe8858c92937b48246108573159126e63329154818b00548074091a33e0324062850b0a0a024436c954c936700549f949b188621a024c7d0a10b3525ee0a5817b18ce040a4bbc7cd10b202c4007840492e31aac5c3496b82960c041a94969846a0c849fb935c92c700cc06787b492bb) (q (ReplayFast.packedGroup 6 0x1bd6228859a8d071bdc34186f4a9f7174478e54dfa3161e92840c6c104fe462c84054d585de0bc484a94bba1e60f8a986c33d29094a4e0a28df496130894584814526192c3636f967096134a4c1604b078dd22c1c5868b08a93f034c6d854898912525aa41cfbd0ba23f22a3dc1490355519e02794669b57010c6d5546f81a6036469e4cf599ea5342a36c0fb02550ec61d880c682b30564a645467a12a00bc0e583328c8b02c43e386449a270124689545f887a517aa32c19f027951861ec802ea8a31ae4a19c7451fd950ae02280350f6a50263ee85950a7e23928eac4430aba056c2cd4ee782ca52ea6a5c35d1a953b8602280e123a90c660d883190e693a2602480471d113b7e7708edf044e08647734edf9dc23b7c10e8f049dc3086c11482251dc1500e77482191e0d3a1e10e82291d0d3a36746821b1d2d0a660e5829890b7216c518540184525a029ffd13f08a2485a9d8c22d0415049e110833b276220cc41a87dd0ffe519c09353f782820cec01e94d506a53e761a781fb156d0036144800c98cf12a4633484b828a238a239c42d0946319a238c4a9109511b623984711b2a11b46c5447188de11c47ce44739f2e363c2398fb8a7e7370c2528f18a7cf530c25384a31bc14f5611082251d9529b60ff8a6ca78704c497547a985da1ea451853bf8cee111482a94128f531cb43d483950f551ea61c987a8a777111c28653a58e5a1c9c3c6866f0ce202023d4ca2907320e5c50787a9072a4e94a9d864f11b94e965148399274a0e545148399072e283c1b082c907914ed61b083cca74b024c538539f872657aa3d4d39f0f5228041cc89ec8f534e7c4f483950e5a1ea24f4c9e9072e27b29cfc2ed13dd2326464802ea7333b040c68d6aa40b161c2f64ff59fea313a6eecddd11f13f9690284ff0a023f9406282e307a14ab63a192aca727058c07989b2a72309149c4c5f50d721a9a935c1b12dad21469359098802b012c00a484b819e319a203c3d71096214499b8406a70f111c9a6532d845200d40a5932ca707095c13482a0a62300d4988537d8cce02029aec4912609414e077844729bd184607a8701089e141a225c1cb20a6013c22586112f0a3e349d2535181f651029a2c9490b124032998c1650b294c869c486eb067d209e1748115104e211a947c5a9279a4a3c9624c458c7e3112284c573279a16d428451c58baa4714376531f8b224c3e810931ea56f16b462248d991b221f4128420f83a6083a515c39714550f861f092b708454c360a5814f1bdd4bf6740833b1e7d4bce03f850ca5df0cf4a9152eb836e05a296dc0e701014b4674c8f3b0ba63cda416c2eb0eb620b492c52c781ca039c1e84e9f87fa484a74dc04f0462020220ec41d230d380e20897949bf7061c0c08e029af706840cb83ce9ac713c42758080883b1d9c2b38aff0f1610748f54d4f9a9e358c74d81871bf5353e6bd817d1a9d35fe9a88fba961b2c642678b0c976713542668a4494ab295451b84cf1481180e39f860297330d849d0832b126249c25cbc39d140d2e166bf8e2d02f63a7a106c20d173213445cb4b6396de0e645f64aff8ece2bfa58ec5cb0b923ed257fd6b30f152bce5798bb3170a0e5c58e4af395e62bfc1ce8b6295e70e6c1cc8af2a57b26a45484a8387322a0a4d4c39b072e2a7a31ac2111f161d9433389a90c694ae680b81d6956f1d6c1a249a58b6e267a453c9a50b6e16d455b43738e820ba435790ab07d6229c9dd883d0d1e0dca95bc02b005a0bda959c07f00f61652153c2a7233e1a9a94ac0c507a14a2e36b80549feb23fc3d88ff4a4e70e2c64f524d836e06ec8aa524b9c9a4b2c7df4d7b9af6388a924c1c3038249248aa858f0bc61c32924c1c3038241748aa84ff2801481628084ff018a1e4c38083d0a04707543534711a40a191c3889022a47f090c1cd8376a467119c234521daa6e38a290dc6cb2d8d481e39d95969a9f37ec0c08d4e8ef30d3c3aa8778a3e3082c11782310f1947b63a182e920d9465603e924aa20f39dc2378d5ca113356c2378e44a10f08dc11e8330898713cc16b80bd09861c22165c0bd05963e9a808c2e91301403e32d96f295d3091c91f43dd88960f741fb49cb93960e641ce8ae89fb309147ec4feb847208d413a4d0d865a0bbc105425d81f63432045c0ef04ba022ca894fd7867606cc8838dc6900f051c2c191230a690b0e2fa87450e69094e1c6825283fb1ae4a3b40af844e0b0a006c219100e1f2c057800b001a07f276ad0852c95382e19d812c9c13129c0594d8987364ae26a5c3cb04660cb2552c24f073e0ad215cc76506960da41b3834503ea18f431b82b90562039c7bb49d78eca19744e1c7450f1926de22084b72aa1267e363901087eb0fd4a44969f0ac9262602c89e292f302ec0dd81a2929713cca1949359fd65342317c62f203924460dd81b70101240e22d83e291e300cc01b8039006a382c6a584911c1123461c78393071200cc01b8035122225bc4a582e903261fac4118743061d22c612887430a22595a457cedd1daa188476348a38ec61e3a43bc66b10ad2196320833e904302240bc4605888e141a0dec867122506e60dc81bd01010cfe7e9908721050c1e4eb830713c24f1c48f430793ae270c19f89b70be61d5c457899f060e219431f86710f12256c4818f79038614442c785910ae2) (ReplayFast.packedGroup 6 0x4f1c1df913d07762954912901b076e332c8b496c104de2afc69e85b113fe16fc6cd81b30ff221c402f8d55030205f42678da1295e354a02fc05f1a7a36ac6e68b85099e54442518aaf152607dc7754d9b9b3636c4267811515115b1e22492272d3e58e43a29150ad5f06040be8d5aaa9f4a0c8ef91cb0d3a45a43b183bf07765754b1c85a30e4a1e3430885eb146d477eb57901522d24a0c1d480cb2a9e0e8c8e5869b244a09bc3b191df157d5b062ee8502a3bf16c44ff85dd0b3e5b04b4087890f064b641e9931923bd5b069f38db0aa9f4a0c8b483a92d5e5754b1c96c10b2227fcae0954ead831ba42818a36ad6705240a18df49f1f10dc2188f8ead5f4a0c8e5869f0d260ee413d51458bbe168a7a8c149029e38827a4d145052137367a88dcd08563d22a16d42d01015a8e11c8e4aa7471d4c9d188a0ad23408c39a568f9cee3be419e8f36960f08341218b06893f112424f56839b323b140bd8e50946b28d4ae089fead03565c0bd9580acff0614718567d83163a8ab3cc0d101ae3512b34c72312da1e32b2cd6590799477e1c991de946f28d423695c112fa28dab30c17b1ae900367498db52c9639540068e8eacb70bcc017565984ce0f42b2bc08906fe05e2b28ceb92c9b363c0bd8e44946b3b046ca8fb9146a3932b25ce991caa0cf4747563380423de2b18c6eb1f2d58be3758decac4f1aec12f86a6abef05040a58e6099c757dc7934ca7a7aa500a63bcca718ee338aa37c0dd28dd585635d827aabfb050c0a78e60abf33a0c72e86eb1ced57de77186211e3157c63758f88abdb1aecaf5c24704f14b7634997569d9b4b7476655e99fb24c4c13c55ab9e3a3be479b8e772b56378aaebcec71c2a3bcc7748e5b2ba70c049fb55c781a60032ad5c0d3028a0032ad3c343067a3cbaad2ce711cb60ce4730559f84c659a214fc29f22c901ce0768072ab2f35d46cc86eb1b1d166e03580670b355606ac08e1aab0f46542cd55819ca21bac722545f9caa381c74c8e8f28be3a12ab8c3c116510c760d8831d0f19558e11290bc9f933ee479186eb1f9155867918e1b0a623c52aaacb9d1e4d5546226850caa9b1ba42fb85f52caa433aaa4cd8f284a378aaa3c0e700e540ae334808093f340ac74949f3a186030c34b80272aad27c64fc89f313e21ebc4fe552d893e112422f5513828a511a89ec19f24ad117e24f802708be44f2107d01d041e0cc2995c6950d42125224ec6950d421272824c4492091399e84a832e9c4f4cac2624dcd9b9a3d647a88e6718ce389aa58d5d52995511e19e800ca62f1cc4bc24a3582f628d26d5c0451b55496e22483da9ecb01fc7b251f980d6019c2cc515d85de0cc285dc07900ea166282bc4510cfe3d9603d85989e2f10b421d8f169d7f591424c4ea184d24572725c16706d535560be81811aa938be1c58b669c031ae4a0947c18f82040a6fcc4592ba535860a7905684fb1a54351827c8e73358439c4df184b209ac3534def8d2a1a8c13d4d7da90627d26b3c9f90c8e27f24fbd52d01551ce64fc89f713e627c439c89fc9ac335846b3817d030a392a6b3cf6502fe38ba6b0cea11c0a062c75f4d578d2e496a6a6c07723a1352634996f497a735345e98d611a9206347004d4d9a9a06040be81851aad35366be817f030635326b0c18b23f2359a5e9cd6123f237e25d9c64b0c8e2f4a52fc6e914bd29566f88dee946b1ba452a8bb309a228d252fd44714bd09be221842484b7096c1374cf9860233e2796c6bb09353c1607b94b09ddf53240d14c298be217cc6144bf58d822fd2772cb8309a22dd2404c69710113ade0a490bc9d63056ca644db19d6e36c42548eb09d931f0ca8e4e6fabf258546134e53976e2eacb478bb49bef053c85d4d51806a00e40198d509acb53a498b95129a8335046b24dab809236aa6f7ce531bde05146fb43298dd219dc1944e5f842a084476f464d88465652194c3290c9a3c141948ec89a8303746a04d659a82038406c8d6495ab131c221954695a7059c11a836a8f471e8c56a864715a5396672c8f2d1cde0cf47774e599dca397c19c8e589dcb0cec1a18ee48f47192c3d151518bf24542a83c0df008a050ca8895068763038c04383b125f536a60228da8aa8f1b84a91c4c5098e118421152dd81ba4b72766cecd25b9371606f80d11b8937c60a48df0a93f050cb7b81aa9d9b0384a4f4329844e087c11283291d99547ea74802d0396547aa12c085020650943fa4f13810a00cc3dc87c3013d3a467898e909d930ca476455138bf61cd2194c3291dbd3c4e219843b1e253b2611082291d91517e18091a49b53011c0218da89b4f01146d34d7f809e08b40404c5f8d8a317a58ecb1d1afd369e0218da6a5b708a4a2f50d3a1a64482746c0db01be35aa729c14b029205047294e879d0e3a32612cce70e69193632a864d0c92309278dc04b25b53c4602780809d233c6c21b8f1095f72a0c57d4dbf83d60d741954daf867a0d5a6b9cd731f7a10c47d14d73887610b47d74d5f819e036c6df47d9846608e419547d38fa61f643e387c529a2133ca8e4d419a82035c06f8d729a83357c06d8e909a7f34fc6d780cf1abd34f66a0951301b6035469e55139aca033c6d84d4181ae037c0688d409be3053c0a18df0a5bf012c0718080a5bb4b7c96e8dbe9a7f035c0688d3e8def24e44b0972f13cd)))) (q (q (ReplayFast.packedGroup 6 0x140aa87c04921790ab696f945704da0ab411f54ff846e075a3e7c76729fe1e3433883dd0f9d4be60a0942aa533581c02c85150add489e91394e10add3fee22680f30a153b5e2249524841b08340cb8bbf83420f425a9ce9b056111a6028855b08d12c1e7228ed71e6e3decae98e7688a7134422948e3977e3a6c7734453894e2bcc6eb420daade52dc374853f0712144c7f0906302e65644aea845324b6140c7fd930529c601e4a5687710ece0f441ca819f074a29542b7842113ae08347e48b5311c5083694c8d21199e1ba4281950f16a6127c1068b0725f13fee7f086e92b22140c831925b02da52dc7fd86e90a0628dc0b284c12b263f227fdd0630d4a1a5c289858b0b1a318c885827903c63fec040550f9f925604298916c8f9f01642b740b381a602cc3e782c0926b36547268de9126a39fa471cf3d1cfe238c77f4935926a2392a7fc7670e4a3f442b754c3833e0f42a5ecf0f1cba0cec78354b59cba435470d546f8c6243a2a16c0e92c89504e2639153281f1a8434d84c4a7cf0dfc59d8734a6ff4cfc472534f91ca1f743f9947aa67f1f7c99dd1032d6d4bfe2e88beaa5f73a4c6da80d3001945b67d096311e2937de1128df6a28b10c463350c3abfa5522812cdb525fe35aa547c5d1151d3c5e78b91269ed34c1456a4f099e3a128c78c4ee79f764cec7924e979d2e202473d4bbf9d02393c79f8deb1f0e3c9478081410676571a5d9c5ad15652e4e7e495810312565a596c22527ed2bde57b8b2d177e0e5c5c94b2d95ee2cb239ccbb30e713a5e40482790d3e12fa6d5c5f90bee1a8434d95569afb1a4c34c82b09acf03dca164bd59e123da43758f58969b4c4c10982ef065927cea5982f703aa09da4e1c82117a507f653c8a8314ed07b60f681fc928f00940e88fda8f5b03a48fb4739969a2f52010d4b7004111c622894130ced119622689c287630d841e940c981e6178cb2240219d620ec4010405f88a245b2010c7ad004211944f9805f019203b4232911d0e521b844a344658f5a017c064802108e248942b886e908ca415c6b385eb0912099cacf87a30e71359e3d6859288cb03243d680210dd23b9c23249f388ca13942c944658bd6164a064c0c907630ec44f983b100be42ec98240c98762008402f92250192359c226846504de12d425b90250156586c2c944659ace113402f83b10042032423892252386518c23286e11b5511966b3844d00be0ec401080c908e21ba4283848113e211926b3c3b1004211c491286e90bd64d3c4fc95811f9205fc6b38d7c9b574ff481280aa876345a402f87630762489413784710dd21eb46d58dcda5de2afa6d5c48d2d811eb68e5869d00be4a0c23883a308cb02249bf8178804300841df928308e2263c1df87ab0e561eb434e914480431ba4010922520ae52f4238898f0bbe470c23281651d2d00866e691cb0d3a1a4c374805f22d2430c94183b901d6059423881c50bbe12546d59567263608dc01094fe9b5737340b2805f01d611c40e286e922d2430c8e5869d0bbe4a0c3b183bd0d2612549128771060e11ac13791c328c636aa6e6d4e300bd36ae6d5858f0b7e56043c68d732bee3bac3a28dcd07ee0854b1952efa7ce543ca614e9780be11c497d922504de56047e48eeb0a6216642248fa10dd63c52238c05f08e20ea49a094bf28ae068a702ce970602381296ec3a907a147e68fc967f1c0d47e60bf967ca3bf4a0c2c9513d97620e2c5a34471a78e11c2861c44d0bc64d1a798c0d508e53bae6b98de31f4639dc7dd8f1d01a6319a6e6d3e710e6368606a80e11b85127eb4795aa81930adc07785ea80bf017c6e6925680bf127c064805f13e716bc2c949f187460e3c865449f819227cc02f8593093e48942f584e515aa27c224fc165297a127c2cc4bc781ae02824f9c05f268227cc1d494bf21765aea5e2c1e32bd92b56ae096ac93e7017c238c1bf0b2503266e6925700be032488e872b0dd211c46d08fde88e3489402f8dcd2386032488e87290dc22b5485d89f288cb1b84a5e8ad501ca030c01384652aad0a7e32a864915b5032602f8dcd01921ba4773829f244a09bc82b847127ce2afa51ac5eb146903269128dcd00be1ba42c990bb20ae03245e28da1178d2f16ac496850bd503266e691c300be42ec06485930dd2489482b8f6523f209bc0b294bd0bbe02042248bc49dcf1134b94429f853e47048b242a7854e430a5e3cd9b13e12f167e4958108e211b49f38531178e2f143238fa09d7f036406d8f1c9abf03646af4dcd80be4d042c990bb075252fc0df8db19d625aea46dc8db1d45368622685dd2b0d366eb4089f8938703a4283405f80be0d844e144719ae639dc6c78e451f463eec2388de29387017c0d889c30ec64894374832b0f1a08dc22881f10cf535560bd80fb25de35c26a9cd5d02f637d2557c22104363b1a4e1c39300bf45a4557928307520eec1db83a30dd2472c02f8d530d3e1d8c4e1940e955f1ba48b491cb00be354c2248aaf1aaa0f4c0b3859525060ea41d18d9b09f616bc99f4d9b8892059c1b394b51e61355637491692396017c6a99283076a0ea41d191cb0d3e1a4c3b18279138726acb03931b1385354e34e869325ba12642ee8d529a7f51bc69f4d53a00e5912557c69d0d262abc8038ee71d7d2abe2ef85e3267d017e3b1954f25060e8cb6386e923be) (q (ReplayFast.packedGroup 6 0x366ca5395e0880f57e429f94ad208a27e46a094b72b02366c9a742adab1a2b8a003c20d0dd2162c3b3858d000e0ab483a80f31ff6556c8dd83c3090a1e34230952f20022f1404042ad841a16c40038407055a065499f42ad880e157400380a525de11ac3b3831d2b02565c1568f271b86157478c8ebf25de53443e58195265a562478342ad855a534499d87c8880f101c69b80069b1723944bb87e29a6f1d9c2b787250fa30f0c3c64407abf2083400380a50ece0c74ac0858d0b1614fc0288ee70282011401a84071e3a3c9c6e184a71b4210ec47287e30f9a1eeca6882152916565a203c141008a11ac01a82ad01a64dfc47295970fc6561cae08fbc855b58bc6f140a58b1a03940cb81c4800f16343b3858b041a14fc003855d055a16c418e86e913f241d42358485014a34fc75589371ad6381c7628e931d863ad47578db5044e12a4204840702223b22052c9f9002a0854374942d09423aac49b8d6b1c0e3b147498eb51d5e036420387d10f860444052440980921edc031884f10ba1022436d5e11a6e1fd23e8c0491df50ab6374858b041a0ab483a80070aba1d9c18e853f10da554428180cd01d212846c580019b8200046ba8f191e2a1f446e14dc19b323ebc7d087d11bd900066a88f8f044e370400081491ab638f46d287d19ada02143e880b0800300243dc80010f6a1f2c42a80b11ada377a6e0c0091c8236344578de102923c4a5efcd991ca22f7c6f64d8b8ab21d9cb4f874505861e3418892972d8d21b6374858b041a0ab483a800709161214a19886c9187362c0bd8e3c88130f5c99b8408915f39040bd8d8c90db04142ac876710da1e1c6e092970622073caf682f690db3d341e842ad800e15741068767063a16342c5853f0b6235ccac08149006a3b9c23587c50922120c8b682ad1e3a3c247938f1901be172c2039652855b11ac77380dd055a3ef47d785cb0946230a156c46b1ae6089c3758fa300922dec1eb87b50f6e12849778855109e0ab496f8409245a08d411788ae8f8b35ccac08149006a565c6a08d9b10da1f1478e8f090b963c5a436cfbd1f5e172c43647c5844e1baca878fa2800f08343b3831d0b161ba429f800713f2395483a85b1090a1a0649b80451ad6381c7628e931d5e0504472822701b2474a003d549041a1ba42d8848b090a50cc2c590750ece0c742c6853f000e1f140a180451c3635d47938f1511ca035c0bd84370fc652d4340942b05f23b2c10e83351dc51f162c58767063a163429f80dd028611ac37490750f8a3664728817b2a011f1606e8143008a1ba483a84851aa211ac11387c51d06356c71e84370f6e1ed488187dd0252002c0514e8382860114472817b0fc654546c547c581ba050c374907508d612143e295011ab51f1611380dd02862394a1587dd086e1fcc0818d8a800f0c74b598d5d1cba035c18e86e91d06354c11380070ff2040a003c0330f9a344c73a80070a0626dc25094d11b59001e3e2803308d612140508e73000e5452aa4c767063a5604afc8143008a14fc47287e32a925914b2bcf1d1e4e037c21d868104da3b2ab22d5492bf214fc3b3831d2b0223943ee87f3028635046cd81ad1e3a172c7735549abf214fc1068767063a560447287dd0fe61f8c01a814301ba5524afc80452b0e3ef42d895c189223e84a88821f04da3b72ac3c2270dd6344c3dd8fa3086e45b424894e0aa93050cacb8d9b020554060d594a78fe61fd43ee9103294e04a2995c14303553acea8884371f790c7618e92ca990b261c0944a35a24a131a0ead4b305ee07540e995ed26de18ec37346138c260aba24ecc2317622d1c6428c18841b1ba41069549219e57bc68883e5265634d47f09305296e435c51b445f9a220f949a3849d0a05083622f8eb3041a1144a80420d88be0834a5689efab224c12106ceb308be08344f7959302c23f84ac88a34a67f03ac82248bf917e0f42759c45f041a52b482289ef13f20834b228fc893df117c3748fe12c8d117e22f89ef0f061634106933488bf561c4f7878907a21e0caa4858d0ece162c106853f21ae071407580e51262144c22f8eb308da57046ca933f1bd127beaa48fc92b0e1d9c10690d707a251c44f756459dce171456755c19c9a239473f5587877255243b3820d0a2624c44f787832b0e57024f7cfc913f256040bf89fe93db27f450089ef03fe27b2b19cbb313fd58c606881ac9933037c64c4b4da4a22d32abdc7292cd12a0e1cb8a8292971b5c4a54e0981aa3822261c6d90985382e0a18e0a979716bc5e549638086258a4b5c22112d551b60a0946c9b7f0e4c6df555782ba34228bcc2172af5116e22d96ea938306744e041ed8ce207b2693c04b22f111862308d26903b011c40e4071889a01c2966c2452599412e0b0904a815f038405751198eda446287bc1b121ed443e0d8910e88bf117caab561b86fa0f42af8c7dd11c9574e1c992caab8f2edc3208bb4ab832b544ff55ababe23deaac4c7872905561e39a93192cad555e98c929702f13ace7599639252e26aaa41c58d2669510e1ba9443108d0836106808d041a0f0c10681672aae564c2ce9453085211347e4958113f200d40a4817f2b8a3f242e894fb29063e8c06e82272a1d555eaa4820d0f123f24ac089f902fe08343c489f91f923b9c2e28a56aa9f068caf38105005d55263748fe12b22) (ReplayFast.packedGroup 6 0x3fc42c695c509a259444ff431d863a0002203c40700021ba42268941076e0f14229807b02c216347f082670dd24d344a084590916194433f84710f4612e4aa24471834612e47504453889a1674000844d080e1d9c82f80511fe1101e000844d063b056c0268ff0841b2a0c1ce8a78800308340008729080e433c226831d0dd241d468885f50bee1c8c2298d3b18c232fc21b84711cde1f4465d447199460114646805b1a2200e4b59817b2179114e37490cf089a41d434d86a119d6349c9c284c908d63fec6308cbb10da323218ec31d28b9101e37480012b321c8c34a85f708e21dc44b684512bde3a6c2fa869b277a43e484687290d461cc42fd85f9296e42bc4949001208a09e41e8871d00b60ecc1408ce719e65a3458441d5ab9202947838407016f0c0476540a5a3120a1c1458dbc800f10b46c54001841a001c00081652b261d9c3c1904b0f1211442d880a50a26117494b80b7208a0dfc4d581d4880f3c1c557860c83ab1aec3bb931b24a902de3b38513252e4c64631938d0b6211741dc87ab0ee21694374853f032a06ec0b8856f1d364e94040849300b20abc10a88f1016e238c203849f08a60754afb884b1be918367838e5d1c364fdc78740b7891634dc99c4007841a1ba40008007016e1144a5695932c9e4c149ae826d00f6056c35b861d04be19fc39087252e8e4dba2abd4d52eb502de10685b10002001cac9816707a20df4374845100f619fc3b6815b2c9e1adc05b851308ba19442b796470c521264306965e816f001c00084510dd2564c03d867f2c9e056c35b876d20be11740b681710c524b4c8794007816e001c00087892985124e93594b289070894a014007841a16c41068007000202dc2c684510dd231740d18493090655bc1d28c630aae02a404045578cd21b9cb13449398ba083400395691d9a120c2498491011200043c494b714aa1e0c3b3877108a21694374853f09424a1c26385570e6a4c64136871911e218740e9867b042a075226cc7fb0b7507566d4849f03aa212c47287e30fce54443dd88491f3e13642dd41d59bea39847398e571cb610cc67c4007841a16c400080b7160e11aca5b853f000e0752583c789177d001e106800700021e24a5b80b70f063504583462b8c561b9a6a0cbdf01ba354c242847f091629543b387710a7e0f441d2905f034205b40b8938d1a6e51bc425817b1af235c4a238d449a6f12d48118718960f11ac0008789296e02dc29f8a5507a2068469f847b88f606aa003c20d000e16c2340c17b1af1001e0008789016e52dc235853f160e0004228858d0f1202dca5b8681000e1e0c62e81a301ee0df474d8d530ece1dc429f905f0a263ddc10a86690842454417c884b02f635546bc484b9c42212c70a4c5d80021e245df80b697bf598470d4007841a02dc00085b108d61e24a5b853f000e2c1e7038d6b1caa0f449bf81a11b69001e6a08a550a7e0f440d0847b000e430c3e7c5cb03591a0622c898b20661f3c9b88bbf0989184e0e991f088f71fcc3fa87dd220611eca8e94a71b5911ee6ad88e51ab902de30980010f061d9c228820d0dd202dc23d848b160e19ec1bf955d0c521a02583c20d0ece00043c1847b09161ba499c837f2aba12d4340d33318b911ee00087830b1a1d9c228847b00021e0ca4180010ece1e0c340808906fd1a063b380010f0619a405b84510d020dfc94c8027012e4dc426287c48d031d9c0008783011e0dfa23dc37f01121a0205bc0010f0602dc35b820d092211ea05bc0010f06520c000878308a2197405b876706fe009c3e2c42120bd1a061bf808f1e090dfe98c817906fe4e3205bc0010ce2163405b84e91eee317205bc0010ce21e0c2c6876708a240cc98c806501ee02dc0bc837f125107567038d6b1caa4dfc6da40079a7e365ca128dea8003001c10681d5089a517437490750a7e52b4b2395030b3a1434033815b0916121423087c5160e2f7c34086e9089a41d4a818d3f2c8e52b4286848508c2122c2ce806708b21284a2e853f0e96000428990010ab612d4b484bdf8c32079c8004b07800e07543e2820d089a16740b39503177d1a063408e548f8b08340ea86e9089a001ca56850d0b3a056c0b396472a06517483a87c50f471214245846b08b24a9c25087a30c32599c390905f096a096a3d1c7a30f932f7c76247c5889a143424584b9054e0f420eac1d50c2716c41064409a6a20ca63ee87f32bc107560038329081208343e286e9026615640ad96b523aa120c1f184930abe01340b98171033a251413684c727de18643a5938d212a184c0ea440986522d6cac087c5267e27e40a48035000e056cb5a91d508d614fc2ce84292b8a27e477385cb26ea3c747de8f971f463b3411384088f8b1f2419480071dce47545ad853f032a11ac3e247c98652001c8ea8b5b1dce11aca5690450a7e1f163e289f8880f36845834329abf2101c10680070f9227e4a8184432ba614fcafc958111ca1f8c0a0803508520f0c248804520be1c84396876d29ea09b48fe833106523bac6d087ba8f93050c1068491008a14fc8b68039296e09b4ac088e50fc61f74b2b80dd2b0e1f2410f8edc8f933acc3da4407800e101c10695972bf211ac29f87c92a06110c22494b7032e56046af92ef11ca3bac6e087e30dd61f34a688dc28f93565cafc853f13f235040a194b72b02))) (q (ReplayFast.packedGroup 6 0x2eb603c8d2a96ff2a6c1cc8aa695f74af44d4820d15551916068864494f32bec53c4ac9975a2dfc0498c0c863f0c7c5644d558ae6303a6a0c15325b534de8ca89bb25e60daa67cc24f073e4382675cb3d168a375459f4ce7a4e21cb47f44c5d85be0ec2616c44708820f8a613cbdb21ba309a5e8c70107a51dd63ba8c42977f2e6c1b8c37117c120e6518883914dd248e4918aa896f32ef4595972f17212d8e506961f160925364a68ae296a7210444c8b098ef22e52583c7590eb62de2572c7412d792abe3cc9010913b22742ea45cf8a2233822e6c5cd2b510d962e78a9e83b70d940ed44f789fa13dc04048b380fa22ca54fcec11f7e17247e34a6d844e1eea51cc0ff2e0d1736ace8ebb0b9a3ae22e7ca391d86173c7e14a398b82171475d4a378e7e0bac8364a2f95ca2aac0498a9e93cb1ad484b45578362144c2ab49e194ee024c53c49a58d2e1a74384494da7722aa24a2cc132511238e4718c3e925316dc91d8c4e91e3393c6cb817b1d85238e5178a6d144921b66b78e1102f63a2a41cc83914e51f2616f83a50d020e943e4484b9b4a0a2470a483da536504a413cb831832214458d4803892a4f12048c0e901211fee7d68fcb0c423c02249c2f7092657aa3e8c6d92df91f2612288ed0db22d4a31bc6d709911256228844d0e15117e5dc8b5d193e2c9a15ec6b30579063e1c7845f0ece063c39186370f1a19d40aa869b0d461a542fd85f90b1a12548b782df0e12005415991bb07660f4231bc78921d91256631900088bf063c34d90af031e162ca1486a10d2a1f247f0845f092a18da3e4c58b031e55c42d8839318c61f442fd85f9200217dc0008c35026a1c8c3b3878d0f9257bc82247d186ce0314054900a8f9355c439786a30d2a1c8c3b3878d07a218fc628839504f225142b783fd25ad1f161988c510f1919fe868953885af012c02884c685a30b4416b8080831f063c631867e8f7b3e1c75485cb1ef51e8e289975e8e2f0df40d146818db202e494f45ff88fe1c222d3cbb116365cbc5c143e991ea427a1b1c94b0d2e45f215ed3710e11076e1b1808083531974a28418f831e15b4ab791bd0ece162c9f7922513563d343e2418f871e0e4c0d481db031e16c4bb4418f83b61ad48ab81a9031e16341c483e90cd65a7c2d8876712620af42d343e98d6a455c36c824523320fa48aa45a794ae2f445a392a118290af62d882bd2e02577a15ec5b10c7e19ac2d3897d2d3e1d9c49884cb0bfe1a045858aeb057a2c7a340c5b10c7e19ac2d3839b1fc216c43b389310b16277ca358e350d02067c8318513096215ba2ffca3d14362984506839b06e5169e5cd8bb51fc2169c5d2449d9fba36220d4c1db0d66455c8bf818f0ece24c42c6858b07120e4c63181a90e16578cb9588ed09fa03143c687370bfe463c2c6858b07120e4c631808103da46342b8849c8d032aa454688e721a22afc56e890113491276340849d16351a063408b0515f22c445919113073216dc4cf914b11f11a06831956904f2076411586810b6e2e9459f91130736510a340c68104861c5c4138c4716691a065db8b67167207ec08a8e128bff291c5188a571436299c50685b705d21d5c1cd8d891fba40d20c7c38f031d17f6012971a87d31ad436c906b11810c3e411884683531ad4335915509fa02a4aef93710d3e520413c418f872627845e08a7313ca308c667876703b624c43b883890ae22d84b0286b505d21d0c8ab8c3d2496386c2d885132d7e2cbc1218ae702da0de42fe88431082211461988b910f2208c3f780b519660c3c0c781a90bfe0fa41129171223518de1c98001183a28e453585b10ae22d7408a924a83b70e3c1c9863700020e2460e8b5d14d616a40ed81a5022a51245dc82e91772004c1ba41db94d62d745dc82e925961d9c1c485710f46076c1e8834b1962004c40f883d06e9076e2d481150e860ba44e789d307120ed4340878d10821d1443c8823185602d418783e903b617fc702943d1c311e8e1c4878907a21a04868890115be0e94593909917191a061ca88e7164e0e9456f4637800231022fec06f09260b0a009cbb907322e32000c001002617d42fb86e907822ca473792888b871a04710447ba3360a5a229cb631741101e025954686ff105c017431d8c6e30b2167c5d12c990a7e19d8e2080270c74b698001063a101c009829f07820edc96384592ada023c16786e5052e12fc35b855b227e0dfc2c6874a853f004c18e84071fc244cc00084a10b4a194402a84c704ce52dc9b880510aba156c94c85fd0a7e00041e283b708d634f41e08a5508a6002437482610cfe23c402f95c5202e1f242e1843b053e1744aeb87bd1d0a200c8bc4013863a116400084a1076e0f141e084070dd214fc51a92872bce429c13394b7033a295433f805f04c24e0c6b990172b8a170c746847b0ba2395475a964b1d0e004a23dc47b28bd19fe2c5858d1fe10c7600083c5080e0c7413394b70b6228dc92d9062863b000418e90c500020f041e283b7063a4b1c0ce82c92d7517462e58e4f02f6365a2e1ceb91cee39644a6964d293d11ee7a881ab0b96393c3fb8f3f1f5a4cb47e54471ab7a11c475c85c51f7511c62e185d11d850c76203831d08920004133937108ba3a82229c47b20490c7618e8001078a0edc0d18abf00020f141db81a3080e52dc13392ef00a2) (q (ReplayFast.packedGroup 6 0x57123c8c63f10a10f26288931c840f081c1e48e131846300460e8bb11706306471488fd11721e44a9d916317d65cd460a47919bbe58fc41343c9840e30046118c1d17622e0c60c87610d820e6417593d725ee1a3c58d82c92a7637945f593211e190ae661d867b1eee113c26340b9837602e44f2420784aa081c60e83611c261b7c6118bb117062c1c360911307324f5c9e5824122220ae2158d21128a1081e12a86df0eca2c3405f8a231c260b24122929f03620f2415880b90f2206dc103937c944702fc5058c0118462ec45c18c15073228da505c7650e8a4eca05fc0bf0b2528063b082eb11ad25e636c82cd2bb912761cd849d11cd24be0a181b290db07ec43643c98712384c1b083c890cb36045118f668deb36247ee8d72817f4f1c05f45a7996e32240bd8c5a84cb09945c244bbad8a3f7491f44b997be3a4a14ed1f914023d9a132cdfb1ad205f46ac40bf817e0e941d082558b4e308a05fc0bf0f121bd412a829d02b659640b083cd04ca5be41c783dd94ae2bcc83c4265853a219212ac0bf053a1bd4228877d0f06101c77740bf8dea0a74af3892f017e42b46e981671c5a5c8a05fc92f0dea0a74af380bf089a03d49a680c508b209540ad816103465be425b84b904ca0f7459d907e87bb2bcc1ee8de1262e0caa132d5711d41095605f844d0b2902fe49786f5053a579c6d5825502ce1e043c3836113ca0f0420380c1017e110c08c84bb26f2099225dc16b282e4a947c98e2f005d099657983dc84ab05cc4978dab0dea0a74af3897902b605840d196f915e62f5425d8de10656215c08582ef04c6099412a902d1a9e282a25dca5707ba353c25d84bd1be12f56579826720f2295a4bcc92f0dea0a74af38eb10e92068cb7c897915e64acc2ca930b227e11245ea83dd1bc2399c39990d287bb384c52b8f451cc6388c7a1854d07b92f56133826914ae5a9c5ea4dd385c6373c4c2492f853a1bd47588865859233c237ac29d0dea1e241e846f5853a579c497816706ce279400a86f50176031489f844901821c2c231945110c92f56a6385b11c6927960ac81a28deb0a7449781590e161e1c3c0816713ca401c2ca96bb08921bd24f2c70b0b625b547e48c1c925f0a741e84865897e1b7470246f5acce1bd4b77826e8deb307490b8c191802308c60a886517d50a762c986f50f1205940dd83bd078e0d9c89f9283053a1254385972b2bc650c463580c5002a2794497429d82ca06ec37a8367227e0d841e383bd07861e1c3c487812662046422681731c263d1c60e8bd515e65534ac09705053a0f749bc95f90a9a3d5a37ac1991c4a1bd25f4cd871e1e03646eb49af81a6544a4aac69b192e132237ac16503762fa484e8955130a1bd422886752065261636b82d712ce4f3c386495582e625542c949678d2e1a74381495597d2065c9e4924d00a2264c4aa89af130a259c1cc85b91ba52fa68ef89a717d20b5c0dd8197256640625f4c17317d13a0e0d8832f1cb31cb43c64be9a6620594985944517d205b40b88e5907963d1c1648af29cb3384c1978e6721ee38be399912097d305cc1e293310886065c6f28be8925f013c157892e97d33b9c60f8be9175e2e041cc8dd29c5b1c94395878c9baf3c3c7388dd71e5e544c7794e2b9e8e3db47188f291cda458411493f69c4b11349984e19ab563c3a4d3c451266124be4d3899312aa26bc4c28539125d37e634b869d08ba58422bec57d17c937b604293d29b27086c1128ee299eb59e40678db499431114a438e9a968715f4ba74b4180fa01d42854a7f8afa15cc5a149e193c229fa0a6c14d16812c769c882451941053658e814c96832c7475d43db888e0f6a37fd19f0dfe1becaa24a598cc25c2a524c4bf2b06131a273c4e70dae5334a10477f8f0a1dfc39a414d9d86171c75c4117829a045a520c5731689270e19d8dc6920b021467a403180620d94b9f474784924fea30bc39f059247841e482751aae35249c881ce853b0a7452c43f98a8210bc2c143dd822a2d0214eca490b722902018c03102da05c487795d5053a0bbcae781e528ce588c196429d806243bc12395d506ca50dc1fc845d0d76168cae587332b8a0f740f38ae91c7e09dc14e901687bb384ca1b83dd2b8a11742d1872b0e4a5754a76878a87f3384c9ca83f907bb1d1c71540319c4a57541b295c513860d846f689050062386423185a30e66146c9c783dd1fd205e46fc930b011e465430b8958920b215c8ec81f12c5a197433790952c6a09d400b8f2d120a2502018d5d51b26117435d80311e59364eb6a8ebd1ec6364c0c08a5693870d947168e1908c6168c28d9437138538b61b28e131c5938961b28e249c5b3d8c7af94370a5638b2712d5c50d6a0b7cb7d83d322ae0da41d988ed0db2230483591549c33229c5684cef8c9633ba4e1c9c313e9384e89e8a5694a71e4c3c78745276d288e0c18ea29417296451190b9141621445294e059bbe308a6f6c821021603fc6f0cfe92b89377e60e8c19104e190460a4dd585ba0f3a3a3c7470a5214ac71243fb87f60fe403f947e9b83034407d8d8b85fe41423e0c0d70f8135ce1cd918289d313a427180c4940f4e640c081851b2928068fc8ec102fa39324f4c9e9140e4e2c5004b7f96fe2b826b7c45d08c6140a6afc38b17492cc67178b309a57494c5354917922e5cda606c0ef2609) (ReplayFast.packedGroup 6 0x4104212409b817e026c9e381bf1faa0ea427d86e3217636c227dc1bf1faa0ea42f485ed0dc609562d781712abe068c0f494c8813709546078255013602fc5d583791812301c5d589a109f60e241c58b45037e4ed4bbf83b116fa266c1ca8b170576239c1218cc3180913ee5d58b7d06170e6490e42558136095461e8bff18820c2c3d78c428617095404d80bf0a222f043cc8bff187a100c3ae85f3188204d40df830b172a0bac2a9864b09f6234c1c5873f16c2239c61945539d6a16940bf85e9296e390227dc2eb037e14443cc8c4117fe192c7d585531086234c5f1914f0e86133c5978b611f460e941b096c117a913d67aa8f530a86399212ac09b04aa02fc5fb84fb1869095604d80bf09ea15545d28bb704aa2ef22aac0bf013613d41ff8555080616e4841833f218e23f4737864703ea219c4ed891317c246e488089218e662ba22aace9d187113d65fa84f5174a2edc20185b90eb21e5c0df830b16ce14e42888b05074a3dcc4428b3906c23ccc19d83390aa9221628882e70e86221242fc75913922e241cc85110e3623f447c88ad10be0e241c5977f16ae2d34ae7899b2202239c5cc81d9184d217e41f82eb229e5aa459187432efe0e4c5ab44f590be16e427a892107125dfc5c4972f1645248642f908311f220fc2dc8b890732453c7c383a51645239e1c981f11731217e5f9885f07120e2c59f81bf276a239cbbf8b75072a214468792d691cf18fc320885717dd217e3ac8b7505d60e6497b906d15ca47b439f8b3f22c65e0a3bdcb7117e113ee2dc84f5880606fc1858fac884f0e6457a430b84de109c7e684251bb230b42f6409b817e0c2c04d43798ef6302a158c65d0562484a04dcc0f175630245be81ff18160e644d08be7037e0de458b809b237216bc91785e909ea13ec7bc80c5035319a4716409b979e026c0d44379874a2c6c4b841a983fe302c4d081a91086453c1c4838b06f22d120d4c45510c65dbc64e8c0507ca06a2185c30b017d192e5ff855317c61ab432545538b5e2f2c2a9464b899e1b0c43188ab193a2c8437683e5186618fca2845539f563f1c2a684a91cfe06746f443ff90be2fea19bc1f11c7d0c2e19b830b0eea06c44f381bf0eca0d8493e878d13ae15c42c8863f0cd230cc28892b717c6404c917430b866e2f0418583a5165e1e645ca82eb072a2d845dd88e710821dd45b08b950ec22cec288898118650cde18583a5072a0cdc1ff864b174a1c6c47d88991772154c5de857521fe248431f88571769154e4408ba50b721d643cb836124fa275c2b88bb50a2217c439f855324c23cfa325cb39174a1c6c47d88990c965d545de464b974a2cec2888b8487ff192c1ff44d3837e17dc3b2836124fa275c49884d307120ec45cc826306f209942dc898c89a71d2438d88f9107e453c269474996222fbc28882430be21cfc623464b83fe06fc5bc972f09a724e41c9837887ff34a43ac907b11f220fc175972f16c60dd219bc337171a2d9c5ba8af90b721c6c47d889912c206fc7f9838906f22e442ba90ff124259021bcc1b124fa48341d885911fe10cde3ac8b6716ea2be459a85b90d190c2e185837907fe1dd43b0879709a62e9436685b90f3a23ec44c8881177a1d84288873b24ea57fc19b833b1a06235a269c1bf03fe0e645fd85b91d4e0e4c7a2818102fa06146c28e371f0650742d794c703450ffe1bc830b0eea1d841ff8ba516722ef436685b9069e1e74b4b88fa87ff07fc1cc8bfb16be1c6c1c5953686f30c2c1bc8b9505f206fc5c88b750d9a16e484188fd11f6219c4408899171a25844af895b24ea2dacaff90ff024605141ff863f0c9619543a481a3290a2e1c0b68fe3015a134c5b48455095d0de65ca837916cd2d3e5af8b2b0d1b0e2c24e43798eb21e5c1858b9116ea2cd4889873b21060e2c28888fb11f2235c41f868d06f125c60df8b4f241a25c41c483cd079e0da41b38f1b13c92d3e0df95e70eca1c948dc8b4f0bda2f543c289e501d203142208171242e557a5a7c5910b1e2d3a4b8c765037e17dc906966312e217a42d78bb092e30bac0df859112e2101c1e8834b06ce539492c801525be21046cd882319622d725eac3d10c221e4a5d8c1bf0bda1d94906878f0a0e03a44f24b4f8f0e2d1e7f883d092e34de40d1430b8a2225c418589d706c22cea185c1bf168e0c2a572cbff25ee2c42185c76115ca2e143cc82eb06160e2c5b08b4f21061cfc8fd4b8597821e5c5c2430b8ec22b940df879905d62f54b028c3316c217c43a08aaf0f7e210440f914f06162ec45974bd58b720e647c34bb185924d4a5c2c76117822ed45c28b3895cb2ffc5d28b3f17de0e64175838b15c92e166ee908292e31d945ba8b95171a2d9c4b087590d8216e48418f8711fa23ec1cd88ab11022be490a86df12e221dc9d4910116d12d1e1c993b496771d943a292130cba38fc4eb920d242208d4a8f4b1b83620d8493e920d263d02fe05f8b0da78e5712583c6dd2c0512ee1cd84ba946f1cb43c749ad93365afa1d5c3ab049e5bb248ccf611cda150c7b540bf82e602fa43bc6ad12310956323833e840f493494a40bf9762081c05f8c01184626b4ae28b8307320bac12a906d0e861cfc5a38877182909561c48e1306c20b7c12a83b094471b6416a94ce84ab49343c94207840e0e9412a482787365c3491f4207840e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22ca9d803e85230e94777419383622c6a029cd951ece061c726403f817e022c01f805309de0f9c272877506e21ab457284130996064c8c5908124e618fc04d885713ad064e3ba84ef07ce13941b881bf082630340c986dd08c6104c0b881a10dee5a64183419395ca3aa46c38181104e2de2029c03f017e022c0df877515ca104c1bb876f032640e43778b1f298e17b46d5893100a6059c269419387ce1dd41bb918b15ca104c16b927313ae064c8dc85af2202146c2f380250ae2415c7f1836e832706c48c5907d11fa204445686cf06e2064c05694c705220aec1c9827503b207c486e853a8327462c83e88fb113255e426395e507fa39bc0c9453b970e07fc61744d3815a1b3c0d08d4f22ea0e2415d8f49247d0dde36e805505ae118c2fb84bf2366531c20c90010052104c2f6805328f2059c0d0837687cf2e341f0c093187d0dde4b48d4e860f16b457286cf04862de447b92e32406464439d907b24e6209c8bb851111f6275c1c48b8710f2425429d4193a5ae301c87f8c38813739bcb0c403f817e06fc05f808b007e104c27584e509de132c3b881a9060e0c3c2f485a509a61e4c31f8193079a0f4c0cf8b29236a239ca1b8169201a24e44a7838b0135064e3cc838906ee2cbc58b8af91646064c28882eb1082498c3a1839315d50dde1c483930137090c1bb8841104621e442188ab1172444ca1b809b22e2301c61a8c3d138e2f6c5ab87610a221b0408a8749108e32cc95683e12896320c110815307cd026e5c48b7d166a17cc88a809a89a70d2c4308361127225844e4894f07161a12209d0fd13990f8661a8bdb0d5a1bc2187c4e50bba16447ef930b181a2f4c1878e2d06ce0ed400a89e4861f17742c8930b09ca303427584f11d360f848778247061d0f8649c8961139225fc2d6886c861f13c42c884eb1d3617747ef873321de53fc833403f817e06fc01f4193a47e134a01fc08b017e0b5c0d48ddb246217b42c7803f03261df43c1823b046e2c4c1f084c7298e3a5a0c9c077130a0d9c2f6858f2462376c16b930516264c2c16b8b47072a068402a911305ae3bbc0c98ff107a5064e34f869307120edc1ba82791b3621040ec830f16b900fe05f808b0bda163c9188ddb05ae06a47bc80bb2bb6015434f86bd032600fc3be878316260f820c9c3610f021e1c1f0403f817e022c2f6858f05ae3de405d85eb1bb63bbc2d2803f0f1a1d340c982dd07a5064e1ca8389076e262c04c8b1322260dd442290d10fde24040c9907b2c0900fe05f808b035217b42c782d71ef202eca9395792866576c01f94db042236a40168027036207cc9d380bf011606c488987370bd617b40d495db29b600aca3c803f14aa163c05d95272af250cc8c68ddb1dde0e5406685a50ee20c1c3cc84a107120edc1ba8e5f1316210442290d101321fbc4808191032606ccb0287f30fee1fe48c587a511221ee440d88d70b763a4416285492bf1081636e84130cce59da0d4c1bf0dba1d94b3885f708c6081427884eb018a06a493e87930cd20204a1b92eb033e25a457a41a98dba1d94b3885dd20ce06a47ef420588c606fc36e87652ce213142f684bf01763de420c866929360814800436f87365cbc5bc8b8d06de2e1a58fc4ef05ae1b5cae682472201261627781bf0bda0b5c6ed915513092c6e0ed878e96270e4c7f883b0884f0e6c2134af58dba1d94b3881bf079a0f3c43083690f0e27942c7840692d33a841e84379ac3a0a1c83e409b8a221d22045c09b1412026c04580be81731b6435a824523ce4a7ca63962104f1022e04590f506f22f045d58ba50b7202e45de8575037e5db49ef83a5011a383c16a86d90d6a4e7c9aa8f5d16710de6045837901721dd21bcc08b01720de404580b912d20ffa4ebcb3503fe2d7a4b4c5b921ea06fcbb693df074a383c1c4808d13ae2e442ba82d50db21ad49cf93551eba2cd23a4c79905d21d0c972408b837e2bd40458b2f17fe2f045f189cd172a1dd41758749108640d41c4838b18ba2d823a4c4550f321b44121881113ce1ad48d6915b231a5d44619408b95ea022c5d58ba5160a2e6c5b3839d0a721c6c5db85ad11f621e42aa8bbd1b0658ec1f283eb022a2ed44b48b3881172bd404583ff06e21d2442fd19118151d2657284550eb216e46c488fd2ede217c1c5874903fe2d3c7fe8c2e90bf16e43ac8d8911f220fc47e845510bd2b9657c81ff1655217e24e914f2ede1d2659a8ffd170d134e92c8af881172bd40df8ae5072a022c5f38b17179e2df422a82eb09a60e241c58c5d1689134e4d0903510865dbc8d68c0481172b941ca8af5037e134c3a4838907162c4c58d85b915ea06fc16f808b0762217c29c8aea9637317459a4b138712317459f47498eb21d2422a871b11fa23e441f851116265dbc8a78b8712c246b2589c93915f20bac8d696a90e7e2c7a3a4c98d16ea46b43a444d397922da4585871b0a7223e442f883f09a6453c1c58b3c95eb06fc63d49698362403a045c6d30bee1ad416f95df25ea54d41e9808b12d20992572c1bf2bce3f948328ddb0b1e3ec438694e522e9275e1cc95370e3502e636c81bf27be0e941b480b92bce455470e497196ee2ff2489c0811f6226e2037c6b320c246e422e85af09f2146424d85e52c0e01bc13195ba8c97100c8e345558da6198470e455396262c3c0ff8aee89f7) (q (ReplayFast.packedGroup 6 0x2c4123824106ee2f9c6078c0b189e23ec44c8c0b0e7a2d0c3bc8b7c84a30b541d283d1036e1f22120c0b106ee0944123824104ca0ffa120c0b106ee0944120826583da420a120c37704ca2fdc17b85b50eb20eac694824085ef0e841f34251848e310c1bb85790e7a094443e88eb1611091e05883770b7e05cc17b82471fce2eac1ba855523161a3458b86d905aa0e944d091e5040e38721bac38b05d202c45f383770b7e3f9c604840d231642d447c883f16fa0e641ba440d8d9a0ba41c5840d162e30243b28b7d0dbe38a447e96ef10ee2f3a206c39b0cfe40d2103c673040d091e058837702e60bdc2da87590f2e115c25d82e90d1a103422d82471162343c511918c88b7117c1bb440d81620ddc22d840d06ee16d43ac84bb0d1a2c9cb7783770eb212ec17487970b7e140c5ee84cd17ba16ac2df85b11a3a22c225dc3770b6a1d6422d8bb908be2edc23bc403048d117e63583fd048d116e132837688af02c41bb817305ee16d43ac8797174a0ba43468b1104ca2fdc16a86d9299e2fbc2f888b085ef303c0b9837705ee155461e85f30f050bde0588bff06ee0bdc6204419a422484a17bc4d10b660bda1f3c249071e0f9ca7193fa881b16d43ac8743022a091c947840318690bde2df8ccf1aaa0afe44e8250848f094443f900481634f44058419b8e7a1de2058c19b048e02c4a9d837702e616a415f8b4518161d3c5d59273162d0afe0b9953b05be1b5c3ac85b5057e2d7c59c8aeb0dea362438982f6857f16d43ac81732a760b7c36b82bf0e7a0bdc3ce86cf06f72b9458242f78af223ec47f88990f6243ec7fb85d4848f05cc0cd80b12a76091c5a28c0b0e9e0bdc5d48d2b09762c5217bcbab071607fc4138af0848f091c1bb42bf969e2ef20cdc173016254ec1bb8c0f18362f046218b61165e0ba42bc873d16a65b92058c0b12e1e0afc058819b2a7605cc5a28b1713422eac939841923150afe1bb819b02e654ec123c24716c61d6422f8aeb04cb04543a1928e848f16d43ac86cf0f3a23ec47c88ff10f220fc3d885a9048e099459c8a410bae05f46b98713258909962da82471fe62ce2123c7590b6a1b3c120c79d03db1fbc47d40b186ee066c058824708c607b44cd817312961b5c35a95df05be42c470e917b22ae090431f924d018a2f441e88389034218dc1fe8c0716fa2eac46f91050f3d091e23181ed133616d44a586d72a761ad416f90b11c3a45ec123924d14b203141e881a1033e069e7928f011e7e37ac4d78e808163066c1bb953b01622d140b987590b6a2bac59c91130de902c60cd81732a7602c45d58b172e5e2df2058d53b06ee05cc25087590b6a0bdc36093cd11fa23fc431881111561ec42d4826507162d8c5cd896f12e6135435693ab06f617642ea863f044e0afc0d381810aee1ee423c84770f961a3c22b83e5166202c4a28839d0526571c167c1f5160d09961bb81732a7616a43ac85b505ee4f3447f87b102e205b4167826509aa2e6c64f8b0a84cb3d8c2df85d91eb20694a2a9195023a099217bcbb9164e0ba437a42cf86ee05cca9d85b5279a23f447c88ff115620fc3d882cf05d2104c1ba42cf8d8254ec0b98b9b160a13543568b67073a47141da8f86842f3ec41e542098e8a19bc8fe42058a82153473440b7816e3c1a0cdc19b181d07b602580510c6d066e0b982052a760ddc4f3853b03da0844420837702e60824102853b03da1d144f3816d08c604d42cf8217108a0bdc80083ef08b650440cd840d0efe4b6448883d3029a12d4bc2421782e6167c102953b06ee08242df8ccf0a7607b4108874513ce04d446882cf20022ba43968216859f118c1f7845b2822096c13684b526e1085e2cf953b03da08443a294370d7605b43b8939722a21854a5982f7084624449218491090a57b416795db2ca2053484283b71d523a247478e851ad63a6475a8e0701b610b419c821722d5082610289e706ee08247ef88470e5614ec35c8614841308241bb42058eca081436e96710832211e1bb85bf2f2216c4a1b9723108e2a7c8038f68908f1c940dd9331127d1e0e61e85110eba1e0a422c24703ce4a42420cfdf124243ba29dc5110a75106635d817102da118c36e903d048e43bc800859f0832232424284be8a7730a429d878397822d843cc82e90f051fbe43c82508f071d0c46c44d3a60a303485d85ec869307ec1ce86c70be60b9c3ac84d311aa52a4415854d069114ee3ae87611715146e2ee81ee89a71b3c1ce82e724c65c9a1f3c38f2df50de60be8e4e86ef05cc01f43718dbe0ad21b7c0db10e50c3e656887483df4b2c56a408b81262dca01fc08b27a200fa0d4c4c7088a259a01fc08b2a7600fc05f808b03de06a2183c85116cd07be0df923083535dac5e08b0503522edc5cd8bab0eb22ee4356830717562f0458281a9176e2ee42f981bf0a221d643cb897516ce07ec0f784f109d60c3c06287930c7e23cc4cd88b506de4e6c4ac88e7167107be5d58b6708c606a45db81fb037e14443ac879712ea17b46ed858f06de42cc8b88e5307fa18fcaed93051ef239eca19947703de08cc6cd436f8be625d445a939b16262ce2183cbbd0e7615d4323966f21fe23a447088ab11ea0de20d4c6dd0352424c5dc41a997362eac5b3839d03522ef439d8575126645dc47d8bb5113243fc3bc863f10ae2ce201fc08b27a2) (ReplayFast.packedGroup 6 0x127c2df83a10a7e12e422f800d16a2366c0d98d53103a1fccaf8884a800f116c05885ed0b0a0f440d081a701ee4f0469f819f014650dc52a849f0b7e0e8429f84b925de001cb28845f036622bc6cd87f9085a3a6c2418004834f02c422d81a72b5a30323f5ce1b1d2605fc79141a787a20e841e9819f0162028c22d943714aa127c0d085bf0bd63b343f581b30fe61f740d380510162022429f845f2b5a02ac4cd85a104be18ac31489428c57560447295f8834f116c1e881a1098e16fc766819f0162028ca1b8a5507420f4c3f581b30fe622442f5849f074a55bc29f92ef08be56b4a2d899b0b4216ec12f8ee70c56069a3f5c45b01620f440cf80a3286e295424f81a1074214fc3f5800d9d9a003422f881d13f11fae76680079d72381c75a8db51caa4bbc003445b87a60f441d283a1014602c4ab7819f03420eaca1b845b0f93000422f445bab8a144c52a85670ad2253c0a687290eda16c42d09569091612e447881d50d4e227c97d85c908b6354a0eac4b50dcd028e05181d5032a1dfe16f83d08ccb159c97587c88ad71c2c38286d70a09154e02881bb036e3ddc48884410e15075616f81d4857b15bc3b3877f2d6a1262128ce391b0e061c7a3423f8aa62bf20eac0a307a202c41e5856b03aa45d40db84950b39084e0528f0f1dc60a346e141d5814602c42b3943725d620640df84c103aa538c2d88213078a014a109c0a30162159ca1b92eb103206fc0cb81d50b62130405c8213128d075616f8173014602c42b3943725d620640cb86b3230e06fc26081a52ade0944109866503aa0af426595c517d22bdc46a92090bb5075605880a30ace50dc97588190d6609441e582130cca461c0df81972b8a0e246ff84c1034a014404c826d032208fc3f5863f088a2264b58874d03aa46a4595481980a20f4416a8cf108223ec222dcefd0aee26bc22d40a385be028a162cc630c29028e1d281a1033e066437480b10426028c2df82c5286e295469f92fb097206cc2419564858b067c1d2819907a6084c0d094370589127e2c39186858b295413685bf0dd214fc63d9305181a033497d81a7194e127c0d987f30ff2224440d85bb058a129c6e142138d6a252c1098817aad20d8eac88c0c814702c40cf819903421ba429f8363286e028a1d5c18f230d028e56a8c0314aa34fc97d84b91aa6120c1628819102e1f84881944111ca002c0518d5a857b259c15e436383320f4c0cf80b107560d8c07780a905c21b4c4b885b112010eaea1b819907a606840cf80b1260a45fc4b78767031e457c1d5496f94aa02c4ae295912ad225ba4b8c767031e0eaa4b7d2fb034e172c24f49699e8e5b7457b4251a25e2304227825092cf1a648a3423f847e1c2a332c6d30cca49a211fc23f09ed15ae0df8767031e550c2b5879300a24932306c6d72af21c2205bc60d016e386a4a7c5e906ca57124a5c94b0e11084e35a821292971c2c3699718857b1c2c35a82bd29ee09e249cc14d2b89084e49c95e91372084a4a3ce7f1dfe3cf479189af1bd124fe2cf856892730744b4d49298c625c2a490c7e10a692406a5685cd2b890d663b9835891e708bc562437b86f62cba097c767025d23ae19d877329b1239e3b693e28ccb1db4bb896710cca244244dd6b52401175e4cd8df887d3306c70984150b6e384c60d84150bae24a444d8af707d123869059313128d236660d92d7176e0e2c4eb48d78ace15a43b6842091ab226c468c8f5113b445c20989cd21322c1229dc7670ee2418c34e86a502e65644289853f0ad215942e6819d033e3b3415a96d529c22bcc7b78f7d1d4a10d429d487f828a0d6243ec9cb166616dc59b48778d4237e220acd5f167d09ce20884150dcd097e12f82730d4d21b601785172d410dfe16b837f098d1c8639087250ad12026122880904f10d6619d83588ef303a40ce877890bf156c8a9484788763b823bcc7790acd2116074877890834974725468d8ee654a233fc68d0cfe3ecc21b8f90904f00d401980030252351a40ecca10c62250a346c4390d19202694f905b055d084640486bb0eee57b4a308498818f084c108802500ee031a3f7d5671c4d1f262088f1a8f3f13443c1c971174d1dfe22695028ef312dc2064713a57209e22bbcd430aee36ca346c43308763e6233fc435087a3e5222bc43909ba43c422b46158b1a162c04045d98cba50ca2d5c667205515de0bd8d9c8aab01a4033836a8a77054488444bb8396251a23bc6290dcd117e9018c3e88b73a5470f817b1aed04be090811f259604ba22bc4390b051036220850a87cf10d4069c0d310390eae2b387950ad211149c743759ebe1514735433f82ce165217bc4412ab50afe7728b8c84cb1d74624424797ae0cfa120c5731f6902c61238b45048e090405883772d962cfc5ab84030b660ea4504928316ba2d7c01085790c8e3e949a18fc0848f090412393c702e6217a123c241048e5b2c13283770b66282461a875d08ed09961bb85b309a216a42b982be848f09040588377075205cc86c9283174a2fcc5fd879905d217cc3a888b0848309045a2824102e62ce45b089d7048e09040588377167e2d8484188ff0f6223ec44085b50eb209945ae85a90d662cfc52085d5200a132c20193f516ad09961bb85a90162090459f837716c2420c47f87b114822052123c0b104822d8467583768483))) (q (ReplayFast.packedGroup 6 0xf1c0df956f02c60dac11e822f046a0464ae295691af61c2c15787ef08be3b9cac08e19022a21f2004c0b1014a04bc0048587031e0a7400480a50162161c097818f014602c400480a50b0e001c2c58c63018a02a42d840b9a20e239484440a5801202e40f780b9000e0024b5180a5261204642ee870b1b3605cc22f40b98162001c05289bb0a79029600388410013001c05883790bda02e43b3836906ce5a24026912910c2404c004972908824f8a004c0b106f217b405c800706ce5a240cf83cf009a2184aa09129033a04cc3b384cb023255bc1399079097200243c285130a8e4e340b9863f01ee51bc24980a50d520a2c69086ed11a2231a145cc41084e2c02004c273000e046425c80b106f217b405c836906ce5a240cf9079033a002469f804d20261d9c3b885bf0a7e44c4b41874507ea089c6a883e9086e0b04ae4828b2c6e15da160cd17255e04440a88e488173001c08c82730c3a0b041bc819d016217b42b384b70882023c41780e9034202e4ad68506817313e405c42c1800e170c9b3819f016204c41b58239046a085403f89bb0aaa0de42f689b30b7e0464139853f09d256b428384a11a7e23c425c80a50b760b0440d889489d3578cb784379816213a40ce9687000e04641398ad5016213a42d8808f033a159c02595c5029a0de425b89ad2abd13a6003811904e62b540b985b10162001c13981190ad619940cf85db078203dc026956f11e241e4579814d09d2121443e92af022a172472445db800e09cc2ed466583461c4c1da8bd28ad7001c08c827315aa001c05889bb023255bc13985c30262067c9b3836b00fe08f411c82af0cca1af469b86b50ad51af600380b10b8604c41b5823d046a09ccab78119033e08e49b382af0cca1214245807f026626ec2aa82792bda1ddcaf185171192553c20b850a8ccb05346cd870b1632307c5c0839d20f1170e003811904e6068c1da80a284e709cc29dc5ed2ad217a2139c007016209cc02580e3298e0674390853b15fe031229dd5912ad224e2139c0b102e6205c35e80b12ade09ccac8960d0a7509ce35e814d1c26001c1b3836901621d9c3b8956f0cca0d2c29f8713009a048c38e819f0b424f8c13982671d9a16c405480c51eee10a42e1877913f256040a491091e42146e28d8fb48ef32ebc5c08c1f0e9b0e644164273adf60f3c1398df08e271d9c49f46bdab8a0d94ab4814c8ccb0464003461d8782028a2edc1190145170e16f84f70e15116e36c82d126a91056afb9292882310ec2198fa087d3230c7574371806a00e471e42e586863ba2134c0df2a21063613482bd04ce3ca20c4ce991e52061479e405380a606240c6818b1ab506266c081891c610af62e18e9884d33a640be8e2084af55a405141a791de3ddc3c9405fa5125a34172400780be06fc00380b1286e069c1db95e704ae16142c48ff084af50dc9e181bf076e579c2f6900d0f26099c5a382c904ae09a41308441088e1864823874b0a2605b40b8975b0e2623220d3c1bf014603b429e40a386e2236a02fc17300be0654a268007078a06ec0db80b10982069c02985b10a26168416c86bb014644fc15e41a7800e0b6402f81bb0162028c1628007014615c413182c905b2017c2608197032a51341e283bf037606dc0d280b12ade1674ac9806b20320fa471540a3800e0b2416c805f032a51341e283bf037606dc05180b12ade461c2b381a72b8a3ddc2068969082a306c92984d11ff109ce16482731fe1017e0588007014650dc02f819f079a596456a8173009a04c483c85a1016255bc2d88ff113360b247508af30822063c3e44411829a138c22088e70dcd017e0b9805e86f31de40a6405f800e02c4051943700be0dc446d83b70346039c1d582d905925aec22f80010cc90dc6b578d6b030e381a0d3d3c30ace01442088ff080bf02c40518007286e55bcb2c80ed04ce4c141ca83a1074a068416c829d092212340d380ed01620b142b891f9016257141bc83710ca2131c02f83fd2b3e026c46c43799d463dac2e58f5a86e3306c20a83e90b6e0de20d3d18712710646b3c8cf51ad50036220814c800f001c0df80b108b60f2c00681950755003622d81a7000e065400684c11f0a39347918f3d1cfe089408a93f6801b05cc2d28007032e06540df80a3016255bc22d83cb0712069430e953b048a0abc31982b506e207d435e851302e2571407b809928aa06443f687f1117222943a68571000200342ed474d81621c842b3856907fa4efc3a68627186a2edc61e8ee70b6e1dea30ec45b0796001c0ca81bf014602c4ab781bb036e069422f85b10a2605c42d080010d761c842b3856900a21db430e87e90822105c4888bc520011fa644d840d093118762d28389013209b4a2a8491032218743f4867711ea227470c468d8b8e146e3758fc488b7066400341a7a89a001a07bc6331011003661f82bf2f2e2ee2003c3d1014602c429f845b0b7e067c0d0849f286e29540d38d3f000e159c25c800d03661fcc3ee80f68907250c28340f7904e00246a988e5025a3884724833d044a1a3470a881d1ca10036058853f0146116c2df83d1033e068424f9437034e001c2b384b91a7e295449b8da71d764bec74c881d044a1a347624007800e069c28d845a800f116c2f683d10342069c07b80b12782001c89f82151a7e067c051943714aa) (q (ReplayFast.packedGroup 6 0x3d43f8c071227e1fc2203c4070b611fc62fb8c75121d101e389877700e61cc43f7833304c61c8c0b387290b1e101a3f7c7130f121ddc978805b1a220f942fa8bf914c11f1667e8c8d0606331a3bbc07307a6175e1b080730d2a1a8cb9242e18e521a6c2fa86950bee1c8c38488410f19063e6888d350a623232039c0731a0905562c3818e80e71ca439182e100e60554394872305c21e34628871300e617743518695199a09e2039c2e10e521c8c3c6871305c211443bb8d1107ca1a8434a8267093201cc68883e50d421a5413396cc880f101c2eb407396521c4c02d8d110bea16440398fb08eef1c4c34d85f50d2a17dc38496550eee1dee0c792b28eef1c4c34d86950e1257bc87c896d08a2161c6d585af13364c143f745d79a2232ec6928d3918de3184219846f10d50b8638982e1078255a43c4817f82fe169e351869504f10b86389878902fe016c68883e50d361a842fa86950bee17ec2fc87030b4e063c17094db0bae296c52e8c75219e57ec63982672aee12645e18d248baf34448a18cc68b4f1c4c3c4869b0d2a1c0c0bf816700b634441f287290bea17dc2fc87230b0e163c3d394db1b5604d469c85a7219e101c9778bf91485169e52585b914890b863c4817f00b634441f285f517f22942125d45904f905fe68883e50e521cbc2fa8723046a0c6c6b24073921a0fac484405b85c21c4c02d816502fe46ec003873100e60d847f487290e46092c3c6924d003a4db20bfc05b0d3605fc1e395df165105fe34a869b0e1205fc1b0824b80e61c4c39487310bea17dc39188650f1905fe0bf805b05c2001caab85a682ff01cc389805b02ca0b84398824b01e205fa125c73105c21c4c02d8073049637ba2d3c0731bdd092e0b280eb02ff07147f4800680e71c4c02d82e1031e389438982e1031e016c394872300e6269c3c640738d36016c34a871305c20f14384818f0bee17e4a6d85fb0f12507c8678c751869016e38994b70e2605fc02d855500e655a422682e10d361cc47f0934704960ccc197826316b25d12125c05b0bad05fe02d80730e26113417087290e465114959833f18fa0556940878c80b71c4c1708073089a063c2d3833f049609b4a22877b18ee34442fb85f929b605fc215859502b650fc02d813f1a2200e4abd86e902aa20248d0417f995e31fc0bf8d148b4f1ddc2d380730d36472c09a871305c2063c35087c5017e266c2da85b7009625544c147c58d36472c09a85f70bf21c4c170818f29b6113439486a10e621c8c45384c900961eb407487f103b61f123f8c7290d2a1c8c06292cd285e1e323bbc2e1199a01ca163c361259501ce16387290e4601cc3c6836110590b1e163800700e61ca43919220858f34441f280731a161c4c170877100721ca439786a30d2a17dc2fc87f1031e2b1c2c5858d0aaa1c7402d856f0842503ca3180e325be0a0416382151d5a52e440c82350eee24f468b896520b11fc638982e10d36472c44d813480e71fc438987890d361cc42fa86950bee209c389869b239604d417080730aaa169c0c78dab114d01ce389869b239604d4228878905c21ca439787310e46226c0c78ac70b1a0cbc0398089285e205a44dcdab10fb229c69c4865865a210611b9654905b4b2c3894827800e421c198965505b61c2240dc23706592026404881a8e275c0c3058361023114ee24680ef28b626ca170c2e1296e14ec17087290bea17dc391878b0f1e26d411e815f23d61c4c873453b8a7617b240dd70919b10b86350872f0b460b8430585df0b4e1ca434d87a7026a161c2ee8dab0d2a15542df83771236206c3818abb02f6433a40dc58f0b221e243f78fb116511fbe2ee85df0d361a8c34a93552bde47446b3453b8fde0b86350872f0b461cbc8dc853b0b0e1ca434d87a7026a17746d585bf260a583403b82e12a9a0ddc55d8d388a77022468883e50e521a84391881b0a7603aca7189f71b461e2a40dc81b103b16bca71481baad217b240cc047008a324240bc69b0d461a5438495ef1fb5202610f821919791fc63948723296e588c3c747ef8e461ca43c783c3078e37ba3f6c3bd070d1fa603580650a191f4608288208e2700743894665957a199454a47c9887a55fa3bdc26704951de603580691e9505ee65d8c8d02f6099c63047778eee32a40a28c8e8eef050c0a78c948e27019c08d46bda626457410546338c661f42316c62d0ced1aa6ad2833b05c91a1619d8e7e8cfb05140a78e548ccb2a8c0ff8ac08bff1acc2ff86a68c3b1a7c34c8a388bb712142d8457d8ae615f22ebc69b2e260b7ca1797448b87364ca0145779a9209d46ab881303e515ae1d1872d254915566298c4b1956061c638424b98b2423a012ca0710c9008e012801b0046092c896453d9de6569c73841ef83de2a6a27cc07d00fe0daa274c48d13bd12e638593570e11124ea569044884f2efc5f143f58e121c2c369867c86f3164c01842c18bee118c95d428b80020082139c0f10ff907be53e8ad90d0a2a9a097c0eb2e7102c655a8ab1154207fc54940a593c228bc1ce839b1521002661f8a9b15c207fc553400781620294097800700120f0c0dd836703de014c0588009014a06ec003836703de418c63185d683df0654162871282df05bc01740a5800e00240b1836b2a7a029400480eb13de02c2052c0b10012001c1e183bd02e6) (ReplayFast.packedGroup 6 0x24600f8090914b007cb6c489f803e271244ec01f1261226e00f921890fb007caa2486b803e4e32432c01f2669210600f9396905b007cb214827803e598a40ec01f2151206600f96be902f007caae4809803e4a723f8c01f23551fbe00f95b28f8b007c84d47a7803e57423bcc01f28e11dde00f8d188967007c2594297803e0a5a3a8c01f26310c8e00f83228543007c1504313803e0c4a18ac01f06291d1e00f950c8e6b007c9bb4731803e4dd2397c01f26f51ca600f936e8e47007c96c471d803e4ca2080c01f02011c4e00f907e8e0f007c81f46a7803e1a9a381c01f0e69064e3b381928d7f1e4c93e93a289f313e44dd85068d470d741af90e68d430d741af8d628d372bf4587809315dd1a565518abd01262a52340ca2103fe28ea321c399172d18d64a18d9a8c2f118c974460b871a346a0b7d41702dd17ee24f8ae68bf33f3c61e4307860e2f022fac7510be917de2df837688f7459400f80e708f517d635f97148baf118cb3d45a796ea2cfc1a78bfa8b37118c0bb82f30e31155639b878e89f71c9c51b449f957e2b2c5408a9d0a722b7212fc01f04bd0eae24f83aa88270db420944e79f9a13ea269c4e70e1505fe173817e824f050c09344bfa4923f9223ec1431fad01a603f8068882b0d2c20a4099813233d2234c0cf120910761c7861680fb0b3434040738a2601ca02fc07d00bd016e0a2805a809f162c02744078bba33421edc38f0e8d0b8623e83da85b700e45bd42c7845e18d213ec2ed229909ce390841c849705444df417f873a3e72034c0691da9052e0df913a826b35f466f407387be11a2038c0dd1bed017e03f93fe80b7086c6d7404f8e422bfa00fc6a10e5e168c02d805f0e5e1ca402785df003e01ac563933c80bf016c02f8072809f016c66e801f0ef20144027804d0bee01c2039c01f0ef20144027804d0e521cbc2fa85f7158e166c4c8899d1326265c4cc86431a5a30c202fc01f00b61de4028804f009a1ca439785f7158e017c2ee80719322509a02fc05b0e5e1ca4563806700d6007c2cc85ec80b701c402d805f026a09cc039814b00b6017c00f827d2ad2092c0bf427d8d361a542fc427380e20f1403883c100e6052c02f801f02ff50e42fd8c2080e7052c038805b00be007c34d86a125025cb422284bf00e6508c09ac99b04e501ce394872f0aca1a6c3d38135017e21f2038c05b00e20574039414b80b6017c00f87290e5e164ca2e844316b615ba039d30b00b501c62eb805b00be007c34d86950e0a101c65d8cd11a7234ec69885c91825016e039807100b60f1c16d83c504f901ce038805b04c655a41e280730d361a5438182e080e701c402d805f003e5cb44cd90a080b7016c351869504f655a403986950d361c1c00f85f50bee433c61f96171a7501ceab482c680b701c402f805b00e6007c68880390e521a6c39787310d2a1c8c3d3870502fe04d469c8c25191a34ec6308cf3086e32fc60980d9029616dc2da8c7919ae011c3dc87bb0f961f8ca6888e518de349c651407380e2016c00f82c72c5208dc2d3405b80be0f0c075956900b6266c822407180be01cc26987130aaa1c74038860b02f60b6c13e460b803e182a389c07304c21c4c2698cc719763234679897b18c11c7600f97332502508cae24713878201ca305d5c50bf734e465d85c91a6117e6381840689a7017c039956905be101a039c5d700be134c66695a300e5175e00f805f09a658a411b95690b4d134e34d86950e12101e00f89451a7234942e58cba85c334ec00f8d1107ca1cc42fa85f717f20ccc3e28b4882f703d4226908480e7007c34d86950e0a29a202fc2e105be017c0bd807285c3007c02f807302f61a5434d870509fe3d2c0c7c07b261505ee2d785dd0d361a845ad943b192e2bb498584c903d101ce02f85dd0c15017e03994b700be1a6c03985df003e1a540c797330e0605ec2aa8a6882f7007cb9985df0d361a54381801f02f629a20c7c05f0d3601cc2ef869526aa568c0c7405f80e652dc039869505c21a6c00f8731080e098cb9983330e06017c03982e1080e098c3988333003e5a8a203c07305c2177c34d869526aa0f4c00f85f70bea19dc2fd941f0b5e1c7400f87290d361cbc2fc94c7260a134ca07807906390b861338073058e433c34d869526aa007c1c7845e858f007c34d85f50d2a17dc3848676831f007c2fa85f70cee29a2039c5ed2b36063c2f680730e6237bca0383c7065d063e40e85ec80e70f0c1e2805a80e3007c34d8695289d016e00f869b0bea1a542fb87090cee43aa00fc073031e01c400e936d00b61cc42fa82c71fd2007c483407185c2063c3898165058e03cc226808100e61a5439486a30e4601c44d1878c85c33414389818f0e521c8c20382e119361e32170c0730e26063c2ef840702ca016c394869b0e621a542fb87230f1a0b8438483cb0c7e0cb4af79673259607145c78cc10752284450b8a0310a204d2203c18f078e1e2434d86950e06016c68883e50bea433c52e8361182e2fe2163c18f078e175a0c7c0730eee063c39882c7065a098c35193fb16510b1e3bb818f165201cc9789712831f1c4c163818f0eee17ec03987310fde0ccc13185f7283e1a54391871304721e240b3805b1a220f9439486a1080e502c3f88498880f1ddc2fd85f7283e08e4389878902ce016c3948723080e)))) (q (q (ReplayFast.packedGroup 6 0x1bc6398826d000e06740d08ecb05f23974093c1271e1d1b2e937873117bd19d60a181491cba49bc70d466d9e3a55a4791465981de122444d401fa8aa41d427486b5003d192e2d781c48c4f08f47bb461d8b8a58c20d4c4ed035118566cb8d6b0b923642277c1c3038202020dcc5870ece06e4898872519b61e4c277870b09fe140406244ef89de161c0dc879304721d9c898872519b60da40c990e70c2913be2c3861c8373161c31381b92d1213bc082864a89df161c27786730cea198471d85e921c61e52277c4ef0bc9192e92381928373189c33986750cc2161c0dc93ad0bda40dc87346278b0e319230ec575249114e65148a73149a291c29c8a668c2b1e4c1e385ee87c319646494373868633b4a49428f88a21474040424185760efc1d383a9076e0eec30e82df05ba0b64147876322d2090430a878f0f2649dc3a2863f15be196c4a48a81157e2b3c5468ad70d8a13448d192d10d561bc417e88cb112e180a120c3a905be2b7c1df861d0042196c14783bb00421e4c1d4916912922afc5678acb09a20902147c2df0cda192c1d483a707460e541b9828f237a00841f0428f93c20aec38086fd0da2090c0fd828f104a20321b9c64b07520e9c1d189e1048619b430e83bf05760e54912901b0d7e1d7c36581fb0df20a3c31f880f116e196c31383fd06e659ac4de470181262af237ed2250d7d1be636581fb20e10dceb1e83730d7f024c56d46a39b7a0cf46d6468b8dc2322c7ef46818e6a413a336c3a9153919ae2c380208cb7064c2f444bf845a12fa325c3a907462aa230ec3a9124917e63b38779230d179e1c795be8aeb01348c94545804249da29dc76710d513e63a78cef126513d667c88c1233e2072278c1930bcd13ae8738fb10e110f262f9875d07923f4a10bc58b02aa163410b4355828a54841aa44bfa626343224fc36112c9120e06a84a512ed109e2c285891f610ace4b382b28827015426386dd29b50e6e1cd8a0f145628ca1cdc643143e0e6c50243eb94f226a455543758dae548a1b9c1fb1df90c8e35891410cb645643369068861f024c54243078eaa4aaa153c681145909565508a9301262ac20c9c193054e28242f68193054e4d041d4956f297e095215ec08f2abd0a9e0de89fe840b13d41028374837b064c0de89f103d32aa46838ae2837b17b40de8193238616bc912916f24ee4a0c0f483950746167c8d890e515022aa456e8acb151a17cc3ae851107161d220dec5ed032613ac27894bf237a48948e183a3291a26ac2119134832717b42d2813b032616bc0de82a704ff09fc53942a794e6291c51e84cb02e628c45148399054e29342a39689088204c415e850120b90af62658a3d148e28c45148399054e29342a384412d125ca4091819f079e0f441c4834b0e990a9e514875b08aa1b34288871b0b7223f447d886310ce220459084ab14c2100c90a8a66837b064c2f685a5027629cc2d781bd04ff05cc42d41bd89e2132c51e817310c228c451484fb0f26550c1cc863f037a299c93e87650b56282c50d94370e06294c8c08a6107d60dcc32894651c660bfc79541bdae4254ec50641938b5e17b409d85bf06ee064c003910f04fe05cc3518377084e1dd4003910f099607a4ab4930b037a0e9483c80130d1617e43239683089e120a13fc00703621d9c898903706461e3c29d8946832704ec00385bf06ee17b426584eb09de13c40c9910f02e6109c49b81bd8eea0dec0de85810bf21ab4323830704fe104cb6188c6837b2e44b978bbc827727fc2d7813b15ce17b40de8ae3054e24244a642a783d22a744a682a7286e2a341a7956909f20af2153c38d2ad24c2c05142798fde0eca0dec1bd02762b9c2f684cb09de19445598adf15c60ab456e86ad0e7609fc46588c7116e226447a966d2cca24cc19c8a9c837b04ec57387970bda169454e894d15962b8c28885751a5e06f4546830f190106f61c69569160504ee2f6813b0b5e2554b44894f127904ee2f68ae70b5e04ec28084ff09de417425f80c50f26550ca9887010dfa1be4335842511360a9cb52861d0d4a09e41cf849e827717b457385af0c961afc0f4813b02421e5c5598a9d157e2b7c5658a8d0a221d6c2dc8743022a0b9c6f98e47190e234c2a281bc8d7f17b457385af0c96132c2d284eb09e203143c9863f027a50dc4868169010240345a3867107a60e541c48aa915662a341b98ad68c9749c493e83610e5a1e4c22786bf121e5ca41e88395157e2b2c56e85110b72192c38d490f827a243a351c6a312cb0b7cb71495589de13fc28080c52a62151c3c984210e02008c4d54909aad20f6a13cc3b31f4e276413c461d92120f8c09e80950c3a05a24a7c54708825a2428984f127c203144a2919d1c862d1a4a5c3930145251e49f80a2928b04148d891f3233924fe3b381b10f1e0c44435493d83d246c249bc3a509d61a84b7c8131261d24c625a88a6923703a48e8490f921e05a48438d62921f26ac985962d12b124363c986bf286e05a48068023ac360f4a00fc01f0045242600f935e8bff007c2ff461d803e18721c0c01f0701217e00f885e8dff007c37f4319803e0c62483c01f2dd9241600f8df09203007c85848ef803e5c1a473c01f252d0a9e00f82a691b3007c750425b803e096a46ac01f24d5112e00f844a91a3007c5cc48c3803e53d2453c01f2f09) (q (ReplayFast.packedGroup 6 0x1ba46918f2313721b64a2b8dc301a2195ca9f84e707aa0fb4294884f1e421edc2ae81431cb9195e7938f1919c60f5c32b88bd07d91866783823d0e76196411a807f00ee006c08c8e930e9a1434247861920ea049c79195551e4a1714528474d8dae506232cc01b20a649b436b865889a73c9c00d843b086e10c478e8f151e32414c93683d909a51cee78381190e921cec79247499aea3a4c5ef8181011a3c2a39dcf0702323a4c6ba80d7046a3b2c01b807700fe01ec7c58ee3008e08f479382150e763c843a4843708623c5478c83d9003608f411a807b00fe16743c3951a8e930854783807700fe01ec7c58ee3008e08d4765803702323a4c6ba80d7217a3a4c0a181491cba2d6c70d473b82a210f42e481b48e6b04b438fc5431e4904661828e5d046a3b2c03b807f00f63e2c77183c3203e0d747858343000e284418181191c351c5e226844725c11c0617c80068df308dc793454f84ea35246ab8b1c8a67157c2ac8314803714cc0c2801b1cba06542a78f21003616f69998e5c8a9f153c70d85bd003639740df926e8de3113c74d45bd8a6647322a7c5330a563c8a299c01b1cba16fc2998f210bbe17745ad8e931e3a386c06f81490de216f437c8dc30a9e157478c842d090644aa37cc19d0d9516f637885331e42177c749801b1cba2d6c70d81490bba3c7406f8f250b7e06b43f987f910aa21c42de85850aba3c6425195192a2e52bc4a98f148de314fc2dec5331e42153e00d8eb11cb914ce00d8e5d009a15c40c98305820a0654923401b8b7e048c1828e93030a14cc78e85dd1e4a3c842a1854f0326012c00d857528aa24746ba803f03021c5c785454f860a06142998f1d0bba3c847928543032615d44854549a27e3c62299c533060a132ca5b85ec8a670c1474980df030a16940a185bf19d2339470d80fb0a9235d45ef81ad0fe61fd43ee91030faa51045ec8c6d0a221d8417387430f7e21d461b8dc30096064c2b894690a65152670d86f11e420c140c28f2501f63a4c06f85bf0df214fc2a68f190a921cc4a6380e3034212447878f1508fa3c1c0b3913f042a17dca834549860a3c9437c854f0a923a4c06f81430b7e33a46728dc3094e1c040d687f30fea1f1c448934b0faa3824636939b11f242642de4701860a3c9437c854d1e3214fc74984cb0b7e05f4785838f0dfb00fc4d5841329951be61828e9301be050c2df94ef11c91876239861d295d1bc618284cb0ae217b230ecdc308d6531a24bcf1929c23c52182c61d1e2a0c14acd8e1b0de23c8c2958f2108921be40cb88c31a02193c372952508b2125c4f146f9ab36386c79283051e3a370c6d084731e32187478a959b1c361bc4791852b1e42112418283d90df214fca9394ca8df3566c70d8f251b860c1478e84a70b7e23943f388490b751bc6acd8e1b0c3a3c541828f1d0b7e177c7928f210a8610e43788dc31b42319c4728f190fc65384438846b23091bc6792959b1c363c744618d010c9e35d42508ebf0de211aca7086168de310e42a180fb09ba2484437461d87ca566c97085df2ac114962538f2486831224a7143058bc63c842f08f230a560c06acd8e1a830b01a47494159a8121fca034cf2300d21714792406983060d040c18127030a149403481590de6397433a89eb1e4631b43ea87f5151e3c7437c8f2482b319d44f581671e1e0c140468e1b0c3a056472e92bf18da0d0c3ea8ee30fea08bc18081ac80d3060c0348340860b06941e74069834a049c0c181850a4a1bc42f58f250df21bf472e81050de605640ce93071e1e4fbc50883051376287403486428dfb061409390b718d91be60a48525089a060c0b38185024e18740ac8e5d21aa31b42a687d51e321fd402881ad019a0c040ed8f648c3b06c429f861c8de3285405f81b10a7e588c70d861da1aa397437985590abe3c3c3d487028a4b060c7918f210a560d06b118e1a85f730dc6ba418583063c8c17c81191c3606142958f20830b0bec06b80d11aea370c39881a1033a061472e42fb85f614fc0c182f90232386c0a48035024e06940d587f30ff21f744728e5d0de615741e78f1902aa0c1410a823d1a263c9a182ce4b03050bee0c1816705f2046470d8149006a0d2c0938f2319d233940ac8e5d030a0e541da8f0b060a0bec1818ecb046a0c040d587f30ff21f745ec85252ac2112447287612b1653942cc87811e4e07d410e949d1a263c62180c0df01a23c7400a8dc2830b060c0b382f90232386c1a581a51e1e0f3c0c2838911ca2f643b0834306824c24771822f06d61e1c18080cd01be3e2c2268f1c86033c9c70d8149024e3c8c6748ce503561fe429287432ac21c7c2248829061207644d8951b07b23c620c2ce1b0292049c79187dd0fe62a3cab08f1d1e4a187465c8dc31aea023ca8441839e4646dc3788f251e0e053c09381a11b8618743f980d1033e39740c182f9074a061419e8ee326263b2c18094371c351bc609389fe830b1f74792934b025a1284254853f0a863c64a588f20830746dc09381a500460f4c0c192dd074a28341c98a13143a5cbc5084183872627aa093cf23034a1fac0c281831e1635d404680ff117e06943f5812716b63972093c1a50fd63c8c0c28f0b011a3c1c00383271d960be40c18d750de2370c093837d1e4a171401f8fe12b22303478e85eb094e4bfa093c1271e0d) (ReplayFast.packedGroup 6 0x59c08388e50fc61f7443887f3035a2f7c071861d0a91041e00d8106843b010c0ce8dc28087017415580431cba06160cf83ce80873c94155805d1d26061403494b71c36052402180d10072006c07d828d02ce0b6c2ce81590f0e1e243c081ad1e4e172c78e91451e32554c78a843725f2088c10e8ecb1dc6072ca74859f06250b6e214844318ce3c62155c2ab0a7e01747498185296e386c02180d11e4a0b6c9a78e5c85b7061415581550a7e017474994b71c36010c068801b02b61574b5a8f191e2a12a421589770ff251ea155cf25003602fc0c2805d1d2601a4a5b8e1b0086172c78e95691aea0aac25084a90b6616dc78c8a4f244a09ba155c08502921912146cf0b0086017474980d11b163c1a134c98711c90616792805d1d263c840a8804300361724b1887f7111609a421c818484d3017474980431e4205442e496310fea440c03480d11e3a55a417d41859926041e29f80be80870174749801b024e010c72e8f25020e3c842e480bf0a7e060c78e956916b62f7a0c1c5c902a210e4649888b0211041e0218e5d1e4a067c787804d000e06c402e8e93024e02b400d8b5b1c362f7c0be95691e163c742e584a7017e157c2ac93ef146a4f9c2294043800e06c402e8e93024e034400d80431e0e1d24ab48f1d020e3c84a5b8e1b02fa3c2c1888f2508e6172c4208f190ab602fa083c05d1d26049c0218f070e9255a478e814301a2006c2e98439017e14fc1f0404380ba3a4c0a1800705f2049c0688043003602dc08394b71e42054c78e95691aea060478583271d964f54b2e932728ea10bc78a95531e31054e0a185d3087202fc29f812d2246324a083c0b7069601747498143024e386c5ef803517b255a43f18f1d0f9a054c08385c282a7010c6348041155a125a083c05d1d26049c5ef95691e3a001c01c86bd0502382479240b78696048c003805d1d26049c01c833d297a3b8c05b8e1b17be1af40be82ab1e16168412f40b79e4a0174749801b296e3c842e480bf0bf24824610405d9e4a0c040cb8dc3016e3c746d0805d1e420c1472e803908e63c640288443122102de0cc8f0f032e370c02e8f2102ca0c1472e803901e6113478880811dc60abc146892a80bb0c1472e81971b8602dc02e8061020e05740b18e1b1e0e170c633822927aa3c647938119839652aa05bc3051cba150c05b8f0702c6041eacd81991e1e065c6e183051cba150c2b880390036386c0368f1d01e61c5c0408f110aea3b8c157828d125902de0cc8f0f060a397400d920910fd00e610a8119069600e47908153031e041c7878183060a39747928543016e0d6437c4183820e4d4c08c4107831e386c08c80391e42054c00d8199033e06847498e5d1e4a01a46e185430b92034403693511e3a1f74ab487f317be06b201cc07b00724c2c70d403980f6006c01c8199060a397408c821500fe03ec9ed8184807301ec03f801b0b3a046474994b71c3600e472e80fb042a1dc40c281a11b86034408381551e160bfc0be9050820f3a4c79280391cba04641a58183296e386c0a7807b00fe006c05f85cb1e3a55a46ba8bdf02b2040a01cc039020a041a0c2ce5d028a0d2c78794bd29ae270a020c48d09223c741348f148073010401c8f1900f601dc00d93051aea061474983d7085e10ac2188f211e2a3c9cb5a86712d3d06166ba8f2501ae00cc72e8119042a15340c281a11b8612a4a6887cb0fc236ec9a88f21296e386a0c2c1191cba05141a582151e1e52f4705949f0fca001c41d94fc80830c1408c834b033e46dc749403982320d2c01c8305298500e601c8185023239740a28f19069608540cb8dc303323c3ca5e8f250a9a12a409687e50fc6202c3e6885929a201046b68d751dc63c54118834109a6120c78e40399e3200e46ba82db1d260fb478e842d07ad0fb616d8e93007235d478c84851e2a10ac1ebc119060a39740a2834b042a065c0cc8dc3297a3c94067896309524d2a16dc0391aea00cc2358f190092046410a807b029e035c16d8f1d090a3c54215930b1c362f7c75b42db81ae00cc78c8049085a0b6c43981e18b963c9201cc46b1e32046424684911e3a3c541eb8e93029e037c0f0803887af3c6408c83051cba051416d8039032e368216dcf1903c3128c7924039809210cc01c82150f6a215403d807f0036546443982db2e3d046610a807b00ee01fc7838f8b046a08f47718ecb1e4e072408c8e930e76134c2738f1d03c23c6430c846b0c36124478a955507ae0fb4429884d101621549b5948f05021284a2b93f28c37338c78e80df1d9600dc771804700363c8c09394fb036a050c0a881491cba3c8470d80fd12ae33dcaaa96090c3618e4608461980ee4c120f0cf0702323a4c2738f1d01be08f439d84d3046a3b2c01b807700fe01ec7c58ee3008e085430c87b70ffe0784a708f271d9655f478a41e19e0e046474984e71e3a186411a8ecb006e085411e873b09a601dc03f807b1f163b8c02380df0f761fe432b8f2703c212445ce46579e46049c54741e19e0e08f439d84d3046a3b2c01b807700fe01ec7c58ee3008e046474984e71e3a037c10a86190f6e1ffc0f082f9000e42f230cc14302a2052472e8f212982386a273cf07047a1cec26981191d2608d4765803700ee01fc03d8f8b1dc6011c10a801b0cb23c54aaa861913be4d1c274846b091e))) (q (ReplayFast.packedGroup 6 0x1fa422c80510096400c37b404d80a2012c89a401d871e07fc032806b0a1601340338915003a04e2033c91500ce0194028804b038a001cab5922a803b0134033801d246e0472026c4cb03fe019403582d7009a142a09cc257053901360ff8139009a07fc4ea828d13ce24542d4850913410aae2df81ff122a0194035817305550b5e2df81ff122a0194035892507420aae01f85752b5a144c2ee8fdf0a0d0aa61de9542854b014402592ee85470e4c003428d817e2b3a026c06700a201340358c630b3a159a0ffc1ff02e624920ffc2df03fe2454492800707260d8424f8199079507fe4928a0913ce25844ba81ff13b50a2e7e192231f59096e776833d1e5101060a2804084971b64159421d873e0efc6808d491aae13120f0c6c30959072e3af921a8217042cb2d817883071adca1941598c8e17d4afa868282a706c484a87028273012c02882d727fa1fa2093c7432d15043e13793430f15042653f8fbe820f0bac3ad86f481f328640038a8a819f11bc1b740c38dca2a9205bc441268d02860aa893e81070e0447740758d02157c92b406d817e27d2034c2f1065d017607e85330271010610d833d18ad00f60c39310807352b40aa9006803714fc2c9401580723a4c00d8015007a386cab987fc807b00e4749801b002a00f479083051cba0104785805d1aea061c4fa827500d20bfc7839739203e0ef406680e51b8602141b98ee3039623ca034c10f13d64354673857913f901760208f0b006a005401c8e930036493c01e8f21060a397402280eb025e1cc478383cb05fe017419e8ee3097601a41058f270f260e7c1d38d4113da36840c5866c80d3005401c8e93003604bc78383051cba00f479080411e16017419e8ee3079603ac03488e1054652e2034c01500723a4c00d812f1e0e0c1472e803d1e420104785805d067a3b8c1e5860f2626416c317839f074e0a8c3c789ed03163c8c39494e280bb0bfc07d920906a9010601c8e93060a397407d83c307723c1c78794bd13861f9441d896b1d9609b401c8e9307860ee418294bd1cba03ec7838f0f13861f9441d896b1d9635d40208f1d00d201746e1406980723a4c1828e5d01f63c1c78789c30fc61f3404280cf06e6347c77182812625017600a80391d26006c1e18305077252f4850803d1e42397404884b71e4a159c2a18a96808300e474983c3060a0ee4a5e8f071cba03ec78789c30fca20ec4b58ecb0fc61f3401e8f2111d63c9c01a8147008a10e406d87bb0b86072c0208dc30c9e3404372846304b5010604294911a3e3c641408928807b00e474983051cba005400d8165007a3c1c8dd81c521423c7407280eb1b8635d444f8e1b01f601040c38f0b07723c3c4e187e30f9a1494a684041802a00e4749801b214205942ce804102aa4b22020c0391d260c1472e8165002a006c850859d038a03ac6ba80e51b8646ec78e803d1e0e3c2c13a82ff04ba46943e98ee313b227ea01ec01b002a00e4749803d1c3604bc1e18d751e16061c4ff403da6da1d1c249403980723c7401e801500360102021c98717b100e601c8f21002a16f402e80391e4252dc70d844d008635d406b803d002a006c091947b0fe61fd40ac87dd220601d40b38bd92a3a028478394bd1b86020c19e80c305523b8a02ec0391e4252dc70d80431aea035c01e80150cea01746e1808f12ba3c9478c80691cba03ec2a68c8480d3005401c93331e4101760218d75007a00e479080150cea021402e8e5d020a4dcc7928f190952191202ec0431aea11ac01c8f21296e386c06b803d002a19d400d80fb00ba14fc642405d810a11342ca88b309421912021c069007a005400d95691e3a01060f089f4807b00e479080150cea006c09394b71c362f7c0be95690e623c2c7928f1d1b86129c2e58ab90c1a131c56680010516495c37e8ad11cba0df42eb8f0f14f604241ce87e117b100e60d280151e4a00e429f85431cba576401e8bdf27d2008c3e8403d802a3c942e4801b13e900e679285c9003600544fa801b1e4a172400a8ac30ae200e472e803d0bf2571201ec1270036386c5ef956900da3c7201cc127002a006c365926f1b862f7cab481831e39005600d805d1d26010c6e1821d1cba01140a180151e4200e46ba803301ae00f478e808f00d23c942e48543008226dc422882f091611fc24286d91e2a1a9c21a82a50496324c3a4888d0b861eea020c0151e420874792805d1d26172400d8567017d00f600a8f210872017474985d3007235d406b821d1cba006c792854304961d240a980b71e0d00e608380431b86531c01c87e7111e1f8c00a8f2100ba3a4c10e8e5d0286011400d80691e4a01042e48061192500e60218dc301c60054790821d1cba00e4146803d0a6a239478794bd068603e470d8ee3293240a47ec94b8820f087472e80150e3e3c8201ec0151e420174749821d1cba050c39a401580ba3a4c083932f00ba3a4c10e8e5d0086370c01c801502c2059c70d8f0701f60a3478794bd007a1f943ef87dd10761f543f9896b0ed257847658f0b04da35d2146c0430342370a083c0431b8600e40838f1d002a05840b38e1b1e0e010c6e1805d1d260a3406b8d75010e1964a2a9560851b087472e80fb0086370c02e8e9308fa0684787410780ba3a4c10e8e5d0286010c6e1803901be52dc70d80fb1e4a0684787847d1e0e) (q (ReplayFast.packedGroup 6 0x13661828ea3052e38c40a481c90bda15747ab8f5b0b7e14fc24780a3033e03b41e7448f885a00ac1828ea31ed6191c89387f308d6215418cd51929ba3d3c1ea9638852f072418285ed0abe22720e4c3050b7a0c1475180dd0b7e0246182815b039214fc09b809083934c2c09c413782b60c14751814f02923ca402e8e3081bb037406b80d1052e3c2c6c08dd109ca0722048c02b060a3a8c7b584d9035900ae7b5802b0122157409b8f5709521412048c3050b7a024209bc319005612847b5855d1eae12a448d8dd08057024425083051ed6123c2de81370a2a00ac7ad94cb09463d5a28acb5b060a04e44ff848f81220c142508f6b033a374425384a91eb63d5c220841f0b7a1774aea4319860a02442508f6b1eb617b425183188123024424780bf01220c147518f6b0b9617247ad8f61089a056c2ca448f96b60c147518f6b159e172c7ad844b827227fa048c3051d463dac22580911ec217245674091889612847b5855d1eae128c2548f5b1ba21134048444b860a3a8c7b5848f0b92112c7b0448f96b65d84610848f0897112c282c19d1ba1123e3b38e3109423d84b5c852b1ece123c02c90551fa248a2247cf6b1eae1594251851528e63d6a14bc0dd01ae03447858d811ba2531ca2b8481091e0a5a259c0f305c35ae41708447090a4eec28294e10c6d112e7b584a109520c669ce8f5685370a6c7b342cd9e5208842258ed08537064c52b42819da20c64804426b84423ca212cce310bc214ac7b341c981c6098c12c826b1da212cca2b861105020b3414d8f6d0c0a2d2c7768f4f1eae0724abe930326d51a0606f80dd01a23d6c7858dd10ceb531c35d848104b212cc14b94568ce317142e58f672ad23d6a246cea31e52053c01a87b90fee056c9958e6c88973ca410d822504523bb47858f6d089600ac98d4287845e3bb403f806b002a493c1de835d000e3d1c1438a0d1afa34ca115ce3122c20cac927800721a9010610a8081046a08dc11580151e523db47768437067a010442380d91eb612346c044a5894212943278dd085e30bc4196466d885e10d47ab83d91e9d19ae1ae91e90659195e1db81a2810308cc0404599889a178c99844b18eca1db42cc44878a7e222c64941d187b253cc24394ab0c62074425886a6855708ec155464781be1f3a30ec44d2629151e2ef9044893f08b404041cd8892125caac8237005a073424f9615292d12beae291bd2ade45bc289876b244a4f944d589450ade013c21042778d9a16dc25741eb84ae091435d961504ee02a40f5804c856b55bc010864685530aa453982b508cb183c42d42b5855229cc15a89ff148e195c23586e908ca420c52684ab0a0616c452b85b71f6d12ae0df84758c1a16f2232c5a512fa130452b85e90bd6161c2c88465149a187477742b593fe291c32b846b0dd223f447c88ff10c622e441f87b109561d9c28984750b4a25f4831817314ae1a9434e846f1462151cb4491131ae606740ca819f141a481415a84412e5111d63b386ad164211d453083e50cd64f8ca2883fd0c7e197446f8a668cd715c42c3881514ad12ae47e88ab10ce27fc52384550d86195c35686ed0c7e29342dc93f90956299c1fe8765242e28340b98a29020e28c230ec3950e350aa6154846b0b6218744ff42a98cae11ac37482a90a06295c4be8fb8855319b4537866b23964a0c34e85e90552168a336ca472dbe4894b128a4c8cb7140cb6084c28cb306fc4ff4657899e291a002c0df09460012323c1bf0c3a17a20b7c16b02dd18e61d089fe898717840c942b388fa13cc05e84c320620aca10bc21702aa162c2c687890096503421842d782ee0d02053c0a705ad0b2e37282ca8c5f1b74a0a45258a2611bc3d1401980321b4c292807709d5006636984ff003118760df956f0042064a30dc6d722e518664b385752bc51836306860f82e627fa25cc359097118362fc858714dd17e65188093145117d6ab789fe8ba7056c25645c3873e497c16488dd0e62153a085c9892561040608091e2803b00740854153803a054a147c01d051d16f600e865a89df00742774253803a094a278c01d09e1085e00e821686470074191445b803a116a2d5c01d0d41109e00e84268277007409d44eb803a13aa0dec01d0379064e00e819282df00740b7417b803a05ea2bac01d27250de600e83788aaf00742d54549803a21b2108c01d042114de00e89108a6700745894207803a081a292c01d1225145e00e855683b700740ed4031803a00c227bc01d09ed0b4600e82d08a1700747334509803a2322283c01d2689139e00e924889a7007492644b7803a2d5204ac01d012912b600e8dce893f0074a7c4497803a326a241c01d136511fe00e916688fb00748aa427d803a09f2237c01d2465116600e8536829700740a54453803a44da218c01d0e190fb600e910e87af007488643a7803a58021c2c01d20010e0600e910a86e70074809436f803a0e121acc01d21cd0d5600e9094868300748454327803a4212180c01d29150bee00e906685b7007480642d7803a40ea155c01d217d0a9600e851684af007481041ff803a3fc2062c01d1ef1020600e8fee80d700744674067803a3ec2032c01d1f25014600e8f8c805f0074017404d803a0202025c0c5003b012c028801d098e2634152801d924a0aac032806b03fe142c00e804d12ea) (ReplayFast.packedGroup 6 0x38c40028e6d02821fdc437806b035a3a8a035c02b1ec2003c718852b1ece01ac7ad85e114ad01ae265802b1ec200dc7ab842f094a137427082a9098e185c680403780563d840078e3100b614ac7b396b929c211ac24284911eb6360421c806b006e1f0c437951d09ba3744250864e806f00ac7b080051cda003c7188141006a1f84445957f28da00dc2c1406b801e00ac7b08e310a560a6a02dc02b000a2462020cf6d044e0f1c785403786a23ca41e3806a80570014736800f1c62050467f8cfb008216fc02d8ea3006e00ac03681ad0fe61fd43ee87d511ca2f64636853f0a221d0c173834d27e23ca440f94e50612088c7b6406d80e201b47ab40718082016c0078f6b02723d6c46d802b00c23a8c01b85bf000a39b471880fb0282128c2a68473025237443f194c710e2542a036c00f00b6236c015844300da098c076832704d63b42036c02b00d7005410c8227043e3bb47b681191da100ae020805b1d4600dc2df80051cda003c7188141006a011403581391eb600ac3dc87f7125d01ae020805b1d4600dc2df80051cda003c7188141006a01140d681b50fe600ac3ee8f5b11ca177429f8f6b1ece15342988f571e9e538427292108057010402d8ea3006e16fc0028e6d001e38c40a0842d087610cc7ab8f6d1e9e0f6403581ad0fe61f744728bd90a7e00aa035c05b001e236ca52829c80b701040df89ff00823dac2f18f5b0bbe05942df80051cda003c7188141006a011402980eb1186538c6e8846b01aa11cc2538f57088644fc0ff8215002a21cc059843b05123db41188eec808301040028e6d001e38c402d844908863d5c03588e50a9a3daa035cf4f1eb6001473687e310b253147b5405b80823d6c0028e6d001e38c407d814100da0594998859d0a7e1dc409487e50fc620ec0358f2900e2016c776849f002a08941ad406b800a39b40078e31028200d4022806b0f1200547b680e1087629b2038c2f9000a39b40078e31028200d40228f2922c2020400a80e1044a1eeca88843b1e9e07347b6406d80823d6c75180df000a39b40078e3101f6050403688db1ed619c4146853f29e101b60208f5b1d46295c2e58f6a808301047a785db00e201b4ac88fe128d501060078e31008216c4048404180da14fc038844d01e6059402680051cda003c71880fb028200d4ac88041050e08aa048c5311ecd01c6036853f001e38c4751807101223604ab484891ece14c47a74091800a39b400784091c6101c6036853f000a39b40078e3101f6050409487dd0fe63a8c22680712bc23602038d5691fc2277a036c00f00da113409c8165267a03cc8dd804d0096066400387d9079501b62cc806d2ad236047b580911eae554c7a795691b023a8c06b844d001e38c40028e6d0c3a164c19f87711e5203747b6802b194a01c495f8463096a0054453916081bb3ca40078e31000a39b4022843704521232048cea3000a39b40078e3101f61534194944080db3dac7b385991d461714036400fab36003a031c5c71ed501762f091ba80931ed43ee8534801f3a8c7b5800f0b7e172c2e48f5b1ec2113444f400fa96e003a015c0051cda5394818825a801f16f400289191ec239b47518f6b02862b3c05f8567001e00ac7ad84412aa6007c7a78d81086a035c1f0402b800a39b47b089190286037c21c83e0801f3a8c7b08a57000a39b40a18045004a02240079509087e3d6c06f84391926221c44687c70fba14d4001800b0f76525410a82cd1ba2057c96f400f9ece3d842948f4e800b003c1828ea31ed600142e585c50b923d6c7b38f6102b61872002c00500563d8201bc0df01ba3d6a015c00f1d61001618285710b7a0c1475181510ae2003c0158f6b2ec25714a0e8e312d7214ac7b380371eae10bc2a083f9110e223442a8871081610141ea9473000a3d6a01bd211223e3f44980941b160d003e1828ea31ed6072401b8f610b92003c7ab85630ac20124bb096b92012308407e81b1062a1e3a024cf6b060a3a8c01b8f610b92072429f802b009211ac02e8f5b091212140128a5680bb054406f976108ad012600794e11ead003e1828ea3006e3d840a88f6b0b92072429f802b085e324c443888910aa440c6b684051e9e0f5400780491eb6111c1f98ea308d612242428d81004a2f1a024c53f005600dc7b0842f060a3a8c0a881c91ed61724649888710aa102c20283d51ada3d3c4468871000b037c00284e109ba1924235962b1ed900de2ae8f570ab2157c0ad81c90a7e0c147518f6b006e04dc04885cb0b8a3d6c7b3844d0b3a4ccc14080490856176c7a740498ee201240ad83051d4601747b6878905b63ca400a82252ac61c046b0405d889a01240ad83051d46018c794805d02f638c409c8015044e3ada031c63f0696018c3c681b1000d0a0606b86811b01018e114804900560c1475180632ac62174785840b01ea35fc3108eec8123072456782811eb60c14751819d1ba20344048428183922b3c0e49761184200ac29f855d1eae157c2ac8037060a3a8c06f8297042a0b1426595db091e2dbc00384af033e1ddc5f68f4707322e8201bc035006e0a047184297885a012418c41c98a7e00ac1828ea30b7e07247ad85ed01be15747ab8049085a0a5c71880350292136418cc87300c611ac42e831889b30c140e485ed0b0a056c10a804d09b20c140e493330bd9))))) (q (q (q (ReplayFast.packedGroup 6 0x13dc2d841c9839200d20c2c195030907263b381730a260e240da80070956384c0e681c90d2e1aecbaf41cd8aca15a40988195033e05341e7844103fd07262c5858d03fe07241e780dd06ce14da0e4c58d0b1607fc0da816d02e606641e989f30f0e14ea0dac76702da49c45e694790b16163428e85370a6506b6b4481952409069e51e82a914d505ee2e685ef159d057e1b082df07260f4c78180dc82b303c42d1415785be0e341d841518a320f8a0a1c0ef090504de0a68ace82571c9c72c41298e4e184a090c79914010476002855282330e4413e400f81ea003a08bc02d0c5d03f6303832281f706748e7405f80f2017a078c5dd098503761e580050799024616281a681031e5c1a4406b92b20ae2032c0650e31016e3518dc8800b0efc03590d9000a016c1e382bb01024f449f780dd000e06c407d82df17222e3415f8b8916fa2dd4201815880d701ac040c005153901ae06e800700d60efc91b406b81ba001c17c81b701220f14002805b078e0efc5c182c905b20b7c0ff84bf0852257c4ad8b8d222e3cbc7388ef3028a086ca4284db1ef60b6c256806b01022e4206ec0051451035672682ff1e790246078805b02ad01a697783fe80534bf47c34005812200140ae83c7077e402408e8061005201a2048c0f100b600140ae81c5078a0f1c1df84c102362d6c048802905e201842d893b12dde4072048cf850d0a3cf2035c2db095a1e4a030c6a90a7900161e383bf000a018418286a880c300141e28061077e0a540358091070e03741648a0d0c860352048c1d300d101ae1e283c7000e0b2425f4005878a001403081b7012203c41e383bf1e5e0bfc035822d032a39c47c380fd21aa001cb49807081fb150c2a68f81227e3dd206ec3bf21b20b2480b406b878e0efc182853c80c30f141e383bf01ba0184a0b83050a7a01a616493b080c30b2406e83c7077e3cbc1e2803501ba02441e283c7077e018403482ff150d0186048806101ba0efc17580fd00d607d408b406b860a01aa08bc2ff0576460c42182df18be2d7207ec0dd078a0f1c1df806880c303741e283c7077e03f40308b6300d312fc034806a81fb03741e383bf1e5d037618283bf078e0f1406e82c901fa045a07dc76301f6228a08bc2e51cc103f69d89017282e436410683ea81f7125c3c640dd8592024406e82ff00c1037619c833b078a0efc06e941727620c1472d40dd878a0f1c1df80fb072e2a0c86c8a75202e037207dc3c5078e0efc54384bf01bb01a4ad240d5872e28ca048c305012102ce14f8df481230efc71c8df5078e0a7a02dc1c100b60b240df80f1078e0efc048928305b2031427d92a500da048407880c50f260aac0594091877e0f140df80912baa035406dd23902ee0072048c0d50122177c2f0805b059206fc1e280f1077e505c8fb93b10b3e037407d80db0e4e0bd49238569293a03f4abc8fed022e08cc6b24117878a0efc2f09417037e036c17a80fd00ca03c416491f7098a1a7cabc81c10c96583a07ec3c5077e505c0bb834101ba03ec16481bf0b3e177c06d82f5248e15a486581c103fe103c2fd40dd81ba03ee39680da81bb03c41df83c5037e177c2cf85650592505c9d880910c7647dc2f090cb098e17ea06dc3bf254902462cf823b09de03c40e08f770556016c16483c5077e024432f80db282e4a9410581f30e5a0bd431e801719a6022401740db859203c404883bf21b2070415585df00b604840df80a5016738e47c0852d1ee1024604880f1047607047bb82c90bc206fc16f8677016603560df81e8816747dc12484c70dce16849c4406b80d639c2048c1bf078a0efc86581e8810f024c51640819e5e3e043b98f8880e3361c0c38e3880b707040df83c501e20f1c985805b1a3607a2034d26f00d2491a036c92307d501ae19e8ef280c70aa41534061878a00d202dcce71d06147406240498ece05543c7404188a23a6a01bcec301ae365a01ac035000a0a04751400f8df6226c2408904800b00d40028dd101aa3d6c066802b1ec2003c718852b1ece17841704005806a03340158f61001e38c400280870a563d9ca7396b8800b065c01a8d8101b23c2c06d8f5b00563d8400780051232096437f88450ace2b2a01ac02b1ec200dc01a80631eb500d601a80370b7e00ac7b0800f1ed617242e08ea309663d9a01ac02b1ec200dc7b585c71eb603a42e48ea3000a2464736800f1c6203ec0a08035008a14d43f180490f765ae42238040809300ac2bd8f60808308541668163009900de015800512320124035803700c2016c437802b1ec20014736800f1c6203ecb5c852b1ece201c90481930bc23dac7ad806d00823742036c02b1ec2003c71880051cda319c8c293631ead01068488040809300dc030802b1ec20014736800f1c6203ec0a08035008a0122035c03700c200ac7b080051cda003c71880fb028200d402280490056003c16696b880c300ac7b080051cda003c71880fb0282018421c8435087a10bc3368f5b1e9e3db47ab81390aea3ca4035812b0fca20ec03691610afe0d5a036d49729121214029406b800a39b419e81d11dd9016e0028e6d001e38c43f0802b1ec203ec29a403780563d840028e6d001e38c407d8141006a33fc67d805b0a5e148401b8f57085e01ac3eb87e1111655fc08b93230b060b9c7678cad06a2088c8a4406b801e) (q (ReplayFast.packedGroup 6 0x1342208566840b19ac1ac42038326418a0f9c35f0c160574bbc41ef85da07bc7f482ed03de0cbc0b38333046a11fa0f7c16103de11fc1768173270219aa0f7c1732702055a0f1c5bd029a02fa0e7c1610061018e03188e282c70aa451f41599c720c0c769413f855e084c506413588fa1c2a084c9ff003f058c00f41058eee26ac0a940d9ab5a118c2d786b7237243044f184e509365754044810d07e21cbc1eb9527049a518a069c1d30f2501e60038a1a80e31ba45a0406d800a005202ec21300c229da00fc007003e538c68480eb0c96017409a83010d7641242f2405d800e007c68494e3026a0dca00fc01f000a042200fc159289a0f0c1de834b000e001409a8079027e034c1829283003e17f4105805d00da01c4984878101b218ec0e781ee80e3131c00380710ace08146e58f430a4e3d1202ec05d00a5007e1e18005003d0366ac09597030e00d203cc13502b2001c1e1800501b201e40e180f304ea35246ab801f098a17f44d590df083e10840f985a30eda1ae440b8b65003a210408282c309261c820e7cd2b282e15da06cc135000a01347bb8441289a0f0c06c8277003e34aa0acc3c31186034c680413f86d604d61e18035045e08d403b83c3077a3fac00294b911860924122821316c504261e18d492e8a15d4aef40d9878600d206ac64f011e5aac7ef40d3800a0ef42a7407b9c2e38441448d9e803f00f4124801f01d652e4a71807b282e48dc06e89950412012a03dc03d0492013c00f80eb29720ef43c982370742566caa1839f2626538c461887702b2168c684935d2ad204fc0698ace803f00f407582492972007c03d81e301aa05cc68440d5807a538c10191b8803f05d401e80eb049252e406c94e301ba0e84acd860b073e4c4c461804f026a00b40f381591a124284ae290d7027e0fdc01a80d3003e564406a810882b307041b985af0bc904d601e808929c603ac12494b901b203741d0959b0c160e7c98988c3009e07cc017820307de57548dc95691a12571409f80d3802a0dc40ac81351f763c046f5843901a505667cd8efd1bce3ed421980d2826b171c77c8f9707ce378a06cc163077a08d491b836a809f00f40758249009e03641de923715a652e206cc03d01d6092406c81771fb5036606e803d29c605941d08d0901d6151caea821f04e20364824804c809f059401e80eb0492013c1c383a1297234242a380c52baa03660f182d6809f0bcc17a8733070200f407581730a8d00f606c804f007a0924b0a8d5704ea05cc96581350b46088c101858f03c613bc5e989fe826b0364027803d04925ba4b0a93dd04ea5a7c2cf81350bbe0f4c7f58781264a1e1c6b24135849209d46ab96150445013e027824927ba09d40e78387077a09d4027813509e2053446280a314ad013e01e8159009e0f4a0acc275282e48dc91c8577046e59d2027c03d09f606640ac813504ea1e4c11b822523c20704277821d03860c142ab804f0bf5056609a803d04925ba46a493dd04ea1e4c11b819901b20874182833503e6461c01695b1214249fa09ac03d026a1e4c13a93dd049205640e787ec82b304d401e879304ea4f7412496152dd2089401e8159039e09241c386f30b7a140c139803082b30924b0a81930b6104d69ee8275046e113c12496e90cf60894b0a813509de556a09ac5bd0a0616c43288030807b00f406cc22d1a36566c1e9403d845a096c01e409b85ee1324281403d8492026c39691e1045a0f4c680872b2dd258546ab8d49007a09ac264815905ed00f6124809b0e5a08b41e9830504ea4f7419a91e11a02005409a8415006a096476f8da90e5658546ab80d90b4600f42d84277ab2e061cac0403d8bbe0fec6a8867f2342565cac082ff007909ae12496e92c2a355c32d85a284b3092404d872d23c208b41e98d0104ea4f7419a96e904f608dcb739505098e005497785a7026b35e477481351bda372204dc259286e026a12dd44d07a5096613a81e50eee080e0bb83410b3e575204dc27527ba352412496e9045a346c19a82030cee026c7a08259026b00d46bc81871c41026e1168d1b27ba0924b0a96e9044a09d419a8d49040604d41168d1b04ea4f746a482492dd20cd4101809b045a346c13a93dd1a920924b748335040619dc01a8d99030e394209aca1b04b2096c1cf813484b7283412d8a2714e22144532425b869e28a212cca5f286a30fa116c27527ba09240e78387118a0ef41d0822b814627fa113d1f701961eb403c864c844b35241d190a32471088e0ba81770b6257542d1802f0e4a1cac0f2882700a6183a10fc0f3269108663598498839b505c2fe41c98d7e2eda041c5a1010506d605081b4815b55bc0b980ad074a28345398a312e5e28a2056c4ab14ae55bc0e4817314d629cc5188a290d8238a4185972f11ee23f41c48a0d0d1e219c46e953b015a291c26882768393144c0e681c8841b039c6bf41d389ce13c428084ff0095019e16f84e70b4a17a42f5850100cd0746b1c83f3088e1792033c59108fa5cac033858f0b46012c716406780ce17742d2857100de06e40e840678b1e164403381b90bee177c8b785dd0e1653944bc83d107a60e3c1d941d1949a28f428882df2b761c2c6228a6081c3064c30a8ace81b3038406c8d8e839b05543b38569032a16f40cf813105be0f441b380a1000e055452b814d06ca) (ReplayFast.packedGroup 6 0x15c11a856f0b0e00243a587270eee15b42c284211ffe575407885df00460e3c8f08018804716242c2842708624c2401140198dce204a004c58500ae144c4d580090ed6447491287ab08423d34932882c8013015c4d585890b0a161c289805d001208d42b78019084203f481c874b011e007443540198012162435a80188013015c2c380370011017602b8587006e1db402e806d0b121614213806920c603c42ef84312f120f4c9ac845a80d31a5c34e89a52e5613ac10f823d17a101762ad876d00ae16242c28587006e017403483b3076e01b437786d9097201dc8e8807301e2418c35291392e5501ce2188231049501b654d91db187d01a62c38057006e018421383d10bc6177c4d2906280c32a6c61f8093248101762ad876d0b1216142c38057006e0ed41e0805d16fe029437786d90c66353425c405d811a0f0c1da860d20f2161cad69305072626ea02bc1ef00ae16f42c285890c1a109c003817102da52dc02e872d0eda156c1c981b903de56b410283d30666052c4d2832525da05441d3405d80ae07bc2de860d000e0174213817103621614ad68513244e11bc28b906301e2052c1c983d306264d6a02ec1b1084e157c0c2819f10d60c448ba405782e600dc289805d026601842c3860d00ae157c61f8007036211bc0b880fb10d6418c17780f106fe4bbc0458ba280c307bc2de405d806e05ccb44845e808f13fc28090630d3a1a9434b95d51fc2144c043858906b20174023872d137254fc2b7405d8d3a1a94023972b0de253fa023c5071afe08cc18e872d03ad010662685df2dbd00de374804100d25a2401b80470d321a5c3498651271219da023c6e900821a5c83180f100ba177cad680692d1200dc02394b70b12161434990af0d32183403093890e9619dc90780cb2eb612c431e800708360072030c08f02e202c2023c08901561ae45d6403780821a5c02e94b720c6177c34980f12b5a00dcb0689f92b02097c306817d006900de020869700ba52dc83185df0b121614078869300d256b42df853f00da018425095792a4a00dc78d820d1aa239dc6ae8e731cb6395410a8411008e5acc067406180821a5c02e94b720c6177c2c485850d2642bc07880692d1256b430680a300c2195c0584061a18a332c07382572d7500de34984a12af2549466580e71e360834193821514aa018409680450fc61f9c42485bb1f7600dca888f9e80db010434b805d296e418c2ef80f11b36183202ec0410d2e418c07880692d1256b428985690ace064ca70959b00ba001400a916d2b0214b428d405d8d261a6434b86e9271218b2020c0692d121ba4ad6851300ba538c020809d0e4215a42b3808701e2566ca7095e50c5a01ccacd8c55012e1bac03640979c8a3e5c2968fb480e71ce47e28e510a5a3e82020c0412b5a0174a7180690a7e177ca5b85e31fc2193c7dc8de91f8e129c49a4041ab5a01a42d28fe1010e183402e86e9019216242c2959b0c9e418c04b86a52baa538cb4485ad00e6001c002801d038613bc5c98041046e075c16b825480e73f8403980b9a5de2f22043d5d51fc2144c04e85672a7e179202ed5ad0b7a52dc02e80f1181a2b54306405d8b7a52dc2c4858500d25a24ad685bf0bd6168404394c72c1a02240558ecd08ea02e476686e90a2604444a180bb244a12c44dd856f0c6218a4817805d0e0e0eca088d4b70a7e18acac095f913f21f740a096fe81731ba429f8007017202ee0658943248a12c491340b98c5656044fc87dd02225bfa043c0692d1256b405c8173017606741548a21010e28ea0cec0b90b7a52dc4a5800681975a7c28b8676817702e40b8816d0b7a52dc2c485850c1a001c06580bb009a36fc00340cb83620dfc177883c8173032c2f585a10b7a52dc03496892b5a16fc29f80b90c1a1944374819d054212f443e8d9b048a250c8fb419d8dd2185c524956d0c6902e62508d3d098e53844ff965111e20fa42dd8433112622543f0887101721372065c5eb0b4216f4a5b858500d25a24ad6851301961dac9f792250ade10844d5837d0455032e4ff94b70dd202c423d91d10196366c5d689430dbe4e42058c0a311e25944058838d157e133c2538a89022a3692058c0b1099e1992034c235095601a483183050266144c003846f2aea16f2034c0f102e61684182819d033e06b410193ef224a28d403492ef0f0508d618293330b7908be2d48ace845b4f8c20b8513044f05c40a942258d8a135a111c31b24a2075a0a4c7650c75010e0a48042815f0504057421d8002164a0f9d1c327a246f437084631356089c02a90a52269058e1c5803480c7018c0b188e283df08740f7819901b907be111821d000a06dc0dd83bd044a07bc0039365027d07beab7923711ba07cc479931303dd089610e80051af5088e0cc821d01ba0d8400380ac843b0f0c0ca83ab05460ee49f7827e83e7084c1bd41ef897609d20abc095031e055c2788938831f0b7c0ab82ed012a1c2c0d894b7065e5394843975b0ea6200a04ac17305da0254197844b000a0ef430c904c812b063c04a815d06b246ea04ac1ef0b7a05dc0f9809503de00c4a2a83da84130d7c1ae804c812b0bb41d193d90daa03746a5940d0e561a941af804d185a02520f9c249209a0e840f9820901e64c2c225420985da08241ae866b2b36346a104c1f3049241341d091b103de))) (q (ReplayFast.packedGroup 6 0x190447e88fb1172444495a86230a960d1a069c04b06d200dc56e803f15ce034c2188acf09fa13cc2da8ab3157e267c4348678811b54ac1b08a8d05ce012c1b4834b006e2b7401f8ae70ece058c56f843101de02341ed8aa882c71d5c83e88fb275e15a2046c361151a058c1da808d2e7627fa0b1c361151a058c4ff4037807e2b9c93e8a8d006e1e4c1a58a9d0eb6074c55483990382144456592a700122afc56786cd0b6e1e9447d8823196627fa0ebd1e11501074e3b280370f161c9c3c992a5072a47d40e085110e422b2a0e0c765006e1e2c3a28ad70be249f45468a9d05ce00fc573875b0f260d2c39b8797124e562c47d81f520fa457c56f4037a4fa2a3401f8ae70f2e18fc330865d15be2b5c35581c1153a1d6c17381d320fa23f447d88ad13020924855851115662b2c01b86bb207a2b3c0438abe83a7070454e86670cd200fc5738395073a2a0436f81d306d2012c12b907325be039420e41d3838207261ca84fb2549021e2db8086838349f45468aa905d2197456b87410cc22b7c355863f007e2b9c3cb8a9d0eb60e6483e88fd11f623fc45689810f621804288851f0a462b2c01b8651159e205455f403f807e22e440881c115be072454086c5153a489456e96130ebe5c5cad0862503962b8c56b863f07fa1d8c9f2928322d21d143c68aa9072a2afc9288243052612a43fd41cf87fa401201fc1c91502210c0e78acf007e074c55441cf9086073c55481c91502074e4668a9c839f23a40e08adf07464f9486c8ae313ba2b720e4c6e3075a40540f441c1a80a45bc0f441bd837a17a201fc3a3007d06e61c589fe835b1dec92e41a789f61144095419d845e27fa0bdc19d036205ec0038a57000a05320bdc19d0b6200140bd419d800a16f20aec5bf00120dda03ec067149901be4d594eb0c2d019e03e8a73033a28a40ae806714c2458c42b833700de2832033ca311452019c5358e2911f6025e2f8809682bb28c40338a6b033a01f450d815d034e1aec5148e2911f60bac3cc81ad141a5bbc0938a66835b1d6429f85390a222abc53084190bb1057650d8a291462019c5358e2911f60bac0ce87590f3205742888127155e299c53086dd250901be3c88a6680cf067403e86b505be019c0d6975d00de09143f841ad94ce14fc29c8a47048e283207cc24501f1029e35d9235014e00ba0cec07d1071019e3b2806680fb27fc9e88a47075200fc86c8a6714124f1c53584030d92295c2d98a6f0af21c42033c06700de27fc16f83a511da01f4103406fa2de29cc514875b05be295c5188a0d13fe02b452685b51b1223f435a88b922ae299c29c861b22e1019e51881b900de293451e916f05be06e43cc8a7314521d64175806714c2181c51195350a722832033c067035a074c2aa819c835b15c42e7419d8be201bc51e81d30f2618fcb05415daa7627fa065ca6f15c62cac065815d27a22ef45fd83a9007e2e446108397033a07bc60580210b662d0c7bf419d8576001c1c983a9079d032e0b98bbd1886090c36288f7172103261dd8014818f086c065403fa38200fa020c25707a100fe2df93ef00821eac2b5803f213a4364a5f819d037e16f406485dd04de28340e08a6303f6291497780c7035907062df803f144906b67808ef509463be2064c5bd0bd60af40648eee833b0ad4020d2830081063e79793e91ce106161e78d01042505761d79237000d03f6915838d012a259c07e83c701b9055e05689fe8297007c32c414381de1134025414182c212b209dcbb905d62e32099c75b25ed048646e80e30a9d045e27695c28223436c476814312f101ce0ae81ce80c301e4543807900e501065718041001227c418f40418a7e045c91291c313e2018408880210f5e16f40208694822f50140f4411183922a6207ec38d02ad03e636c89790e3a436a073c6d908fa0b4438240cf83de493a065c045028a4c32064c15b034502ee3968781065d02c67c08f870b923aa204bc5110e7e0482049c20901b9022e3b28116810f134448b407785d25aa2039c30f01f101b65f28b9f01262db2030c061153501a64578eb480c3024c553405d81fe02243958119286d015e0f38ae90e4e4da2020c04103e5011e27295ad0b5e48c406a89e30dfa1792020d4bf0dc20dbc3458d0101e255e2011c02f054a52ea00cc58118810026004851300ae006411a80230ace5a244d580370b7a021c00281c303820ee407880610e16111474d88d712ce57cc680928a8047015c11a80090ace008c9f7801900ae00dcad685bd01ba021ca71959b000a070c0e086590c4e03c43858b7f04a1008e00480570b7a08d4020801900ae0ecc00480370b7a08d4acd81c1077a4b541978cd51a5600d200cc0090b7a015c00c81750012491c04340198012015cad6856d0276538c1ed8057001215b409d82350ace00dc1b680f1000a5a2400c84452b5a538428985690e420274700862c80331c2c920400980ae56b42898587001200643b6823502ea05dc2b790f305e621ac02e874a803300642af800906da00dc28981750046418c1c080470bc600144d29240808f17ac0239240804700241c785df001203c401b92e7031e008a00cc0090b0a161c02b85130eee05dc00c88e710d600741c195d501ba177c4dd8327079d00662c3805700121d2cad6823502ea05dc00c854900bb0e3c9ca40198a26) (q (ReplayFast.packedGroup 6 0x487c55f89df099a16c477b4047809e00f401d802b008e00fc01b858d05be1ad48ab849500de0be4b87845d10322a041d989ff25960924389819d07b6045490f958500f602a42748134809f00ac16f86b522ae2b74037803d159e00ec01f8acb009e2accb8780f90bf5013e01f8ae7072a16d44cf88fd10ce19e455f84630f8a09e2015c02b007a2b7c0238acf007e2b9c565804f279900ae03a8a81006e01bc01e802b008e0be42c6858b03fe00544ff92cb071608bc08a8e4d155216c412486bb0f4e58542f3905b2b0a212a03ac03700de00ac023803b073e06e4554406f808e00ec1ca8037007e2b9c1c4815515960e3c8f68aa8809f07b44ff4047951a0e4c4ff803d151a057c56f803b072a00dc015804707622b3c2b8803f15ce0b6416e82c5159608bc9e6923d11f605f443c928f016a1cfc1f2924515ad011e01e8a8d02be2b7c1b081b1159e00ec1ca8037000a0594850904523760394075827503e22b5c35580470c7e27443c640479aae352401f8ae7010e131455f403d807600dc2b8803f15ce1e5c2c385910b1e2b2c3ac851103fe00f41cf8a9d15520bac0238a8d072607acb8e804e808f00ec01e8a9d073e2aa417580370b0e2b2c1ca857113fe1d0c55482450a2200fc57387590b7e1e5c1c5807711f21c6c55f86e508c6011c9c4804f956658cc6708ad6807b00dc2c7859103fe00ec01f83b3008200f42998a8c807b00dc2c7803f00760ecc1c7859103fe01041e9804b06ce2a745738a810d9e161c56585110e86020456e804f232e00f404582fb01c6104a027ca9d05ce00dc2c38acb0a2200fc573875900760e543cb87a511f622044c0921515ad01061c7804e807700ec02f80411519017e1b0838d01b9010601b804105f227fc965973a808300ec54e836d007e2b9c1ce95b5151a0b9c54080370082495c565857100ea01bc02f89ff25960454059405f807e2b9c1b38781018a012c567805f01a501d6173803f15ce2b2c3ad8797157e465c84188fb0a22221444089810aa22b7474f8ad680df0b4c05e80c2808300fc573803b153a00dc29f8767042e094c2c681550b162b7c54680dd00961e243c38101019a503403a8041073a2a0412b8109079d010671c8e191ce2044c08a800504d23aa201dc037007e2b9c5548a9d0eb60e6401d836106ce0da43c48a8d00822a0403782170b160b1456f8c9f071207fca068e1880df01bc5678aa9153a00fc5738399159616d47c3406f80822a0401d8361151a00dc3c4836706962aa454e803f15ce161c0a580c5159614443a1808115ba01bc1c48dd480df0bac1cc875b2d5212744159197059e2ada020c03b06c22a341b4836706962aa454e82eb007e2b9c1cc875b006e01042c3814b0b1e031456582570a221d0c1e783892d5220ac47c8ab70e3607d4b648abe8083010401b803b0f120da41b08aa9007e2b9c54e839902220b242a78adf02863862020c03b006e1e24554803f15ce2a741cc83c102aa23b456f8e19089a0da42ca403b95522a7401b80dd071201bc540803b05920f4482281652142493c18092c701ed00ee5548a9d01ba0e2401b815500de2a0401f8ae7073216fc2c8858f0082178c2ef8f8713fe465c0238bb30dca175c5598ed7298e00ea037c2eb007e04cc5734037807e2b9c0378123006e07240374037a3ea5a1c01f8ae7024e2a741b08a8d05ce02345678acb006e034e56e87570be61e5c069412780de0e5406e8127151a2b2c01f8ae7011a2b3c01b8add0eae17cc3cb8a9d05ce034e45889fe811b0234069412780de00fc573838d02472a741cc8aa881a72a7427d806f007e2b9c1cc839d02c62aa2046c361029616f2037c03715ba00fc573879700de1e4c1b08a9d151a0b9c4ff801f011a2b2c09389ff0b6a06f4567408d80de1e4c8fa806f0ece54ac2b4406f953a02343398adf0cde2b5c355863f007e2b9c01b8add0eae17cc3cb80d303b21cfc037860326c22a3445695b524f20bac3438aca81a701bc546836124e20e4c9d0406f811a19bc56b873f13fe2a743398adf007e2b9c01b8add00de2aa409184fb01a62b2c288808102c7534c540412385ce0be41a5801f219a49ec540406f953a02343378ad70e7e113c22280370a1e0db4173863f15ba00fc5738797159614441e48081157e01bc540408d953a00fc573803715ba1b1c3ab808d0f26550c27d863f01a62b2c091899f11fa22e47e996950c462afc0fa961307fa1b940b18a8d048a24048b18393103649fa0b1c08d01a62b2c01f8ae70f2e0b9c01b8add0f26550c27d8123024f049c4cf4123959618fc01f8ae70eae17cc3cb85b5232e2b3c7ef84630b7a03c427781c32b362924288908707fa2a3446f939b1169034e3c9863f2a8600fc573803715ba1b1c3ab876724f215a43c78a8d02461d14173871515ae2a0483d88fd115a22ac8558ab30012202440c8acf157e4fb456f408d806e2b741a5836106d2012c54682e7011a18fc3c292671502034c1b488652d0d034e12b863f007e2b9c01b8add0d8e1d5c56580d329be41f48cb8adf0dae0aca069c03f15ce1b1c47e88b91fa65a5455f81f5059502361b08a8d05ce00fc573803715ba1d5c3cb808d0e8a1e2c3b38acb01a62b7c83e8127824e23ea046c361151a0b9c1a5803f15ce00dc56e86c70eae1e5c56b8741011a2b2c0698adf20fa) (ReplayFast.packedGroup 6 0x37047064043829e010c17e822106a620cc41a87dd0ffe077400887db1b8e37d2021ce571b723834068804280c30b24120819f07650176007814f00360edc01a83bb000a0bf411080610ee20d6c41a88370ffe1fdc0ee92cf020606ac0e380d101be5dec77c8d710cea016a027c0351caa3a14b25814505fa0884bbd8061038e1dc440081dc80930bf459a4029876e0904468803c803700141db801b0b7a52dc051829d0b5e583200dc063076e001400d8029009e00d4024802501da017443b85a2809349bca5b81372ad20122027c02924de006c07f83b7006a00144108a07296e012607088a9030239547618543159500a600d8ccb001e0edc01a8241077600141d28007017e067c25f802900e60b640274029800e0be405f82df000a52dc0f19569009222a430a80330302026472a8eaf1d1e10d4063401b85be0edc01a83bb000a006c50394b7005203d403385a100de001c0cf856725aa1034498832c80df09049464067800a0eec1db801b005200d450394b7074225448c3856701c22b8ca3e818123b900a6a5b8137000e49e449c401b876e0eec1318029296e006a014c08901fe05e445094368037001c9d096d0801f0edc01a83bb000a3a64007818d031206046bc8ccb12a255a4a5b95fd25a23cdc2788dc51e7606cc1468439090e1fda007c3bb000a3a6400d8d7901da27fc1d08ccb033e372479f95fd1cc203440d587f30fba00a479a80672882002c3228c9909423cdc03e806f0b7a003c206406f85be183405b402981a206ac3f987dd09521534322800b2881006e4ff83bb000a3a6400d81af0fea440c74c80d700ed006e03783bb000a3a6406b83b7006a06040148f3700f20b8c79f85bf0b8a172479e8f3b080e174c7108f511cc2006c134407981ea16fc79f85c50b923cf479d84072aa23d4423587c080df0eec0028e99076e00d40378d790302035c03c81ab1ea22d6cafe40799d3235e406b81810fea440c03bc09f010a332c6e4406f84c60edc1dd806f2d260cb40d384fb00eb05840ff406f800e0e84120807d015a20e2031c0050776003401a80a3031a098c19580631c1a001c17e8a8c80c70bfc03c8a8c807b32d441c800500c600f4012837901da27ba01ec0632b8a32d441c8005007a16c40768ccd092201bca5b893880df0cac199866304121ccc17780890a12110c0a64063996a20e40ae81e8807b028c01a8b5b2c4652dc454832d03264b5401e405381ba00341e8405192ce1b4c2ff4049890a4e1a014cf3f0b963a62006c3b7001a4fbc02887ab0ad64a0c0f4400d80a6003409e8053009200341e083b700c600a454e4063807e16d45654053801a01461c782a300f9013e1b284ad08e10126146800d8592014428983b7000a012402780ff001a3f841b2838119e24b2c1c685fc801b01240028051009e03fc28983b7296e159c04e814d001a03d459281a305be0754286848b0105013e52b82a3159d01261db800504ce0124567817307b901260288267009e012402985b108d6018a029c00504ce2b54ac8805313fd013e02483c1000a01440b4800104ce0edc0028393071e0b7c027907911c50036006856680c70f040028a55076e0e3c1648393009e41e46c387c11d51014e1db81730092014c00082df11c5014e0b9800506ca02c42d0839b05aa095c701806280a30124ae2838f07260edc00282c905b2013c3de85d30161013e1cd80070149012628983c1076e00143bf876702aa01242b287930e8a111411d867b0ca218a44a0817b08ba2362013c04b03de009c0aa84928097009c9648037008305cc03e4037804e164c01b8007003e52dc0dd804107260372023d2ef0095010600f816507720a3c7414037a592009e01381bf0386177c2f185bf001201f44d580d508261bf401b930503a211b405c4037a37204340bc88212a59009e0028040803f007c2ef8005037e0f0c32c94b70082014c41094e3021a46e200fc165003e03cc226804d06ce007c226933d01e60594067804c803f009c00f898f078601d40288165004e4a8c00f94b7008e0ef43c3836106ce00ec01b804d227e11241b88077029247dc96180150e160d2c109804f00de57e48d3834315f101de9899567058d00de0728a1b027e27a4989803680eb007c01083bd21b201440238165004e4a8c38580752b721b84960806e80eb007c013898e80df49441098a7c80a30f0c013801f131e0d84013816525460ef4028404f831e3dec7c48e39008a02ba00fc01f009e0f0c0b280272546011c1de806f00ee01d486c91bd24a24b04109407595f601d203bc45924a2061203ac16525461c2c70c8ade80df1c2c9f7806f1c3229f2037c1b103fa4134176885f1a0255ac6e6401f803e013c0b2802725460ef482280e513761e1c3c0813f025214ea028c12f0a9d013e02783c302ca009c95183bd0242013c0b2805100fe0d9c2ce4051858a392a027c165004e07141b094ac804f07bc01385928097084c11f4027877a05940dd8367009600ec1e1807d227e11240b5941702de009c02785b1015611b451e404f80a20542023c45102ca1e242ce403f807e2b9a01ecb432b8900ee1b0801e806f056401a402b806e00ac16f84950d6a455c027858d007625e436c906b01cd00ee01e8037008e58cc5598acf007600ac01f82df0d6a455c24a806f0766584c12487c507b6)))) (q (q (ReplayFast.packedGroup 6 0x2b74033805a803300fc84c8a81049e0242009c04915660db454e803f0026006456785b50b6e2b2c55f865115ba006c54681b105da56d429d964915c5006e1c78013007e01245598019159e16d456585b7157e19444ff8a9d05f20b9c08a943700362b8c0429209069e394471093091c91006e289865115ba2a7401f87670052220c0eb40198012006c8cb4013871e00fc3608a9d0eb61e740bb817511f6226447e88b900922acc12480130d762a041ce804f207a008c0048acb00322b5c3a982b1151a5d54571401980122b2c2888249007e2a743ad87972552249c57180191519008e0248ab30d76092401f86c1153a1d6c3ce88fd117205d40bb8013009e40f455f87a711fe1ec447d8881115a11745678057005a00bc011851907c6073c565402d959e1aec124903d157e00fc54e81750f4e27fc3ad8797005a073400180a72ace2a340ec81e705ce2b5c4c086ab0e821824117851f1029015e35d88ad07ca015c06d802f000648d4ab38a8d03b2079c56b86ab237d015e1f286bb115622b41f78ad70d561cfc30481e103b20aec2f3404f95021aec54e803f15ba487cb8b95a110a22b8c56b863f0306015c1f7802e80930184356803f153a1d6c0ba817713fe0e3c0098a81073a5b1447e88b900922a34176875302322b5cad084f9009d0126540824900c22a74173803f073a1d6cb6288fd1156012447d88992222208c45c88630d5a247c015803515c65c5c18395af069e1cf4662819b15ba051c56b8ab70ca6195449d86b903f21ffc16081df157e0c3422a84cf030e062c23c406180c2115403b8abe80c3018456b86af00ca018456b85f1013e005401f8a9d0eb61e5c0578a810d9e0e74b62838f049209ecadf88fd28c64c4c3488285050636f2030c02b15c6027c01f8a9d0eb6018403c80af15ba2a041ce96c50ea623ec546911102fd013e56e876515c50046027801080a3014400840b987ea0042021c043002102de10c801081371ba404d40b5826a0042059d16f002102c68e48010815f13d40084045808a0042054c3750021029662e8010813f0b7c008409d823a004204cc6e91089025e84e801080d71ba403540958dd235ba048c9070021023627b8010810f125400840858dd20ab2041c4d300210206504801080f723040084079aa6a004203bc7c5002101d66ff801080e745fc008406fa35e0042033c6d30021019635a801080c71acc00840618d62004202fc4f300210176276801080b71c2400840598e160042027c0fd000d01263568224808b06a408b4043871a025201ec0f10bb500ce233815080530bd43b385131b6e05dc76c859a803716bc06c810a801f003c1e94019871a54cc02f80032b360ec2009c38f0b85004656f8a6b0032004400381b1171a006c6208173002616043ad8bb9027630fc29d82ef0dea2c9c2298bf70d9a1e9447c883f24b20e240f783612f0d006e0088513036200640b9876b2d3a22945dc813b0ea22c9cac7817105de460c42188b900361b6c88c401b964e2e340088c3520ee07ec0e58ef107fa1e6a00cd24100220064b4e8b2704864f445fb86d106da2e34ac788cd1086204445c96cb186a07ec0e584a905250066920836d0022144c620801b183a16dc5fb8fe102e205b453580070362006461f87670a76054c17780650a4a105c2298549090a2704263401180222e3200dc15d14d500469738adf18122ee40088c4100320e6461f801b005230742da8a6b00662fdc2318107164e030437285d701364654148403397ba001c38d88fd10ce19e461a833710f630aa014cadf0bee29aa00dcadf00360ddc535401b80223104604846b003230fc5dc813b00361d842da83990f4223fc3d888fb1102444447e88b9139e274c2b980970b2e401491e85d5185604941fe80df085a484c61a826509be475c0fb8344803716a4535401195be0ea486c8c3515be4f445fb8c0907522ee40089341164d004636487610e1e07ec45a88bb107e1ecc418906e801b1ccc8dc800d0006037400880070e661cb4001836106261eac01e401182e6004400193ef00f90046164800301ba08e4002817300fa11d452b839b0022059c25687bc8023001423a8a57000602c2007c00301b9002e02c90430931000e01480030466006c12083bb00860e8416e807d0262024441c4003809e00a413182df05920014007867d0466006c1db803504820eec6658191000601246b58db500660214234809f09421f0c3eb87e104ba04b4703853f00163b1400891ff08ee56c41ef88a68023114403a400b808a08a4a0087c91d72050475d4003808a098c99587f30fba20140058d4500b6527c6e3934b00060044250805d0a7e086c10090bd0c3e100421484251b19016e19e805c80171fd488187f30fba027c00580851b8e4c4c02d405da62635c2027c02904c60014007867d003639546ae80d703561fd4881809f010a332c6d640498532592a021c01b13fd00a600d863905920b6400783b7006a0eec002806100523954742814505fa08840218353106620d43ee87ff03ba00446e34043ac96343402740298086003c0308ccb05920b6400d83b704820eec0318029001e0edc01a805d0091018e0a78e571b723b6c068932b0fe6018c763833d293e4d2c2dc8b9480c703fc686811e80870184665801b001e0edc01a83bb0656010c02e8e571b72) (q (ReplayFast.packedGroup 5 0x9e0158007088606c4391877d062e50440138033214e022c03580a8806706c4087862911b2097c10840278342014a011d4b709960074009800d0056001c01180bb004e124401980318b3e089a013c02b296e00740518023a96e132c00e8013001a00ac0038039035a008c248844903b601340ad802b000e028405f85d100a6068403488f11b6a39547988e068047004c265801d001a00cc2cf8021a96e00ac0038171070a054c1aa878103ca0cc2006c02b000e1174ae2814d0b2652dc289817102da00348f79453089244842848355004208741e0808680430794199400dab8a05342c981710a2652dc0158007001a008428589030922028a010c59302da05c4289925d296e00ac003821d00425ad4098856f0e5a1db419894f704c20162010c51308ba145c284820f2b9d0036ae2814d0b2605c401580070a2649740d8855b0886217c0a9800f001a235410e941100c602e200ec013036e4c2c00284cb00620074010801300b201cc0289343036e06ec031807b016a00ac0038173017e1dbc02180230082009a021c1bb036e00ac003845d096e02dc01980890b3e054a011c17305f20654025800503323e1c0118f1f1efe39e479c8b2d1c8d01062d985b7159100c60108013017e134401581730096007401480310332037401d857d0f3e1a2403640318042004c05f80290096066426581bb036e001406e8015032e131c313802f8d1a3b9a013c3ff0f0500860f78012803b00743b58030803b00fc2658027003a00bcae284d1002627c403680212682078c912869b2192193c0028199003243a41094031aa96004a00ec0411bfa010c01f802108ba56549e889f11356023c00d801d006206c4813876308465714850814c80874f444f8876b0a26023c01840418e564472013c9f10996009c9e886e100aa118c00d85b10362168ca50872b0ea1009e0098b0d007e13542688bc8803f009c00f402b808200ac03e40418bea29cc0ab8464803300641458e750a863ea2004c00900260574020401f803e037201fc081002500c6082801a805f02cc2a289f10035002e35d800a805b001c009402b82e6004a014c393071e006a011d20915ed000e00983bd076a000c01183a1074a00a41b080c9005603bc13a8321014617e4065402b8b564f441048441089a138c2b385b1006100a61d0801a8047017402f80130742082400dc013000e01f42fc80ad14dd00661fe92231cfa0a2a009c013005607a2009c36d007e2a743ad80491566004c0158ae3003223ec44c8023151a006cada4023869e5cc4903863f0161006e54e80491566004c00c88fd117200ac5718063013e010c3a98ad72b6e) (ReplayFast.packedGroup 4 0x3522005c0130002065c0ca802d2b8a007c00e800503de005473b8fbb00163ed200ac01509a2005c222802e803f004c0008199003d0076014800c802f0064019400d802600040cc8007000706ec0494001802605cc009801b005a5714011800303420034000814d01d20af4029820909c616c2006c0032682030400080fb005a57140a680990ace00646058be7008248247e140038006008c01695c500020534006803d2ad216840b6801b12a250741f68031045a11843968563070a4fac264956b00a6088c462801680070004006816d005a57140a681a30062000c00e400d805a57140008029004d002e2a1920918150006a5b8001005a08740514001804652dc016800b02e255a40068eb91c8a02ac0be82b7000200d2011c02d004a571401680230b260d8c238402586ca00b4ae24023805a57141b2802d004a004c00080bf15aa33240114033898e2f9a016c029005900c6038811a805b00c40078361005900c6009819900760372013c1390299008ea5b814c8043003c04391ee8017002c2d8401d8052003a005c01d0056132c0098007001a002c93c81e28017132c00e8013001a00ac0038023088600841ec800b036a110c19f800e8043528c018400b888600ac00380a1067e06b40b6859f296e117401080270256060c198826d0015))) (q (ReplayFast.packedGroup 2 0x27402340038002006c0f78037000a06fc001400586c20012001c001007e00a40f7804b0332006c001807f032e07bc18281a52b8a16a40008537013a011400c8c0b179e2f9c7fa8c0e800b020c3c940018012000400280290002002c0098197012a00540b68007001a029c28c8c2c802b538c04d80050052) (q (ReplayFast.packedGroup 1 0x1600480010006006c05295c5013e008401340038026065c000800300ea018c00d81ef006e00140cc8097036e027c0378029246a566c6df820b011a) (ReplayFast.packedGroup 0 0xac001800100260e8400840038052000c0029623001d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39454 : (runProg 6 (evenMask 217) (s39454,get4 s39454 0) p39454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h62 h64 h77 h78 h86 h91 h96 h106 h109 h111 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s39454 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z941,(R (R Z4750 u15 15) u78 78),Z941,Z941⟩,⟨Z1773,(R (R Z5800 u62 62) u126 126),Z1773,Z1773⟩,⟨Z2581,Z7078,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z174 68),Z3719,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1129,(R (R (R Z4935 u15 15) u62 62) u126 126),Z1129,Z1129⟩,⟨Z1954,Z6146,Z1954,Z1954⟩,⟨Z2718,(R (R (R Z7291 u64 64) u111 111) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R u65 Z421 65),Z3886,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1302,Z5231,Z1302,Z1302⟩,⟨Z2076,Z6578,Z2076,Z2076⟩,⟨Z2904,(R (R (R Z7631 u64 64) u111 111) u128 128),Z2904,Z2904⟩⟩,⟨⟨Z666,Z4510,Z666,Z666⟩,⟨(R u77 Z1481 77),(R Z5490 u91 91),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u42 Z2258 42),(R (R Z6847 u64 64) u128 128),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3088,(R (R Z7790 u64 64) u128 128),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3564,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z984 4),(R (R Z4801 u78 78) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1814,(R (R Z5850 u62 62) u126 126),Z1814,Z1814⟩,⟨Z2623,(R (R Z7127 u64 64) u128 128),Z2623,Z2623⟩⟩,⟨⟨Z250,Z3762,Z250,Z250⟩,⟨Z1165,(R Z4967 u15 15),Z1165,Z1165⟩,⟨Z1977,(R Z6222 u111 111),Z1977,Z1977⟩,⟨(R u117 Z2747 117),Z7451,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z4114 u15 15) u62 62) u126 126),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1328,Z5302,Z1328,Z1328⟩,⟨(R u42 Z2140 42),Z6666,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z2930 121),(R (R Z7681 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u77 Z745 77),(R (R Z4616 u62 62) u126 126),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R u96 Z1582 96),Z5535,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u109 (R u77 Z2330 77) 109),(R Z6898 u111 111),(R u109 (R u77 Z2330 77) 109),(R u109 (R u77 Z2330 77) 109)⟩,⟨(R Z3234 u64 64),(R (R Z7817 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3593,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,(R Z4852 u78 78),Z1023,Z1023⟩,⟨(R u68 Z1851 68),(R (R Z5871 u62 62) u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2667,(R (R Z7157 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨Z327,Z3806,Z327,Z327⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5011 u15 15),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R Z2025 u111 111),Z6358,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2808 53),(R (R Z7485 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4291,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1353,Z5383,Z1353,Z1353⟩,⟨Z2194,Z6725,Z2194,Z2194⟩,⟨(R u57 Z2955 57),(R (R Z7732 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u96 Z803 96),Z4698,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1643 96),(R (R Z5586 u62 62) u126 126),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2455,Z6980,Z2455,Z2455⟩,⟨Z3373,(R Z7846 u111 111),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3674,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1113 86),(R (R (R Z4892 u62 62) u78 78) u126 126),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u117 Z1909 117),(R (R Z6026 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2697,(R (R Z7247 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨(R u4 Z353 4),Z3858,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u86 Z1224 86),(R Z5053 u15 15),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2055,Z6474,Z2055,Z2055⟩,⟨(R u117 Z2846 117),Z7576,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4364 u62 62) u91 91) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1433 96),(R (R Z5417 u62 62) u126 126),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2230,Z6783,Z2230,Z2230⟩,⟨(R u57 Z3015 57),(R (R Z7762 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z888,(R (R Z4729 u62 62) u126 126),Z888,Z888⟩,⟨(R u65 Z1700 65),(R (R Z5705 u62 62) u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2495,(R (R Z7021 u64 64) u128 128),Z2495,Z2495⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3503,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z956,(R Z4775 u78 78),Z956,Z956⟩,⟨Z1789,(R (R Z5812 u62 62) u126 126),Z1789,Z1789⟩,⟨Z2585,Z7087,Z2585,Z2585⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3726,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1135,(R Z4940 u15 15),Z1135,Z1135⟩,⟨Z1963,(R Z6158 u111 111),Z1963,Z1963⟩,⟨(R u53 Z2726 53),Z7416,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4004 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1310,Z5251,Z1310,Z1310⟩,⟨Z2080,(R (R Z6598 u64 64) u128 128),Z2080,Z2080⟩,⟨(R Z2909 u128 128),(R Z7649 u111 111),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z670,(R (R Z4545 u62 62) u126 126),Z670,Z670⟩,⟨Z1500,(R (R (R Z5501 u62 62) u91 91) u126 126),Z1500,Z1500⟩,⟨Z2275,Z6856,Z2275,Z2275⟩,⟨Z3098,(R (R Z7796 u64 64) u128 128),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3570,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),(R (R (R (R Z4811 u62 62) u78 78) u91 91) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1818,Z5856,Z1818,Z1818⟩,⟨Z2645,Z7132,Z2645,Z2645⟩⟩,⟨⟨(R u86 Z270 86),Z3776,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1172,(R (R (R Z4977 u15 15) u62 62) u126 126),Z1172,Z1172⟩,⟨Z1995,Z6306,Z1995,Z1995⟩,⟨Z2753,(R (R Z7460 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R Z515 u15 15),Z4190,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1334,Z5309,Z1334,Z1334⟩,⟨(R u42 Z2147 42),(R Z6677 u111 111),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u121 Z2936 121),(R (R Z7696 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z773,Z4663,Z773,Z773⟩,⟨(R u96 Z1589 96),Z5555,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u42 Z2361 42),Z6904,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7826 u64 64) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3613,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4869 u78 78),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u68 Z1859 68),Z5962,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2673,(R (R Z7166 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨Z332,Z3827,Z332,Z332⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z5026 u15 15),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R Z2029 u111 111),Z6402,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2818 53),Z7510,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4303,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1367,Z5403,Z1367,Z1367⟩,⟨Z2202,Z6733,Z2202,Z2202⟩,⟨(R u121 Z2981 121),Z7742,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4704 u62 62) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1653 96),(R (R Z5661 u62 62) u126 126),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2461,(R (R Z6991 u64 64) u128 128),Z2461,Z2461⟩,⟨Z3384,(R (R Z7851 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3686,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1117 86),(R Z4898 u78 78),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6078,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2701,Z7252,Z2701,Z2701⟩⟩,⟨⟨(R u68 Z367 68),Z3862,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1242 57),Z5194,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2060,(R (R Z6491 u64 64) u128 128),Z2060,Z2060⟩,⟨Z2859,(R (R Z7587 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z595,Z4398,Z595,Z595⟩,⟨(R u96 Z1439 96),(R (R (R Z5452 u62 62) u91 91) u126 126),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2238 u111 111),(R Z6790 u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z3036 121),(R Z7766 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z899,(R (R Z4734 u15 15) u78 78),Z899,Z899⟩,⟨(R u42 Z1726 42),Z5734,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z7033 u64 64) u128 128),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3540,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z968 u91 91),(R (R Z4784 u78 78) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1796,Z5838,Z1796,Z1796⟩,⟨Z2602,Z7103,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z213 65),Z3750,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1153,(R (R Z4952 u15 15) u91 91),Z1153,Z1153⟩,⟨Z1968,Z6182,Z1968,Z1968⟩,⟨(R u53 Z2736 53),Z7428,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u42 Z453 42),(R (R (R Z4041 u62 62) u78 78) u126 126),(R u42 Z453 42),(R u42 Z453 42)⟩,⟨Z1315,(R (R Z5266 u62 62) u126 126),Z1315,Z1315⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z6626 u64 64) u128 128),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z2917 57),Z7661,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z676 u13 13),Z4595,(R Z676 u13 13),(R Z676 u13 13)⟩,⟨(R u86 Z1531 86),(R (R (R Z5506 u62 62) u91 91) u126 126),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2287,(R (R Z6877 u64 64) u128 128),Z2287,Z2287⟩,⟨Z3102,Z7803,Z3102,Z3102⟩⟩⟩,⟨⟨⟨Z35,Z3579,Z35,Z35⟩,⟨(R u68 Z1006 68),(R (R (R Z4824 u62 62) u78 78) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1828 4),Z5861,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2649,(R (R Z7136 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨(R Z303 u15 15),Z3783,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1177,(R Z4999 u15 15),Z1177,Z1177⟩,⟨Z2004,Z6326,Z2004,Z2004⟩,⟨(R u117 Z2780 117),Z7468,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z526,Z4242,Z526,Z526⟩,⟨Z1338,(R Z5313 u91 91),Z1338,Z1338⟩,⟨(R u42 Z2154 42),(R (R Z6686 u64 64) u128 128),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u121 Z2943 121),(R (R Z7711 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4674,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1599,(R (R Z5570 u62 62) u126 126),Z1599,Z1599⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z6940,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨Z3337,(R Z7834 u111 111),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3635,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4883 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1864 68),Z5986,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2681,(R (R Z7172 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u4 Z339 4),Z3831,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1215,(R Z5041 u15 15),Z1215,Z1215⟩,⟨Z2038,Z6422,Z2038,Z2038⟩,⟨(R u53 Z2822 53),(R (R Z7530 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4309,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1403,Z5407,Z1403,Z1403⟩,⟨Z2210,Z6740,Z2210,Z2210⟩,⟨(R u57 Z3001 57),Z7748,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4714 u62 62) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5691 u62 62) u126 126),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2469,(R (R Z7000 u64 64) u128 128),Z2469,Z2469⟩,Z3390⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3692,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1121 86),(R Z4902 u78 78),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1939,Z6110,Z1939,Z1939⟩,⟨Z2707,(R (R Z7264 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R u68 Z377 68),Z3868,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1271 121),(R Z5213 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2065,(R (R Z6529 u64 64) u128 128),Z2065,Z2065⟩,⟨Z2882,(R Z7602 u111 111),Z2882,Z2882⟩⟩,⟨⟨(R u109 (R u77 Z640 77) 109),(R (R Z4414 u62 62) u126 126),(R u109 (R u77 Z640 77) 109),(R u109 (R u77 Z640 77) 109)⟩,⟨Z1452,(R Z5459 u91 91),Z1452,Z1452⟩,⟨Z2242,(R (R Z6817 u64 64) u128 128),Z2242,Z2242⟩,⟨Z3052,(R (R Z7775 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u86 Z908 86),(R (R Z4740 u15 15) u78 78),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1750,Z5744,Z1750,Z1750⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7042,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),(R Z4796 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1803,(R (R Z5845 u62 62) u126 126),Z1803,Z1803⟩,⟨Z2609,Z7116,Z2609,Z2609⟩⟩,⟨⟨Z228,Z3757,Z228,Z228⟩,⟨Z1160,(R (R Z4961 u15 15) u91 91),Z1160,Z1160⟩,⟨Z1973,Z6206,Z1973,Z1973⟩,⟨(R u117 Z2741 117),(R (R Z7443 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4058 u15 15),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1322,Z5294,Z1322,Z1322⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z6650 u64 64) u128 128),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2922 57),(R (R Z7672 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u77 Z734 77),Z4604,(R u77 Z734 77),(R u77 Z734 77)⟩,⟨Z1566,Z5525,Z1566,Z1566⟩,⟨(R Z2292 u106 106),(R (R Z6883 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7810,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3585,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4845 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1836 4),(R (R Z5866 u62 62) u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2662,(R (R Z7144 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨Z315,Z3789,Z315,Z315⟩,⟨Z1181,(R Z5005 u15 15),Z1181,Z1181⟩,⟨Z2013,Z6342,Z2013,Z2013⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7478 u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4248 u62 62) u126 126),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1346,(R (R Z5338 u62 62) u126 126),Z1346,Z1346⟩,⟨(R u42 Z2160 42),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u57 Z2948 57),(R Z7724 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z791,(R (R Z4686 u62 62) u126 126),Z791,Z791⟩,⟨(R u96 Z1635 96),(R (R Z5582 u62 62) u126 126),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2418,(R (R Z6958 u64 64) u128 128),Z2418,Z2418⟩,⟨Z3353,(R (R Z7839 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3647,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u86 Z1105 86),(R Z4888 u78 78),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u117 Z1900 117),Z6014,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2690,Z7221,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z346 4),Z3839,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z5047 u15 15),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2047,Z6450,Z2047,Z2047⟩,⟨(R u117 Z2836 117),(R (R Z7560 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4359 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1419 u32 32),Z5411,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2219,(R Z6745 u111 111),Z2219,Z2219⟩,⟨(R u57 Z3011 57),(R Z7756 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z864,(R (R Z4722 u62 62) u126 126),Z864,Z864⟩,⟨(R u65 Z1689 65),Z5699,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2478 u64 64),Z7009,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3710,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1125 86),(R Z4923 u15 15),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1948,Z6126,Z1948,Z1948⟩,⟨Z2714,(R Z7284 u111 111),Z2714,Z2714⟩⟩,⟨⟨Z387,Z3882,Z387,Z387⟩,⟨Z1288,(R (R (R Z5220 u62 62) u91 91) u126 126),Z1288,Z1288⟩,⟨Z2070,Z6562,Z2070,Z2070⟩,⟨Z2891,(R (R Z7622 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R (R Z4505 u62 62) u126 126),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨(R Z1472 u13 13),(R Z5474 u91 91),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2248,(R (R Z6838 u64 64) u128 128),Z2248,Z2248⟩,⟨(R Z3075 u64 64),(R Z7784 u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z928,(R (R Z4746 u15 15) u78 78),Z928,Z928⟩,⟨(R Z1763 u106 106),Z5749,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7072,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z944,(R Z4768 u78 78),Z944,Z944⟩,⟨Z1782,Z5802,Z1782,Z1782⟩,⟨Z2582,(R Z7079 u111 111),Z2582,Z2582⟩⟩,⟨⟨Z175,Z3721,Z175,Z175⟩,⟨Z1130,(R Z4936 u15 15),Z1130,Z1130⟩,⟨Z1959,Z6149,Z1959,Z1959⟩,⟨(R u53 Z2721 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3966 u62 62) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1305,Z5232,Z1305,Z1305⟩,⟨Z2077,(R Z6589 u111 111),Z2077,Z2077⟩,⟨(R Z2906 u128 128),(R (R Z7632 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z667,Z4520,Z667,Z667⟩,⟨(R u77 Z1485 77),(R (R (R Z5492 u62 62) u91 91) u126 126),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2267,Z6852,Z2267,Z2267⟩,⟨Z3092,(R Z7791 u111 111),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3566,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),(R (R Z4806 u78 78) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1815,(R (R Z5852 u62 62) u126 126),Z1815,Z1815⟩,⟨Z2634,Z7128,Z2634,Z2634⟩⟩,⟨⟨(R Z251 u22 22),Z3763,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1166,(R Z4968 u15 15),Z1166,Z1166⟩,⟨Z1982,(R (R Z6230 u64 64) u128 128),Z1982,Z1982⟩,⟨(R u117 Z2748 117),(R (R Z7452 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z493,(R (R (R Z4115 u15 15) u62 62) u126 126),Z493,Z493⟩,⟨Z1329,(R (R Z5305 u62 62) u126 126),Z1329,Z1329⟩,⟨(R u42 Z2141 42),(R (R Z6669 u64 64) u128 128),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u121 Z2932 121),(R (R Z7684 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z756 u111 111),Z4620,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u96 Z1583 96),Z5538,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z6899,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R Z3235 u64 64),(R (R Z7822 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3594,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4853 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1853 68),(R (R Z5872 u62 62) u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2668,(R Z7160 u111 111),Z2668,Z2668⟩⟩,⟨⟨Z328,Z3808,Z328,Z328⟩,⟨(R Z1207 u32 32),(R Z5022 u15 15),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2026,Z6362,Z2026,Z2026⟩,⟨(R u53 Z2809 53),(R (R (R Z7487 u64 64) u111 111) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4294,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1358,Z5387,Z1358,Z1358⟩,⟨Z2196,Z6726,Z2196,Z2196⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7734,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4701 u62 62) u126 126),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1644 96),Z5657,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2456,(R (R Z6981 u64 64) u128 128),Z2456,Z2456⟩,⟨Z3375,(R (R (R Z7847 u64 64) u111 111) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3675,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1114 86),(R Z4894 u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6042,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2698,Z7248,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z361 68),Z3859,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1226 96),(R (R (R Z5054 u15 15) u62 62) u126 126),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2057,Z6478,Z2057,Z2057⟩,⟨(R u117 Z2847 117),(R (R Z7577 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4366 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1435,(R Z5424 u91 91),Z1435,Z1435⟩,⟨Z2235,Z6784,Z2235,Z2235⟩,⟨(R u121 Z3026 121),(R Z7763 u111 111),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u86 Z891 86),(R (R Z4730 u62 62) u126 126),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1706,(R (R Z5707 u62 62) u126 126),Z1706,Z1706⟩,⟨Z2498,(R (R Z7026 u64 64) u128 128),Z2498,Z2498⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z964 u91 91),(R Z4777 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1790,(R (R Z5814 u62 62) u126 126),Z1790,Z1790⟩,⟨Z2598,Z7091,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z207 65),Z3727,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1137,(R Z4949 u15 15),Z1137,Z1137⟩,⟨Z1964,(R (R Z6165 u64 64) u128 128),Z1964,Z1964⟩,⟨(R u53 Z2729 53),Z7419,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4016 u78 78),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1311,(R (R Z5256 u62 62) u126 126),Z1311,Z1311⟩,⟨Z2081,Z6606,Z2081,Z2081⟩,⟨(R Z2910 u128 128),(R (R Z7651 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z671,(R (R Z4546 u62 62) u126 126),Z671,Z671⟩,⟨Z1506,(R Z5502 u91 91),Z1506,Z1506⟩,⟨Z2276,(R (R Z6862 u64 64) u128 128),Z2276,Z2276⟩,⟨(R Z3099 u128 128),Z7797,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3574,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R (R Z4812 u78 78) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1822 4),(R (R Z5858 u62 62) u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2646,Z7133,Z2646,Z2646⟩⟩,⟨⟨(R Z276 u78 78),Z3778,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1173,(R Z4978 u15 15),Z1173,Z1173⟩,⟨Z1998,Z6310,Z1998,Z1998⟩,⟨(R u53 Z2754 53),Z7461,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z517,(R Z4196 u91 91),Z517,Z517⟩,⟨Z1335,(R (R Z5310 u62 62) u126 126),Z1335,Z1335⟩,⟨(R u42 Z2149 42),(R Z6678 u111 111),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u121 Z2937 121),Z7697,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4666 u62 62) u126 126),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1593,(R (R Z5557 u62 62) u126 126),Z1593,Z1593⟩,⟨Z2363,Z6910,Z2363,Z2363⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R Z7829 u64 64) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3620,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4872 u78 78),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u68 Z1860 68),Z5970,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2677,Z7168,Z2677,Z2677⟩⟩,⟨⟨Z333,Z3828,Z333,Z333⟩,⟨(R u86 Z1211 86),(R (R (R Z5027 u15 15) u62 62) u126 126),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2030,Z6406,Z2030,Z2030⟩,⟨(R u53 Z2819 53),(R (R Z7511 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4305 u62 62) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1394,Z5404,Z1394,Z1394⟩,⟨Z2204,Z6734,Z2204,Z2204⟩,⟨(R (R Z2998 u106 106) u126 126),Z7743,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z840 65),Z4706,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5662,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2463,Z6992,Z2463,Z2463⟩,⟨Z3385,(R (R (R Z7852 u64 64) u111 111) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3689,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1118 86),(R (R (R Z4899 u62 62) u78 78) u126 126),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1924,Z6082,Z1924,Z1924⟩,⟨Z2703,(R Z7254 u111 111),Z2703,Z2703⟩⟩,⟨⟨(R u68 Z371 68),Z3863,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1248 57),(R (R Z5206 u62 62) u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2061,Z6494,Z2061,Z2061⟩,⟨Z2878,Z7590,Z2878,Z2878⟩⟩,⟨⟨(R u77 Z637 77),Z4410,(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R Z1444 u91 91),(R Z5453 u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2239,(R (R Z6792 u64 64) u128 128),Z2239,Z2239⟩,⟨(R u121 Z3037 121),(R (R (R Z7767 u64 64) u111 111) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u86 Z901 86),(R (R Z4735 u15 15) u78 78),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u42 Z1729 42),(R (R Z5736 u62 62) u126 126),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R (R Z2504 u111 111) u128 128),(R (R (R Z7035 u64 64) u111 111) u128 128),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3543,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z969 u91 91),(R Z4785 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1797,Z5839,Z1797,Z1797⟩,⟨Z2606,(R Z7104 u111 111),Z2606,Z2606⟩⟩,⟨⟨(R u65 Z214 65),Z3753,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1155,(R (R Z4954 u15 15) u91 91),Z1155,Z1155⟩,⟨Z1970,Z6186,Z1970,Z1970⟩,⟨(R u117 Z2737 117),(R (R Z7433 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u42 Z456 42),(R (R (R Z4042 u62 62) u78 78) u126 126),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1316,Z5267,Z1316,Z1316⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6634,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2918 57),Z7665,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z677 u13 13),Z4596,(R Z677 u13 13),(R Z677 u13 13)⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z5507 u91 91),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R Z2289 u106 106),(R Z6878 u111 111),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3103 u128 128),(R Z7805 u111 111),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3581,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4825 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),(R (R Z5862 u62 62) u126 126),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2659,Z7137,Z2659,Z2659⟩⟩,⟨⟨(R Z306 u15 15),Z3784,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1178,(R (R (R Z5000 u15 15) u62 62) u126 126),Z1178,Z1178⟩,⟨Z2007,Z6330,Z2007,Z2007⟩,⟨(R u117 Z2782 117),Z7472,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z532,Z4243,Z532,Z532⟩,⟨Z1339,(R Z5316 u91 91),Z1339,Z1339⟩,⟨(R u42 Z2157 42),(R (R Z6697 u64 64) u128 128),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u121 Z2944 121),(R Z7715 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4682,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1605 u91 91),Z5571,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2406,Z6941,Z2406,Z2406⟩,⟨Z3339,Z7835,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3639,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1069 117),(R Z4884 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1871,Z5990,Z1871,Z1871⟩,⟨Z2683,Z7191,Z2683,Z2683⟩⟩,⟨⟨(R u4 Z340 4),Z3833,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1216 96),(R Z5042 u15 15),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2040,Z6426,Z2040,Z2040⟩,⟨(R u117 Z2833 117),(R (R Z7538 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4310,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1415 u32 32),Z5408,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2212,Z6741,Z2212,Z2212⟩,⟨(R u57 Z3002 57),Z7749,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4715 u62 62) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5693,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2472,(R Z7006 u111 111),Z2472,Z2472⟩,Z3412⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3696,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1122 86),(R (R (R Z4903 u62 62) u78 78) u126 126),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1942,Z6114,Z1942,Z1942⟩,⟨Z2709,(R (R Z7271 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R u68 Z378 68),Z3875,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1279 121),(R Z5215 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2066,(R (R Z6530 u64 64) u128 128),Z2066,Z2066⟩,⟨(R Z2883 u64 64),(R (R Z7604 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u109 (R u77 Z641 77) 109),(R (R Z4415 u62 62) u126 126),(R u109 (R u77 Z641 77) 109),(R u109 (R u77 Z641 77) 109)⟩,⟨Z1469,(R Z5460 u91 91),Z1469,Z1469⟩,⟨(R u42 Z2243 42),Z6823,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3072,(R Z7779 u111 111),Z3072,Z3072⟩⟩,⟨⟨Z914,(R (R Z4742 u15 15) u78 78),Z914,Z914⟩,⟨(R Z1760 u106 106),(R (R Z5745 u62 62) u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7050 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3548,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z978 4),(R (R (R Z4797 u62 62) u78 78) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1805,Z5846,Z1805,Z1805⟩,⟨Z2610,(R (R Z7117 u64 64) u128 128),Z2610,Z2610⟩⟩,⟨⟨Z237,Z3758,Z237,Z237⟩,⟨Z1161,(R (R Z4962 u15 15) u91 91),Z1161,Z1161⟩,⟨Z1974,Z6210,Z1974,Z1974⟩,⟨(R u117 Z2742 117),Z7444,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4080 u15 15),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1325,(R (R Z5296 u62 62) u126 126),Z1325,Z1325⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6654,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2927 57),Z7676,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z737,Z4611,Z737,Z737⟩,⟨Z1568,(R (R Z5530 u62 62) u126 126),Z1568,Z1568⟩,⟨Z2293,Z6886,Z2293,Z2293⟩,⟨Z3211,(R (R Z7811 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3586,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4846 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1837 4),Z5867,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2663,Z7148,Z2663,Z2663⟩⟩,⟨⟨Z316,Z3792,Z316,Z316⟩,⟨Z1182,(R Z5008 u15 15),Z1182,Z1182⟩,⟨Z2016,(R (R Z6346 u64 64) u128 128),Z2016,Z2016⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7482 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R Z544 u91 91),Z4250,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1347,Z5339,Z1347,Z1347⟩,⟨(R u42 Z2161 42),(R (R Z6710 u64 64) u128 128),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u57 (R u42 Z2949 42) 57),(R (R Z7726 u64 64) u128 128),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u96 Z792 96),(R (R Z4688 u62 62) u126 126),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u96 Z1637 96),Z5583,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2423 u15 15) u45 45),Z6969,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨Z3355,(R (R (R Z7841 u64 64) u111 111) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3649,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1107 86),(R Z4889 u78 78),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u117 Z1903 117),(R Z6018 u111 111),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2693,(R (R Z7226 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨(R u4 Z347 4),Z3840,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u86 Z1221 86),(R Z5048 u15 15),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2050,Z6454,Z2050,Z2050⟩,⟨(R u117 Z2843 117),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4361 u62 62) u91 91) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1420 u32 32),Z5412,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2223,(R (R Z6747 u64 64) u128 128),Z2223,Z2223⟩,⟨(R u57 Z3012 57),(R (R Z7758 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z879,(R (R Z4724 u62 62) u126 126),Z879,Z879⟩,⟨(R u65 Z1692 65),(R (R Z5700 u62 62) u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2480 u64 64),Z7010,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3418⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3712,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1126 86),(R Z4930 u15 15),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1950,Z6129,Z1950,Z1950⟩,⟨Z2715,Z7285,Z2715,Z2715⟩⟩,⟨⟨(R u1 Z389 1),Z3883,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1294,(R Z5221 u91 91),Z1294,Z1294⟩,⟨Z2071,(R (R Z6565 u64 64) u128 128),Z2071,Z2071⟩,⟨Z2895,Z7623,Z2895,Z2895⟩⟩,⟨⟨Z663,(R (R Z4506 u62 62) u126 126),Z663,Z663⟩,⟨(R Z1473 u13 13),(R Z5478 u91 91),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u42 Z2253 42),Z6839,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3076,(R (R Z7786 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨Z935,(R (R Z4747 u15 15) u78 78),Z935,Z935⟩,⟨(R Z1764 u106 106),(R (R Z5750 u62 62) u126 126),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7073,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3498,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z947,(R (R Z4769 u78 78) u91 91),Z947,Z947⟩,⟨Z1787,(R (R Z5805 u62 62) u126 126),Z1787,Z1787⟩,⟨Z2583,Z7080,Z2583,Z2583⟩⟩,⟨⟨(R u1 Z176 1),Z3722,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1132,(R (R Z4937 u15 15) u91 91),Z1132,Z1132⟩,⟨Z1961,Z6154,Z1961,Z1961⟩,⟨(R u53 Z2724 53),(R (R Z7410 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z3967 u62 62) u126 126),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1307,(R (R Z5233 u62 62) u126 126),Z1307,Z1307⟩,⟨Z2078,Z6594,Z2078,Z2078⟩,⟨(R Z2907 u128 128),Z7641,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z668,Z4528,Z668,Z668⟩,⟨(R u77 Z1487 77),(R Z5493 u91 91),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2273,(R Z6853 u111 111),Z2273,Z2273⟩,⟨Z3093,(R (R Z7793 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3568,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),(R (R Z4809 u78 78) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1816,Z5854,Z1816,Z1816⟩,⟨Z2635,Z7129,Z2635,Z2635⟩⟩,⟨⟨(R Z254 u22 22),Z3764,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1167,(R Z4970 u15 15),Z1167,Z1167⟩,⟨Z1984,Z6298,Z1984,Z1984⟩,⟨(R u117 Z2751 117),Z7457,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z503,(R (R (R Z4116 u15 15) u62 62) u126 126),Z503,Z503⟩,⟨Z1330,Z5306,Z1330,Z1330⟩,⟨(R u42 Z2143 42),(R (R Z6670 u64 64) u128 128),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u121 Z2933 121),(R (R (R Z7686 u64 64) u111 111) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z758,Z4651,Z758,Z758⟩,⟨(R u96 Z1587 96),(R (R Z5540 u62 62) u126 126),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2348,(R (R Z6900 u64 64) u128 128),Z2348,Z2348⟩,⟨Z3237,(R Z7824 u111 111),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3595,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4855 u78 78),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u68 Z1854 68),Z5954,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2669,(R (R Z7162 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨Z329,Z3823,Z329,Z329⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5023 u15 15),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R Z2027 u111 111),Z6378,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2810 53),(R (R Z7488 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4298,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1363,(R (R Z5388 u62 62) u126 126),Z1363,Z1363⟩,⟨Z2198,(R (R Z6730 u64 64) u128 128),Z2198,Z2198⟩,⟨(R u121 Z2974 121),(R Z7738 u111 111),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4702 u62 62) u126 126),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u96 Z1646 96),Z5658,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2458,Z6986,Z2458,Z2458⟩,⟨Z3376,(R (R Z7848 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3677,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1115 86),(R Z4895 u78 78),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u117 Z1913 117),Z6054,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2699,Z7250,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z365 68),Z3860,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1228 96),(R Z5055 u15 15),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2058,(R (R Z6489 u64 64) u128 128),Z2058,Z2058⟩,⟨(R u117 Z2848 117),Z7582,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4368 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1436,(R Z5428 u91 91),Z1436,Z1436⟩,⟨(R Z2236 u111 111),Z6787,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z3027 121),Z7764,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u86 Z895 86),(R (R Z4731 u62 62) u126 126),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1712,Z5722,Z1712,Z1712⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z7028 u111 111),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3538,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z966,(R (R (R Z4782 u62 62) u78 78) u126 126),Z966,Z966⟩,⟨Z1792,Z5815,Z1792,Z1792⟩,⟨Z2600,(R (R Z7094 u64 64) u128 128),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z208 65),Z3729,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1146,(R (R (R Z4950 u15 15) u62 62) u126 126),Z1146,Z1146⟩,⟨Z1965,(R (R Z6166 u64 64) u128 128),Z1965,Z1965⟩,⟨(R u53 Z2732 53),Z7421,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4028 u78 78),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1312,Z5261,Z1312,Z1312⟩,⟨Z2082,Z6622,Z2082,Z2082⟩,⟨(R Z2911 u128 128),(R Z7657 u111 111),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z672,(R (R Z4548 u62 62) u126 126),Z672,Z672⟩,⟨(R u96 Z1527 96),(R (R (R Z5504 u62 62) u91 91) u126 126),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2278,(R (R Z6868 u64 64) u128 128),Z2278,Z2278⟩,⟨(R Z3100 u128 128),(R Z7800 u111 111),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3575,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R Z4814 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1825 4),Z5859,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2647,(R Z7134 u111 111),Z2647,Z2647⟩⟩,⟨⟨Z281,Z3780,Z281,Z281⟩,⟨Z1174,(R Z4993 u15 15),Z1174,Z1174⟩,⟨Z2000,Z6314,Z2000,Z2000⟩,⟨(R u53 Z2756 53),Z7466,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z518 u15 15),Z4220,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1336,Z5311,Z1336,Z1336⟩,⟨(R u42 Z2151 42),Z6682,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2938 121),Z7699,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4668 u62 62) u126 126),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1594,Z5558,Z1594,Z1594⟩,⟨(R u42 Z2366 42),(R (R Z6916 u64 64) u128 128),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z7831 u64 64) u111 111) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3632,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z4874 u62 62) u78 78) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1862 68),Z5974,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2679,(R (R Z7169 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨Z334,Z3829,Z334,Z334⟩,⟨(R u86 Z1212 86),(R Z5038 u15 15),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2032,Z6410,Z2032,Z2032⟩,⟨(R u53 Z2820 53),Z7520,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4306 u62 62) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1396,Z5405,Z1396,Z1396⟩,⟨Z2207,Z6738,Z2207,Z2207⟩,⟨Z2999,Z7744,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z843 65),Z4708,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5675,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2465,Z6995,Z2465,Z2465⟩,Z3386⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3690,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1119 86),(R Z4900 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1935,Z6094,Z1935,Z1935⟩,⟨Z2704,(R (R Z7256 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u68 Z372 68),Z3864,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1268 121),Z5207,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2062,Z6498,Z2062,Z2062⟩,⟨(R Z2880 u64 64),(R (R Z7596 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u109 (R u77 Z638 77) 109),Z4411,(R u109 (R u77 Z638 77) 109),(R u109 (R u77 Z638 77) 109)⟩,⟨Z1447,(R Z5455 u91 91),Z1447,Z1447⟩,⟨(R Z2240 u111 111),Z6796,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z3039 121),(R (R Z7768 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u86 Z903 86),(R (R (R Z4736 u15 15) u78 78) u91 91),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1735,Z5737,Z1735,Z1735⟩,⟨(R (R Z2505 u111 111) u128 128),(R (R Z7036 u64 64) u128 128),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,(R Z4792 u78 78),Z970,Z970⟩,⟨Z1799,(R (R Z5841 u62 62) u126 126),Z1799,Z1799⟩,⟨Z2607,(R (R Z7106 u64 64) u128 128),Z2607,Z2607⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3754,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1156,(R (R Z4955 u15 15) u91 91),Z1156,Z1156⟩,⟨Z1971,Z6190,Z1971,Z1971⟩,⟨(R u117 Z2738 117),Z7439,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u42 Z459 42),(R (R (R Z4044 u62 62) u78 78) u126 126),(R u42 Z459 42),(R u42 Z459 42)⟩,⟨Z1317,Z5281,Z1317,Z1317⟩,⟨(R u121 Z2123 121),Z6638,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2920 57),(R (R Z7666 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u77 Z732 77),Z4599,(R u77 Z732 77),(R u77 Z732 77)⟩,⟨Z1553,(R (R (R Z5508 u62 62) u91 91) u126 126),Z1553,Z1553⟩,⟨(R Z2290 u106 106),(R (R Z6880 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3104 u128 128),Z7806,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3582,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4838 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),(R (R Z5864 u62 62) u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2660,Z7141,Z2660,Z2660⟩⟩,⟨⟨(R Z307 u15 15),Z3786,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1179,(R Z5001 u15 15),Z1179,Z1179⟩,⟨Z2009,Z6334,Z2009,Z2009⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z7473 u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4245 u62 62) u126 126),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1340,(R (R (R Z5325 u62 62) u91 91) u126 126),Z1340,Z1340⟩,⟨(R u42 Z2158 42),(R (R Z6698 u64 64) u128 128),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z7717 u64 64) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R Z784 u32 32),Z4683,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1633 96),(R (R Z5575 u62 62) u126 126),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2407,(R (R Z6945 u64 64) u128 128),Z2407,Z2407⟩,⟨Z3351,(R (R Z7836 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3642,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u86 Z1103 86),(R Z4885 u78 78),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u53 Z1874 53),Z6002,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2684,(R (R Z7201 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨(R u4 Z341 4),Z3835,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1217 96),(R Z5044 u15 15),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2044,Z6430,Z2044,Z2044⟩,⟨(R u117 Z2834 117),(R (R Z7551 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4344 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1417 u32 32),Z5409,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2215,Z6742,Z2215,Z2215⟩,⟨(R u57 Z3003 57),(R Z7751 u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4716 u62 62) u126 126),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,Z5695,Z1659,Z1659⟩,⟨(R Z2475 u64 64),Z7007,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3413⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3707,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1123 86),(R Z4921 u15 15),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1945,Z6118,Z1945,Z1945⟩,⟨Z2710,(R (R Z7277 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R u68 Z379 68),Z3880,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1280 121),(R Z5218 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2067,Z6534,Z2067,Z2067⟩,⟨(R Z2884 u64 64),(R (R Z7617 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u109 (R u77 Z644 77) 109),(R (R Z4416 u62 62) u126 126),(R u109 (R u77 Z644 77) 109),(R u109 (R u77 Z644 77) 109)⟩,⟨(R Z1470 u13 13),(R (R (R Z5462 u62 62) u91 91) u126 126),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u42 Z2245 42),(R (R Z6828 u64 64) u128 128),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R Z3073 u64 64),(R (R Z7781 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z917,(R (R Z4744 u15 15) u78 78),Z917,Z917⟩,⟨Z1761,Z5746,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7052 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3550,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z980 4),(R Z4798 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1808,(R (R Z5848 u62 62) u126 126),Z1808,Z1808⟩,⟨Z2611,Z7118,Z2611,Z2611⟩⟩,⟨⟨Z243,Z3759,Z243,Z243⟩,⟨Z1162,(R (R (R (R Z4964 u15 15) u62 62) u91 91) u126 126),Z1162,Z1162⟩,⟨Z1975,Z6214,Z1975,Z1975⟩,⟨(R u117 Z2744 117),Z7449,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4088 u15 15),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1326,Z5297,Z1326,Z1326⟩,⟨(R u42 Z2137 42),Z6657,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u57 Z2928 57),(R (R Z7677 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u77 Z742 77),Z4612,(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1571,Z5531,Z1571,Z1571⟩,⟨(R Z2294 u106 106),Z6896,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3232 u64 64),(R (R Z7814 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3589,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),(R (R (R Z4847 u62 62) u78 78) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1838 4),(R (R Z5868 u62 62) u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2665,(R (R Z7151 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨Z317,Z3794,Z317,Z317⟩,⟨Z1189,(R Z5009 u15 15),Z1189,Z1189⟩,⟨Z2022,Z6350,Z2022,Z2022⟩,⟨Z2806,(R Z7483 u111 111),Z2806,Z2806⟩⟩,⟨⟨(R Z545 u91 91),Z4252,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1349,(R (R Z5361 u62 62) u126 126),Z1349,Z1349⟩,⟨(R u42 Z2162 42),Z6716,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u57 Z2950 57),(R (R Z7729 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z793,Z4690,Z793,Z793⟩,⟨(R u96 Z1638 96),(R (R Z5584 u62 62) u126 126),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2425 u15 15) u45 45),(R (R Z6970 u64 64) u128 128),(R (R Z2425 u15 15) u45 45),(R (R Z2425 u15 15) u45 45)⟩,⟨Z3357,(R (R Z7842 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3651,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1108 86),(R Z4890 u78 78),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6022,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2694,(R (R Z7237 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨(R u4 Z351 4),Z3841,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R (R (R Z5049 u15 15) u62 62) u126 126),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2052,Z6462,Z2052,Z2052⟩,⟨(R u117 Z2844 117),(R (R Z7566 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4362 u62 62) u91 91) u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1431 96),(R (R Z5413 u62 62) u126 126),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2224,(R (R Z6763 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u57 Z3013 57),Z7759,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z885 u22 22),Z4726,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u65 Z1694 65),(R (R Z5703 u62 62) u126 126),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2491,(R Z7013 u111 111),Z2491,Z2491⟩,Z3422⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3713,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1127 86),(R Z4933 u15 15),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1951,Z6130,Z1951,Z1951⟩,⟨Z2716,(R (R Z7286 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R u65 Z415 65),Z3884,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1299,Z5224,Z1299,Z1299⟩,⟨Z2072,(R (R Z6566 u64 64) u128 128),Z2072,Z2072⟩,⟨Z2897,(R (R Z7626 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨Z664,(R (R Z4507 u62 62) u126 126),Z664,Z664⟩,⟨(R u77 Z1476 77),(R (R (R Z5479 u62 62) u91 91) u126 126),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u42 Z2254 42),Z6844,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3086,Z7787,Z3086,Z3086⟩⟩,⟨⟨Z938,(R (R Z4748 u15 15) u78 78),Z938,Z938⟩,⟨Z1765,Z5751,Z1765,Z1765⟩,⟨Z2560,Z7075,Z2560,Z2560⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3501,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z950,(R Z4770 u78 78),Z950,Z950⟩,⟨Z1788,(R (R Z5809 u62 62) u126 126),Z1788,Z1788⟩,⟨Z2584,(R (R Z7081 u64 64) u128 128),Z2584,Z2584⟩⟩,⟨⟨(R u65 Z202 65),Z3725,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1134,(R Z4938 u15 15),Z1134,Z1134⟩,⟨Z1962,(R Z6157 u111 111),Z1962,Z1962⟩,⟨(R u53 Z2725 53),Z7412,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3988 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1309,Z5247,Z1309,Z1309⟩,⟨Z2079,(R (R Z6597 u64 64) u128 128),Z2079,Z2079⟩,⟨Z2908,(R (R Z7642 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨Z669,Z4543,Z669,Z669⟩,⟨(R Z1495 u125 125),(R (R (R Z5497 u62 62) u91 91) u126 126),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2274,(R (R Z6855 u64 64) u128 128),Z2274,Z2274⟩,⟨Z3094,(R (R (R Z7795 u64 64) u111 111) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3569,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R (R Z4810 u78 78) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1817,(R (R Z5855 u62 62) u126 126),Z1817,Z1817⟩,⟨Z2639,Z7131,Z2639,Z2639⟩⟩,⟨⟨(R u86 Z264 86),Z3775,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1169,(R Z4975 u15 15),Z1169,Z1169⟩,⟨Z1986,Z6302,Z1986,Z1986⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7458 u111 111),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4118 u15 15),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1331,(R (R Z5308 u62 62) u126 126),Z1331,Z1331⟩,⟨(R u42 Z2145 42),Z6674,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z2934 121),(R (R Z7687 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z771,Z4656,Z771,Z771⟩,⟨(R u96 Z1588 96),Z5541,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u42 Z2359 42),Z6902,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7825,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3596,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R (R Z4857 u62 62) u78 78) u126 126),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u68 Z1857 68),Z5958,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2671,(R Z7164 u111 111),Z2671,Z2671⟩⟩,⟨⟨Z330,Z3826,Z330,Z330⟩,⟨(R u86 Z1209 86),(R Z5025 u15 15),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R Z2028 u111 111),(R (R Z6398 u64 64) u128 128),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2817 53),(R (R Z7500 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4302,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1364,(R (R Z5401 u62 62) u126 126),Z1364,Z1364⟩,⟨Z2200,Z6731,Z2200,Z2200⟩,⟨(R u121 Z2976 121),(R (R Z7740 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z811,(R (R Z4703 u62 62) u126 126),Z811,Z811⟩,⟨(R u96 Z1649 96),Z5660,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2459,Z6990,Z2459,Z2459⟩,⟨Z3382,(R (R (R Z7850 u64 64) u111 111) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3684,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1116 86),(R (R (R Z4896 u62 62) u78 78) u126 126),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6062,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2700,Z7251,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z366 68),Z3861,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1239 57),(R (R (R Z5056 u15 15) u62 62) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2059,(R (R Z6490 u64 64) u128 128),Z2059,Z2059⟩,⟨Z2857,Z7586,Z2857,Z2857⟩⟩,⟨⟨(R u68 Z592 68),Z4396,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1438 96),(R (R (R Z5429 u62 62) u91 91) u126 126),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2237 u111 111),Z6789,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z3028 121),(R (R Z7765 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u86 Z897 86),(R (R Z4732 u62 62) u126 126),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u42 Z1723 42),(R (R Z5723 u62 62) u126 126),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R Z2502 u111 111),(R (R Z7030 u64 64) u128 128),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3539,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z967 u91 91),(R Z4783 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1794,(R (R Z5816 u62 62) u126 126),Z1794,Z1794⟩,⟨Z2601,Z7097,Z2601,Z2601⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3732,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1151,(R Z4951 u15 15),Z1151,Z1151⟩,⟨Z1966,Z6174,Z1966,Z1966⟩,⟨(R u53 Z2735 53),(R (R Z7422 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z440,(R Z4032 u78 78),Z440,Z440⟩,⟨Z1313,Z5265,Z1313,Z1313⟩,⟨Z2083,(R (R Z6625 u64 64) u128 128),Z2083,Z2083⟩,⟨(R u57 Z2914 57),(R (R Z7659 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z675 u13 13),Z4552,(R Z675 u13 13),(R Z675 u13 13)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R Z5505 u91 91),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2285,(R (R Z6873 u64 64) u128 128),Z2285,Z2285⟩,⟨(R Z3101 u128 128),(R (R Z7802 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3577,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R Z4822 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1827 4),(R (R Z5860 u62 62) u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2648,Z7135,Z2648,Z2648⟩⟩,⟨⟨(R Z302 u15 15),Z3782,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1176,(R Z4997 u15 15),Z1176,Z1176⟩,⟨Z2001,Z6322,Z2001,Z2001⟩,⟨(R u53 Z2759 53),(R (R Z7467 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z523,Z4228,Z523,Z523⟩,⟨Z1337,(R (R Z5312 u62 62) u126 126),Z1337,Z1337⟩,⟨(R u42 Z2152 42),(R (R Z6685 u64 64) u128 128),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u121 Z2942 121),(R (R Z7704 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4672,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1595,Z5568,Z1595,Z1595⟩,⟨(R u109 Z2376 109),Z6934,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R Z7832 u64 64) u128 128),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3633,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4875 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1863 68),Z5978,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2680,(R (R (R Z7171 u64 64) u111 111) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u4 Z335 4),Z3830,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1213 96),(R (R (R Z5040 u15 15) u62 62) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2033,Z6414,Z2033,Z2033⟩,⟨(R u53 Z2821 53),(R (R Z7521 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4308 u62 62) u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1398,(R (R Z5406 u62 62) u126 126),Z1398,Z1398⟩,⟨Z2208,Z6739,Z2208,Z2208⟩,⟨(R u57 Z3000 57),(R (R Z7747 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4713 u62 62) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z5678 u62 62) u126 126),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2467,Z6999,Z2467,Z2467⟩,Z3388⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3691,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1120 86),(R (R (R Z4901 u62 62) u78 78) u126 126),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1937,(R (R Z6098 u64 64) u128 128),Z1937,Z1937⟩,⟨Z2706,Z7259,Z2706,Z2706⟩⟩,⟨⟨(R u68 Z373 68),Z3866,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1270 121),(R Z5211 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2064,Z6510,Z2064,Z2064⟩,⟨(R Z2881 u64 64),Z7599,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u77 Z639 77),(R (R Z4413 u62 62) u126 126),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨Z1448,(R Z5457 u91 91),Z1448,Z1448⟩,⟨(R Z2241 u111 111),Z6814,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3050 u91 91),Z7772,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z905,(R (R Z4737 u15 15) u78 78),Z905,Z905⟩,⟨Z1744,(R (R Z5741 u62 62) u126 126),Z1744,Z1744⟩,⟨(R Z2506 u128 128),Z7038,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R Z4794 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1802,Z5843,Z1802,Z1802⟩,⟨Z2608,Z7114,Z2608,Z2608⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3756,(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1158,(R (R Z4957 u15 15) u91 91),Z1158,Z1158⟩,⟨Z1972,Z6194,Z1972,Z1972⟩,⟨(R u117 Z2740 117),Z7442,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z461,(R Z4046 u78 78),Z461,Z461⟩,⟨Z1319,(R (R Z5283 u62 62) u126 126),Z1319,Z1319⟩,⟨(R u121 Z2125 121),(R Z6642 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2921 57),Z7671,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u77 Z733 77),Z4600,(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1564,Z5521,Z1564,Z1564⟩,⟨(R Z2291 u106 106),(R (R (R Z6882 u64 64) u111 111) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7807 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3583,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4842 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1834 4),Z5865,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2661,(R Z7142 u111 111),Z2661,Z2661⟩⟩,⟨⟨Z311,Z3787,Z311,Z311⟩,⟨Z1180,(R Z5003 u15 15),Z1180,Z1180⟩,⟨Z2010,(R Z6338 u111 111),Z2010,Z2010⟩,⟨(R u117 Z2785 117),(R Z7476 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z541,(R (R Z4246 u62 62) u126 126),Z541,Z541⟩,⟨Z1344,(R Z5326 u91 91),Z1344,Z1344⟩,⟨(R u42 Z2159 42),(R Z6702 u111 111),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z2946,(R (R Z7722 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u96 Z790 96),(R (R Z4685 u62 62) u126 126),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u96 Z1634 96),(R (R Z5579 u62 62) u126 126),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2409,Z6957,Z2409,Z2409⟩,⟨Z3352,(R Z7837 u111 111),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3645,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u86 Z1104 86),(R (R (R Z4887 u62 62) u78 78) u126 126),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u53 Z1881 53),Z6006,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2689,(R (R Z7214 u64 64) u128 128),Z2689,Z2689⟩⟩,⟨⟨(R u4 Z345 4),Z3837,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1218,(R (R (R Z5045 u15 15) u62 62) u126 126),Z1218,Z1218⟩,⟨Z2046,(R (R Z6446 u64 64) u128 128),Z2046,Z2046⟩,⟨(R u117 Z2835 117),(R (R Z7556 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4346 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1418,(R (R Z5410 u62 62) u126 126),Z1418,Z1418⟩,⟨Z2217,Z6744,Z2217,Z2217⟩,⟨(R u57 Z3010 57),(R (R Z7753 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z859,(R (R Z4721 u62 62) u126 126),Z859,Z859⟩,⟨(R u1 Z1663 1),(R (R Z5696 u62 62) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2477 u64 64),(R (R Z7008 u64 64) u128 128),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3415⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3708,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1124 86),(R (R Z4922 u15 15) u91 91),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1946,Z6122,Z1946,Z1946⟩,⟨Z2713,(R (R Z7282 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨Z384,Z3881,Z384,Z384⟩,⟨(R Z1282 u91 91),(R Z5219 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2068,Z6546,Z2068,Z2068⟩,⟨(R Z2885 u64 64),Z7619,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u109 (R u77 Z645 77) 109),Z4418,(R u109 (R u77 Z645 77) 109),(R u109 (R u77 Z645 77) 109)⟩,⟨(R Z1471 u13 13),(R Z5463 u91 91),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2247,Z6834,Z2247,Z2247⟩,⟨(R Z3074 u64 64),Z7783,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z926,(R (R Z4745 u15 15) u78 78),Z926,Z926⟩,⟨(R Z1762 u106 106),(R (R Z5748 u62 62) u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7071,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3563,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z982 4),(R (R Z4799 u78 78) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1813,Z5849,Z1813,Z1813⟩,⟨Z2613,Z7123,Z2613,Z2613⟩⟩,⟨⟨(R Z249 u22 22),Z3760,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1163,(R (R Z4965 u15 15) u91 91),Z1163,Z1163⟩,⟨Z1976,Z6218,Z1976,Z1976⟩,⟨(R u117 Z2745 117),(R Z7450 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z4113 u15 15) u62 62) u126 126),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1327,(R (R Z5301 u62 62) u126 126),Z1327,Z1327⟩,⟨(R u42 Z2138 42),(R Z6662 u111 111),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z2929 57),(R Z7679 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u77 Z743 77),(R (R Z4613 u62 62) u126 126),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R u96 Z1581 96),Z5533,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u109 (R u77 Z2328 77) 109),Z6897,(R u109 (R u77 Z2328 77) 109),(R u109 (R u77 Z2328 77) 109)⟩,⟨(R Z3233 u64 64),(R (R (R Z7816 u64 64) u111 111) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3591,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1018,(R Z4848 u78 78),Z1018,Z1018⟩,⟨(R u68 Z1848 68),(R (R Z5869 u62 62) u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,(R Z7155 u111 111),Z2666,Z2666⟩⟩,⟨⟨Z322,Z3795,Z322,Z322⟩,⟨Z1192,(R (R (R Z5010 u15 15) u62 62) u126 126),Z1192,Z1192⟩,⟨(R Z2024 u111 111),Z6354,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2807 53),Z7484,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z546,(R Z4254 u91 91),Z546,Z546⟩,⟨Z1352,(R (R Z5371 u62 62) u126 126),Z1352,Z1352⟩,⟨Z2189,Z6719,Z2189,Z2189⟩,⟨(R u57 (R u42 Z2954 42) 57),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u96 Z794 96),Z4694,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u96 Z1640 96),Z5585,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2454,Z6976,Z2454,Z2454⟩,⟨Z3359,(R (R Z7845 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3672,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1110 86),(R Z4891 u78 78),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u117 Z1907 117),(R (R Z6025 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2695,Z7242,Z2695,Z2695⟩⟩,⟨⟨(R u4 Z352 4),Z3854,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R (R (R Z5052 u15 15) u62 62) u126 126),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2053,Z6470,Z2053,Z2053⟩,⟨(R u117 Z2845 117),Z7567,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4363 u62 62) u91 91) u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1432 96),(R (R Z5415 u62 62) u126 126),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2225,Z6781,Z2225,Z2225⟩,⟨(R u57 Z3014 57),(R Z7760 u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z887 u22 22),Z4727,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u65 Z1698 65),Z5704,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2493,(R (R Z7015 u64 64) u128 128),Z2493,Z2493⟩,Z3424⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3718,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1128 86),(R Z4934 u15 15),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1952,Z6142,Z1952,Z1952⟩,⟨Z2717,(R (R Z7289 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z3885,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1300,Z5228,Z1300,Z1300⟩,⟨Z2073,(R (R Z6567 u64 64) u128 128),Z2073,Z2073⟩,⟨Z2901,(R (R Z7629 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨Z665,(R (R Z4508 u62 62) u126 126),Z665,Z665⟩,⟨(R u77 Z1479 77),(R Z5480 u91 91),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u42 Z2256 42),(R Z6845 u111 111),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3087,(R Z7788 u111 111),Z3087,Z3087⟩⟩,⟨⟨Z940,(R (R (R (R Z4749 u15 15) u62 62) u78 78) u126 126),Z940,Z940⟩,⟨Z1770,(R (R Z5752 u62 62) u126 126),Z1770,Z1770⟩,⟨Z2576,Z7076,Z2576,Z2576⟩,Z3489⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39454 ok39454)
