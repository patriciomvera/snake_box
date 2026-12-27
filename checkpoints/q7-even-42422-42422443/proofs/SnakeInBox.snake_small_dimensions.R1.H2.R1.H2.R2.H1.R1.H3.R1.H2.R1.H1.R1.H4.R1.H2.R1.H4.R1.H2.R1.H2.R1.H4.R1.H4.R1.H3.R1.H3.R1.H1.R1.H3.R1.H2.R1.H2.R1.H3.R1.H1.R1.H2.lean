import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s18196 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1022413883576811558) (lf 155659) (lf 155659)) (lf 33538930286629) (lf 136903762043033) (lf 3383707)) (node (node (lf 10403111059) (lf 6789077437138304417806) (lf 10403111059) (lf 10403111059)) (lf 103916399665325) (lf 107598678076773038304280612) (lf 3490139)) (node (node (lf 125905692598437) (lf 8191291199919214952470) (lf 125905692598437) (lf 125905692598437)) (lf 5973286981) (lf 16980484301) (lf 126456320278586)) (node (node (lf 103915728511141) (lf 8191345261806441168952) (lf 103915728511141) (lf 103915728511141)) (lf 131405666967695) (lf 8523800679) (lf 139652607492186))) (node (node (node (lf 1384601) (lf 1022420481854636088) (lf 1384601) (lf 1384601)) (lf 9002857884217955877012) (lf 121510733373595) (lf 3211543)) (node (node (lf 14429642899) (lf 7674638246268285353998) (lf 14429642899) (lf 14429642899)) (lf 4228341807) (lf 66527500755045) (lf 3457387)) (node (node (lf 15503581351) (lf 8560289133987883630618) (lf 15503581351) (lf 15503581351)) (lf 5302231115) (lf 17114718415) (lf 98967589650476)) (node (lf 1433647) (lf 114912858316945) (lf 13872496543863466164280) (lf 1022408384407977998))) (node (node (node (lf 7453250302387237781643) (lf 1022425980218163268) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8120639541) (lf 138553297944780) (lf 3277113)) (node (node (lf 119859250946194) (lf 6789194534027151147028) (lf 119859250946194) (lf 119859250946194)) (lf 13356277955) (lf 892971) (lf 3219847)) (node (node (lf 11879653541) (lf 8117396151526836600880) (lf 11879653541) (lf 11879653541)) (lf 51132727140421) (lf 111830139851395718072385586) (lf 9298086853637220974644)) (node (lf 105015105904783) (lf 6241853461) (lf 2056411) (lf 1022435872601735188))) (node (node (node (lf 113261375783055) (lf 1044959922616074328) (lf 113261375783055) (lf 113261375783055)) (lf 105015911211163) (lf 140202699612367) (lf 3457357)) (node (node (lf 2885984291) (lf 8117261029244364079126) (lf 2885984291) (lf 2885984291)) (lf 1630279) (lf 1859755) (lf 1409068)) (node (node (lf 11745452171) (lf 7969930285327948841008) (lf 11745452171) (lf 11745452171)) (lf 8117504253868195217548) (lf 8121131061) (lf 126456320278586)) (node (lf 97318457376912) (lf 122610110881991) (lf 14093884496544365527102) (lf 1022420479841370138)))) (node (node (node (node (lf 1204363) (lf 1022424878693253158) (lf 1204363) (lf 1204363)) (lf 93091568025198314593337380) (lf 1117012018962432152) (lf 3260681)) (node (node (lf 14161240211) (lf 7674521152677973508110) (lf 14161240211) (lf 14161240211)) (lf 103916332548268) (lf 9003056068993060733092) (lf 3375461)) (node (node (lf 1026915284316102818) (lf 6936768489915630878746) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 7047159881) (lf 1957999) (lf 1687630)) (node (node (lf 130304812916909) (lf 7969849227131725791292) (lf 130304812916909) (lf 130304812916909)) (lf 122609439662223) (lf 16712130791) (lf 1022408384273760268))) (node (node (node (lf 1138699) (lf 1022431476971077688) (lf 1138699) (lf 1138699)) (lf 12819308695) (lf 120410684874907) (lf 3309861)) (node (node (lf 14563877015) (lf 8191183109130111352846) (lf 14563877015) (lf 14563877015)) (lf 17114325179) (lf 7047258185) (lf 3441009)) (node (node (lf 3288670247) (lf 7674692301558441803812) (lf 3288670247) (lf 3288670247)) (lf 13893214411) (lf 1657385143260479568) (lf 117659287601196)) (node (lf 34637770711055) (lf 114912656949392) (lf 16712114393) (lf 1022435872199081998))) (node (node (node (lf 112711552835723) (lf 1022439174357893188) (lf 112711552835723) (lf 112711552835723)) (lf 1116994424494424216) (lf 16913244364) (lf 3506491)) (node (node (lf 221207) (lf 7674674278363839266836) (lf 221207) (lf 221207)) (lf 14161600707) (lf 811051) (lf 3441021)) (node (node (lf 15637815465) (lf 7674692308155511570480) (lf 15637815465) (lf 15637815465)) (lf 100344827939109294114947140) (lf 2023651) (lf 126455917625396)) (node (lf 8781505959783715651726) (lf 12544308438262711205908) (lf 14020088513050138345532) (lf 1022401787874983958))) (node (node (node (lf 14026940559) (lf 7010438364923710062604) (lf 14026940559) (lf 14026940559)) (lf 9224218816401005428890) (lf 139652943790286) (lf 3244369)) (node (node (lf 11476983971) (lf 7674638250666331865110) (lf 11476983971) (lf 11476983971)) (lf 12027736550504451858498) (lf 893029) (lf 1425454)) (node (node (lf 1417261) (lf 8191327243009885143088) (lf 1417261) (lf 1417261)) (lf 8707854109071898083468) (lf 958565) (lf 117661435084876)) (node (lf 3959840803) (lf 135804250415255) (lf 17114718431) (lf 1022435873004388378)))) (node (node (node (node (lf 1597587) (lf 846773493613166640) (lf 1597587) (lf 1597587)) (lf 103916265447573) (lf 104576584825608357357961242) (lf 3244301)) (node (node (lf 98966248267922) (lf 7010456380421731205134) (lf 98966248267922) (lf 98966248267922)) (lf 138551150149804) (lf 108203214782563847118798886) (lf 3506533)) (node (node (lf 1368103) (lf 8191183115727181119514) (lf 1368103) (lf 1368103)) (lf 15638012103) (lf 909359) (lf 1884262)) (node (node (lf 130303739076749) (lf 8117504244514963456060) (lf 130303739076749) (lf 130303739076749)) (lf 8191291231262545068174) (lf 17114783959) (lf 1022425976460066828))) (node (node (node (lf 10403029131) (lf 1022424880169648188) (lf 10403029131) (lf 10403029131)) (lf 12819161239) (lf 9224362949183415074970) (lf 3375405)) (node (node (lf 1269787) (lf 8117423154432903200782) (lf 1269787) (lf 1269787)) (lf 516157) (lf 136904835915945) (lf 3424627)) (node (node (lf 3825541157) (lf 8191291207615796346916) (lf 3825541157) (lf 3825541157)) (lf 13893198019) (lf 958563) (lf 113261375242286)) (node (lf 91277957943850287122137102) (lf 6107619411) (lf 136904835801273) (lf 1022408384810631188))) (node (node (node (lf 918828891648401546) (lf 1044959921408114758) (lf 918828891648401546) (lf 918828891648401546)) (lf 94905178124558541550600218) (lf 6376087631) (lf 3408193)) (node (node (lf 188431) (lf 8117423157731438084116) (lf 188431) (lf 188431)) (lf 6778626117) (lf 1941731) (lf 3383707)) (node (node (lf 3959791659) (lf 7231979457584931782704) (lf 3959791659) (lf 3959791659)) (lf 121509793849485) (lf 2056403) (lf 112162668904506)) (node (lf 3288719405) (lf 48934106488855) (lf 16980353213) (lf 1022431474689376278))) (node (node (node (lf 936845489248256140) (lf 7231952416195958210572) (lf 936845489248256140) (lf 936845489248256140)) (lf 4094124077) (lf 843875) (lf 3490133)) (node (node (lf 55528894341157) (lf 8191183113528157863958) (lf 55528894341157) (lf 55528894341157)) (lf 963883583378350274) (lf 8389501029) (lf 117659824472116)) (node (node (lf 90673421238059478307651620) (lf 8560136028093227171896) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 100949364644900102929465358) (lf 16712114405) (lf 139651667968076)) (node (lf 12148170899) (lf 8191327264458147414166) (lf 17114833145) (lf 1022413883442593828)))) (node (node (node (node (lf 17717329960) (lf 1022435874480783408) (lf 17717329960) (lf 17717329960)) (lf 6936804533563976614036) (lf 122610379350219) (lf 3195157)) (node (node (lf 12080840853) (lf 8191048001141289992206) (lf 12080840853) (lf 12080840853)) (lf 8523341883) (lf 9076870068535266394278) (lf 3457383)) (node (node (lf 1324114368224616482) (lf 8117504225823265783834) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 14564335817) (lf 8523735087) (lf 126459138850916)) (node (node (lf 8707655931444491223180) (lf 8191291225207982391364) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 8781650092016033906830) (lf 2023639) (lf 1044959917515800588))) (node (node (node (lf 11476787339) (lf 1022424880303865918) (lf 11476787339) (lf 11476787339)) (lf 1107986675349635222) (lf 8389369947) (lf 3457327)) (node (node (lf 120409073868947) (lf 5682272796012252938260) (lf 120409073868947) (lf 120409073868947)) (lf 499761) (lf 9150634525732254580904) (lf 3424633)) (node (node (lf 7046897705) (lf 8117423167627042734118) (lf 7046897705) (lf 7046897705)) (lf 14698504331) (lf 974931) (lf 102266661453876)) (node (lf 97318524477583) (lf 14698569923) (lf 1007707) (lf 1022421578950361108))) (node (node (node (lf 5301985295) (lf 1022439175163199568) (lf 5301985295) (lf 5301985295)) (lf 103916399648939) (lf 8523604055) (lf 3547567)) (node (node (lf 778255) (lf 6493947550754970746902) (lf 778255) (lf 778255)) (lf 1026932878649893058) (lf 1958115) (lf 3506559)) (node (node (lf 12550774955) (lf 8191210149419573297200) (lf 12550774955) (lf 12550774955)) (lf 121510062301325) (lf 9224480056518695862450) (lf 9298122885732774887482)) (node (lf 97318524526737) (lf 103367511405016791359471638) (lf 2089087) (lf 1022407285701640218))) (node (node (node (lf 10134659219) (lf 5682263785514463297550) (lf 10134659219) (lf 10134659219)) (lf 4094074925) (lf 1859747) (lf 3359067)) (node (node (lf 99517413499043) (lf 7674701301061115166742) (lf 99517413499043) (lf 99517413499043)) (lf 4899528773) (lf 7315497005) (lf 126455917625396)) (node (node (lf 97318390292621) (lf 8560145035292481929272) (lf 97318390292621) (lf 97318390292621)) (lf 131405666967751) (lf 16443547829) (lf 139651802185806)) (node (lf 12550824099) (lf 1777753) (lf 2064632) (lf 1022424878559035428))))) (node (node (node (node (node (lf 548875) (lf 1022418281623388198) (lf 548875) (lf 548875)) (lf 33538930286613) (lf 136354006221000) (lf 3178761)) (node (node (lf 12013723795) (lf 6936651389728249266190) (lf 12013723795) (lf 12013723795)) (lf 139100906021045) (lf 107598678076771388835266596) (lf 3539291)) (node (node (lf 125906229469349) (lf 8191345243114743496726) (lf 125906229469349) (lf 125906229469349)) (lf 7047028805) (lf 16980484269) (lf 119860458373196)) (node (node (lf 97318390243469) (lf 8560280143281303289912) (lf 97318390243469) (lf 97318390243469)) (lf 122609439695047) (lf 8523800663) (lf 139653278580836))) (node (node (node (lf 1646745) (lf 1022421581366280248) (lf 1646745) (lf 1646745)) (lf 9002857885867424645268) (lf 122610245066955) (lf 3178789)) (node (node (lf 117657945956498) (lf 7969786151448175050766) (lf 117657945956498) (lf 117657945956498)) (lf 69823216705583) (lf 8121032807) (lf 3285391)) (node (node (lf 1035923583082487970) (lf 6936768495413189017636) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 6107537483) (lf 17114718383) (lf 102266124582956)) (node (lf 34637904994343) (lf 114912791199944) (lf 13872496543863466033208) (lf 1022420479036063758))) (node (node (node (lf 147337511018506) (lf 1022431477776384068) (lf 147337511018506) (lf 147337511018506)) (lf 1405189058262892584) (lf 14832845004) (lf 3359035)) (node (node (lf 119859250946186) (lf 6936768486617095995412) (lf 119859250946186) (lf 119859250946186)) (lf 13624713411) (lf 909411) (lf 3375485)) (node (node (lf 12416524453) (lf 8191183127821809025072) (lf 12416524453) (lf 12416524453)) (lf 44535388872717) (lf 2007267) (lf 9298122882434240004148)) (node (lf 105015105872015) (lf 5973254165) (lf 2056379) (lf 1022438071625023508))) (node (node (node (lf 113261375774858) (lf 1044959922884509788) (lf 113261375774858) (lf 113261375774858)) (lf 9224227824150620029098) (lf 140202699579599) (lf 3440975)) (node (node (lf 3422855203) (lf 8191048005539336503318) (lf 3422855203) (lf 3422855203)) (lf 56630687899719) (lf 2056395) (lf 125355869110316)) (node (node (lf 12550758563) (lf 8117504237917893689392) (lf 12550758563) (lf 12550758563)) (lf 8707800064226900869260) (lf 8389566565) (lf 138550948364346)) (node (lf 97318323159184) (lf 135804653084887) (lf 115457101795695841518534718) (lf 1022424877887946778)))) (node (node (node (node (lf 1335435) (lf 1022438072832983078) (lf 1335435) (lf 1335435)) (lf 93091568025198314593337364) (lf 1117012018962432152) (lf 3293449)) (node (node (lf 7748434236364146507923) (lf 8117243010447808053262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1135011022429913260) (lf 9003074083391570215076) (lf 3391845)) (node (node (lf 1026919682362613922) (lf 7010555466210603302938) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 13490512069) (lf 909415) (lf 1753174)) (node (node (lf 130304007577741) (lf 8117423179721670639676) (lf 130304007577741) (lf 130304007577741)) (lf 131405532684431) (lf 16712130775) (lf 1022413881831981068))) (node (node (node (lf 1006739467) (lf 1022438074040942648) (lf 1006739467) (lf 1006739467)) (lf 16577454265) (lf 9224371956933029675210) (lf 3162407)) (node (node (lf 12416393365) (lf 8117414147233648443406) (lf 12416393365) (lf 12416393365)) (lf 140200551866543) (lf 66527500738633) (lf 3457393)) (node (node (lf 3825541159) (lf 8117414159328276348964) (lf 3825541159) (lf 3825541159)) (lf 13758980291) (lf 1657385143260479536) (lf 98967723868206)) (node (lf 91276186993368266130636814) (lf 1728595) (lf 16712016089) (lf 1044959917650018318))) (node (node (node (lf 112711552868493) (lf 1044959921273897028) (lf 112711552868493) (lf 112711552868493)) (lf 1531963) (lf 1826911) (lf 3522875)) (node (node (lf 221199) (lf 8560117993903508357140) (lf 221199) (lf 221199)) (lf 14161633475) (lf 614443) (lf 3473789)) (node (node (lf 15637881001) (lf 7969840213335401267248) (lf 15637881001) (lf 15637881001)) (lf 100344827939109294114947084) (lf 2023635) (lf 138550545711156)) (node (lf 8781505959233624260750) (lf 12544308436063285182484) (lf 114852565098911132447113276) (lf 1022407285433204758))) (node (node (node (lf 11879456909) (lf 8191093036038052151308) (lf 11879456909) (lf 11879456909)) (lf 9224227823600260169882) (lf 139652943757518) (lf 3342673)) (node (node (lf 12013854883) (lf 8117360108436166410262) (lf 12013854883) (lf 12013854883)) (lf 118211393151171) (lf 1024109) (lf 102266661453876)) (node (node (lf 26941055131661) (lf 8191345257408394657840) (lf 26941055131661) (lf 26941055131661)) (lf 1695823) (lf 7852564533) (lf 125358016593996)) (node (lf 1482931) (lf 122609976631447) (lf 17114718399) (lf 1022438072027676698)))) (node (node (node (node (lf 1597603) (lf 1022420481317765168) (lf 1597603) (lf 1597603)) (lf 101716973625493) (lf 104576584816600607743361050) (lf 3260685)) (node (node (lf 10201768082) (lf 7231817309306648477710) (lf 10201768082) (lf 10201768082)) (lf 1564735) (lf 108202919607636519910162470) (lf 3359079)) (node (node (lf 56628003266595) (lf 7010609509406131847194) (lf 56628003266595) (lf 56628003266595)) (lf 14027399365) (lf 8523735143) (lf 2031736)) (node (node (lf 130304812884109) (lf 8560280145480326545468) (lf 130304812884109) (lf 130304812884109)) (lf 8781587041621250719886) (lf 2089207) (lf 1022431474018287628))) (node (node (node (lf 11476770955) (lf 1022425979681292348) (lf 11476770955) (lf 11476770955)) (lf 855785096216887446) (lf 9224371956382669815962) (lf 3391789)) (node (node (lf 6107127827) (lf 8117504219226196017166) (lf 6107127827) (lf 6107127827)) (lf 516153) (lf 1117020816129425608) (lf 3252619)) (node (node (lf 7046766629) (lf 8191345250811324891172) (lf 7046766629) (lf 7046766629)) (lf 14698537163) (lf 958547) (lf 8486430111093989425198)) (node (lf 105015240155307) (lf 14698602707) (lf 9187586568371679461560) (lf 1022413882368851988))) (node (node (node (lf 112161729912970) (lf 1022435876628267088) (lf 112161729912970) (lf 112161729912970)) (lf 105016045559987) (lf 8523604059) (lf 3440961)) (node (node (lf 516119) (lf 8191210134026410508308) (lf 516119) (lf 516119)) (lf 11953940561512800755778) (lf 2056429) (lf 3408255)) (node (node (lf 3959808043) (lf 7674701315354766327856) (lf 3959808043) (lf 3959808043)) (lf 121510062301381) (lf 1859795) (lf 113262180548666)) (node (lf 401455) (lf 52232641372183) (lf 139104664395965) (lf 1022435872735952918))) (node (node (node (lf 1204243) (lf 8191183108030599725068) (lf 1204243) (lf 1204243)) (lf 8389107771) (lf 1876195) (lf 3359063)) (node (node (lf 10773132750418941878306) (lf 8117414151631694954518) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 1035941177416278210) (lf 7315693613) (lf 119858847760436)) (node (node (lf 90673421238059478307651596) (lf 7674701319752812838968) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 122609573945547) (lf 16712114357) (lf 117661569302606)) (node (lf 1532083) (lf 9076798002144061571222) (lf 17047716088) (lf 1022418281489170468)))) (node (node (node (node (lf 1253521) (lf 1022438073504071728) (lf 1253521) (lf 1253521)) (lf 9002857885867424759972) (lf 122610379350171) (lf 3277077)) (node (node (lf 1237015) (lf 8559982882616152113166) (lf 1237015) (lf 1237015)) (lf 516143) (lf 9076870067985174806694) (lf 3342697)) (node (node (lf 1324114368627277863) (lf 8191291202118238208026) (lf 1324114368627277863) (lf 1324114368627277863)) (lf 15638077641) (lf 17114718439) (lf 136354743648356)) (node (node (lf 8707709976289488486540) (lf 8191345275000580702288) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1712209) (lf 2039929) (lf 1022398488803180558))) (node (node (node (lf 13624270987) (lf 1022435875420307518) (lf 13624270987) (lf 13624270987)) (lf 1107989974287171734) (lf 68725718605901) (lf 3424565)) (node (node (lf 120409073868939) (lf 7674521155976508391444) (lf 120409073868939) (lf 120409073868939)) (lf 466993) (lf 1117020816129196200) (lf 3449251)) (node (node (lf 11342766245) (lf 6936804530807277813808) (lf 11342766245) (lf 11342766245)) (lf 1679437) (lf 974899) (lf 8412553066105004310580)) (node (lf 105015240155279) (lf 14698569875) (lf 1007675) (lf 1022424877485293588))) (node (node (node (lf 113811198697611) (lf 1044959922079203408) (lf 113811198697611) (lf 113811198697611)) (lf 103916399648923) (lf 8523604047) (lf 3195205)) (node (node (lf 778303) (lf 7010456384819777716246) (lf 778303) (lf 778303)) (lf 125357748953282) (lf 1958091) (lf 3539327)) (node (node (lf 11611234443) (lf 8560145030894435418160) (lf 11611234443) (lf 11611234443)) (lf 130306155323533) (lf 8389599349) (lf 119859250413626)) (node (lf 797232803100295312) (lf 122610110882003) (lf 14093884496544902529118) (lf 1022408385213284378))) (node (node (node (lf 10403094675) (lf 7674512145478718750734) (lf 10403094675) (lf 10403094675)) (lf 8389107765) (lf 57731139018789) (lf 3391835)) (node (node (lf 125905692565667) (lf 8560145016600784257046) (lf 125905692565667) (lf 125905692565667)) (lf 5436416071) (lf 16980484325) (lf 138550545711156)) (node (node (lf 103915460059301) (lf 7674728341350577111096) (lf 103915460059301) (lf 103915460059301)) (lf 114912858267791) (lf 8523817079) (lf 119861129461846)) (node (lf 12550824083) (lf 8120901719) (lf 3227907) (lf 1022435873675477028))))) (node (node (node (node (node (lf 286739) (lf 1022420480646676518) (lf 286739) (lf 286739)) (lf 31339638464533) (lf 119311374549144) (lf 3211529)) (node (node (lf 14161207443) (lf 7010438366023221690382) (lf 14161207443) (lf 14161207443)) (lf 139100906021037) (lf 9003074085041039229124) (lf 3318163)) (node (node (lf 125906229502117) (lf 8560289131788860375062) (lf 125906229502117) (lf 125906229502117)) (lf 5973352521) (lf 15906480301) (lf 1671244)) (node (node (lf 130304007577765) (lf 8560289150480558047288) (lf 130304007577765) (lf 130304007577765)) (lf 113813078204559) (lf 7986798679) (lf 138553901154406))) (node (node (node (lf 1646761) (lf 1022424879901212728) (lf 1646761) (lf 1646761)) (lf 12819308723) (lf 122610245066907) (lf 3195173)) (node (node (lf 10268893333) (lf 8117360104038119899150) (lf 10268893333) (lf 10268893333)) (lf 8523341883) (lf 7047274569) (lf 3375473)) (node (node (lf 1384489) (lf 7674674287159932289060) (lf 1384489) (lf 1384489)) (lf 6107553867) (lf 16040714415) (lf 112161729380396)) (node (lf 26941189316623) (lf 114912791199888) (lf 13872496542763149099064) (lf 1022424877082640398))) (node (node (node (lf 147339658502154) (lf 1022435875822960708) (lf 147339658502154) (lf 147339658502154)) (lf 16711622837) (lf 16913244378) (lf 3391803)) (node (node (lf 981886983751221386) (lf 7010555462912068419604) (lf 981886983751221386) (lf 981886983751221386)) (lf 14161584323) (lf 909387) (lf 3391869)) (node (node (lf 15637749925) (lf 8560118009296671146032) (lf 15637749925) (lf 15637749925)) (lf 51132727140365) (lf 2007251) (lf 9298140896832749518900)) (node (lf 8781505959783715651750) (lf 6241689621) (lf 14020088513050675347548) (lf 1022439171136667668))) (node (node (node (lf 9731956877) (lf 1044959923018727518) (lf 9731956877) (lf 9731956877)) (lf 9224227824150620029082) (lf 122610177982670) (lf 3457359)) (node (node (lf 11208532131) (lf 8559982887014198624278) (lf 11208532131) (lf 11208532131)) (lf 56630687948871) (lf 1663147) (lf 126455380754476)) (node (node (lf 12550758539) (lf 8191291214212866113584) (lf 12550758539) (lf 12550758539)) (lf 8707854109071898132620) (lf 1024117) (lf 139650460008506)) (node (lf 1466419) (lf 122610110881943) (lf 17114783967) (lf 1022425977399590938)))) (node (node (node (node (lf 1597579) (lf 1044959919260631078) (lf 1597579) (lf 1597579)) (lf 103915996995749) (lf 136354006106264) (lf 3326217)) (node (node (lf 1220629) (lf 8191029986742780477454) (lf 1220629) (lf 1220629)) (lf 138551150198964) (lf 57731273252903) (lf 3424613)) (node (node (lf 1026919682631049378) (lf 8117360110635189665818) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 14027399367) (lf 1040495) (lf 1785946)) (node (node (lf 103915460010125) (lf 8191210156016643063868) (lf 103915460010125) (lf 103915460010125)) (lf 131406606491791) (lf 2040055) (lf 1022418279878557708))) (node (node (node (lf 1812045835) (lf 1044959920468590648) (lf 1812045835) (lf 1812045835)) (lf 12416508055) (lf 9224371956933029675162) (lf 3211559)) (node (node (lf 14563877013) (lf 8191201123528620867598) (lf 14563877013) (lf 14563877013)) (lf 17114325167) (lf 108807751456828358694338600) (lf 3482023)) (node (node (lf 7046766631) (lf 8560136017098110894116) (lf 7046766631) (lf 7046766631)) (lf 14698520779) (lf 1657385143260282928) (lf 102266258800686)) (node (lf 91277957943850287122169894) (lf 712787) (lf 16712016057) (lf 1022401787740766228))) (node (node (node (lf 94567664820362) (lf 1022431477910601798) (lf 94567664820362) (lf 94567664820362)) (lf 94905178124558541550665770) (lf 52232909938767) (lf 3350935)) (node (node (lf 516123) (lf 7674692292762348781588) (lf 516123) (lf 516123)) (lf 8338874188302428700867) (lf 109412288176133264657432618) (lf 3539325)) (node (node (lf 1400875) (lf 8117414165925346115632) (lf 1400875) (lf 1400875)) (lf 114912724082829) (lf 2023603) (lf 139650057355316)) (node (lf 1450033) (lf 1761367) (lf 16980549821) (lf 1022408384944848918))) (node (node (node (lf 14026940557) (lf 7231916387398939181068) (lf 14026940557) (lf 14026940557)) (lf 1548349) (lf 1859683) (lf 3391829)) (node (node (lf 8338730055520019054755) (lf 8191147084731138834454) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 127007486173379) (lf 893005) (lf 112162266251316)) (node (node (lf 26941055082509) (lf 7674692312553558081592) (lf 26941055082509) (lf 26941055082509)) (lf 44535523106831) (lf 958517) (lf 126457528238156)) (node (lf 12550840499) (lf 122609976533143) (lf 17114587327) (lf 1044959918455324698)))) (node (node (node (node (lf 106663500726410) (lf 1022421580829409328) (lf 106663500726410) (lf 106663500726410)) (lf 134702591025301) (lf 104576584825607806998102042) (lf 3293453)) (node (node (lf 98966248267922) (lf 7674539167076483022862) (lf 98966248267922) (lf 98966248267922)) (lf 4228341807) (lf 131407277777063) (lf 3408231)) (node (node (lf 1324083581899038754) (lf 8117414153830718210074) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 14564270277) (lf 7449927759) (lf 2064508)) (node (node (lf 6936768500368374268044) (lf 7969930293024530235454) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 8781650092566125297806) (lf 16577781975) (lf 1022435872064864268))) (node (node (node (lf 13624254603) (lf 1022435875286089788) (lf 13624254603) (lf 13624254603)) (lf 1107989974287270054) (lf 1810525) (lf 3457325)) (node (node (lf 6107127819) (lf 8191327224318187470862) (lf 6107127819) (lf 6107127819)) (lf 516145) (lf 1117020816129425576) (lf 3375481)) (node (node (lf 3825606697) (lf 8560280132286187012132) (lf 3825606697) (lf 3825606697)) (lf 13893197963) (lf 958515) (lf 117659421818926)) (node (lf 97318524510351) (lf 14430134467) (lf 1024123) (lf 1022418280415428628))) (node (node (node (lf 112161729937549) (lf 990906273875329104) (lf 112161729937549) (lf 112161729937549)) (lf 105016045559979) (lf 69825364418639) (lf 3473729)) (node (node (lf 778263) (lf 8191291198819703324692) (lf 778263) (lf 778263)) (lf 125907840311491) (lf 1941707) (lf 3441023)) (node (node (lf 11745468587) (lf 7969849220534656024624) (lf 11745468587) (lf 11745468587)) (lf 114912724033677) (lf 1859763) (lf 9298086856935755857978)) (node (lf 401453) (lf 103367511432038939215151174) (lf 139104127525053) (lf 1022438071759241238))) (node (node (node (lf 1543675923) (lf 7231979437793722482700) (lf 1543675923) (lf 1543675923)) (lf 33539064504365) (lf 1892579) (lf 3424599)) (node (node (lf 10773348923201055662114) (lf 8191201127926667378710) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1035945575462789314) (lf 8389501005) (lf 1474612)) (node (node (lf 97318390292645) (lf 8117423177522647384120) (lf 97318390292645) (lf 97318390292645)) (lf 114912858300559) (lf 16980549861) (lf 119860592590926)) (node (lf 1466531) (lf 9076798002144061472918) (lf 2081020) (lf 1022420480512458788)))) (node (node (node (node (lf 1384593) (lf 1022439173015715888) (lf 1384593) (lf 1384593)) (lf 9002857885867424759956) (lf 121510733439179) (lf 3293461)) (node (node (lf 152837887811602) (lf 8117315068041846112270) (lf 152837887811602) (lf 152837887811602)) (lf 8523341871) (lf 1908841) (lf 3359083)) (node (node (lf 11745419427) (lf 8191345245313766752282) (lf 11745419427) (lf 11745419427)) (lf 15638143177) (lf 16040911055) (lf 136354877866086)) (node (node (lf 8707709974640019669132) (lf 8560289170271767347292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 5436465229) (lf 66527500640313) (lf 1022399588314824718))) (node (node (node (lf 11476885643) (lf 999903577525436478) (lf 11476885643) (lf 11476885643)) (lf 1107989973884518550) (lf 8389369933) (lf 3473717)) (node (node (lf 102264984453258) (lf 8191048004439824875540) (lf 102264984453258) (lf 102264984453258)) (lf 1441185969646010416) (lf 1117020815994978472) (lf 3473785)) (node (node (lf 11879653543) (lf 7674674293757002055728) (lf 11879653543) (lf 11879653543)) (lf 44535388921925) (lf 811059) (lf 112162266251316)) (node (lf 131404458762415) (lf 981902380672499858) (lf 2072827) (lf 1022425976996937748))) (node (node (node (lf 95667176464522) (lf 1022438076188426328) (lf 95667176464522) (lf 95667176464522)) (lf 103916399583387) (lf 122610245099727) (lf 3162439)) (node (node (lf 6375530511) (lf 7231817313704694988822) (lf 6375530511) (lf 6375530511)) (lf 125358017388738) (lf 1958059) (lf 98967589650476)) (node (node (lf 11745452195) (lf 7674728336952530599984) (lf 11745452195) (lf 11745452195)) (lf 121509793800333) (lf 8121131109) (lf 9298140900131284402234)) (node (lf 97318457409704) (lf 119311441748167) (lf 14093884496544902529086) (lf 1022413882771505178))) (node (node (node (lf 12013707411) (lf 5682272792713718054926) (lf 12013707411) (lf 12013707411)) (lf 8389107757) (lf 64328208785445) (lf 3440987)) (node (node (lf 125906229436579) (lf 7674728322658879438870) (lf 125906229436579) (lf 125906229436579)) (lf 7047028807) (lf 15906676941) (lf 139650057355316)) (node (node (lf 95119232770189) (lf 8117504242315940200504) (lf 95119232770189) (lf 95119232770189)) (lf 131406606508239) (lf 8121147495) (lf 139652339056726)) (node (lf 1482805) (lf 1549304248486510664) (lf 3514795) (lf 1022438072698765348))))) (node (node (node (node (node (lf 1161964990027153418) (lf 1022421580158320678) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 33538661720085) (lf 136354006220952) (lf 3227913)) (node (node (lf 12013756563) (lf 7231799294908138962958) (lf 12013756563) (lf 12013756563)) (lf 139100905971885) (lf 9003074085041039229092) (lf 3514795)) (node (node (lf 810742502202319010) (lf 8191093043734633545754) (lf 810742502202319010) (lf 810742502202319010)) (lf 7047094345) (lf 1135037413527748780) (lf 125358016593996)) (node (node (lf 103915728511117) (lf 7674701321951836094524) (lf 103915728511117) (lf 103915728511117)) (lf 122609439694991) (lf 17114800375) (lf 1022395190134030348))) (node (node (node (lf 109962438312080) (lf 1022425979412856888) (lf 109962438312080) (lf 109962438312080)) (lf 12819308711) (lf 122610245001371) (lf 3260709)) (node (node (lf 12416393367) (lf 7674674275065304383502) (lf 12416393367) (lf 12416393367)) (lf 12819325103) (lf 8121032805) (lf 3408241)) (node (node (lf 2751782949) (lf 8117396144929766834212) (lf 2751782949) (lf 2751782949)) (lf 6107521091) (lf 7047094321) (lf 113261241024556)) (node (lf 34637904994319) (lf 114912791167120) (lf 16712130777) (lf 1022431474152505358))) (node (node (node (lf 147339658756109) (lf 1022438074846249028) (lf 147339658756109) (lf 147339658756109)) (lf 136901614280857) (lf 138553297944780) (lf 3473723)) (node (node (lf 981886983751221386) (lf 7010591491709087449108) (lf 981886983751221386) (lf 981886983751221386)) (lf 13624729795) (lf 909355) (lf 3416479)) (node (node (lf 12416589993) (lf 7010609521500759752752) (lf 12416589993) (lf 12416589993)) (lf 51132458639373) (lf 2007219) (lf 125356405981236)) (node (lf 8781442908838841073806) (lf 12544308438262711205956) (lf 14020088513050675347516) (lf 1044959918052671508))) (node (node (node (lf 11879456911) (lf 8191020978444014092300) (lf 11879456911) (lf 11879456911)) (lf 9224227824150619963546) (lf 139652943790294) (lf 3490127)) (node (node (lf 12013838499) (lf 7010555464011580047382) (lf 12013838499) (lf 12013838499)) (lf 12027664488512367419458) (lf 9224444023323630321834) (lf 138550008840236)) (node (node (lf 6862972516324592599178) (lf 8117540266714912718896) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 8707854107422429315212) (lf 8389566517) (lf 113263388508236)) (node (lf 3959857203) (lf 119311441649815) (lf 17114783935) (lf 1022431474957811738)))) (node (node (node (node (lf 1335443) (lf 1022418282294476848) (lf 1335443) (lf 1335443)) (lf 103916265447589) (lf 104576584825608357357961290) (lf 3195149)) (node (node (lf 151736094466066) (lf 6493947546356924235790) (lf 151736094466066) (lf 151736094466066)) (lf 138551150198956) (lf 108203214782563847118798918) (lf 3457381)) (node (node (lf 1026919682631073957) (lf 8191147086930162090010) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 14564270279) (lf 909391) (lf 1867876)) (node (node (lf 130304812884133) (lf 8117450201319434911804) (lf 130304812884133) (lf 130304812884133)) (lf 8781650092566125297862) (lf 17114783975) (lf 1022424876948422668))) (node (node (node (lf 9597722763) (lf 1022421581634715708) (lf 9597722763) (lf 9597722763)) (lf 12819259543) (lf 9224371956933029609626) (lf 3309863)) (node (node (lf 14564139161) (lf 7674701296663068655630) (lf 14564139161) (lf 14564139161)) (lf 139650796044462) (lf 136904835916005) (lf 3391859)) (node (node (lf 3288670245) (lf 8117423166527531106340) (lf 3288670245) (lf 3288670245)) (lf 13758980235) (lf 1657384043480219696) (lf 112161863598126)) (node (lf 91277957943850287122169870) (lf 745555) (lf 16711884985) (lf 1022407285298987028))) (node (node (node (lf 112159850864778) (lf 1022435875957178438) (lf 112159850864778) (lf 112159850864778)) (lf 94905178124558541550665754) (lf 6376087639) (lf 3375425)) (node (node (lf 778267) (lf 8560136008302017871892) (lf 778267) (lf 778267)) (lf 1613893) (lf 1958125) (lf 3359103)) (node (node (lf 3154485291) (lf 8191201142220318539824) (lf 3154485291) (lf 3154485291)) (lf 112713566560397) (lf 2056419) (lf 9298194940028278063156)) (node (lf 3288719405) (lf 52232775720983) (lf 16980484285) (lf 1022424877619511318))) (node (node (node (lf 14027202705) (lf 7969786150348663422988) (lf 14027202705) (lf 14027202705)) (lf 4094124085) (lf 827491) (lf 3424597)) (node (node (lf 1351717) (lf 7010591492808599076886) (lf 1351717) (lf 1351717)) (lf 127008023109831) (lf 892973) (lf 113261777895476)) (node (node (lf 33538124849165) (lf 8117414170323392626744) (lf 33538124849165) (lf 33538124849165)) (lf 100949364644900102929465414) (lf 16980582645) (lf 138552156323916)) (node (lf 12148170915) (lf 9076798002144061571270) (lf 9408965512754617893054) (lf 1022408385884373028)))) (node (node (node (node (lf 598057) (lf 1022424879364341808) (lf 598057) (lf 598057)) (lf 103915996881045) (lf 122610379350227) (lf 3178773)) (node (node (lf 12080816274) (lf 8117261024846317568014) (lf 12080816274) (lf 12080816274)) (lf 516155) (lf 9076870068535266394310) (lf 3424615)) (node (node (lf 10847144907794660253730) (lf 8191201130125690634266) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 15638012101) (lf 8523735119) (lf 2080894)) (node (node (lf 8707709976289488486564) (lf 8191345265104976052286) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8781650092566125265038) (lf 2023655) (lf 1022438071088152588))) (node (node (node (lf 10403045515) (lf 1044959920737026108) (lf 10403045515) (lf 10403045515)) (lf 1107989974287270038) (lf 6241869901) (lf 3359023)) (node (node (lf 6107389979) (lf 8191345238716696985614) (lf 6107389979) (lf 6107389979)) (lf 499769) (lf 1049465172316979368) (lf 3408249)) (node (node (lf 7046832169) (lf 8117360117232259432486) (lf 7046832169) (lf 7046832169)) (lf 14698504387) (lf 974947) (lf 139649654702126)) (node (lf 105015240155303) (lf 14430134419) (lf 1040507) (lf 1022420479438716948))) (node (node (node (lf 1171471) (lf 1022438075651555408) (lf 1171471) (lf 1171471)) (lf 105016045559963) (lf 6376054863) (lf 3522881)) (node (node (lf 516111) (lf 8191345242015231868948) (lf 516111) (lf 516111)) (lf 112163609419970) (lf 1941675) (lf 3473791)) (node (node (lf 11611234467) (lf 8117423173124600873008) (lf 11611234467) (lf 11611234467)) (lf 130306960662733) (lf 1728691) (lf 117660227125306)) (node (lf 97318524526761) (lf 103367511432038939215151126) (lf 9335178535360133824700) (lf 1044959918186889238))) (node (node (node (lf 1812111379) (lf 5534689832924518449166) (lf 1812111379) (lf 1812111379)) (lf 68723570860085) (lf 1859779) (lf 3342681)) (node (node (lf 10773348927599102173218) (lf 7231979443291280621590) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 1646665) (lf 8389500973) (lf 125356405981236)) (node (node (lf 103915728511147) (lf 8191210153817619808312) (lf 103915728511147) (lf 103915728511147)) (lf 122609573945543) (lf 16980549813) (lf 125358150811726)) (node (lf 1466515) (lf 9076798001593970114710) (lf 2081016) (lf 1022421580024102948)))) (node (node (node (node (lf 1646737) (lf 1044959919931719728) (lf 1646737) (lf 1646737)) (lf 9002839869819446395028) (lf 121510733439131) (lf 3162391)) (node (node (lf 14429659287) (lf 7010555459613533536270) (lf 14429659287) (lf 14429659287)) (lf 1040447) (lf 7047274597) (lf 3391851)) (node (node (lf 15503515811) (lf 8560280126788628873242) (lf 15503515811) (lf 15503515811)) (lf 1663051) (lf 16040911023) (lf 95669054717996)) (node (lf 8707709976289488437388) (lf 1513254010252525640) (lf 13872496543863466164312) (lf 1022401787338113038))) (node (node (node (lf 13624369291) (lf 1044959920871243838) (lf 13624369291) (lf 13624369291)) (lf 1515577) (lf 139103053766861) (lf 3178809)) (node (node (lf 119857170497674) (lf 7674584206371291693076) (lf 119857170497674) (lf 119857170497674)) (lf 4765294659) (lf 893003) (lf 3187075)) (node (node (lf 15637749927) (lf 7969822198936891752496) (lf 15637749927) (lf 15637749927)) (lf 44535388921869) (lf 679987) (lf 113261777895476)) (node (lf 131403519221903) (lf 6241804357) (lf 2089211) (lf 1022431474555158548))) (node (node (node (lf 113259362508938) (lf 1022439175700070488) (lf 113259362508938) (lf 113259362508938)) (lf 105015911276699) (lf 140202699612375) (lf 3342663)) (node (node (lf 2617548835) (lf 7674539171474529533974) (lf 2617548835) (lf 2617548835)) (lf 125358017413317) (lf 1859787) (lf 102266124582956)) (node (node (lf 12550791339) (lf 7969876242132420296752) (lf 12550791339) (lf 12550791339)) (lf 8707854109071898132676) (lf 991349) (lf 125356808634426)) (node (lf 97318457409680) (lf 119311441748119) (lf 14093884496544902398014) (lf 1022418280818081818))) (node (node (node (lf 14161191059) (lf 6493929531958414721038) (lf 14161191059) (lf 14161191059)) (lf 68723570810925) (lf 107598678076773038304280644) (lf 3473755)) (node (node (lf 99517413531813) (lf 8117504223624242528278) (lf 99517413531813) (lf 99517413531813)) (lf 5436416069) (lf 15906676909) (lf 1523770)) (node (node (lf 103915460059277) (lf 8191291218610912624696) (lf 103915460059277) (lf 103915460059277)) (lf 122609573945487) (lf 8121147479) (lf 138553095848026)) (node (lf 31339638579221) (lf 136903762043081) (lf 3547567) (lf 1044959919126413348))))))
set_option maxRecDepth 524288 in
private def p18196 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1acc00346718d0e19c2266c6ad099919de35686aa8cdf1aec35c463b8d7618ea335c6bb0cdd1936326869a8cbf193433b465b8c9a19aa317c64d0cbd18ae342862e8c531a14314460d8d82196a305c6bf0c55006630680188c0b182c00c46038c0a00622fdc6030031001e2fd80068cf7114c15280b7049e14fc2db8251099614ec26385e30da61b1c33d8414880f16dc203424d8b760932127c5bb049d17162da85c48b9716d42e545c98b6a17222f1c5b70bc510562dc8414881f16e420744118b721042209c5b9082512062378480890711bc2414a4b88c2292a4f8c06b13e11a76239869c8bb7145c2ed49ef8b8227ba4f5c5c313d5278e09d89e28cbb00c432e45ef8b7e17ba4cfc5bf133d10be2e0842e885b1704216426b8b8609aa219c5c1086510ae2e0842a8863170421840ed88f203b2166c4770599126e23a849a890f11cc243448988e6122224cc4750931125e23a849684c7170c13142658b860992133c5c304cd09a62e1826884ff16d413f448b88e6122a2ebc5bd0bad28e62e08a388077017401c803b09cd29e600c808f0c32181253bc2f508ee0b242ac46678ab2022c3334a7589c205940b189a98ab220ee1da83b70029199e27086668f7320ec41c83c30f71199e26f804114210dc62db851706e2178c4d4866694e701a41ba8a718076017a537c15f054e0722279c4f301e205c2536c47909c2042c0cc43f1813e0fc2535c32907290fc620083f094d3003c04081230479171e2da85c68c6b1ab431a49b982a626e20bbc17709cd199635686648d9f0a7c36746cd8d9a17fc15e46cf8b6a1b3c2e3468f87ba1562104c1e7041118f6104868f0d5a18f2533c6390c8d18de368863694cb049c406477f8efe0062531c0190efe011a530c3a50c9d297e356868e94bb16fc2e181bb055d123e289848e8c0f1acc303801894af006452b80f294b7088c11c46c98ac613c4237821f043a03bc13684810b8e1a3634686bb0d911abe0db81228c3f1afc30f45418d8e1abc2a046198d8218623bfc60f0c091dbe3bf84370edd1ac635d86b10a81183e360860e8e7709ec139873a878f0b3c1e34a59803203d452bc2e70c0929560348026935b26b415e4a53815e009a061c5c10b86030606180090181192e128864b0829294611e8a4f846a020405380a2949b04bc0794a4b8b82148419985ef0a9610aa51fc5c1085e10b426d8a3e949328e421884e707760ee4341c15b02ae005232cc1fb03f2286a325c64b0cb21a0a33ac6bb0ce9291e0378026948b196432546998d5a1a622eec5b70bba14ec1264a43874a1b0a51fc54b0bdd274e2dd8297016e28fc12784cb13a5290601281e2947f0a5c4d84a3d8aaa139a51dc06700bd28e626f8553086128de172848e946b12d4519c1470491269e1f6823c934b170c3508269134e07e40fd8a1e8c13182400c46a18b8613940b181651349133635084cc943b170c2ab81f903f628742194a3187720052517c39d0a5928b650d84e68cf31b4433c45e18b6e1782515c5c302ca02ec13449b785de2682203c5170bc1100e2e189b683bf100c011840683bb077c00e81dc87eb170c154899e87e30fd42a583f094530cd419880148d9f1b3c513c5b70b02144c2ee4a2588ea147417785950935288e1948a088d3b04fc09d84868d0311d423c81228c03180434e84cc8bfb17f43404a218d8e19ea50fc339143b0cdc00a4a1b865e0cac00a4a19802202fa50bc03f0596022400a4a15836e0782509c1d50a551a5e34b86d4942311dc23c80148bb7160c22a85da941f1b2c330c6ad0cc128361cd83948d8b14ac36286c70d4d282e27789fd0a5618dc36886a4941314144ef4a07875e10dc2074a058b6e1772501c4730aea13ec2434a0182be07224f9c47309fe277a367c9f30d9d27fe11b855707ed1a5e35d869693fb053c0e881ac8d3f1a7c26649fb80d607824fcc4d9099e27e22edc5b70bb527e62ba848693ef054c0e981ac93eb19e44f9c6d10d8518e635686388c131a8c304454783ee15640428236844704ec072810a843308642a3822293e3061c02649ef876610b24f6c07f00fa15624f5c1ed04c527a60f582369343165c4d049e787b60f8c2ac49e5811210941de49e381ca04224f0c47308ee0b621c1c13d0276065a163c383058e0bc24efc5c302b2139a4eec51d13b70ca4273409180f602424ecc1550a0a0cb42734377861a0ddc1d349d7830e078a4eac4750b7e163c2ac465d831a0132312c04d009e14140cb42e78d821892001c00300320b9c30186bf0cb9274e29f841293a305640ce819704d200c44e7c06b009d273618d8026939701e404b49c980361012321c52507310e96368864287470e8c00f83a49347268c21949c78b6e0a8c28c81530bc226ec12849c583da0882242c4730909270e2cc85588caf170419684308bff17fc32b49c183e6156222ec5c107661174199842a84ff159c27b827f0b8d26fe2e181f304c526f62e885f48983093c29a84c093771b4c322c6c70c8926e60f3824c936f07cc0af8262936b166c2fb44c184a213042e349b3862e12ea34fc6c70d3d26c62dc80b704a126be0e78519053a0af42ee89ad8c9e26ae36886ce935317f436c49a78862155c13449a58862268e1dc83bb0029268623a851f0242126a4cfc5930bdd12d600d802103c512ce25980250969) (ReplayFast.packedGroup 6 0x2bda5c0c47308ee0b6a5b5c47508ee0f8417a471d86a60c4c16c471b88e611d438d849f0e39144e055809888ff11cc23a86f9093e1bda1aac31300da0d541d443bf8da61914127420b850a0a1c3898b6b0ba2082c239847516ea0efc0e687110e1e1bfc2c08513053213a45968a0488db2d942d943bf88e62de438785b708da11d438886f50dfe15a42c0851303ce0a642748a050dae1b5452f86b1077e11fa5bfc82d0576207a5bec47308ee2dee18a82da96f320ac15d881a841709b411f85ad0b5e2dd443086ff0532082a5bacb7516ef11cc3874b7588ea15ae24f8710841711cc23a87110e1e1bd451381e70ad613a436b86d514be18ec23f83c304152c760368b1c96e7028411c4b718a92155423a8479004202bc5b7c12304712db60a1810a96d71c4c2f8871696d301ec5b3c03114212d96239847516c7008c01084b696c301bc1d34b5f8aea175a550c57915412d7627f8484881302a41f3830f08112d6e16082da96b30ccc1ca4b5781ca041a131c06b0099058e0fc816304c52d56245814509092d4e282819c966715745994b5180d601bc1b14a1d8aae28720b2c4e502c6059435c440788b6101a5a7c32d08552d362ab8417084a1a8413540f5826603d25a5c45f0bdd2d2650889c08d5b143c23884a30d592d1e290899e8d0b1a143614b458d9619dc2944a1d88660ce450e4b4387660fba4d2c42513492d062c689c0967f17644da49dd88ea27724e0c5c313812cf62ed85a1167719bc3544a1383aa05c2104c2410411176e2778a1288ab0b942ed84550dae19941b74a6194c20af259cc5bf0b26187259bc151049929a60778a68965b2cb436b4b3583da271410d80ab01251a1e34386a695d72bac36a4b31894e120459885a09667129c23f4b318d0e1ada597c49f08fd2cb633b852a9657152c2d94b298b1a09144f44b27815a1012550c4ff15412c960d48114810702140418558964700bc032804d009e2bdc02e8b218652149458943698a3e07121b0c36909aa0d824edc4ff090d188e16d82d709fa276a254c4d709ca0d92252c31b07510e5e2bc848a87230e441cb41178a3617ba07ac0df094a045c30586230bf612a407a440b8042102a58fc06f07512c761ac83a8963701b41d34b19804a00842024b1784760ea2562c021158929ae2908a6a962b133c26d83649627141455644a5894a127c52c4b11804a00741d342d3893e0b4a587c0790125171627585c4961b0bf43034b0b89d6159c13d85c6961307ac5774b078b2e147c0908498960b135427281968a9b140c2bb85d684770d341ad84e6846708ec2a68232810f021c018825b018918a604385588c3b07ac2ac461581ce042a00bc01701e618a430e86151607023c0008042960301ec04940398072139a57fc031009d2bf601e80be807300e402f4afb89fe139c0be848695f307dc00a4af7805e019402f45dd93560e942ee4af58aaa152411c4af38b7614dc26686470dae177229bc5370a7a28144dd824c8d8b050408545c58d8a1712578c14302112bbe2c6823495db19b435b4aeb8cde16823b1c72304fa1d8a566cacd05792ba62d0853b0499084605582110491046e094811a94bb0c1442d469780ce06ec52e803a891f16045138697091d2b9e0a981ae95cb00bc02e4ae381be03ca570c18302112b7e1038add8ff60f0c3fc4adb8f8e081c3ff46df84de09e436f4a3d8b86057c2928a3d04d12b662e181f313852b5e056809895ab05641334ac383e62b0a203c29f080d126e28e811f09352b4e28e84e695a300dc05f4acf80ca0152566c6330ca12b2e0f98236959307cc1548264958f079c137824e958b006c0f04ac3854e2b060af826a957f15ec2ef4abd94ea098a55dc12104792ae604080a28d7f1afc091800b017d27d612289f4898309cc2604ab782a626c255ac51d0b2a0bbc24b49f583d627d2559c57d0d612ac60fa8122955f15e42ac4aad82aa139a208c3af08212aae29182ab0bdd2aa60828220954f096c2ac49fd8af227f2540c51d15012a962bc8484954700bc00a4aa1820a121a54fc49d09312a76272819a953712742434a998996105254bc25701812a560c784e69527041427f848a952313f416d4a8f84e205441284a8d8a4a139a545c15904c52a260f68558950f13c42b185c4950b05644f54a8381f2065a540c2ef071d29fe16282d694fb039c0834a7b85820bc21ebc0c907ad29b628d858f061e0c7424b46ad8d5a167c34286b494d308fc10d49e589f62792524c03700b928de0a584b69417157425085a0940f1814315811493fb041410d49f58ae608724f2c5750909275e01b8a3a8d2300dc02f46718ce21a4227ac4f50b8910ee27a843b13ae27d42e249d7876210ec191840e821f050408749d1829212da4dcc3af064a103a331c14909750f56331867507a926be03380608723136c1c849a387f6167a34dc3230d351b262da86c88da31704524464b8b76192a363c5c313a11b062398a6c8d7f07dc53446bb83a2282a35cc5c1134513062da84c08d6716dc4d746ad8b0a28da355c5bb1371123e238848e8d4714444fe469b8b72281a349c3db13c91a2e03589d6892711c424942518b76094223fc46f08fd177e2db85de892311c424846338d8e18ca336c6c70cd91a1e363868a8d0b1b4434946738da219ca313c6a30c4d184e3518612800f)) (q (ReplayFast.packedGroup 6 0x1321bac3750702139a413c31907511dbe29085ee8e070e44194838f162a149457246ab84de0a5435546738afe0eb42af85a30d6a19cc1ec462b88c62aaa302c29902a217722a6c2870a990e2e3b78439087a1c0a1c2c3850716139a246c1b5037e139a1f5c0a907ca028a08cc2fd091a18143158118810b0fac04280a28fc30e1c53847af815a024a363c01f1391184e09380df01ed0e260a58143090d091e1c48690842b01bc4e64213842a144a057c50308f211d42aa84e10a9202bc12380090c261ebc36380790f72084c3f0819b070608e2406cadd056620ba3f0c6c70a0602bc12380090c261ebc27087b904261bf23dcc197139e0672363c503015e091c00486130f5e20342a185550d8e16bc10e47af89c211cc23c8a59009e0074035810b032d1b1e28180af101a1ebc12386130012140c2a180af101a1524270847308ea013c00f801d00d612dc36381968f5f27d452c4613848e140c2a180af101a17c42eb88270c261ebc2d68bbf0aaa150c11086f508e611d456d47af81021ebc3dbc7b10aaa150c10e86f487070e0c35782368f5f15542a1821d172d184e00485490aa613842aa847308f2150c04586130336065c1ae87e1177e1edc0858b85004a00842d98b730809184e41985ad0aaa11cc23a85430f5e07f430982208f5f16bc2aa84e104d22964114835d0f5e1ee2419c5550a86087452c835d0f5e1bd2413c5030a8602bc2eb880d09c2137c2aa847308ee20cc53c85af16f62b5c056821b01fe209c1ac831903362d4401348278aaa150c56b821b09be209a56ec2b70562208a53cc5490a8616cc41ac2450a2520ce26f855508e611d42a185ad16ca026410d80ff096e0c6c18b882786c61bf60c18bb6848f140c2a180af101a152412388270dfa024c5b28a788dfb140c057880d048e27d437e8a588c2715ac3f686130f8d209e270819d0dfb0124508424788e611dc16e82468d8f2efc2d9448f8e161c4438482e5091d091e2818543015e20342f8854909be154c41a8b2d0d8e091c53c86fd041629642d98b6708662dac56e88271066080c3de46fd8a861524596824714f207f437e42478aaa150c5c380970126091c10d4b878aaa11cc23a854304422b6c56ec47315b92cb62aa85430b5a2d94049821d15bf2e143d886f48d8f152426f855308e611e42a186c714f21bf40fe820b14b2042c11185b316ce00940108433170e101253cc0970126084c05685b28dfb1bf44fa847e8feb00dc50846fd8aaa150c42587c70c261fb45b38a59043a16bc5d0461382d201dc047861b0c262ee45ce81830f311b1e270855508ea11e40cb819d0d8e29e41c186af15be1fd4122847f0dfa1bac152883e95bf11cc23a81fd012e2b6e2b58ada94f301ac027802f09b2138456f81fd012e1ec40a381e1039608a456d847514f212343884adb95b620da56fc4730fea091456ec47f0dda1bdc168884a8feb15542a1821b0fe915ae2b5870e94f31f3406887a0891f1c5c38787110ad6123a52cc4e1178120d62818543015e110c2eb47f588fe2cb441647b98e721d3414c87b88f5f060c2a985550f6216b43d7822d17551ec65d787f31042081c3da47af978a060c0b487ef0fea1f1c3dd87b114b21eba3fac7f5163a0c6456e820710691fd65d787f5040e1fcc2d78ade8f6f15542a181fd043a08fc2d685af0f6e20045e28b9b17861f8c03b8a78978b0bdc58e8a6497872e6c15c83c310312f060ce86c503352efe122820a977b0c6458f4bab81162842532cbab10960bfc42d47ef8fde29943ff4bbb840e2b8a3fac8370fea20c440287ef1756296623d80df14b11f862a9855508e6150c1118a11043a08b404547b7906e204c41087e10f6e20c409b820b00ee0c0c0fe8a78976701945724b8989c2155423984790a86066c0cb8b69176520365c4880d17761c6c4164bbb815e2e2438d82b7106d2ee60168042976f2edc41082b9101d2ede15b82bb10251b1623984790d892ed6049821c97632ec410e4bb3843a042a5d8c237161f02945874baf975e1edc10087ae975f080c10287f4901b11cc23a84b310192eb6239847717451fbe099812d0fdd2eae18383031085295e06f8a56975302ac5804ba78686298a581c61916052e96004809297470d7416e483590620f0c41a4ba1878621825cfc1bb03c1282e109820a901b20340e6823f08e611d438d87130e221c3c2be850b141613a459d852a901b02bc5cf48019002207c094880c900304dc0968800973f1c6c5cec81f057220da5b5c30f16d52e6e15c87b2971f007400d82489037215c293881a8e3711cc23a87190e352db603d8096965b11cc23a86f90dee1bf415d82b30a16289c2748b2c8abb0c4c5c0420b88e611e45b640af84162bac2ae8b8f04160a1c2818b9b015e20b4108c2410de902be2cd8147042209243e38023015e21845c083c310952e6e270847308f206645b68b7e8abb2e3c1058285050e061c575881f056a20fc2ae82ad16ef074c3744aeb95d612845bb4aeb88ea1c422aec47308ea1c4438786f50e2e1bfc2be855d053209045758a2697330dec1794b9788e62e561118af497270aec40b4b9185761eca5c7c20b171b166c5c447198946129c38c4b8b8a92155423a847902460ab411b4b8988e611d42594b8787ca2bd25b9c5490aaa2dca5c2c47308f205140854b8386fe) (ReplayFast.packedGroup 6 0x2dc61546bb82221aea327c511052a05442778647074a18d431c86770c9e05c40b98ae70a5a14ac15e8131179e0c1c3bf4b3388961a6a04bc9ed012d2cc60fa8c1295d305840ae801486930e741a446538c5202f2128c29502a60942328c153052a0af432986510cde19145744a618766156229dc55f0a7528ee59d85da9367157c61049a38a1e298231ec2d116650f2e16d8360872f0e5c16783ca8b3f15f459e43cb8abe121c10f849d011a0f2a29dc57f1345122e243848b02922e744d089b2879728ec1e5452f894e167c35e8a5f0cee2ccc29782cf07360d7a078c4ef01e2129c59884810a7618f2530c39d0a5109d61388a6104e91ee608288f5001a1ee254fc295128d1a8e28886390cee1a8c2ed8111153d126628d858f0931204618a82d6882710dc209419d89aa13940ce45618a460ab44cf4323875e02dc21b83230ac226c2300c4ef1022252c34f86010b3a194415e4c2d872a0c7c2664aa9867e14b2373c2710dcd2a4e006801101790c5e5498aa1155e0b1418b48f595262a8418bc31705ad23c61948364818f18a406345798af22aa2456c51103a61a1e168868691530adc441c8a911ea036444148a981aa03444564881915223c406c8880950b0a045424c2b875e11441928414945f143c51748eb92d603544754909856e242250ec165143a09a2484c94f019e2422614c52107e9227e06c889e984f0aa413584dd07e92b061558ac088270ebc2094b3189d22cc2209c32308251a1e27484a716661a1c295405580d60152612c4cf09b60d7a4e2c9c504d1308e16182dc982b144429548f38b121262455c8ab01a223ca201c2a708052cd659a8c1505ad28660068a18981313bc0a786a302e204440778c08984315fc1fd85a2812b02b404a4c1f89b610ca60ec06d17b92d560a08b54983702a4051436982420da260cc14903c52aee2cb8aba927f0acc49f464b8c9610aa60bc629017d0b2e1658558927f0ad449f4aed961e27a251dcaed0b3d28c603781e285970b2c1de49f98aae096c21844958b8609ac2ac8629017628c21c4c1c51476072a124c1f9166e09aa04fc4fb0aea2cd460a84730ab218a450b82c509ce0ef404f8235027612544fc409f8aea13ec60a8389020e09244fc809f092a08f260acb35004a0c5c60a469d8d3a048a60ac107090d26fe4df84dd133d05ce277817296772cec2cf4bb583962d5603381e28d5b157c35644898276122259ac48b16aa041a528c1f315860ecc05d83b914a2047400a49c5966e050a029c03100a518062ed86010d49050e0f6814300f62714578821c828707b459a81090042050c5da4a8382ae2a0a07cc1eb01f2304e0ae811d01d93046278856309012cb62888b2c981f0ee419b842a97db14141b34b07865a2822325c55309cd13ce13c81cf029e13ca262c159137d0c4622980b70bc2177c26384c50a72192a178c9a1160e0c441784b378016003c05f427583ce09d459b4b1780da2c5a55ec5c315792f7e2718c0e823304b408c4b8989a22e2257dc47315f529d62e18a748d5709bc3554b2d89d62fb2302c2710c0926962e18b2c8ce70fec33944558a2e115229bc4171349130e26185368d83134436046bb8a221aea557c473155d125609f849497770cdc5ef480d824e2eea115c23f1019060e0358182814b0294115462b8b2218aa571c12715c52cce2748b3296e302a45b84b09848a2c2224dc59709352b860a08ae08d5f04f43574693858a1a4a345c1470d1520be017882e96b70c2c5ad41178b1e045a549c579152529ee1858a7a981f18a401f80c6981b09bc0e986aa9153034406a88a88d9b09ec0e986cd1615302e15489be83df07c40f745618c9217f420942098ac20822355c29514c21aaa604c21f161e08e2603c31d0819269e4d08121134d294e0a38a52830705040c181e2842702ac1094bcd85ae2f3416d421384262c0a602c025003e0782552c107154a0422601c571090d3006034837f0d212ffe292839297fb01ac5ee4bfb89ba13941cc4bf985860b5a5ebcbd70e1908560a4821497ef00fc01e84e683df07bc00a4bf58d7202e400a4a898b862a225f9c1ef03e228a25f8c48d17df019c01d434986420d225f6c1d30a552fae18682f297d314440d744af895e2c1a5afc4fb16bd2f9e36d85e097cb10bc21883b308d52f665ec835e97c72a441b244838d96297c2414b2f89d22cba5f0c3b308be10aa5efc00d00220ee405e843097bb00c402646ad8b0a0fec3564bdb887a1c125ecc505009a0d825ebc4390e292f5616b8b9d05860e3a5e9c60f170d2f461788a7905e918a60448628979f00ac0224bcd89fa121a0bec17d09cd2f2e0568319004d2f261878026833f070c5244195832a135c0cf4bc7879a02725e2c36b00bd125624a84ba978700240264bc1883611125d7c31705b52e8618882f496bb041c5ae810a955f07ac5574b9d85820c2c16b4b9b862a10125cbc34300892e1e016804496e71644231876e96cf020c0514b65861e0bc25abc02f00ca013a115c0790145089611582250ab11ebe03d87ae965b15cc0f689e6960727b40494ae58c1e2c0a00dc01b003e103256dc08307d52ae625a8155158912e60a584b894f3147424c4033806600d42734a5987ca20ca4e7c31901520f94202413b82762d5a4e6c18903b927261ab8826906702a455c482f80ca))) (q (q (ReplayFast.packedGroup 6 0x9f613e86e081372cfc04d44a784221c12237c4590ef5026e04d8716887f090433643d988de1d8a1b4c3690e2909f613e871484a310fc2eb42498af61bd412084c483d316ec322824882331a8c25383fb075a15ec2db855f0dd21b840a98519039e28142ee86d70daa1b4c35a86390cea1ac4322853b035a07a4128811901920f6204fca39013e10c2108c2111369135e23985751381122e2ef86d30c8a122c37f44c987121bfa262c6e90dc209e435944c3848209e427981cf1599129e26484c289172a3c370445188a2116c229877488a31e04228877888df09cc37342118916166c04d832d042210dc21f8be103be129c38583fb0dfe0aa43558a4b04120774237893f171e018406b88a2894f0cb421f8be10b2615841dc8ac3080602ec2e68424877315842308bbb05e20ee205cc0bb01722842251c29b0e59122e04d832d042210dc21f8be1049511c65fb865288df0824221c1dd12a910de2cd85f887731d5c3a986ad0ec10846108809b0b3617e421f85010aee175c14186fe85e3158423082f0872f16fc29189d8842307ac2c9859b01360cb42fc843f17c2077c2a685770a0216fc2af870b0dc208441d683fb0afe0754277823f0a5e1d6c387871108e60e5c557851b01fa0ee41dd84e7002a00f40b0842f0dd207742f6829512a90f1e31c8635041207ac2c986e904221b8414a823f18110e2613786f486d309ec37a4323987209aa125c55f0dea1c2c12083ad0afe26cc12586b684bb0974273424b8c8a16ec13781e7052e092629e854084270a5c12641af87ea0aa45a640f980b2115c45a409f87720eec57484e681371c3407c81af0b3617e404d809f0dea1b8412081d5052e09d204fc0af0b7e1bd41208c0d03ce1ba42918b2102aa168c384832f013e19f459d409f855a148c1d785b90abe11c438881210711026e07c859b0bf2157c04d83fb013d08260ea81d30e3d027e2df859b0dea1bfc385859103e60aa410486e101e21c3c2ba8a7504d6092404f4209850a131204dc59b0bf216fc2af859b0dea1bfc12086ab0dc20754078875b0e1e1c4423985750a36163c0f982a907ea026c33886e903ba0a6c4aa40f9835e0824386833b01f208fc2cd85f90aee164c0f58213055a2ec44f4823504da0a1c587811102421b8410f871109de0544077850b094615f42488a130c661a52109c24b0dd20a540e982130d461b843278ab684271ba40e981eb0b2608fc2cd85f90aee16fc0578287176208742f68b0301822b1448440f98b3617e40f58593075e15dc2df855f042202bc143854d167210d4109870f08de129c27483c907f61c2c1db83230dd2148c07c8a1b0b450c8e2dd829502a6074c28884810d521a9c352866f0d3e18dc2d0831f064a2b9c388870900ae146c23185a4842715e410989fc8423164c2af86e104221ba42b082ad01361c4428584a30b3d026e55d89a1134e026c17086730e15084637081d50d46194425186550e21031e5fb80c684131c342cd85f9035e14042bb86ff050607b426b843504120fec385859105522af2104c1ed075e0f24387859305522b245d889bf016208fc22583c70cfa10420d7c3230b3617e40d7870d0e0a10dc12584430b36082435182890dc207544a68a35042225ba104c503075e16ec2af859b0dea0904606826f03ce1ba42b082ad02aa112c34d867f0cfa297c31d84710c7a0824388870f01de0da42ba848a835f1c14386859b0bf2110c21b81af09f614e41448b5e89f7166c2fc81f30b260aa42af86e10dea03c4120870f08e615d427d89c10d7a0fec3858a75076a092459a46bd886e157c3ad83c70e2219f45998116835f140c05781af0d5707cc154828515150c8e2cd85f90886153435586e10e1a0c8c38246ab88861bfc26bc28316be135a351c2710dc1135e2a68577050607b42eb84d7138919b60e786aa8cab146c0ea8295057a1a8c32a40f1848203c22d2c2ef0731125e28d84968b47140c0578aac8903074c60a43c98abe129c27483c90b4a08fc10d85a304390f2635e86b714be19b424083c901de0234110486d862a0b7a3adc50b094615f451d433f852a1a9c35286450c6e30ba19ec31f07360cfc19e8395071e2b3c5ce886c864705441388297064519ae0e9866a8d130904606467193ce077a335c5110a59168e04680ef079219c424040f184f203c20d7c55f0eb61ce412085a30cde26cc2d087570ec2146c2df81af0e5a05542b082ad0242139c1b481cb03b21f820d7c3af03a6144414d866b0d4e1a945108637035e104a335c4ed145e14ac3a9849d1569168e33e8413019e1a6a29cc75b0ebe18f434486790d36112c2b088ad0e590f1e2af866b0cde16942d1849d0a720f1c2424ab3865a0d92238c4711565050e2a18473028530ee26f8558987305641484c378a3a125a61ac1ef0ab114f6264853d04992d26199842e96572c3c59449418b1a15cc12285b284cf09ac13381ed052107ee615894083f3057c135826703f207ec50f89f88a8b15145954425817210945a44c33860e0e7a4e9c589092d10e61d2867904e610e44e94c3189ca0662617c1d30a2209440658ae6835f074c28881ae98570acc4ab41af819e032c20784cb035d309e28584a30afa12425a1c59116852a161548a84984313f424245a1894615f42d04c1385361b32605c1f3184d2cf60ac8c0a9677) (ReplayFast.packedGroup 6 0x1abc57a44918b0a1242344c2050ff512ce2d684b28d0f0a9c144467f88e611d400f801d096d19f62398477175d19ee2a48555037606e411a467388e611e40c0867182820422337c81b10c519b63fe847b108d19561b282dc86231e3c18887e28ca302043fa464f8f5620fc0d3881e8c7b208c15d88148c770c641d3463786322952191c0510e25099619182648c6708444e1463187662d3a30ec52106520e6222ac32108a9180624f87008be70c3c18c838e8bc715bc5a045df8b3207d42ac44c7891a00ea0d8c1f302422b0c55d89a7149d06ae0d884c703550c3618682f48bbb079c2b383c88b97160c22c85e28b7314e42e084df067230d22d2c5c1187610ca2d1c06d0949084e0a882710425168627585c68b3f0514084459b806627c22cac5ed1151163e2e78a9b0a5515fe2e08a60877b0cb41de457d94860932175c2eb071d15ee4cb80d7116d126e17781851502126c0508a288aef0aa45b944e989d210f4168857704d115e628685e08aef283c1a44437893e10da2b9c3330865157e19684328a770d8c22445398ae615dc2fc433f867e2cb2297c3e503bd145e290838e8a070c3c17a442583a6109227cc33308c210aa27ac58b0b6510ee2c685b28473113421d40e981d208e226bc32d02e113162c385ee8987049c52b44a7830e2ff2035c06b03c5128e0af8a8c892f30443468a8686231dfc5dc42a5854a0c4213ac5bd04e9122e2e089d884d3159413444438b7a168a21fc58f092d10de2858528849b054c126442589da28ba0c2c59503090b6613786fa85830b0416c43d78b7a0f5a1fdc33507290c4633d89bb0621061617783f682eb05d40c284e687af14942d143c9849a290c2e542cd85d60b321e3c3b3086627bc19684488773117c5a1433d97ee031218bc597186d09462808250862711641eb42f197ee02f2125c4f309b62f820d7c4dd033503c61968be080a3166c02885f6813703c439e405180a2026c355843681371bfc04d81af0495026e04d86fe84d310f427a424988be158204dc09b136908460fa8af88137026c22f8561035e1bd434486e8835f166c2fb81eb00a2026c2e082110b260c5c12484370aee153414381af086a0eac387870b07f60f22124c05101360ecc21b81af815e14e20a1c3b30b8217442e68aa713dd0146370859b00a217da078c39d0e7d01462c9814300a20a4414482490136157c38586f507f603c43ad870f0e22135c28d81ae8493026c0a1805105220a241d985d10b9a2b6405cc0b9147109062e0859108be2f844f784df0672194a028c05102860a0c21b41cf8c0a18c2028c143051e17440284119867a1c12028c051053e073c37f811901621b845478a450db61c2c22c8abe82331bfc370829f028609b4108870b02a21c1427c843f053e050c14785cf0136170438481190666149404f41cf80a20a7c2bd8143051e026c1d984c509be28e421580b10896122a028c143051e026c02882930482128c28185d1052e0ee2028c0510e2e050c14785d10dc2050c14785770136073c54980b10dfe1c2c1fd8a8f0c8e050c136809b0abe0f1c3ad82f10e21073e26284df17c101460a1828f013601442e082410946148c2b085d10b9e28e429c8423013d014638b86e102860a3c2e8809b02860a3c5dd809b0b3609240ef814304221c2c1fd85c1039e0ab42f68b490b9e17b42f581d503ba01444b341cf8b82164c51c8275147e073c21185e90b9e027a124c4c509be05c2120c297053e1d92112c20d0ab103e6189838e80a307540ee8819074603e44b08345068221bc4af803300a2007c16b41cf83aa110a07cc72f0ece073c22b80f9135e25a20b8c3b308be10ca0a1c2250a2e050c370859b013609e437a85770bee07cc5158ac90552164c21289be82871b84112852f0e2e0a7c11281f30a2e14bc0a187170af6100c25384f9049215dc374870b08b2053c0b885df135618c20a1c2250a5e1c5c14f809b044a145c0a183b30b32135c2978403049209020a1c1f3098a11e4270814304d1090604d82110e6e09043c184c30e9914be20182a90a7614ba28bc27d044a08442cd85f308060aa428b853b85361ba228bc44913162f6c38a4225967e0892262c5c10766166413a443f8a2e0c84579433d85a21c3a13ac5770c39089611282970dfd089621b82250e2d09062e083b30b321dc42bb81eb155e15643c1847705a20b744184225844a1a8c37f422584221314382859b0a5e09d4391872d039e08940ef875707f607744a542258e461cb40e7809b0b820ecc0ee88130a2214e434387390ebe09042ba8225127509d604d859b04ea0cf40ef843f0e510cf638f83b303ba1a241048721102614e213ac5bb0a5e08442cd84f902a209d40ef853b039e07744a583fb0bd617b4288833f0c0228bc296833d0ee514ee2cd81df0e6a10fe1fd81dd0412252a13ac09b0766077413a81cf102614e421f86f484eb077410488130a721cac12082748a7315dc59c452f841207744a344c5813608442cd85230ac20ab4279846103be0e8c262852f0a7609c43ab85390ea514ee2cd81df0e521c9c29cc3fb073a2652297c59b03be26244c383fb073a1dca262c2110ea21c9413884c48a07148c27944fb88c21dba279c5911695128e14b84a2898b026c108859b0ac20ab422f81df0ed20fec14b898882e3073c3598a6902e1)) (q (ReplayFast.packedGroup 6 0xcec531816903aa078c407402d8a92150c2d9800508e611dc046816f0f820b745ad833b109e2c34308802c822b1efc58087e6811b15242a185b3000a00bc3738309011a04540b7c59d0e2504564278139000a2c3430886030c3211cc23c847717020b74012833b008a298c0008169011e0424344407b811a0012017c0050aba00ba03cc47308ea12da016c045179e00b43d4807b0fd100be002847308ee134401784df0ca900be08a802f16ea218443183c10f8d01de06487d4805f01dc58080770132045401780790fd900be08a802f00f3250438d402f88f211dc35180790196005401787aa80ef01dc002416d8a92155423a84790246070c11b41298aaa152411b41278ba217e208ac67d000903de19d82dc81bf085c5c2409d88e611d44e8408d88e62d6a03bc0231701001600287bb161e1f3c00287bb019203443f1807b0f4901d6026836280e72e94026404388ea11dc186401780a20ff2002c005013a209404681350262205c25587f8800b00143e78075002e027441284730086023c0fe8205172a1fe2021c075108611d423b86170c36187c30482f705f621045e382f4800b005c421809d104a02342aa84750a86037c08a86410c36180c17380430ff2087c102808f000a03dc37c8243171a1282021c0171086037c04e86030c1e045430d808d08e611e423b84ab102e04a40fe808f00e6000403b80150fc600c43c7804302d2167c0934129813a02342558817170a049e293884a823704f40dc8680822b005c421860901bf0bdc18282fb0bf6211200bc09d011a15542a18017043e12ac40b82bb1049005e04e88251726005c3f18077013a209406f808f0c36189c04684ab0ff2046c08a87a4823711d423c82b310721abc0dd81dd101205a45714115802e032c3f140df802e1f8c04e8825023602342a485530aaa153c239847508f211dc2a1820504061fe4418810b170a04340c68025109605a43c78bb90c22181c586860b10822e643334017813a209423a8479056e0acc15d88311072205c33984a70d5e1fe43c78809040a037c08a81a103ba05a400b84c2823711cc23a81250272212c18d84b6813b0274307811b02da205c0b7812705ce186415a82b9107220c412b812917ba19740b480af0ff20a340fe8a4d000a023a094c12702da205c15c8831056a20e412b809d0c32183c27084d10f1e04a40218ae5000207f43918199051105be03680690f1e1e94094802b008505b608d86b11096049c046855508e611e42a1816d0f1e2b8425387f910620884103847e82db046c04e860f02de1e94015816d008505be0b78127013a186401b808f00e628420b7c1fd0236049c04e860f02de011c021833b00561e94600884903b628cc2d782e285fb06ec52442e3823601bc0a388450782078c42380af0891076e05380d50f9d05be08d816d82d21ad2093c7e3024e1e3c08d809d0c1e2ee40b481290d6a205a093c7e3024e032c3d241278fc6046c5c180cf1091046e09388170236210a095c5d1051d04a6239847902d205b457887f8824f049c3d280d71072184c11487ce824f027430c82e30ff2049c0178a1100e61c944188207011d049e0958809013a0b9c17187f9024e04a406f860f09be13443c7836302de20c40ed8169015e0c44079804703fa1aac423828d088e095c20d883901b621220edc7f9024e019c0a381db03421af2171c147013a11cc23c820b02122b840fe816915ca1e3a0b7c16f101904a617b8128813b0274095c22d044e1f3c0698838825311cc23a8843060a299442285b10971046e23984750a4e12cc425409d90120274094811b1096182c17e411b8236029c0a5802705ee180a094c12d0256212a08dc47308ea007c08d812d146e212a08dc01f045220e4316847308ea180c305884b09722efc2d887f9108a037c1828b25108601a43d2409d901218b431085490aaa153c23a85430f9e08f403a809d079a184c40b8129079e21241e9801f0c7e29dc30187a510820694171811a87a70f4c06887a48c7f15242aa854f08ea150c00f806914ee1a5430143d38192180c3f18c011086091c31f43cf879a11d423b83cf07a6211428188408c2703443d280670376292406487e285fb04b4301412b88e611d42594115847e044457a82fd022a04ac03c8a110052184c35ec7f901be281a309c47308f22b843c7877f0e410bf6239847505ee274430987cf05ee212c53282fd00de21041d3837706f6212406e87a4822b08fc25581148d2b210c31fc2fb10811286250884a8c2711cc23a82f70c162744425460b85ee1af417e85fb8d2a2102255c5550a8619cc10e86c4822b1eec09581110ff2037c10281150c5a182c173863f0c26090c5c685fb0956212a392c02f13e11c8e505820b0f7607f404747218ce205a4021422b95ba08ac410471f8192032c3ce471d84d60a3a37dcb910f69171628585c480f711e423b803700f6005233fc67f183108e62b1823886131bec184830710a51bee52e88608dcf11cc23b871c890713c42b18483150d1af618183091089184e3fc861310111ade2e882908d6b051c51846b387861f1a358c47308ea0c6c51b46ad961e1a32338c47308f219c2355c78f068a210a354c7dd05761f7a353c7c901a21e7a351c7d701921fb234fc131026a1fc234ac47508ee0f9c17a468d8a92155423a8479046e) (ReplayFast.packedGroup 6 0x17ee06580c910ed12de2d585f8858f0b1c21f44b3896612dc06b80d310f9177e51486428bbb24f415989528baf229c15988ae8b732514159895a8b6312b423f41478282051c10544e3896611fa046c08d0751134e26984e306c9167645d80d110f5166643c80d111710f3e1e7872e8b0b034446f45718b7e028c2f3808280e301c4013455f8b5e17e22aec0d901a224122a8c47909a21554552820a8a7f01b41d444ff89fe15c4242451f8b7e16f42fa41a589a2137c1b1402b90d223dc47d88f9005604e45cb860f034914560548bc88987019441781570c4912f64a1897f0a4e261225cc6df0dd609c436e44b791b6034444844b3819a032c0648884843f0f7c10f44ad81960324067888c894b229c06e897e894722ec47e83c511fd0bae290846305d5128605b8679074a2a644d8449b94362822221c15506bb11cc27f84e6844b14e4112423d8a3e110a11ac1410302078a053c4df09b20e4a02ec00900b900f601b803d039102062018ac303e6057c15685930a4608d411e81c503960204053806706ba1a42241c33704230ce4108447f911e034446c446f925e25d410288d0889b03240688896888f244445e8205120d0ff637f80b70e190f461e8877d089e1e021f8c3f107fa111c10288d5068a235a223c981068a25fa1fec931068a24ca1f8c86710e6081443543d5893e1db207cc3df046d011e02380f905bd039e073810c87a71444287850b0e650f46229846e879f0e7439843c18e0a0ec61ce87088237046c3a843a791c6034444c41c1838229cc273439f9612278c122438384ea0a221bdc3370b7109160f5824504150dbe5ee836286db14340a881d5053209c4302817315e61a94554414b828a052c105436b853228144dd8ac686bb2dcc05142ef88e615c42ac424f89fe300a0e7c0ad1735061629f824e82e7054428681d5039e05ca050c51d144a0bbc55a811f027e02842a8883b066a2a041cc831b00d2009c01d84a507e213f425e40a1956a289409f811f05de165c28e849b07de061405080a9145218dc1cc42a18d961b0c31c83a5054102562d380948693169c0224313806202f204ac9ed01290b962c282e50a2a113419283b107aa0dba188c19b02b6056405e430d84ae0a32091c5230a36048a185c319148d0c261a2870484ef09dc2ee416f873a05ba182c5c3094501e618d807883db11e42ef412d83da04b2020c33500810b361da82cc85fb14e4544421b8a72086a10ec53904390a861508c2e85f7160c18942f789fe1ee2171cb810c450b7629c86c885b313bc50942c18b82192a13cc2bb1855090e26f8bde845f13b41a4422d8ade175a114c0cb1115089e45980d111fd08865918392843f08bc2ac420f871a0e1c273420b8a72087a0edc9af071a2fba0d3c5471459069617f8602834708cc5588236808b02b4022416f8642143c1b74137834e069449c4135914a22740d188b0825b14e4140821a824b14140ad8049033101060b0805b0081046e1ce87528103095c040823c822b127424c402d805a25c410388ca81ef14e459c402d840200b2055c9ad0bc1027628685da811b02341b3408f84e60b62046c329074d01ee2cc853903d615fa023c30b0581011656b8539160500be2de85c3051900b610288ce805311242af8444804b11e423b8aa2803f0dfc588400586f611d423b8bea80070c6c04e4001800a2df4002847308ee2ebc0008003025a00b400f8001000604cc016822d044e00943fb80d30f9500965df871a803f009440087cd01921f6c06880d30f42007c4034025845a200411687ef0ce620141588229100d000e0008125005a138423984d108f2000c1058109041e20dc046819b056220fc11487d70d4603443d5801f80ce0bf2001c7ef044e08b441f80d30fad00060168003000202ac58087e901922c3c3e94001800601ec4278005005e1b9c4298861061211cc23b87c1161a180c30886690c320b7419d835d073e1e541b58000802f2f4c3014003800a11cc23b80f7005e00143738309005a04d403d80030052011400b86030c1e2e1c00f87bd17521f9200fc6e7008e282c0558b81022a2c0400f802506da1f643cf85270fba078c08d81e102d21f6c0d080f4808f0dac3df87ad06da149c3cd89d70f65005e00c865f0c9a005a022cbad000900a601780050dce0c24016813500f6000c1b5847308ee180c00c860f0c32197c32680011746005e00286e7086a11d43c9879106da149c3c3878b00ce051c0f1811b03c2005c5758169015e1e240d082e501ea12b42418784800300bc0028047008a2f3c0b480290002023c0fe82791702007c02f86b70f45000e00286e708e611dc16e835d0c060064307865b073e21343c98b870fce01145e780030f4e0f4432887d0826b001401786e710b60c242398477011a1e6430180190c1e196c5c082dd003e0cec0228bcf073e00a45e287aa811b00145d6802e805b0014017847308ee0234016813517461e6209ac005005e023401685490a8616cc239847705ba0d743ca816f0f1902362a484e10aaa11cc268847508f204940468137027204cc096880f0fe6200c084867309562c3c1c1408d905a04d4098881f0ffe1ab4255402d800a00bc3738309005a0014239847717020b7400f80250676298c5bf816903c500b6002802f0dce00b4184847308ee2e0416e801f004a)))) (q (q (q (ReplayFast.packedGroup 6 0x11245878091042e28e45c581e10716068440587fd01ea218a094c5ed01ba02bc5be84df09a204a44e78a5906c60b2a094c0dd03be16bc2f681288597077c2d7855504ca19cc164c6c703be16bc4138449147209e20cfc51b087e126408b8b65033e0e52162c56116dd0a0618a8bf884672cdc0608281021506de44082bb0b61064e57b84e2831f0c7420584ba8247113447040e58aba18940db40dd8d8e077c2d585a70b5217c406e80e5031a05fc0c98aff0246063c26d85210c761ab40f786b7083e11120f7c315058a2f320c7c5bf0bde139c196833c824716fc31485e90c5a139c583825b059503960ef80dd0b52169c09180e51556063c29185bf0a0a0e5c063418f8246077c2d380e501ba148c2f785a90b7e18a45558349163216ac37584ff031e07bc0c482f083df077c2f885af0562112418680c10856155c10540e5824616fc0ef80dd0d8e16a42d386290be216ac072850503de14841948bf7149205ec273861d049e055c5ad80150c460b2422280f70d9107be0728b190d8e077c0f0812301ba16a42d385f10c7607bc2f782570a0a18b20f7c5bf162a111420f86dd0d91039658c81df0b7e03741a485f10b52169c2d580e50bd61bac0f7418f831e05ec3038429018d07be27f830d048a063c0bd860708520cf2072c6c71632077c0f081230b7e16a42d385af0b56131408b84cf09ba0664072831510da101407d869d015208ca091c1df01ba16bc52c85f10bda169c34a40dd83be16a406e85230bd6146c36f8b1903be169c2d781a281bb077c2d486df0d8e03742df81930066077c2f885a70b5e108c2f681231556013c0bf819309ce00cc0c6832b008a07bc1464123884617b436380dd02fe16fc0c984e70246077c2d581871766138a211c1df0be2169c2d7869482470d3441340dd9632077c2d485a70b5e16ac36385bf01ba133c26e85230bd607840cc842301cb13fc303855715de039409144238d8e148c29085eb062a101405480610965037658c81df0be21b1c2df868908460374413863b0a0a1a94590832903c205ec273812502ae128e35c844481bb077c34485f101ba14141b08363065a11120dbc61301aa032448740dd83be16a42d384230bde15c42d58b190be21b1c06e8617094607840db81bb09321882251c449056210bc25146178782185a252c97d0576258a06ec1df0b7e169c2f884490b52108c2f785710b561a240c0817b01ba0ccc251c38b0c4e23aa06ec6c703be16fc2d380450be211242d485710b5e0f0453884a301ba0aec252442383be1a242f886c7084614143118445065a118431d83628c47188c1b0442383be17c4224842282ef06240bb44238d1216fc0ef85ab0b5e169c2d485f10bda1b1c4138423008a09942ab86ac858f29b416346ad8b521ab2211c1df09fe2c640c0817b0c0e108c13c4607844a181a13cc38b03f709e40fd897c8d132c640ef85f10b52169c2d785ab0d8e16fc0e783150dd610140548689179a0cac58981e10be2091436046898b7e05ec16182db15421a22375c31510da0b5c12782c302f51b9e0d186df815219f236ec4cf09ba136411281988d9317e414685a70d8b1b142aa84d90b4a095c26246c58b7e1564305825b183e1312102c2050de91b0614686c114110bd623b84df05e90fee1fd804e826f04dc09a40a796d6029a352c32917d919362f6869481230114268855509c21a94048408f811e193413d86ea8d7b10fc0d146b78092012c5ec46b18cbe196c357c3c101a51ab62f880f70d572d04146426584160992352c21703310b96340804481bb259445080dd11d10246048826584ca0a3211cc9f50c2a296a100c19d0432196c1e0820105ca1bb437b86f30dde08e437846a3828218541118aee867b18a412b833c8d2b2ca4344c19105190e763bb839d0ed51a0626884e1033519f62df80a30b26020a33ccbd9009d197e26a8a9c835f133c0d7462d8b7e11c20bdc17b152915c605485708b7318b42dc465d85760ad44b9465b8a0a0d920f7c1ef0415184615d82b312b100b6016860f924624ec10288c283230aa4565417d832205f2158c4d5186100b6293802c840f074c1378a9e81a7034c4b982b112d907ee0fd85270c5908061008207119a081449442038c22183a100c2070406080445f46018e7609cc300402d805a24b232ac4eb168a1942172c7410e9e1d1417287428ca3159c2d0464d8e021d643aa82e50eb9081e49288c9040e25b2325c6c50282060453e85588c8305045da81dc8c7f06040ee460796ba185430340398fc200e2069c2b3056e261a066c0d3019a032447340d39216034c46c462d856a0aec4bc42f585ea145a313c6170a4e15762ae80c9019e24122aec8e501aa2482271c4ad09c61574312c5270c2d188e18c808c8c430e441878618826704cc09881391269187e2c981a28abb157444d461b8ac22eca30bc6170192033c48040d19126034446e460581b221f215cc60512da0ae449e46198a420e541c8833105e9185e48d80d511bd123624681dc8c27236406788ec8c230aec15a88c68c1f231415988c08c1716fc2f3860984a61562086cb5d002603945e840e781ce0434303c4790ab1181615b82bb12910f561ea876a8267249c0998982827b04f401345fb915222022ccc5fb0b31035e38c87128057034406b802b11dd138e27185ed0b61) (ReplayFast.packedGroup 6 0xa3a012c1a9126d003e0ef808b004a16fc2d7800f15ae0d242aa86fd0435003e045803500962c642f885a90b4e16bc2d580250b7e013c2908329012a0a4c2f685f3080a02a4047800f01362e240218b9f0c39026e51186290625003e29085bf06522bec58c804b14d62e7c007408f8a4216fc194808f0a0a012407d84e702f2055c04d86b917ae186c07a40fb8aaa154c5d540f58652023c1cc8043162e288c0a687150dea13ac13b86fe813714842df832915f60124535851716b6043435b84c30945025629085a90b5616fc1948afb009617c42d385af0a0a131427d84450136273c1bf80950b7e05e44fd823b1716072a04ac5ab098a0ddc21f89cf0b5216fc57d85af0b4e025430f409b86521adc5be8b5b0441003e58c85050b7e2e24314800f160a277c189400f8a0a05f40078a831435013e045809b1632046c027808b01362bdc2d485af004a03d2027c08b0136013c2d785ab098a045c2918b1913f615ac2dc409b809e022c01a804b163217c42d485a70b5e16ac01285bf0bda17a404d822b01f610fc163851516262ecc25940fb80962c6404d822b0c7614142df80fb030605e44fd8b31034d03ee56a85bf176e16e415c852701f60d44047817d0e2a1bd4300860e81f714140fd8bd7065a1b4204dc04b14b21a4404d84e117162e240e589fa813714142df862d0c52058c24d409582aa08e40cb400f821618540be8013001e0ef42ac404f811600d42d485a70b5e16ac02485bf08e613fc12782d5069e03ec57d80150bd6151a01ac1df011600942df85ab0b5e1b1c58c8827009e02b404d81290bd600d457b80a50bf500d60568bc90b52169c1c7839109aa137c01a8331173e02544f68a83002904a62f884491602131451f852313f6037204dc08b0be2013c3638b19015a2f2441385af0b5600942df85ed0bd2026c23080dd030605e40c581290456083a094c5a90b5e029c1c9809517e6086a04dc08b009e02b458085ed014a2bdc259404f804a022c2d785a70be21b1c413804f0b56026c2f58b1902520fec5cf86c70bd60fec2df85af176e2c8a094c025011616bc2d385f10d8e209c02785ab0b52026c58c8af701ea046e2b089fa81eb2edc2b885fa81372c6436384c50ede136c29189fb01a603741e78aff15aa10cc08d8557040e087404d404f8d8e209c2f885a90b4e16bc2d5808b004a17b42f4804e81bb0e2c22081fa809f1b1c57f86c70b7e0374230838b088207ec0c58b57009e029c01940dd95aa16fc06e84ff01ea2bdc2248a39012103d61c5844103f6034c0c18219073a046c04d826f131e264c23d892a81bb21b41408afa811f087410c855502f9022e363808b1632023c2b081e0811f00940ef808f0b4e16fc172408f83be16bc58c86c7004a16fc0478319104e18ec20280dd03c22ae459084ab16a5037601286c7011e2c640ef8319080a02a404588270a0a037431d83290d0216fc58985af007617ea047c1df011600943638b1901ba16a42d385bf011e141407a832d06c62df458984e703c2056c0ab86b90c520c4207ac08f0a0a1b1c0ef808b004a2c6406e84c50be216a42d784450c4612a45be819b0ae204a2047c6c703be022c0128b1901ba13142f885a90b4e16bc2d5808f0ae2145407a408f8d8e11240ef8b1901ba13140478c0f031e0ccc0ba842f033e140a0c7c3c1057204a65cf85fa811f1b1c0ef8b1901ba13141c5808f09fe04a40ca8a79142a063a0cac0dd098a05d418784ff0c322e7c0c7c239032905d61c88517173e197a094c4490782264415b897c811f0e2c22483f9062a21b45ce8bd505022a844f9843f0782023c4c840dd8a4607840d7408b804a17b40ef85af0456077c2d785ab16321b1c2f685bf0116209c1bb863b139e10fc590861e8117077c2df834903be17c42d486c70bd217942f685bf0116112422285050916106c01d809195b612ca045c6c703be16a42d785e90bca17b401285bf0116141425486230cb62d4c18a832b05b603ec0d3408b8d8e077c01285f10b5216bc2d58b190bd217942f685bf01ba2964314808b087e0b1c5ce8247025205d40c7821907160da4455408b8b7e18a458c81df011613fc048812902ea063c1fc820115a20e4c50c8502825306543588461166e030457e89eb16b9037636381df004a17c42d785ab163217a42f285ed025210fc24c851501ba07840dc84b28253077c2df808b09fe024406e81750252063e23086ae8253086456a838b0e2a1bd413d83fd12290376358846104f1024632f819d13ea1a8a045cb19062a21b4140840506ba02a40aa81a2804b063c06e8475025202440578b7d09be154c3638b19004a02b43d78093179600a40048678804b037405784d90a92063c2f7855f08ea04a4048818d08ee140c26f85530aaa082c0d08319163610141cc80a9004a0c3404541a1830e02bc2a985430d922f5c222866e831f037423a812901222df42a485ed0d8e077c2d781a1031e2bb456b41a18bda15242aa89cf046d063e0c680af09be15541328031178219e2094c5ab031d024606e80af0a9202442af8b190d8e11d423b850316fa137c2aa84d108f203d41b18319080a02a416240f589b2137c27084d1104e112428b82c107160f0442b409181ba2df426f84d10bda1b1c0ef8b190b5e04a4056840506320d8c3d780ad015e15240b485bf15ae)) (q (ReplayFast.packedGroup 6 0x65c047419f874600bc0ae83db07ca0dcc1be8667011e139c12c828902aa06820cec5f10b9e00bc0ae858b02fe06740d180eb833e12cc1ef83e70106156407581a78dd22ddc094829b113d068e194802f07ca0df44f384e704b20a2459081a1855e12ca0cec19d03361144094819f8b16087c0db419d87b6195c234419b88ba18c41d1419787ce0e620cac0ad15ae0a1c039419390b60c243cc418f88e611d40c5c56b16fd05fe5be804e82fb2dec5ad83b507ed05ee53f8b9d07ed05e64cd896b0a4e26720bac5ab180d05b618a8bd482cf01a431d40a38b7a0a14051416583d60a220b1c3910d1e058626f84d9072905762e685a90bf1028e05180c4829b170c55341378a0a0ac41b3413588a204a2063c37d018d026e60e80af0135031e5be8693154e031a04dc5bd0c5200c45ee82850189013604d804c81db13940768a288257196c2548034825318444a182b512ed048e42c881d0a4e219208dc6f507e21c12086caf717662d5c417832907ad04260848918821707640eb802681d714945fd85df01d6071a084c90d0a4e247a082c341068a21c4159887480bf193c0e8805e82031c5c37481fb03a60a744a883c5040501261448049002901c61278101031a01c202fc05f0dc5004600880cf01aa238207ac31d0cc503a6147828d031a082a073c18d04160c32069c86d050205ec4ed40d194ce2b9a066cb2116fa1a92064c03104b602f2051c0af0c51026e282817f09cd024e1948bfe811f150c2aa85530ccd022638f86a680ff01fc065858480ff2254064888880fb06ec4d74061870e131a02ec0d1019603244434055830e0152025c47f0196032443f4043824611341144025826e04d40128956806b099c1474023820a0912008c91d0192240a007c20d14f9002600780ad011e00240668521001e02b42df8099012614e4008807f00fa2754281838f09be01142f38b46801f0024290800f0b7e034c02180230632012c01a86c7080a077c2af83a9139212d42d385a9098a01740958bb708e1017619485210b7e2aac12f82611492277453b83988097010c00480e70112002429080d30086039c0ef84c5001e00d42af8833051e165444040238086034c00485210b7e00d4363805d00c2077c25b80230b4e16a42628c29009600dc52481c309320bd4329405d8086034c00480e700ba022601b80c1017a022427c405d8a422d64060404b96b2090c1ca404381a6002429085bf006a1b1c02e8319075217e420284c50152012c1ab80430136016c07d81c081372dc401d404380ba0c6436383a9006a12dc2fc85a900960d4c6108357163a002429080d3080a02a40078b190b4e0ca42af85bf0c3a010c27380a3013601040ae84a28137026c0058109048a0a2c2fd40a382ca1112025c00901a6148400783f516921b1c58c81e3006a17e42af8bd7051e27d4025405d8d8e034c004852101d202a405180110ac2164c4cf823100ba0e44310830f0a2a10242588bd081d3034c0078035096e1b1c58c81e301c9039e0048c2901a7002401a855f01a620cc2f2846101bb064406040d38bda0024066837f139e12ca066c009001e1b1c58c81e3006a157c25b846117ae11142f681fa813f077410480cc811f0c642024061880a17cc19983290881017e24f86e480970a3c25c896f0576253201ac5f103bd00260048b0f001202b4580805e8013012c41986c7009601840ef85f10b5e003c00480350d2217ea030c0610096077c2d386c70c762c64004800f0bde133c26d808f0152009c18a836e80eb17c4362828e80c3003c3638b1903c618ec0ef85af0be2012c03a803500c101d600781df0be216a42d785ab00121314267808f0152101418a8485073e01d2047c00903be13142d785231632045c2d381a28097077c2f885a90012023c025805f0ae2154c014409b82ce07d4074405f83be003c00485ab0d8e2c640f1863b01c9012e047804b03be16a4363863b00be15c404acb7d0115017e007800903be16ac3638b1903c618ec0c9800f0012077c2d5804b0d8e2c640f1863b06c20c54048805f09c502461b0800d065e2f8a047cb1903be16a42d385af0012131408b84d90a461b9a025c00f0d8e2c640f181df0be216bc31d80090096018203ac6c71632078c31d829100c1002603a800903be17c42d785ab0bd217942f6800f17821b1c5ee869114b22c640f1863b06c212a453d81c90d7901d60ef85f10012003c2d785e50bda1b1c52c8b1903c618ec0ef869500c30f0415c402d8cba1772004c1df0be216a42d785ab0d8e18ec2f485e50bda003c2df808f001202b40e7834901262f0c0d240098d8e2c640f1863b03be16fc03a882f0122111420c841700c2017c004816107d6099c0e2828f02da139c59484fd005a034a048c6c71632078c31d84a906c2099c18a81fb17ae2acc5dd8a9080eb1b1c31d8091088a106425980a907d619f400484d116fa01d2048c5bf08ca195c51c855715b608da047c00f0d8e2c640f181df0be216a42d785ab0bd217b42df808f012202b456b8349012607c4270871d04550246224863b0b7e03743f0806100be10c40fc809f001a05842ab828f0a0e20440e2821d0911023e363800f03be17c458c81e30b5216ac2f285ed0b7e0b24048408b89a2137c1af404f89a2137c1b3404b98160a3a016c0e7097200b437a403584ae) (ReplayFast.packedGroup 6 0xfe19882cc806f15d42c74031854e2942012c0d901b622c2008c5af0022147c2c58045080205d40c74011806e0094008858b080205d40ae851f007e00c40218053008200ec5eb8087166e19bc4d440418062028c05783b30081010e2c580950c62305a01fc011080205d401b89ef007e010c1c58109019e05e2021c03f0bea004428f8037004a02540218b2314d5010e01f85f5080205d40128011006e2bdc02183df09c5010e0088095007e17d40ae840102ea00dc012804302061aaa021caf709c617d201fc037004a004401f83e700860e44032870316ad010e01f85f1080205d4008803713de057402184510245010e2f8851f0b16087c09a403f806e10040ba801101c900de1ed80250022162c200817502ba147c01b85f508be00fc0208bd70cdd00fe2fa846315ee033201bc0110a3e05741ed80250b1600dc01f8041012a02bc02940418ab218a4064403f88ba2bdc1f283db0cae0f0403f40378be2004428f815d08020f941f083db004a162c1ff8469006e021c08680a713cd00de2f88175006e2d5c021804b03aa1b8201bc51f02ba02542ac81f308d2043404981a0804b009401b803b8766303c215842d007e137c2e0815d0c6500de01b802508be17d201bc0410ade00941d985c1006e10ac60784df007e18ca01bc40102ea0044020856f004a11741d9803b0b160ffc1f285c107820174026803700d218a40a680bc80d3000433783c50f7d01764f08811029a2eea026c59d044e0f144bd82bb12b901062b78025076617042188a3906720cdc319402d829a0302012c04d00da01a4036840102ea0134008815d0076162c1ff8025008205ec0728257005a07ec082870480830f7c1f380711681009603685f1080205d40268ab50b9e017428f815d0b160f6c1f2804104ae053401287168083023c1c3809b013e0c1402080fa81370954129820f05de062a047c66704a612ca036c05d00da0a3a041c16317e60e52036c40102ea013402e801101820a2403680e507ce02fc038c4df09b20e3a036c0c10b1601b41fe86a880db0f6c1c1405d809a017414280698aee17d202ec04d002200ec02e85f508c610040ba838b0cde17d414680c1020d01762008175009a004428f815d0076162c2f880af01820174072821f0e2e04a4031c4530e1901761f280c1015e17c420081750022147c0ae83ff00860e341c380d307ae0abc080404380e2010c2cc886d078a0172026c40102ea00ec008804d07160f04252404d8be211a41e08451097a0aec4b2403b802200ec55980f1009900ee00883610952134c58a83ff00760ca447882e305d6013628085f4807700ec00884d307fe024404a858b02ba305c008840102ea01342fa83ff012203ac0318ac105561964095404d86c20a3c146865b15420cac5bd403b8022134c1ff8091162a02542c584010ade17c4280817508d20d941958049026a0cf40724025853e18f2008c15d0b160ffc008806d16361174012809b152e00ce5b985f4804b10040ba83ff00222c6c22e853f02ba0d5461080250aaa138426c8033041606344f1882f038e00ec5eb8b7880770a0c2f882af073d00ce01283ff00222c6c22e803305222f5c0c6882b0f8608143fe4033804a13641ff8011163614fc1a6810d00660e641f3808880670f94044402587fe004429f835b16360d3403680330bea16fc2908024806700cc1ff8011163614fc1ad834d00da162c2de82830be202fc012852506f20df401d403387fe004458d83550a7e0d34166835b00da00bc012837d02ba00ca024c3df0c6500ee15789fe806700bc591858b036e0f7c0418b4103da0122012c03300990046200817507fe0094008803b09a211cc2aa8b7d009e082c04683a3003a1174119855080770044012815d080205d42c583ff00d20a0c01d80c108ba0e8a034c0110b1600942fa810300d2066c06e406988be2694060403b8186173c1418a9301820ecc1968225179a0d9a008c15d0b160ffc00884d10a9e15542a98b7d009e02341d18069011e0f943334011804a0ffc06383a9074601a422e803b0bea2f5c0818463002100ee2c580bf007606da063c0c70bea135c5eb80f9020f0044081c3df01ed03e623181670199031e20081750b16173c02f80bf036e29cc31b836702fa040c50140bf8b160f7c13a405f8b1600ee1ed8274804b057420081750b160ffc017803b017e0ea41d1801d00d2117455a80c1166e286412b82d716e62d742fa8a03050a031c26c800114021ba435f805f004a0f143d940c788ba030412b8b730bea173c12d8b3702ba162c31489e714520c140d340bf807600bc0ae858b02fe18a40638167006e117405f40c782fe00ec0ae858b018e0a34186814d04b603e2063c17f007600bc0ae858b0b9e041c22e832901820d9c12b8305018e069a083c5cf02fe00ec0ae840102ea162c58881970336030459b814d050a285c08381ef06cd065e2f885cf02ba00bc2c5817f0c5202c4136844b07b611a40a68427177602f41b38b7b17ee14240cb87170dfe12bc4e386e8832f1c5c37a86ff0e2216041b5403b805e00ec2fa8291051a065c2bb83a2832f05640bf850501d60dd40b340eb8bea302c066c3e50bda12ca01dc02f0b9e03ac539816700d20e04413817f00760c14066828881d717c42e7802f02ba162c0ce83a3033e03ac047c4df09b2))) (q (q (ReplayFast.packedGroup 6 0x662cb831714f20bb400c404b8b2e012a023cc23008d017e0908b0880bb17c4191405b8a3a23ca024c54d0b1208f420e837a80730eb42b68038808b0a641df85e08087000416781a4807f05242d9403b8a8615242d9403983ce09bc0f440338bfa1052017c2730dfd00ae000834706821e4a012c00106060be4428401b948a2f9a00cc11f002900461568b28801f0a54126400b8022002c23a8001059e003c00c80f50bf21744045805500020b3c045847308ea035c0c9886280330044005800f07fe006c0128055015e0774239847513a20f342d785d1003219ec021401988ea11dc17983c100020b3c532885b10ae20a43c9884d02720d1c00c402580020b3c26f84d10ba20d7a00dc00b08e6004423a83ff13a2003c00082cf0ce6137c2fa801b00aa11245f0838b10c6215c3cb866d06861c1a00dc001059e137c26881a506be129c038400f801600440078025015e17c400d4025802201bc18c800b16c2003c2318a5316e6000416786730aaa13442fc840106160094034808d030e01cc013c20b0521009618687af028d003e008831916c2002c0378001059e19cc26c84df09c2155426885f5015e01fc35a81dd027a17440468195105e082c34381ca8017002c0128011001e17c45b982ad0065003e2fb800b0076117400880250b7a0ffc2c584010ade003c1ed83e513ce00b4013802b0a4a12cc03385cf00c100ae2de81dd0312076c259400f801e00942b7858b001616f402f8011005614940b6803f005e019c0da81b900b608d42e78bf100920e141fb8557076e03b2017c52502c60e542ab83350c6500ae008800f00aa162c01285bd008a002c01d845d00be18fc0ee82870b5e014c08d400f8076003a005c02500160f8c015845f07b617c42f680388057017400583e307ca0f6c01285bd00be00440178189030e0604031815d0bee16ac2d789e707fe100450182df0216009c0ed83c10056175a031c36506c205742fb85ab05860c545e6402f802200942de805d00160f8c25a801b07fe07742b789e707b600bc013806303f20592013c275004d018e0a6816480bb00942de800b0baa00441f2802f0836106402e828502ee01f425981bd055d01760ee848d012a12ca017c4690017004401d800b006617dc2c885230bde0574031805c801700942f8858b004a16f420080450ade0ffc01d801100be003c0ba800b0302093c16f802f076610ac60782110afd00be1e08451133626641e288d48017100401280110076162c2de800f02ea173c2b783ff005e0a0c032814116aa0834112857f07be0edc53f8aa5001603140364065804a00bc2c585bd008a0912017c401004a004401d858b0b7a003c0ba856f07fe00bc087864b14fe2792017c0250b16017c008803b0b7a011400780550512050c2d784510235003e20083ff004a017c008850102ea003c0c38181049e00ba007c401004a05d4280858b07fe16f402f801100ea280c0a08183001e024403280fd10760bba032c05f0022009420081750b7a0ffc28080751406060c58a80650512057c09d82a70c8101d601782630b3600345bd8c2480cb18fc0ee824f030e00ba01dc5d1004900ce5628c050819009e1298027051100be0328364804b0094019802500be00442fa85eb00ea17d42c885ed02ba00ec1c883dd005d01d634b81bb139900ee29c85f50bd616fc041402f805e1824146402580be004401283b300ea06240c0818702ba17d42fc84b7090e164422f86c5078e00ec549844908422dec1b1407d837e26ba03ac01105220a3c00d858b05f900962fa855f0bf2164401283e50c9900962fa859102ba2f5c222801100ba17bc29189af004a15ea02ec07d152e17b402e806c803712d400d8a410819019619583ca80bf004418c8b61163e0ca403a8501010e2dcc03f808f0b7a01941be89e702ee139c12c828900be17da032c01106322d8458f832900ca01d4280808716e601fc2de82150616050450185d10bee162c0be8367030e166c1bc8092810f16f40438095836606f4273407f896a0f5c562407580220c645b0803300220c6458f8b61065217d42f3846300ea0774555828e80cb004418c8b1f16c20ca403783df07d20f9405483e714a60c2c0a0807f0b7a01945b9808f0ab207cc13a80450ba2117401680530dea0ff4223409383ba1234321408f8ade1032032c065010f07741428075055d01fe03f8011063200cc5b0407f87ce0f940088319163e2d84194806503ba17d403ac5bf0bd605da032c1bb0c85009e08582ae8023004403285430aaa154c26c854916fa174409385f50abe009c222845f078e13cc03a84490f5e039c0d240278022049c20083ff0ba217d4032854308ea13442a484d90aa6138421a826d07362c7403f8bc1088a11242f78075061a066407f8027074209241e9847308ea1c5427585c90d9619dc2b5852880ff00442e885f500ca137c038c171088901b625683a701aa1812034c3c70889019603281270021006630180190c1a18bc15f82d305d101962d480110ba2162c22484450b820ecc03284d708be01d40a68629051a089409280bc80cb26f40084063876617dc0ae82410c16092a02ec5910b7e087a01cc15d0bf200b42e78038802300441914039803616fc29785e9007212ca029c0630e2d0136276836c80970a9c0d84043814e0582020c5930321) (ReplayFast.packedGroup 6 0x17c42e68717053e002c02785790dae199433b870b00a601e436986450a1a173c13680b100e61bfc142800100761b8428e801d8dd2176c2b5814f003901e638b870b0b060a7c00585790da619142db850d04da11ac5f2842b01620eac03986ff05060a1412b86f516da1b8441e88d30ada07542a081ff015501ce5638a8f0dea0a1c370405389b60ccc19687090e0a0f0427689a302de115424e82e113a61c42027c50d0766019c24181e504da10c44fc80b1008a1bfa005c45908b61c2c22e8708800f0c8c03c870d0ade17c438b8053053e14342bc86d70daa19dc33a800704da0a9437f82850dc2075404e80ab093a08fc0058ac3008610ec233870b03ba0eac1fc82fb121d001e0298717053e15e43698a210dae19dc31c850d0e1a013c19d850100e608b41fe80b5016610d44dc83af0e12103c19484cb097e0c9c51e86e903a6120433581ad093a30cc088805b0cd21c440898006809f014c38b829f0e1a013c38240798e1a02c419185f10e2e014c14f85790da6288403c807308261c12039c50100e608b203cc29f0af21b5c33b850d0ade03042de826d050a2a5c12d86e103aa0274055849d0b1a08fc00580250b66306c11b4005800a010a03bc5ed122501d62be85c680e710d420840718a460aac26285f8802f143414c80170bb5018e4db806280bf0ab402f402d805a174c5e0400b801613d2037c27305421682016c41b005a161c2c5846680db0a54068800e802f013400b40678b1600c2032c3a5016e0a5c0c284a0806f1b842a686f4803b13bc0ea86350cee00da00bc50d09de09c40a8801d03aa2a3c16c82bd0a5a04c4183801680c313dc2e3403785b203bc01b40558b1a14e401f8b28809f1a6c2fe86d90af10036549800c8003000403340438002178a016c001005900fe0008b66807700041824035800201ea018c0010afd00ae0008a22805300041cb402780021252012c0010c5100860008b22803f000407b40138002139a006c00d00260cdc35c401b8a32006a002c54b0009000e2888002803b09c40b94005877600c2001c29513ed0006191801f000a155400e80270436000c01080ad02820c2c239847915c21344012822d0b562c0400082cf14ca137c268836714720e2c431882b10ae1e5c3f581390686005a013c061004100960018021000a007c00e80ad0aaa11cc23c8ad704362b840a08671061601b2010c005003e007425587b6803f00740028bb6803b000c005801d0b5e007c052868c803f007400f80030016000416784df09a200840278b51030e2c640f14021803e11d423b80030016140c00e85af0b562ef401286c71632009c33980550041009e05781e2804315541058001051a0a4405c816917ae215c3cb8133174d0076001800b003a0c645938026803b007400f8003001616bc01380ad16fe2de400082cf01161b1c01080af00e600ac239847507a9009e00185af003e2de400083c50df5008600485f4803f000c0058009137900762d58002800b16bc001c0050006021c01d8001059e137c2688b0100422da403c836300850016043803b0aaa001410e8ade800b000c043803b093a0014136803b093a0004167855509a211d4048839b00f20c6c00e814b011a307438886f5015e142c32a8714800b155423985d117821c3c222871505ba01ba001c087007600d40018bb700020b3c01484d1006a021c01d8079003a0c6c0468021007e01cc043803b005200d403c803f027e000c51c854909b2154c2708027010617c410481c7003e001404783ef07a100fe51c80af17ae01945878076806b0244014c075005200d40438555007601e40a2821b027e272c57a4035810e00ec01a803f0cfe01b60578001059e137c268853a807f021c01a802900ea1554239847915c2086c4e5868c806b00a40438bb68053021c03a85d1006a154c5878029003e022201ac5d1006a00fc22440358ba2000416784df09a214ec04380750ba201c401d8435093a000423987150e1e125c23e86e10e2a13dc23a871104da1384367803500da17b438b4071810e01d401d80df00fe01c427084d100fa0662030c5430a92153c030407d82d2021c2e880750076037c1368435093a11cc38a870f09e2158c24b860305ce01f40fe812d01e61bfc07180e1052e0f2203ec4730e1e1c542b184f108ea1c444e5826d0aaa0224367828d17662b0438b4075886a01d40438bb7010e00ec33f8087007607342aa821d170a1ec424e80af08e611d43a387490e9615a42e24075810e00ec27084d10ba201d403c800300fa05140cc8027810e009c01d40758ba2000416784df09a214ec2aa85430aa6152404385d1088a169403a85f4810f20d4043408381060002048c001059e022c021c00108e6046201fc5490a8600fc02140878b5a000423984750ad6021a047c00110be0f0c3e240878d662182041c81907861eca038c0710d3e04bc3f9407f80020bfc180885280df01bc146401f8076007c03c407780ee1faa03ec3590b4501d627085550bda09ac07440718d3e203a037c4df08f211dc05d8bf480db152426c84df0aa611d423b8b0f07e62e841c78af700d9009e2aa847308f2167c013406b88ea17041998ad280d3002c00440678b860972032c0010f860f0c42e403f830e1a2c01f806a80c711d405040618a26026456b846d012d006e151801b0499)) (q (ReplayFast.packedGroup 5 0xac2b080810096044438880150e26156c613868500c10056040811d0ac2148c2c982a71586100c0af81f30b860a4429c801f0022009c01280851432005425a803c803307cc2e1800102b200cc38b8593055209ac00c86e90a4602042fc811d00360bbc50b844280370004019871700321ba4038804b0e22142c04081110a4600ac54286f516161b2c33b869914be159c59e80690b8613ac387856b044610dc597852b0926124416781cd05c21c2c53783b90c5600841e08445026d006601580330e2e2a1437a8b0b0d9619dc31c8a5f03e60564154826b167a01a42c98001165a074c24e85f900761c3c2b5851b13a6045c00c849902220a6c36681ab047e01642a280410e1200b41f680a5003a006c237403b96161b2c33b8b2d093a170c1778545047e304a01cc0010676112401580510e120ec419d83a30b6a0c8428784ed09d210f413488550d96198433b84cd045e0d2c294852d02d60b3c24e87130e1e13fc37040378ac21ba201acb0b0d8626ac286829f080e172c38587090a1a0a7c2f0844b144e018c38840338bb200c600085f48057000438a401d8a4200aa009c15b066a004a00dc43514960e2a00cc0ef044604546084017965627d2007c53903d600c2005c1d3001500161948004801709cc27585bb0a22054c14a800b0b8e14c429a806d001e015c3238677099a19ac18f8a0c8017054c28885bb0d961b0c31c8677074a2fa4335853d00ae0e6c61640078a0a055c00940058a0a004a001c32504e602dc03282970d8613042d086490a6600ca000c0070646000c37f8005000e000c37f8001001628ac02e87170646143414f80170e16172c36b86770ade094438284ed0dd210942408709093a010c29b83bb143a006420f8b5f0ad5000e02e8717000e0c8c286829f002e1c2c2e586d70cee18e43698583000215bc128870509da013437080390dea006c37484250902000c384849d02222a8402d856a8037017438b80170e16160c00383230a1a0a7c2e586d3000215bc1288705009a1b8401c86f508b21b5c332867700a6055402483d705ee123a00bc007064615bc03380350016079402e87170a1a0e2400b86e903a601b406c801a802f000400580070646017438b81f70ade0944382804d0dc207d450f838903ca143414f83d7047a1c241e0871108b60c842c0804501960dc2005c1f30dfd00062e685d1000e0c8c2f88717053e002c2bc86d70da61b6c31a86770c8a17fc027870b0b06000437f8017007200da000c0010ba2001c19185f10b9a1c5c14f800b009e15e436b86650cee1c2c02980790a1a173c13682850d4200ec370806b003900062e880070646) (q (ReplayFast.packedGroup 4 0xe00a802f00550006001801500020a3c13680310012006437f802b0646250424e8005067e1ba2002c5bf055a004402f8055014a008c5b140038002005400183d90dc21c2c01880190a721bfc0ea8297000a1c2422b80070bda005c2fc40078b7e253c4c684b503ba06ec2f3803f1105001600a86ff006200ac2908005001600da002c0150dfe0a5c000800307b200c423083fd018201da001c031002a1bfc0158003003600140608007005e0a5c03b40078e160014386844f002a0304001801b005600bc48b4005803214e40188003002a118400680050e0a1484000802b11ea2f6c22480470e1e0b44017898e800b0ccc23085210b7e1414002800700261a0c19186b90b0e009200dc0310a4216fc00a800101620ff42308573169200341dd84490d060012001c70b00721c2438284570a1e00c400a86ff005600bc001870d00521ba4037805903a614d40364019802a1bfc00c86e90dea079c0158567099213ac14a80748033006437080150002132437a86ff0056006c32886c3074a0a5c56380b107fa00a4382803908c211245a4401b80561bd401a87168033005437f86f503ce00ac13f86c3074a084a00ac3230062006437080150dd2074400082a903ba09f414d894700d20a444a08b09093a1aea00ac031080609b400c86e10002) (ReplayFast.packedGroup 1 0x56000c00086c30aca1682000c0310002164400c80150dfe00ac00784390e19))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18196 : (runProg 6 (evenMask 217) (s18196,get4 s18196 0) p18196).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h16 h32 h64 h78 h79 h91 h96 h106 h112 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u12 := (R u32 (R u16 (R u15 Z764 15) 16) 32)
  have u8 := (R u32 (R u16 (R u15 Z766 15) 16) 32)
  have u48 := (R u32 (R u16 (R u15 Z768 15) 16) 32)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4021 u14 14) u48 48) u78 78) u112 112)
  have u66 := (R (R (R (R Z4022 u14 14) u48 48) u78 78) u112 112)
  have u3 := (R (R (R (R Z4023 u14 14) u48 48) u78 78) u112 112)
  have u67 := (R (R (R (R Z4024 u14 14) u48 48) u78 78) u112 112)
  have u42 := (R (R (R (R (R Z4861 u14 14) u48 48) u78 78) u106 106) u112 112)
  have u56 := (R (R (R (R (R Z4885 u14 14) u48 48) u78 78) u112 112) u120 120)
  have good : Claims4 f s18196 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z6402,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1299,Z2278,Z3341⟩,⟨⟨(R u65 Z424 65),Z6906,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1531,Z2582,Z3739⟩,⟨⟨Z903,Z7280,Z903,Z903⟩,(R u4 Z1833 4),(R u117 Z2787 117),(R (R Z4821 u14 14) u78 78)⟩,⟨⟨Z1113,Z7727,Z1113,Z1113⟩,Z2013,(R u57 Z3010 57),(R (R Z5822 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6494,(R u68 Z171 68),(R u68 Z171 68)⟩,Z1339,Z2330,Z3424⟩,⟨⟨(R u91 Z535 91),Z6976,(R u91 Z535 91),(R u91 Z535 91)⟩,(R u15 Z1567 15),Z2668,Z3806⟩,⟨⟨(R u91 Z961 91),Z7395,(R u91 Z961 91),(R u91 Z961 91)⟩,(R u53 Z1874 53),(R u117 Z2846 117),(R (R Z5081 u48 48) u112 112)⟩,⟨Z1129,Z2060,(R Z3074 u64 64),Z6050⟩⟩,⟨⟨⟨Z225,Z6602,Z225,Z225⟩,(R u32 Z1407 32),(R (R Z2395 u106 106) u112 112),Z3585⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z7107,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,(R u65 Z1689 65),(R u53 Z2725 53),Z3868⟩,⟨⟨(R u68 Z1008 68),Z7639,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z1935,(R u57 Z2929 57),Z5371⟩,⟨Z1169,(R u42 Z2149 42),(R u121 (R u117 Z3148 117) 121),Z6150⟩⟩,⟨⟨⟨(R (R Z332 u67 67) u79 79),Z6682,(R (R Z332 u67 67) u79 79),(R (R Z332 u67 67) u79 79)⟩,Z1487,Z2441,Z3675⟩,⟨⟨(R u1 Z817 1),Z7184,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1765,(R u117 Z2748 117),(R (R (R (R Z4761 u14 14) u48 48) u78 78) u112 112)⟩,⟨⟨(R u117 Z1065 117),Z7673,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z1972,(R u57 Z2950 57),(R (R Z5567 u48 48) u112 112)⟩,⟨(R (R Z1233 u96 96) u120 120),Z2220,(R Z3235 u64 64),Z6254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6418,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1310,(R Z2292 u106 106),Z3355⟩,⟨⟨(R u65 Z431 65),Z6911,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1547 u78 78) u96 96),Z2610,Z3775⟩,⟨⟨(R Z913 u66 66),Z7333,(R Z913 u66 66),(R Z913 u66 66)⟩,(R u4 Z1838 4),Z2806,(R (R (R (R Z4852 u14 14) u48 48) u78 78) u112 112)⟩,⟨⟨Z1117,Z7736,Z1117,Z1117⟩,Z2021,(R u121 Z3027 121),Z5978⟩⟩,⟨⟨⟨Z175,Z6510,Z175,Z175⟩,(R u91 Z1373 91),Z2339,Z3495⟩,⟨⟨(R u68 Z581 68),Z6989,(R u68 Z581 68),(R u68 Z581 68)⟩,(R u91 Z1592 91),(R u56 Z2678 56),Z3828⟩,⟨⟨(R u4 Z976 4),Z7525,(R u4 Z976 4),(R u4 Z976 4)⟩,(R u117 Z1900 117),(R (R u56 Z2880 56) u64 64),(R (R Z5158 u48 48) u112 112)⟩,⟨Z1146,(R (R Z2082 u112 112) u120 120),(R u128 Z3090 128),Z6082⟩⟩,⟨⟨⟨Z264,Z6618,Z264,Z264⟩,(R Z1446 u96 96),(R (R (R Z2400 u78 78) u106 106) u112 112),Z3595⟩,⟨⟨(R u16 (R u15 Z706 15) 16),Z7122,(R u16 (R u15 Z706 15) 16),(R u16 (R u15 Z706 15) 16)⟩,(R u65 Z1700 65),(R u53 Z2732 53),Z3876⟩,⟨⟨(R u68 Z1015 68),Z7646,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z1945,(R u121 Z2936 121),(R (R Z5398 u48 48) u112 112)⟩,⟨Z1179,(R u42 Z2159 42),(R Z3182 u64 64),Z6170⟩⟩,⟨⟨⟨(R u68 Z367 68),Z6755,(R u68 Z367 68),(R u68 Z367 68)⟩,Z1498,(R (R Z2451 u79 79) u112 112),Z3691⟩,⟨⟨(R u65 Z849 65),Z7232,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1789 u3 3),(R u56 (R u53 Z2754 53) 56),(R (R (R (R Z4777 u14 14) u48 48) u78 78) u112 112)⟩,⟨⟨Z1076,Z7679,Z1076,Z1076⟩,Z1976,(R u57 (R u42 Z2954 42) 57),(R (R Z5673 u48 48) u112 112)⟩,⟨(R u57 Z1253 57),Z2225,(R u128 Z3245 128),Z6274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6453,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1326,Z2318,Z3375⟩,⟨⟨(R (R Z487 u66 66) u78 78),Z6923,(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,(R (R Z1552 u78 78) u96 96),Z2635,Z3782⟩,⟨⟨Z917,Z7350,Z917,Z917⟩,(R u68 Z1854 68),(R u56 (R u53 Z2810 53) 56),(R (R (R (R Z4884 u14 14) u48 48) u78 78) u112 112)⟩,⟨⟨Z1121,Z7755,Z1121,Z1121⟩,Z2025,(R u121 Z3037 121),Z6002⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6538,(R u65 Z206 65),(R u65 Z206 65)⟩,(R u91 Z1384 91),Z2346,Z3527⟩,⟨⟨Z599,Z7005,Z599,Z599⟩,(R u32 (R u16 Z1609 16) 32),Z2701,Z3837⟩,⟨⟨(R u4 Z984 4),Z7554,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u117 Z1909 117),(R u57 Z2916 57),(R (R Z5261 u48 48) u112 112)⟩,⟨Z1154,(R u57 Z2095 57),Z3098,Z6118⟩⟩,⟨⟨⟨(R Z277 u66 66),Z6646,(R Z277 u66 66),(R Z277 u66 66)⟩,Z1471,(R u15 Z2416 15),Z3615⟩,⟨⟨(R u16 (R u15 Z710 15) 16),Z7141,(R u16 (R u15 Z710 15) 16),(R u16 (R u15 Z710 15) 16)⟩,(R u42 Z1729 42),(R u117 Z2738 117),Z3881⟩,⟨⟨(R u53 Z1032 53),Z7652,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z1959,(R u121 Z2940 121),(R (R Z5525 u48 48) u112 112)⟩,⟨(R u56 Z1186 56),Z2198,(R u128 Z3200 128),Z6210⟩⟩,⟨⟨⟨(R Z384 u80 80),Z6831,(R Z384 u80 80),(R Z384 u80 80)⟩,(R u32 Z1502 32),(R u57 (R u53 Z2518 53) 57),Z3713⟩,⟨⟨Z882,Z7245,Z882,Z882⟩,(R Z1813 u67 67),(R u53 Z2758 53),(R (R Z4790 u14 14) u78 78)⟩,⟨⟨Z1098,Z7695,Z1098,Z1098⟩,Z2001,(R u121 Z2974 121),(R (R Z5692 u48 48) u112 112)⟩,⟨(R u121 Z1271 121),Z2237,(R u128 Z3291 128),Z6354⟩⟩⟩,⟨⟨⟨⟨(R (R (R u4 (R (R Z158 u2 2) u3 3) 4) u8 8) u12 12),Z6474,(R (R (R u4 (R (R Z158 u2 2) u3 3) 4) u8 8) u12 12),(R (R (R u4 (R (R Z158 u2 2) u3 3) 4) u8 8) u12 12)⟩,Z1335,Z2323,Z3413⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),Z6929,(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,(R u32 Z1557 32),Z2661,Z3789⟩,⟨⟨(R (R Z941 u3 3) u27 27),Z7384,(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,(R u68 Z1862 68),(R u53 Z2821 53),(R (R Z4889 u14 14) u78 78)⟩,⟨⟨Z1125,Z7805,Z1125,Z1125⟩,Z2029,(R u121 (R u91 Z3041 91) 121),Z6022⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6570,(R u65 Z213 65),(R u65 Z213 65)⟩,(R u91 Z1391 91),(R u42 Z2354 42),Z3540⟩,⟨⟨Z644,Z7037,Z644,Z644⟩,(R u32 (R u16 Z1620 16) 32),Z2716,Z3860⟩,⟨⟨(R u4 Z990 4),Z7601,(R u4 Z990 4),(R u4 Z990 4)⟩,(R u117 Z1917 117),(R u57 Z2921 57),(R (R Z5333 u48 48) u112 112)⟩,⟨Z1161,(R u121 Z2126 121),(R u57 (R u53 Z3122 53) 57),Z6134⟩⟩,⟨⟨⟨(R u15 Z301 15),Z6662,(R u15 Z301 15),(R u15 Z301 15)⟩,Z1478,(R u15 Z2420 15),Z3620⟩,⟨⟨(R u16 (R u15 Z714 15) 16),Z7176,(R u16 (R u15 Z714 15) 16),(R u16 (R u15 Z714 15) 16)⟩,(R Z1761 u66 66),(R u117 Z2742 117),Z3885⟩,⟨⟨(R u117 Z1058 117),Z7657,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z1965,(R u121 Z2945 121),Z5557⟩,⟨Z1211,Z2213,Z3211,Z6238⟩⟩,⟨⟨⟨(R u65 Z415 65),Z6885,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u32 Z1511 32),(R u121 (R u117 Z2551 117) 121),Z3733⟩,⟨⟨Z895,Z7259,Z895,Z895⟩,(R u4 Z1822 4),(R u53 Z2763 53),(R (R Z4794 u14 14) u78 78)⟩,⟨⟨Z1105,Z7703,Z1105,Z1105⟩,Z2009,(R u121 Z2981 121),(R (R Z5737 u48 48) u112 112)⟩,⟨(R u121 Z1279 121),Z2242,(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),Z6370⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z6406,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1300,(R (R Z2289 u106 106) u112 112),Z3351⟩,⟨⟨(R u65 Z427 65),Z6907,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1533,Z2585,Z3741⟩,⟨⟨Z905,Z7287,Z905,Z905⟩,(R u4 Z1834 4),(R u117 Z2788 117),(R (R Z4841 u14 14) u78 78)⟩,⟨⟨Z1114,Z7728,Z1114,Z1114⟩,Z2014,(R u57 Z3011 57),(R (R Z5842 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6498,(R u68 Z172 68),(R u68 Z172 68)⟩,Z1340,Z2332,Z3488⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z6977,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,Z1568,(R u56 Z2671 56),Z3823⟩,⟨⟨(R Z966 u67 67),Z7502,(R Z966 u67 67),(R Z966 u67 67)⟩,(R u53 Z1879 53),(R u117 Z2847 117),(R (R Z5108 u48 48) u112 112)⟩,⟨Z1134,(R (R Z2077 u112 112) u120 120),(R Z3075 u64 64),Z6062⟩⟩,⟨⟨⟨(R (R (R Z249 u2 2) u8 8) u14 14),Z6606,(R (R (R Z249 u2 2) u8 8) u14 14),(R (R (R Z249 u2 2) u8 8) u14 14)⟩,(R (R Z1418 u12 12) u27 27),(R (R (R Z2396 u78 78) u106 106) u112 112),Z3589⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z7108,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,(R u65 Z1692 65),(R u53 Z2726 53),Z3873⟩,⟨⟨(R u68 Z1010 68),Z7640,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z1937,(R u121 Z2932 121),Z5388⟩,⟨Z1172,(R u42 Z2151 42),(R u121 (R u117 Z3149 117) 121),Z6154⟩⟩,⟨⟨⟨(R (R Z333 u67 67) u79 79),Z6694,(R (R Z333 u67 67) u79 79),(R (R Z333 u67 67) u79 79)⟩,Z1495,Z2444,Z3683⟩,⟨⟨(R u1 Z819 1),Z7185,(R u1 Z819 1),(R u1 Z819 1)⟩,Z1773,(R u117 Z2749 117),(R (R Z4762 u14 14) u78 78)⟩,⟨⟨(R u117 Z1067 117),Z7674,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z1973,(R u57 Z2951 57),(R (R Z5570 u48 48) u112 112)⟩,⟨(R (R Z1234 u96 96) u120 120),Z2221,Z3237,Z6262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6434,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1311,(R Z2293 u112 112),Z3357⟩,⟨⟨Z436,Z6913,Z436,Z436⟩,(R Z1548 u96 96),Z2611,Z3776⟩,⟨⟨(R Z914 u66 66),Z7334,(R Z914 u66 66),(R Z914 u66 66)⟩,(R u68 Z1848 68),(R u56 (R u53 Z2807 53) 56),(R (R (R (R Z4869 u14 14) u48 48) u78 78) u112 112)⟩,⟨⟨Z1118,Z7737,Z1118,Z1118⟩,Z2022,(R u121 Z3028 121),Z5982⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6518,(R u1 Z176 1),(R u1 Z176 1)⟩,(R u91 Z1374 91),Z2342,Z3498⟩,⟨⟨(R u68 Z586 68),Z6997,(R u68 Z586 68),(R u68 Z586 68)⟩,Z1594,Z2680,Z3829⟩,⟨⟨(R u4 Z978 4),Z7527,(R u4 Z978 4),(R u4 Z978 4)⟩,(R u117 Z1903 117),(R (R u56 Z2881 56) u64 64),(R (R Z5201 u48 48) u112 112)⟩,⟨Z1150,Z2083,(R u128 Z3095 128),Z6094⟩⟩,⟨⟨⟨Z270,Z6622,Z270,Z270⟩,Z1447,Z2401,Z3596⟩,⟨⟨(R u16 (R u15 Z707 15) 16),Z7126,(R u16 (R u15 Z707 15) 16),(R u16 (R u15 Z707 15) 16)⟩,(R u65 Z1703 65),(R u53 Z2735 53),Z3877⟩,⟨⟨(R u68 Z1016 68),Z7647,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z1948,(R u121 Z2937 121),(R (R Z5401 u48 48) u112 112)⟩,⟨Z1181,(R u42 Z2160 42),Z3183,Z6178⟩⟩,⟨⟨⟨(R u68 Z372 68),Z6803,(R u68 Z372 68),(R u68 Z372 68)⟩,Z1499,(R (R Z2452 u79 79) u112 112),Z3696⟩,⟨⟨(R u65 Z851 65),Z7234,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1802,(R u56 (R u53 Z2755 53) 56),(R (R Z4785 u14 14) u78 78)⟩,⟨⟨Z1079,Z7682,Z1079,Z1079⟩,Z1977,(R u57 Z2955 57),(R (R Z5687 u48 48) u112 112)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2228,(R u128 Z3246 128),Z6278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6454,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1328,Z2320,Z3376⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),Z6924,(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,Z1553,Z2636,Z3784⟩,⟨⟨Z930,Z7353,Z930,Z930⟩,(R u68 Z1857 68),(R u53 Z2817 53),(R (R (R (R Z4886 u14 14) u48 48) u78 78) u112 112)⟩,⟨⟨Z1122,Z7764,Z1122,Z1122⟩,Z2026,(R u121 (R u91 Z3038 91) 121),Z6006⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6542,(R u65 Z207 65),(R u65 Z207 65)⟩,(R u91 Z1388 91),Z2347,Z3528⟩,⟨⟨(R u15 Z612 15),Z7023,(R u15 Z612 15),(R u15 Z612 15)⟩,(R u32 (R u16 Z1612 16) 32),(R Z2713 u120 120),Z3854⟩,⟨⟨(R u4 Z986 4),Z7561,(R u4 Z986 4),(R u4 Z986 4)⟩,(R u117 Z1911 117),(R u57 Z2917 57),Z5263⟩,⟨Z1157,(R u121 Z2121 121),Z3102,Z6122⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z6654,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,Z1474,(R u15 Z2417 15),Z3616⟩,⟨⟨(R u16 (R u15 Z711 15) 16),Z7142,(R u16 (R u15 Z711 15) 16),(R u16 (R u15 Z711 15) 16)⟩,(R Z1735 u2 2),(R u117 Z2739 117),Z3882⟩,⟨⟨(R u53 Z1038 53),Z7654,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z1961,(R u121 Z2942 121),(R (R Z5535 u48 48) u112 112)⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2207,Z3203,Z6214⟩⟩,⟨⟨⟨Z387,Z6836,Z387,Z387⟩,(R u32 Z1504 32),(R u121 (R u117 Z2538 117) 121),Z3716⟩,⟨⟨(R Z885 u2 2),Z7253,(R Z885 u2 2),(R Z885 u2 2)⟩,(R Z1814 u67 67),(R u53 Z2760 53),(R (R Z4791 u14 14) u78 78)⟩,⟨⟨Z1100,Z7699,Z1100,Z1100⟩,Z2005,(R u121 Z2976 121),(R (R Z5718 u48 48) u112 112)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2238,(R u128 (R (R Z3313 u96 96) u112 112) 128),Z6358⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),Z6478,(R u68 Z168 68),(R u68 Z168 68)⟩,Z1336,Z2325,Z3417⟩,⟨⟨Z493,Z6930,Z493,Z493⟩,(R u32 (R u15 Z1561 15) 32),Z2665,Z3800⟩,⟨⟨(R (R Z942 u3 3) u27 27),Z7385,(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,(R u68 Z1863 68),(R u117 Z2843 117),(R (R Z4891 u14 14) u78 78)⟩,⟨⟨Z1126,Z7837,Z1126,Z1126⟩,Z2030,Z3052,Z6030⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6582,(R u65 Z214 65),(R u65 Z214 65)⟩,(R u91 Z1392 91),Z2356,Z3566⟩,⟨⟨Z645,Z7047,Z645,Z645⟩,(R u32 (R u16 Z1623 16) 32),(R Z2717 u120 120),Z3861⟩,⟨⟨(R u68 Z999 68),Z7633,(R u68 Z999 68),(R u68 Z999 68)⟩,Z1924,(R u57 Z2922 57),Z5334⟩,⟨Z1163,(R u121 Z2128 121),(R u57 (R u53 Z3123 53) 57),Z6138⟩⟩,⟨⟨⟨Z323,Z6666,Z323,Z323⟩,Z1479,(R u15 Z2421 15),Z3633⟩,⟨⟨(R u16 (R u15 Z715 15) 16),Z7179,(R u16 (R u15 Z715 15) 16),(R u16 (R u15 Z715 15) 16)⟩,(R (R Z1762 u66 66) u106 106),(R u117 Z2744 117),Z3886⟩,⟨⟨(R u117 Z1059 117),Z7658,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z1966,(R u57 Z2947 57),(R (R Z5559 u48 48) u112 112)⟩,⟨(R Z1229 u96 96),Z2216,(R Z3232 u64 64),Z6242⟩⟩,⟨⟨⟨(R u65 Z418 65),Z6895,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u32 Z1513 32),Z2576,Z3735⟩,⟨⟨Z897,Z7263,Z897,Z897⟩,(R u4 Z1825 4),(R u117 Z2784 117),(R (R Z4797 u14 14) u78 78)⟩,⟨⟨Z1107,Z7706,Z1107,Z1107⟩,Z2010,(R u57 Z3000 57),(R (R Z5789 u48 48) u112 112)⟩,⟨(R u121 Z1280 121),(R u42 Z2245 42),Z3321,Z6382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6410,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1302,(R (R Z2290 u106 106) u112 112),Z3352⟩,⟨⟨(R u65 Z428 65),Z6908,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1535,Z2607,Z3756⟩,⟨⟨Z908,Z7290,Z908,Z908⟩,(R u4 Z1836 4),(R u117 Z2789 117),(R (R (R (R Z4842 u14 14) u48 48) u78 78) u112 112)⟩,⟨⟨Z1115,Z7730,Z1115,Z1115⟩,Z2016,(R u57 Z3013 57),(R (R Z5845 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6502,(R u68 Z173 68),(R u68 Z173 68)⟩,(R u91 Z1368 91),Z2334,Z3489⟩,⟨⟨(R u68 Z574 68),Z6978,(R u68 Z574 68),(R u68 Z574 68)⟩,(R u15 Z1569 15),(R u56 Z2672 56),Z3826⟩,⟨⟨Z970,Z7516,Z970,Z970⟩,(R u53 Z1885 53),(R u117 Z2848 117),(R (R Z5131 u48 48) u112 112)⟩,⟨Z1135,(R (R Z2080 u112 112) u120 120),(R Z3078 u64 64),Z6070⟩⟩,⟨⟨⟨(R (R (R Z250 u2 2) u8 8) u14 14),Z6610,(R (R (R Z250 u2 2) u8 8) u14 14),(R (R (R Z250 u2 2) u8 8) u14 14)⟩,(R u91 Z1424 91),(R (R (R Z2397 u78 78) u106 106) u112 112),Z3591⟩,⟨⟨(R Z650 u78 78),Z7109,(R Z650 u78 78),(R Z650 u78 78)⟩,(R u65 Z1694 65),(R u53 Z2728 53),Z3874⟩,⟨⟨(R u68 Z1012 68),Z7641,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z1939,(R u121 Z2933 121),Z5395⟩,⟨Z1177,(R u42 Z2154 42),(R Z3179 u64 64),Z6158⟩⟩,⟨⟨⟨(R u68 Z361 68),Z6702,(R u68 Z361 68),(R u68 Z361 68)⟩,Z1496,(R (R Z2449 u79 79) u112 112),Z3684⟩,⟨⟨(R u65 Z840 65),Z7186,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1782,(R u117 Z2751 117),(R (R Z4763 u14 14) u78 78)⟩,⟨⟨(R u117 Z1069 117),Z7675,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z1974,(R u57 (R u42 Z2952 42) 57),(R (R Z5571 u48 48) u112 112)⟩,⟨Z1235,Z2222,(R u128 Z3243 128),Z6266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6442,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1319,(R (R Z2294 u106 106) u112 112),Z3359⟩,⟨⟨Z440,Z6914,Z440,Z440⟩,(R (R Z1549 u78 78) u96 96),Z2623,Z3778⟩,⟨⟨(R Z915 u66 66),Z7339,(R Z915 u66 66),(R Z915 u66 66)⟩,(R u68 Z1851 68),(R u56 (R u53 Z2808 53) 56),(R (R (R (R Z4876 u14 14) u48 48) u78 78) u112 112)⟩,⟨⟨Z1119,Z7738,Z1119,Z1119⟩,Z2023,(R u121 (R u91 Z3029 91) 121),Z5986⟩⟩,⟨⟨⟨(R u1 Z180 1),Z6526,(R u1 Z180 1),(R u1 Z180 1)⟩,(R u91 Z1375 91),Z2344,Z3500⟩,⟨⟨(R u68 Z587 68),Z6998,(R u68 Z587 68),(R u68 Z587 68)⟩,(R u91 Z1597 91),Z2690,Z3830⟩,⟨⟨(R u4 Z980 4),Z7529,(R u4 Z980 4),(R u4 Z980 4)⟩,(R u117 Z1905 117),(R (R u56 Z2883 56) u64 64),(R (R Z5228 u48 48) u112 112)⟩,⟨Z1151,(R u57 (R u42 Z2086 42) 57),(R u128 Z3096 128),Z6106⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z6630,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,Z1469,Z2412,Z3613⟩,⟨⟨(R u16 (R u15 Z708 15) 16),Z7131,(R u16 (R u15 Z708 15) 16),(R u16 (R u15 Z708 15) 16)⟩,Z1706,(R u53 Z2736 53),Z3879⟩,⟨⟨Z1023,Z7648,Z1023,Z1023⟩,Z1954,(R u121 Z2938 121),(R (R Z5402 u48 48) u112 112)⟩,⟨Z1182,Z2189,(R u128 Z3197 128),Z6182⟩⟩,⟨⟨⟨(R u68 Z373 68),Z6821,(R u68 Z373 68),(R u68 Z373 68)⟩,Z1500,Z2507,Z3708⟩,⟨⟨Z859,Z7235,Z859,Z859⟩,Z1803,(R u56 (R u53 Z2756 53) 56),(R (R Z4787 u14 14) u78 78)⟩,⟨⟨Z1088,Z7691,Z1088,Z1088⟩,Z1984,(R u57 (R u42 Z2956 42) 57),(R (R Z5688 u48 48) u112 112)⟩,⟨(R u121 Z1268 121),Z2233,(R u128 Z3247 128),Z6286⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z6458,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,Z1330,Z2321,Z3378⟩,⟨⟨(R (R Z490 u66 66) u106 106),Z6926,(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,(R u32 Z1555 32),Z2646,Z3786⟩,⟨⟨(R (R Z938 u3 3) u27 27),Z7358,(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,(R u68 Z1859 68),(R u53 Z2818 53),(R (R (R (R Z4887 u14 14) u48 48) u78 78) u112 112)⟩,⟨⟨Z1123,Z7782,Z1123,Z1123⟩,Z2027,(R u121 Z3039 121),Z6010⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6550,(R u65 Z208 65),(R u65 Z208 65)⟩,(R u91 Z1389 91),Z2348,Z3531⟩,⟨⟨(R u15 Z614 15),Z7028,(R u15 Z614 15),(R u15 Z614 15)⟩,(R u32 (R u16 Z1614 16) 32),(R Z2714 u120 120),Z3858⟩,⟨⟨(R u4 Z987 4),Z7562,(R u4 Z987 4),(R u4 Z987 4)⟩,(R u117 Z1913 117),(R u57 Z2918 57),(R (R Z5278 u48 48) u112 112)⟩,⟨Z1158,(R u121 Z2123 121),(R u57 (R u53 Z3110 53) 57),Z6126⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),Z6657,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,Z1475,Z2418,Z3617⟩,⟨⟨(R u16 (R u15 Z712 15) 16),Z7160,(R u16 (R u15 Z712 15) 16),(R u16 (R u15 Z712 15) 16)⟩,Z1744,(R u117 Z2740 117),Z3883⟩,⟨⟨(R u117 Z1053 117),Z7655,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z1963,(R u121 Z2943 121),Z5540⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2210,Z3204,Z6218⟩⟩,⟨⟨⟨(R u1 Z389 1),Z6848,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1505,(R u121 (R u117 Z2544 117) 121),Z3719⟩,⟨⟨(R Z887 u2 2),Z7254,(R Z887 u2 2),(R Z887 u2 2)⟩,(R Z1815 u67 67),(R u53 Z2761 53),(R (R (R (R Z4792 u14 14) u48 48) u78 78) u112 112)⟩,⟨⟨Z1103,Z7701,Z1103,Z1103⟩,Z2007,(R u121 Z2977 121),(R (R Z5725 u48 48) u112 112)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z2240,(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),Z6362⟩⟩⟩,⟨⟨⟨⟨(R u68 Z169 68),Z6482,(R u68 Z169 68),(R u68 Z169 68)⟩,Z1337,Z2326,Z3418⟩,⟨⟨(R (R (R Z517 u3 3) u12 12) u27 27),Z6967,(R (R (R Z517 u3 3) u12 12) u27 27),(R (R (R Z517 u3 3) u12 12) u27 27)⟩,(R u32 Z1562 32),Z2666,Z3801⟩,⟨⟨(R u91 Z954 91),Z7392,(R u91 Z954 91),(R u91 Z954 91)⟩,(R u68 Z1864 68),(R u117 Z2844 117),(R (R Z4895 u14 14) u78 78)⟩,⟨⟨Z1127,Z7849,Z1127,Z1127⟩,(R u56 Z2033 56),Z3072,Z6034⟩⟩,⟨⟨⟨(R u65 Z218 65),Z6589,(R u65 Z218 65),(R u65 Z218 65)⟩,(R u91 Z1393 91),(R u42 Z2365 42),Z3568⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z7065,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,(R (R u32 Z1628 32) u64 64),(R Z2718 u120 120),Z3862⟩,⟨⟨(R u68 Z1002 68),Z7637,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z1925,(R u57 Z2927 57),(R (R Z5356 u48 48) u112 112)⟩,⟨Z1164,(R Z2131 u106 106),(R u121 (R u117 Z3136 117) 121),Z6142⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),Z6674,(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,Z1481,Z2438,Z3642⟩,⟨⟨(R u15 Z723 15),Z7180,(R u15 Z723 15),(R u15 Z723 15)⟩,(R (R Z1763 u66 66) u106 106),(R u117 Z2745 117),(R (R Z4752 u14 14) u78 78)⟩,⟨⟨(R u117 Z1062 117),Z7661,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z1968,(R u57 Z2948 57),Z5564⟩,⟨(R (R Z1230 u96 96) u120 120),Z2217,(R Z3233 u64 64),Z6246⟩⟩,⟨⟨⟨(R u65 Z421 65),Z6901,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u32 Z1515 32),Z2580,Z3737⟩,⟨⟨Z899,Z7266,Z899,Z899⟩,(R u4 Z1828 4),(R u117 Z2785 117),(R (R Z4798 u14 14) u78 78)⟩,⟨⟨Z1108,Z7719,Z1108,Z1108⟩,Z2011,(R u57 Z3001 57),(R (R Z5801 u48 48) u112 112)⟩,⟨Z1288,(R (R Z2267 u12 12) u48 48),Z3337,Z6386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z6414,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1305,(R (R Z2291 u106 106) u112 112),Z3353⟩,⟨⟨(R u65 Z430 65),Z6909,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1544,Z2608,Z3763⟩,⟨⟨(R Z911 u66 66),Z7317,(R Z911 u66 66),(R Z911 u66 66)⟩,(R u4 Z1837 4),(R Z2805 u120 120),(R (R Z4843 u14 14) u78 78)⟩,⟨⟨Z1116,Z7735,Z1116,Z1116⟩,Z2018,(R u121 Z3026 121),Z5954⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z6506,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,(R u91 Z1372 91),Z2336,Z3493⟩,⟨⟨(R u68 Z580 68),Z6986,(R u68 Z580 68),(R u68 Z580 68)⟩,(R u91 Z1590 91),(R u56 Z2677 56),Z3827⟩,⟨⟨(R u4 Z973 4),Z7518,(R u4 Z973 4),(R u4 Z973 4)⟩,(R u53 Z1888 53),(R u56 Z2878 56),(R (R Z5141 u48 48) u112 112)⟩,⟨Z1137,(R (R Z2081 u112 112) u120 120),(R u128 Z3084 128),Z6078⟩⟩,⟨⟨⟨(R (R (R Z254 u2 2) u8 8) u14 14),Z6614,(R (R (R Z254 u2 2) u8 8) u14 14),(R (R (R Z254 u2 2) u8 8) u14 14)⟩,Z1436,(R (R Z2399 u78 78) u106 106),Z3594⟩,⟨⟨(R Z651 u79 79),Z7119,(R Z651 u79 79),(R Z651 u79 79)⟩,(R u65 Z1698 65),(R u53 Z2729 53),Z3875⟩,⟨⟨(R u68 Z1013 68),Z7643,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z1942,(R u121 Z2934 121),(R (R Z5397 u48 48) u112 112)⟩,⟨Z1178,(R u42 Z2157 42),(R Z3180 u64 64),Z6162⟩⟩,⟨⟨⟨(R u68 Z366 68),Z6745,(R u68 Z366 68),(R u68 Z366 68)⟩,Z1497,(R (R Z2450 u79 79) u112 112),Z3686⟩,⟨⟨(R u65 Z845 65),Z7229,(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z1787 u3 3),(R u117 Z2752 117),(R (R Z4766 u14 14) u78 78)⟩,⟨⟨Z1070,Z7678,Z1070,Z1070⟩,Z1975,(R u57 Z2953 57),(R (R Z5656 u48 48) u112 112)⟩,⟨(R u57 Z1242 57),Z2224,(R u128 Z3244 128),Z6270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6450,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1325,Z2316,Z3373⟩,⟨⟨(R (R (R Z461 u2 2) u12 12) u14 14),Z6920,(R (R (R Z461 u2 2) u12 12) u14 14),(R (R (R Z461 u2 2) u12 12) u14 14)⟩,(R (R Z1550 u78 78) u96 96),Z2634,Z3780⟩,⟨⟨(R Z916 u66 66),Z7340,(R Z916 u66 66),(R Z916 u66 66)⟩,(R u68 Z1853 68),(R u56 (R u53 Z2809 53) 56),(R (R (R (R Z4883 u14 14) u48 48) u78 78) u112 112)⟩,⟨⟨Z1120,Z7744,Z1120,Z1120⟩,Z2024,(R u121 Z3036 121),Z5998⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6534,(R u65 Z202 65),(R u65 Z202 65)⟩,(R u91 Z1379 91),Z2345,Z3505⟩,⟨⟨(R u68 Z592 68),Z7003,(R u68 Z592 68),(R u68 Z592 68)⟩,(R (R Z1603 u79 79) u96 96),Z2694,Z3835⟩,⟨⟨(R u4 Z982 4),Z7535,(R u4 Z982 4),(R u4 Z982 4)⟩,(R u117 Z1907 117),(R (R u56 Z2885 56) u64 64),(R (R Z5251 u48 48) u112 112)⟩,⟨Z1153,(R u57 (R u42 Z2089 42) 57),(R u128 Z3097 128),Z6114⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z6634,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,Z1470,(R u15 Z2414 15),Z3614⟩,⟨⟨(R u16 (R u15 Z709 15) 16),Z7135,(R u16 (R u15 Z709 15) 16),(R u16 (R u15 Z709 15) 16)⟩,Z1712,(R u117 Z2737 117),Z3880⟩,⟨⟨(R u53 Z1027 53),Z7649,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z1957,(R u121 Z2939 121),Z5410⟩,⟨(R u32 Z1184 32),Z2196,(R u128 Z3199 128),Z6202⟩⟩,⟨⟨⟨(R u68 Z379 68),Z6824,(R u68 Z379 68),(R u68 Z379 68)⟩,(R u32 Z1501 32),(R u57 (R u53 Z2512 53) 57),Z3710⟩,⟨⟨Z864,Z7239,Z864,Z864⟩,Z1808,(R u56 (R u53 Z2757 53) 56),(R (R Z4788 u14 14) u78 78)⟩,⟨⟨Z1093,Z7693,Z1093,Z1093⟩,Z1998,(R u121 Z2973 121),(R (R Z5691 u48 48) u112 112)⟩,⟨(R u121 Z1270 121),Z2236,Z3263,Z6350⟩⟩⟩,⟨⟨⟨⟨(R u4 Z157 4),Z6462,(R u4 Z157 4),(R u4 Z157 4)⟩,Z1331,Z2322,Z3412⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),Z6928,(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,(R u32 (R u15 Z1556 15) 32),Z2660,Z3787⟩,⟨⟨(R Z940 u3 3),Z7359,(R Z940 u3 3),(R Z940 u3 3)⟩,(R u68 Z1860 68),(R u53 Z2820 53),(R (R (R (R Z4888 u14 14) u48 48) u78 78) u112 112)⟩,⟨⟨Z1124,Z7791,Z1124,Z1124⟩,Z2028,(R u121 (R u91 Z3040 91) 121),Z6014⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6562,(R u65 Z212 65),(R u65 Z212 65)⟩,(R u91 Z1390 91),(R u42 Z2353 42),Z3536⟩,⟨⟨(R u15 Z615 15),Z7031,(R u15 Z615 15),(R u15 Z615 15)⟩,(R u32 (R u16 Z1618 16) 32),(R Z2715 u120 120),Z3859⟩,⟨⟨(R u4 Z989 4),Z7574,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u117 Z1914 117),(R u57 Z2920 57),(R (R Z5297 u48 48) u112 112)⟩,⟨Z1160,(R u121 Z2125 121),(R u57 (R u53 Z3116 53) 57),Z6130⟩⟩,⟨⟨⟨Z281,Z6658,Z281,Z281⟩,Z1476,(R u15 Z2419 15),Z3619⟩,⟨⟨(R u16 (R u15 Z713 15) 16),Z7167,(R u16 (R u15 Z713 15) 16),(R u16 (R u15 Z713 15) 16)⟩,(R (R Z1760 u66 66) u106 106),(R u117 Z2741 117),Z3884⟩,⟨⟨(R u117 Z1056 117),Z7656,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z1964,(R u121 Z2944 121),(R (R Z5552 u48 48) u112 112)⟩,⟨Z1209,Z2212,Z3209,Z6226⟩⟩,⟨⟨⟨(R u1 Z392 1),Z6884,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1507,(R u121 (R u117 Z2550 117) 121),Z3732⟩,⟨⟨(R Z888 u2 2),Z7257,(R Z888 u2 2),(R Z888 u2 2)⟩,Z1818,(R u53 Z2762 53),(R (R Z4793 u14 14) u78 78)⟩,⟨⟨Z1104,Z7702,Z1104,Z1104⟩,Z2008,(R u121 Z2979 121),(R (R Z5732 u48 48) u112 112)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2241,(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128),Z6366⟩⟩⟩,⟨⟨⟨⟨(R u68 Z170 68),Z6486,(R u68 Z170 68),(R u68 Z170 68)⟩,Z1338,Z2328,Z3422⟩,⟨⟨(R u91 Z529 91),Z6973,(R u91 Z529 91),(R u91 Z529 91)⟩,(R u32 (R u15 Z1563 15) 32),(R u56 Z2667 56),Z3803⟩,⟨⟨(R u91 Z958 91),Z7393,(R u91 Z958 91),(R u91 Z958 91)⟩,Z1871,(R u117 Z2845 117),(R (R Z5066 u48 48) u112 112)⟩,⟨Z1128,(R (R Z2052 u8 8) u48 48),(R Z3073 u64 64),Z6038⟩⟩,⟨⟨⟨(R u65 Z219 65),Z6594,(R u65 Z219 65),(R u65 Z219 65)⟩,Z1394,Z2382,Z3581⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z7089,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,(R u1 Z1663 1),(R u53 Z2724 53),Z3866⟩,⟨⟨(R u68 Z1006 68),Z7638,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z1928,(R u57 Z2928 57),(R (R Z5366 u48 48) u112 112)⟩,⟨Z1165,(R u42 Z2141 42),(R u121 (R u117 Z3142 117) 121),Z6146⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),Z6678,(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,Z1485,Z2439,Z3651⟩,⟨⟨(R u1 Z814 1),Z7182,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1764 u66 66) u106 106),(R u117 Z2747 117),(R (R Z4754 u14 14) u78 78)⟩,⟨⟨(R u117 Z1064 117),Z7662,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z1971,(R u57 (R u42 Z2949 42) 57),(R (R Z5566 u48 48) u112 112)⟩,⟨(R (R Z1232 u96 96) u120 120),Z2219,(R Z3234 u64 64),Z6250⟩⟩,⟨⟨⟨(R u65 Z422 65),Z6905,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1518,Z2581,Z3738⟩,⟨⟨Z901,Z7279,Z901,Z901⟩,(R u4 Z1831 4),(R u117 Z2786 117),(R (R (R (R Z4819 u14 14) u48 48) u78 78) u112 112)⟩,⟨⟨Z1110,Z7720,Z1110,Z1110⟩,Z2012,(R u57 Z3002 57),(R (R Z5821 u48 48) u112 112)⟩,⟨Z1291,Z2276,Z3339,Z6394⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18196 ok18196)
