import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s38440 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178761) (lf 990893079265738772) (lf 90117)) (node (lf 1335331) (lf 1135002772535476270) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 11543511084) (lf 14161633475) (lf 14161633475)) (node (lf 128108474179749) (lf 846766896543399972) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1253509) (lf 3277113) (lf 7305757414586021543962) (lf 1253509)) (node (lf 11745452171) (lf 927853682350473292) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 138546787385396) (lf 1679437) (lf 1679437)) (node (lf 1859755) (lf 990895278759051324) (lf 1859755) (lf 1859755))) (node (node (lf 5436219409) (lf 3457383) (lf 8560145037491505184828) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 1135043454465704056) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553310987325458780586000) (lf 112156629221452) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 882782497342128140) (lf 811091) (lf 811091))) (node (node (lf 50031738707979) (lf 125351036682247) (lf 50031738707979) (lf 50031738707979)) (node (lf 1531963) (lf 1035945568885194780) (lf 1531963) (lf 1531963)) (node (lf 66526963769417) (lf 1022431474152505358) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905641238713) (lf 6936669404126758780942) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1335429) (lf 3326223) (lf 140750642249748) (lf 1335429)) (node (lf 1026913085091496068) (lf 136347495333895) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 56630687948871) (lf 7600896323561772761134) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805189808295) (lf 1022420480646676518) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10403029131) (lf 3227973) (lf 6789194542823244169252) (lf 10403029131)) (node (lf 103915460059301) (lf 1035941172919189582) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301381) (lf 1135009369001033786) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676941) (lf 140754334236734) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013756563) (lf 3408249) (lf 140752388063292) (lf 12013756563)) (node (lf 3959840803) (lf 1144001175226662940) (lf 3959840803) (lf 3959840803)) (node (lf 1728707) (lf 9298194958719975735382) (lf 1728707) (lf 1728707)) (node (lf 1859795) (lf 7010501415318493364236) (lf 1859795) (lf 1859795))) (node (node (lf 51131384569883) (lf 10604290078) (lf 51131384569883) (lf 51131384569883)) (node (lf 102816351084699) (lf 1117019159478976540) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765696388745191374874) (lf 124807320944660) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1007675) (lf 1153018271159943182) (lf 1007675) (lf 1007675)))) (node (node (node (lf 565253) (lf 3211553) (lf 1153018271696814102) (lf 565253)) (node (lf 1384489) (lf 13825064965) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 9298086850338686091310) (lf 4899528773) (lf 4899528773)) (node (lf 136904835916005) (lf 1022424879364341808) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 774698310208405636) (lf 3457359) (lf 1153018272770555942) (lf 774698310208405636)) (node (lf 8707709974640019669132) (lf 1144031962022789206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920481182758551622) (lf 126457662455886) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17114718439) (lf 1022435876628267088) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268893331) (lf 3441023) (lf 999920078051573848) (lf 10268893331)) (node (lf 93091568025198314593222676) (lf 126450682724380) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134155184308420) (lf 1022395190134030348) (lf 134155184308420) (lf 134155184308420)) (node (lf 2007269) (lf 7231979437793722482700) (lf 2007269) (lf 2007269))) (node (node (lf 4228112407) (lf 1134993976442454046) (lf 4228112407) (lf 4228112407)) (node (lf 68723570745373) (lf 10603986974) (lf 68723570745373) (lf 68723570745373)) (node (lf 16913244364) (lf 1022420479572934678) (lf 16913244364) (lf 16913244364)) (node (lf 139104664395965) (lf 1153040261392826382) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 335879) (lf 3457325) (lf 140752387751958) (lf 335879)) (node (lf 12416524453) (lf 15301640197) (lf 12416524453) (lf 12416524453)) (node (lf 15638012101) (lf 14362001460) (lf 15638012101) (lf 15638012101)) (node (lf 909387) (lf 124809469427768) (lf 909387) (lf 909387))) (node (node (lf 113811198828687) (lf 3391835) (lf 1153024870511509552) (lf 113811198828687)) (node (lf 131403519221927) (lf 138547391594592) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609439662223) (lf 17046683738) (lf 122609439662223) (lf 122609439662223)) (node (lf 17248886961) (lf 17181728990) (lf 17248886961) (lf 17248886961))) (node (node (lf 5972893717) (lf 9060122652) (lf 5972893717) (lf 5972893717)) (node (lf 855785096216887446) (lf 15435874332) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 122609976631495) (lf 1022438071088152588) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023639) (lf 140752387670028) (lf 2023639) (lf 2023639))) (node (node (lf 999886538786652302) (lf 1116987274514333740) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325179) (lf 8486529181489698734110) (lf 17114325179) (lf 17114325179)) (node (lf 827491) (lf 846761398985261082) (lf 827491) (lf 827491)) (node (lf 9445881521099734106334) (lf 936833390257324052) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 155655) (lf 3293449) (lf 936852081955274772) (lf 155655)) (node (lf 12013838499) (lf 1105972) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 138550008840236) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074083391570215076) (lf 1022424878559035428) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1384593) (lf 3391803) (lf 8560136011600552755226) (lf 1384593)) (node (lf 1417261) (lf 112159246516300) (lf 1417261) (lf 1417261)) (node (lf 51132458688525) (lf 117660227125306) (lf 51132458688525) (lf 51132458688525)) (node (lf 9224444023323630321834) (lf 1044938474623098940) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456909) (lf 3342697) (lf 8117459208518689669180) (lf 11879456909)) (node (lf 1369121227708629008) (lf 774706000279355420) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 12396644407632368042000) (lf 9298276018015710412876) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023669) (lf 1044912086343385100) (lf 2023669) (lf 2023669))) (node (node (lf 86871821664394) (lf 136348368306204) (lf 86871821664394) (lf 86871821664394)) (node (lf 94905178124558541550600218) (lf 6443188252) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103972048137830297584074776) (lf 1044959917650018318) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 141303956054201) (lf 1153006176531857422) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1335431) (lf 3277077) (lf 122060555386900) (lf 1335431)) (node (lf 56628003282983) (lf 12483338298) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217821735768226848774) (lf 112161863598126) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1908841) (lf 1022425978204897318) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3162439) (lf 1153018272636338212) (lf 11476787339)) (node (lf 97318390243469) (lf 1144027564110495822) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 113263388508236) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906480301) (lf 1022438074846249028) (lf 15906480301) (lf 15906480301))) (node (node (lf 29139004497941) (lf 3187075) (lf 8117540274411494113342) (lf 29139004497941)) (node (lf 1466515) (lf 918828887084204060) (lf 1466515) (lf 1466515)) (node (lf 14832836819) (lf 139646433230938) (lf 14832836819) (lf 14832836819)) (node (lf 2007157) (lf 8117360102938608271372) (lf 2007157) (lf 2007157))) (node (node (lf 4093878285) (lf 918821194462494750) (lf 4093878285) (lf 4093878285)) (node (lf 9224218816401005428890) (lf 1144050653250650140) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810525) (lf 124808529051668) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 1153024868229808142) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1105927) (lf 3178789) (lf 999902481436082198) (lf 1105927)) (node (lf 7046766631) (lf 14362001413) (lf 7046766631) (lf 7046766631)) (node (lf 5436416069) (lf 95663954804782) (lf 5436416069) (lf 5436416069)) (node (lf 16712016101) (lf 1022438073504071728) (lf 16712016101) (lf 16712016101))) (node (node (lf 918828891648401540) (lf 3260753) (lf 999903582021468198) (lf 918828891648401540)) (node (lf 26941189316623) (lf 125353386082394) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609573945547) (lf 14362034262) (lf 122609573945547) (lf 122609573945547)) (node (lf 17114718383) (lf 140752723771472) (lf 17114718383) (lf 17114718383))) (node (node (lf 10671546515) (lf 95666437472263) (lf 140752388325468) (lf 10671546515)) (node (lf 12819308695) (lf 927843783054671900) (lf 12819308695) (lf 12819308695)) (node (lf 12618104419557713788950) (lf 1022407284762116108) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8523800679) (lf 1153029266142167052) (lf 8523800679) (lf 8523800679))) (node (node (lf 34636696838159) (lf 94561490010119) (lf 34636696838159) (lf 34636696838159)) (node (lf 138551150198956) (lf 138549069316126) (lf 138551150198956) (lf 138551150198956)) (node (lf 140202699514015) (lf 1022425977131155478) (lf 140202699514015) (lf 140202699514015)) (node (lf 9445872513900345000124) (lf 1153049057485979662) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 335889) (lf 3178801) (lf 6789149501329412243482) (lf 335889)) (node (lf 15637881001) (lf 15436128358) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 15435874356) (lf 1663051) (lf 1663051)) (node (lf 614443) (lf 855787289937690684) (lf 614443) (lf 614443))) (node (node (lf 7600842271574581174406) (lf 3539291) (lf 1153030368069730352) (lf 7600842271574581174406)) (node (lf 96218744414351) (lf 1035953267547095140) (lf 96218744414351) (lf 96218744414351)) (node (lf 8191291231262545068174) (lf 16912449632) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153052362330144944) (lf 639588114242846732) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 12416393367) (lf 1105948) (lf 12416393367) (lf 12416393367)) (node (lf 1107989974287171734) (lf 112156226453532) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122609976533143) (lf 140754333827084) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543863466164280) (lf 990869989521260558) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8191210140077751713934) (lf 837765197128482862) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 9372080983420424912926) (lf 12819226783) (lf 12819226783)) (node (lf 1876195) (lf 1022424877887946778) (lf 1876195) (lf 1876195)) (node (lf 9408965512754617893054) (lf 792723697592205332) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 286731) (lf 3244301) (lf 1044938474622779412) (lf 286731)) (node (lf 29140078338083) (lf 117656670355508) (lf 29140078338083) (lf 29140078338083)) (node (lf 13758931139) (lf 9298122878036193493036) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798886) (lf 1022438072698765348) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1646761) (lf 3522875) (lf 8117504225823265783834) (lf 1646761)) (node (lf 33538124849165) (lf 1135019265209892940) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947084) (lf 126456320278586) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501005) (lf 140752723607612) (lf 8389501005) (lf 8389501005))) (node (node (lf 1204243) (lf 3457387) (lf 999913479102660668) (lf 1204243)) (node (lf 11879702673) (lf 10603446300) (lf 11879702673) (lf 11879702673)) (node (lf 14027432137) (lf 9298194954321929224270) (lf 14027432137) (lf 14027432137)) (node (lf 2007219) (lf 1153003977374351372) (lf 2007219) (lf 2007219))) (node (node (lf 837756402512576650) (lf 138546786828295) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105016045559979) (lf 139646433181724) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564384921) (lf 124804904730644) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812229816) (lf 1153011674090078222) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1335443) (lf 3211543) (lf 6936669408524805292054) (lf 1335443)) (node (lf 10847144907794660253702) (lf 102263641866298) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 127008023044291) (lf 11677728814) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500754985) (lf 124809469280294) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 999902482375606308) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 1026938371710943318) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 125358016593996) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927727) (lf 140754334285892) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182836931262867980292) (lf 3416479) (lf 999917877820325958) (lf 10182836931262867980292)) (node (lf 31339638579221) (lf 1035922479140667420) (lf 31339638579221) (lf 31339638579221)) (node (lf 16443482329) (lf 1135033558256894048) (lf 16443482329) (lf 16443482329)) (node (lf 8389566565) (lf 1153022669072302092) (lf 8389566565) (lf 8389566565))) (node (node (lf 51129237020685) (lf 963857190736281630) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064504349) (lf 837756396002246686) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718605901) (lf 127558583386132) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020088513050675216444) (lf 1153025967741452302) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 581639) (lf 3162407) (lf 999903580947726358) (lf 581639)) (node (lf 3825606697) (lf 737285) (lf 3825606697) (lf 3825606697)) (node (lf 7047094345) (lf 9298194936729743179822) (lf 7047094345) (lf 7047094345)) (node (lf 16712016073) (lf 140754334122032) (lf 16712016073) (lf 16712016073))) (node (node (lf 81604190059559036492267526) (lf 3473751) (lf 1153022671488221232) (lf 81604190059559036492267526)) (node (lf 34637770711055) (lf 138547525812314) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858267791) (lf 136353804124246) (lf 114912858267791) (lf 114912858267791)) (node (lf 17248936145) (lf 1044959922616074328) (lf 17248936145) (lf 17248936145))) (node (node (lf 7895918115861830975622) (lf 125353386082309) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16577405079) (lf 1116994970222805020) (lf 16577405079) (lf 16577405079)) (node (lf 122610110882003) (lf 846753702403866636) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712130791) (lf 1153035863212032012) (lf 16712130791) (lf 16712130791))) (node (node (lf 105014032031887) (lf 918828890909671468) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564735) (lf 9371864810638310735902) (lf 1564735) (lf 1564735)) (node (lf 139652943691934) (lf 124809469149206) (lf 139652943691934) (lf 139652943691934)) (node (lf 14093884496544902529086) (lf 972859988789870612) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 598057) (lf 3309873) (lf 8117360110635189665818) (lf 598057)) (node (lf 3959791659) (lf 16643981319) (lf 3959791659) (lf 3959791659)) (node (lf 5167996939) (lf 112156629106740) (lf 5167996939) (lf 5167996939)) (node (lf 2056429) (lf 891816086956720188) (lf 2056429) (lf 2056429))) (node (node (lf 139279) (lf 3490145) (lf 1153042462697816112) (lf 139279)) (node (lf 131404458745999) (lf 1135032459349426276) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092016033906830) (lf 138553766936676) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153051262549885104) (lf 8117206980551277395980) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 32437673631771) (lf 117656670355484) (lf 32437673631771) (lf 32437673631771)) (node (lf 66524279119897) (lf 1144026463994478620) (lf 66524279119897) (lf 66524279119897)) (node (lf 9076798002144061571222) (lf 1022407284896333838) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956299961) (lf 6936651389728249266190) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 6509797401) (lf 963865986695086126) (lf 6509797401) (lf 6509797401)) (node (lf 1144019321196232862) (lf 94564442865708) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1876069) (lf 1022438072027676698) (lf 1876069) (lf 1876069)) (node (lf 17249050873) (lf 990882084149297172) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 548899) (lf 3211535) (lf 122058541875220) (lf 548899)) (node (lf 88255274378863047984037892) (lf 125351036878855) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369609413) (lf 9372080991117006307372) (lf 15369609413) (lf 15369609413)) (node (lf 135805324288199) (lf 140754334023716) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1812045835) (lf 3350935) (lf 8560280126788628873242) (lf 1812045835)) (node (lf 90673421238057828838834188) (lf 113258623877198) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724082829) (lf 963872581281824826) (lf 114912724082829) (lf 114912724082829)) (node (lf 2072813) (lf 1022435875420307518) (lf 2072813) (lf 2072813))) (node (node (lf 3422740499) (lf 3424627) (lf 1153040264479834172) (lf 3422740499)) (node (lf 1466419) (lf 1026907583170199580) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 1135024762163822678) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 1153006176397639692) (lf 2023603) (lf 2023603))) (node (node (lf 6241361947) (lf 139647037456412) (lf 6241361947) (lf 6241361947)) (node (lf 103916399583387) (lf 138546787385372) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711884953) (lf 124806918242324) (lf 16711884953) (lf 16711884953)) (node (lf 2056315) (lf 6936768483318561112078) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1089541) (lf 3326231) (lf 1153006177068728342) (lf 1089541)) (node (lf 127005338427555) (lf 1144016568860000314) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466154191170060422) (lf 138550143057966) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751456828358694338600) (lf 1022418282294476848) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 81000833945388945089052676) (lf 3490125) (lf 6789194543922755797030) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 1117010364258517078) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 139651667968076) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958119) (lf 124809469542470) (lf 1958119) (lf 1958119))) (node (node (lf 84023517438318590189256710) (lf 3539325) (lf 1153040265822011472) (lf 84023517438318590189256710)) (node (lf 33538661720085) (lf 1116988373152940060) (lf 33538661720085) (lf 33538661720085)) (node (lf 120960776290500) (lf 9372063007504822370404) (lf 120960776290500) (lf 120960776290500)) (node (lf 16712114405) (lf 8117414146134136815628) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080595991) (lf 1035914784640122910) (lf 2080595991) (lf 2080595991)) (node (lf 68723570860061) (lf 112160789856286) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555702301) (lf 1022407285433204758) (lf 53332555702301) (lf 53332555702301)) (node (lf 141304224719037) (lf 8117459183229922230286) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1630343) (lf 3309863) (lf 999907978994302998) (lf 1630343)) (node (lf 11879653543) (lf 786437) (lf 11879653543) (lf 11879653543)) (node (lf 14564270279) (lf 102261024309300) (lf 14564270279) (lf 14564270279)) (node (lf 893003) (lf 1022425979412856888) (lf 893003) (lf 893003))) (node (node (lf 96217938927759) (lf 3227993) (lf 7969840213335401267248) (lf 96217938927759)) (node (lf 105015240155307) (lf 125353251864672) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609439695047) (lf 15301640282) (lf 122609439695047) (lf 122609439695047)) (node (lf 17248919761) (lf 1044959922884509788) (lf 17248919761) (lf 17248919761))) (node (node (lf 3825410071) (lf 94566925828124) (lf 3825410071) (lf 3825410071)) (node (lf 12819161239) (lf 14362001436) (lf 12819161239) (lf 12819161239)) (node (lf 122610110881943) (lf 1022424876948422668) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783959) (lf 1153040261258608652) (lf 17114783959) (lf 17114783959))) (node (node (lf 122606218043535) (lf 94566926254124) (lf 122606218043535) (lf 122606218043535)) (node (lf 69823216607263) (lf 1035914782559649822) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510321745) (lf 1022407285701640218) (lf 6510321745) (lf 6510321745)) (node (lf 141304358953183) (lf 792718200033984532) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1253511) (lf 3522869) (lf 999900282681229338) (lf 1253511)) (node (lf 12550774955) (lf 17046683653) (lf 12550774955) (lf 12550774955)) (node (lf 13758980235) (lf 1135024762163740724) (lf 13758980235) (lf 13758980235)) (node (lf 2056431) (lf 1130517868296405052) (lf 2056431) (lf 2056431))) (node (node (lf 3288473613) (lf 3457381) (lf 999902483717783608) (lf 3288473613)) (node (lf 8781505959783715651726) (lf 1144039658738401380) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750412305) (lf 139653412798566) (lf 53331750412305) (lf 53331750412305)) (node (lf 958515) (lf 792710503452540940) (lf 958515) (lf 958515))) (node (node (lf 32437539397643) (lf 6442680327) (lf 32437539397643) (lf 32437539397643)) (node (lf 11511308765289616048152) (lf 1117005965339246620) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1777753) (lf 846754801915494414) (lf 1777753) (lf 1777753)) (node (lf 141303956283625) (lf 7969669057857863204878) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1297089471254331416) (lf 95666572099630) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 13356277955) (lf 9371783753541599313964) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 140752723329050) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227907) (lf 846773490995822612) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 140749836845076) (lf 155653)) (node (lf 2617548835) (lf 102263507337268) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 125355869110316) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229124) (lf 1022420480512458788) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1384581) (lf 3309881) (lf 7674692296060883664922) (lf 1384581)) (node (lf 12550758563) (lf 963882479369502796) (lf 12550758563) (lf 12550758563)) (node (lf 44535388921925) (lf 1144052852273938484) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056395) (lf 1022438074309378108) (lf 2056395) (lf 2056395))) (node (node (lf 9731956877) (lf 3506535) (lf 1153025970828460092) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 1144050653720461432) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396576851988690042896) (lf 1117004865827717196) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811059) (lf 936825693675880460) (lf 811059) (lf 811059))) (node (node (lf 102815008776339) (lf 125353386082332) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638710399003) (lf 1117010363385823260) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769369) (lf 1022435872199081998) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905641107641) (lf 7010456380421731205134) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1597573) (lf 3178773) (lf 990906273405468692) (lf 1597573)) (node (lf 1026915284114751620) (lf 138547391594548) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98530627489893313900199942) (lf 7896044228741662457902) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 1130506871703568422) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11476770955) (lf 3260741) (lf 6936768495413189017636) (lf 11476770955)) (node (lf 95119232770189) (lf 1117005966212005966) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 1144016568389992506) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676909) (lf 1022425980218163268) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161240211) (lf 3424633) (lf 1153049060572987452) (lf 14161240211)) (node (lf 3959840787) (lf 94561490010140) (lf 3959840787) (lf 3959840787)) (node (lf 1728659) (lf 9298276023513268551766) (lf 1728659) (lf 1728659)) (node (lf 1859763) (lf 8117306059743079727116) (lf 1859763) (lf 1859763))) (node (node (lf 1946329101) (lf 10603446279) (lf 1946329101) (lf 1946329101)) (node (lf 9224227824150620029098) (lf 1135033558256893980) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12765696388745191309338) (lf 124807723646996) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2072827) (lf 1153022669206519822) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1155205) (lf 3244321) (lf 1153022669743390742) (lf 1155205)) (node (lf 2751782949) (lf 13825515598) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 963865984212058158) (lf 5436416071) (lf 5436416071)) (node (lf 16712016103) (lf 1022425978875985968) (lf 16712016103) (lf 16712016103))) (node (node (lf 918813498284261508) (lf 3490127) (lf 8560118003799113007142) (lf 918813498284261508)) (node (lf 8707709976289488437388) (lf 8926265434) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920481182758551566) (lf 136353267253326) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040911055) (lf 1022438075651555408) (lf 16040911055) (lf 16040911055))) (node (node (lf 118207768879251) (lf 3473791) (lf 1153042465382170712) (lf 118207768879251)) (node (lf 12819308723) (lf 136347495333916) (lf 12819308723) (lf 12819308723)) (node (lf 1761367) (lf 124803965157388) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 8117423153333391573004) (lf 8523817079) (lf 8523817079))) (node (node (lf 4228112399) (lf 1144001175831429150) (lf 4228112399) (lf 4228112399)) (node (lf 11658900734476825231388) (lf 125354929586206) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 140202699579599) (lf 1130506870629826582) (lf 140202699579599) (lf 140202699579599)) (node (lf 139104127525053) (lf 999920073085517838) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 598023) (lf 3506477) (lf 6936714446720102334490) (lf 598023)) (node (lf 15637749925) (lf 15301910628) (lf 15637749925) (lf 15637749925)) (node (lf 14564335817) (lf 737332) (lf 14564335817) (lf 14564335817)) (node (lf 909355) (lf 1044959920468590648) (lf 909355) (lf 909355))) (node (node (lf 6420178585566483398790) (lf 3440987) (lf 999903582692556848) (lf 6420178585566483398790)) (node (lf 105015240155279) (lf 138547525812320) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405532684431) (lf 15301640288) (lf 131405532684431) (lf 131405532684431)) (node (lf 15638077617) (lf 17181925598) (lf 15638077617) (lf 15638077617))) (node (node (lf 466969) (lf 229381) (lf 466969) (lf 466969)) (node (lf 1107989974287270054) (lf 16643981340) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 122609976631447) (lf 124809469067276) (lf 122609976631447) (lf 122609976631447)) (node (lf 2039929) (lf 675618010907705358) (lf 2039929) (lf 2039929))) (node (node (lf 999903581552459926) (lf 1135001673023848492) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105015911243935) (lf 9371972897029367824414) (lf 105015911243935) (lf 105015911243935)) (node (lf 843875) (lf 1022420479841370138) (lf 843875) (lf 843875)) (node (lf 9445881521099734106302) (lf 990876586591076372) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 286727) (lf 3326217) (lf 972880879511109652) (lf 286727)) (node (lf 12013854883) (lf 112159112134708) (lf 12013854883) (lf 12013854883)) (node (lf 11953832472922519257092) (lf 139649520484396) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892455) (lf 1022425978070679588) (lf 1892455) (lf 1892455))) (node (node (lf 1646737) (lf 3440955) (lf 1153024869035114522) (lf 1646737)) (node (lf 33538393350181) (lf 1026932874152804428) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 12482986042) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501029) (lf 1044959920737026108) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940557) (lf 3359083) (lf 999907981544439868) (lf 14026940557)) (node (lf 97318524526761) (lf 783713199668314140) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027448525) (lf 963883576398102606) (lf 14027448525) (lf 14027448525)) (node (lf 2056437) (lf 140746883760140) (lf 2056437) (lf 2056437))) (node (node (lf 102265185853586) (lf 136348502523932) (lf 102265185853586) (lf 102265185853586)) (node (lf 94905178115550791936065562) (lf 126450683035676) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12691900407449987383320) (lf 140752723230734) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 136904835801273) (lf 6125057700878335901710) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1204363) (lf 3293461) (lf 1044956066809085972) (lf 1204363)) (node (lf 10846892702916925472774) (lf 12483354682) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 98531217821735768159698950) (lf 113261375242286) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755045) (lf 1022431475763118118) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13624270987) (lf 3211591) (lf 6936804524210208047140) (lf 13624270987)) (node (lf 103915728511117) (lf 117656670388310) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793800333) (lf 117661435084876) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 124809469526084) (lf 1957999) (lf 1957999))) (node (node (lf 83417800140907063963435012) (lf 3219847) (lf 999920076306743358) (lf 83417800140907063963435012)) (node (lf 12550824099) (lf 927836086473162780) (lf 12550824099) (lf 12550824099)) (node (lf 14564352197) (lf 1035953265466703962) (lf 14564352197) (lf 14564352197)) (node (lf 8389599349) (lf 1153018271025725452) (lf 8389599349) (lf 8389599349))) (node (node (lf 6241361933) (lf 927828393583034398) (lf 6241361933) (lf 6241361933)) (node (lf 9224227823600260169882) (lf 1144052852273938460) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555817037) (lf 124809065988116) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727329366109) (lf 7674701296663068655630) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 122887) (lf 3195173) (lf 1153024868766679062) (lf 122887)) (node (lf 3288670245) (lf 14362386518) (lf 3288670245) (lf 3288670245)) (node (lf 5973286981) (lf 1035923578652721198) (lf 5973286981) (lf 5973286981)) (node (lf 15638241481) (lf 124809469362224) (lf 15638241481) (lf 15638241481))) (node (node (lf 1171471) (lf 3293521) (lf 1153029267886997542) (lf 1171471)) (node (lf 34637904994319) (lf 126452763508826) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300559) (lf 14362083414) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040714415) (lf 140754334384208) (lf 16040714415) (lf 16040714415))) (node (node (lf 118208171532435) (lf 8925904903) (lf 140753059430504) (lf 118208171532435)) (node (lf 16577454265) (lf 102260621656092) (lf 16577454265) (lf 16577454265)) (node (lf 103367511405016791359471638) (lf 1022408384273760268) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800663) (lf 8117459182130410602508) (lf 8523800663) (lf 8523800663))) (node (node (lf 87421577519247) (lf 837764097616855084) (lf 87421577519247) (lf 87421577519247)) (node (lf 16912982202) (lf 139648580960286) (lf 16912982202) (lf 16912982202)) (node (lf 139652943757518) (lf 1022431474689376278) (lf 139652943757518) (lf 139652943757518)) (node (lf 9335178535360133824700) (lf 828744798566531092) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 598033) (lf 3211569) (lf 6936723453919357091866) (lf 598033)) (node (lf 1400875) (lf 15436144742) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 16643981364) (lf 5302231115) (lf 5302231115)) (node (lf 109412288176133264657432618) (lf 1022421581634715708) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7600842271574514024582) (lf 3318163) (lf 1153035865627951152) (lf 7600842271574514024582)) (node (lf 105015105904783) (lf 1035953267681312868) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781587041621250719886) (lf 17046683744) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1071986469257216176) (lf 6051171644292049518604) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 14563877015) (lf 112159112134684) (lf 14563877015) (lf 14563877015)) (node (lf 1107989973884518550) (lf 112156629106716) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 135804116066455) (lf 124804099375118) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466033208) (lf 122055320305678) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6509813789) (lf 11678031918) (lf 6509813789) (lf 6509813789)) (node (lf 17114325167) (lf 95669054717996) (lf 17114325167) (lf 17114325167)) (node (lf 1892579) (lf 1022425977399590938) (lf 1892579) (lf 1892579)) (node (lf 141304359002361) (lf 846766893925957652) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 548875) (lf 3260685) (lf 140750105313300) (lf 548875)) (node (lf 55528894308389) (lf 8926216244) (lf 55528894308389) (lf 55528894308389)) (node (lf 15369543875) (lf 94564443177004) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563297027211302) (lf 124809469263908) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7379454317793767374980) (lf 3195197) (lf 8117540254620284813338) (lf 7379454317793767374980)) (node (lf 90671650296583557193433100) (lf 1144026464464650316) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939107644646129676) (lf 136351925076026) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389500973) (lf 140754334220348) (lf 8389500973) (lf 8389500973))) (node (node (lf 1543675923) (lf 3506539) (lf 1153035866433257532) (lf 1543675923)) (node (lf 11879686313) (lf 918821190502694940) (lf 11879686313) (lf 11879686313)) (node (lf 14027432081) (lf 9298276019115222040654) (lf 14027432081) (lf 14027432081)) (node (lf 2056439) (lf 6936669403027247153164) (lf 2056439) (lf 2056439))) (node (node (lf 1946378261) (lf 138547525812252) (lf 1946378261) (lf 1946378261)) (node (lf 105016045559963) (lf 125351037239324) (lf 105016045559963) (lf 105016045559963)) (node (lf 136903762043081) (lf 124805575901204) (lf 136903762043081) (lf 136903762043081)) (node (lf 9187586568371679461560) (lf 6936723447322287325198) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1597587) (lf 3227927) (lf 7010456384819777716246) (lf 1597587)) (node (lf 10847144907794593103878) (lf 1026922978548154426) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023109831) (lf 125356003328046) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738633) (lf 1044959919260631078) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155085) (lf 3342663) (lf 1153024869706203172) (lf 1155085)) (node (lf 130304812884133) (lf 1026938371845161046) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117504253868195217548) (lf 126457528238156) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735119) (lf 1022431477910601798) (lf 8523735119) (lf 8523735119))) (node (node (lf 10182836931263069331460) (lf 3441021) (lf 999920076843614278) (lf 10182836931263069331460)) (node (lf 33538930286629) (lf 1116987273641295900) (lf 33538930286629) (lf 33538930286629)) (node (lf 16443449541) (lf 1144040757645852768) (lf 16443449541) (lf 16443449541)) (node (lf 8389566517) (lf 7010609501709550452748) (lf 8389566517) (lf 8389566517))) (node (node (lf 51131384569877) (lf 86870479028254) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860085) (lf 10603626526) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398229021) (lf 17181728788) (lf 51133398229021) (lf 51133398229021)) (node (lf 14020088513050138345532) (lf 7305793436785970806798) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1171591) (lf 3211559) (lf 1153025968278323222) (lf 1171591)) (node (lf 7046832169) (lf 1089626) (lf 7046832169) (lf 7046832169)) (node (lf 7047159881) (lf 9298276001523035996206) (lf 7047159881) (lf 7047159881)) (node (lf 16712016041) (lf 846777891659677752) (lf 16712016041) (lf 16712016041))) (node (node (lf 81605370651179753903570950) (lf 3490135) (lf 7231970450385677025328) (lf 81605370651179753903570950)) (node (lf 91277957880799342247591950) (lf 139646903238746) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 131406606508239) (lf 138552827412566) (lf 131406606508239) (lf 131406606508239)) (node (lf 17248936113) (lf 140752723837016) (lf 17248936113) (lf 17248936113))) (node (node (lf 1253401) (lf 126452897726469) (lf 1253401) (lf 1253401)) (node (lf 12819259559) (lf 1144016568389681180) (lf 12819259559) (lf 12819259559)) (node (lf 119311441748119) (lf 1022420478901846028) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130775) (lf 8117540246923703418892) (lf 16712130775) (lf 16712130775))) (node (node (lf 122606218076303) (lf 927836090164428844) (lf 122606218076303) (lf 122606218076303)) (node (lf 34638576082975) (lf 927828391100006430) (lf 34638576082975) (lf 34638576082975)) (node (lf 1144036915261587614) (lf 1044959918186889238) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 1720444884832141374) (lf 990874387567788052) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 79791760605869320014184452) (lf 3375413) (lf 1153018271965249562) (lf 79791760605869320014184452)) (node (lf 3959808043) (lf 16912449541) (lf 3959808043) (lf 3959808043)) (node (lf 6107553867) (lf 1035941170838618164) (lf 6107553867) (lf 6107553867)) (node (lf 1941707) (lf 1130512370738184252) (lf 1941707) (lf 1941707))) (node (node (lf 3288473615) (lf 3514795) (lf 140752387964976) (lf 3288473615)) (node (lf 7010555477762724118670) (lf 1144039658134208517) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 139653278580836) (lf 1712209) (lf 1712209)) (node (lf 974965) (lf 1152999579327774732) (lf 974965) (lf 974965))) (node (node (lf 50029859676187) (lf 117656804573212) (lf 50029859676187) (lf 50029859676187)) (node (lf 1405154423310975000) (lf 963883575726948380) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 9076770979996205891734) (lf 1022408384407977998) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775456473) (lf 7010438366023221690382) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6509797393) (lf 963865986829303854) (lf 6509797393) (lf 6509797393)) (node (lf 1597507) (lf 1144008871808237612) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 124809469181978) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304291885304) (lf 140748494503956) (lf 141304291885304) (lf 141304291885304))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 1044939574134423572) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 126452763508788) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 11677368366) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805324288167) (lf 1022413883576811558) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 2885787659) (lf 3547567) (lf 1153042461221421082) (lf 2885787659)) (node (lf 90673421238059478307602444) (lf 113258623926350) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793849541) (lf 102261024571450) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941709) (lf 124809469476926) (lf 1941709) (lf 1941709))) (node (node (lf 10403111059) (lf 3506547) (lf 999920076172525628) (lf 10403111059)) (node (lf 3959857203) (lf 1035914782559158300) (lf 3959857203) (lf 3959857203)) (node (lf 5839151171) (lf 1144031961552781398) (lf 5839151171) (lf 5839151171)) (node (lf 2056419) (lf 6493992581253686394892) (lf 2056419) (lf 2056419))) (node (node (lf 15944730714125) (lf 774706006252159006) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276715) (lf 139646433230876) (lf 105015911276715) (lf 105015911276715)) (node (lf 1117012018962432152) (lf 103360737280020) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1024123) (lf 7674638246268285353998) (lf 1024123) (lf 1024123)))) (node (node (node (lf 106501) (lf 3375389) (lf 1153011674626949142) (lf 106501)) (node (lf 15503515811) (lf 13690830853) (lf 15503515811) (lf 15503515811)) (node (lf 8486466157489772093574) (lf 139649654702126) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13282196222757367775272) (lf 846773493613166640) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 81000834017446539126980612) (lf 3539277) (lf 6936768496512700645414) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 1117010364392734806) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898083468) (lf 117661569302606) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2089199) (lf 1044959921408114758) (lf 2089199) (lf 2089199))) (node (node (lf 10256777027746147745798) (lf 3359103) (lf 999920077514702928) (lf 10256777027746147745798)) (node (lf 93089501971846011145191444) (lf 426012) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134155184308434) (lf 9298276032309361573990) (lf 134155184308434) (lf 134155184308434)) (node (lf 2040053) (lf 999902480764993548) (lf 2040053) (lf 2040053))) (node (node (lf 2080595983) (lf 1035914784774340638) (lf 2080595983) (lf 2080595983)) (node (lf 33538661785629) (lf 113260301500446) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725987057693) (lf 1022408384944848918) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224653533) (lf 8560181040999756775438) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 57349) (lf 3326247) (lf 999913476552523798) (lf 57349)) (node (lf 12416524455) (lf 1089632) (lf 12416524455) (lf 12416524455)) (node (lf 15638012103) (lf 1144016568389681204) (lf 15638012103) (lf 15638012103)) (node (lf 892971) (lf 1022431476971077688) (lf 892971) (lf 892971))) (node (node (lf 113810124972175) (lf 3277145) (lf 8117414165925346115632) (lf 113810124972175)) (node (lf 97318524510351) (lf 126452763508832) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813078204559) (lf 15435874394) (lf 113813078204559) (lf 113813078204559)) (node (lf 17248919729) (lf 140752723869788) (lf 17248919729) (lf 17248919729))) (node (node (lf 5972893719) (lf 95666437472284) (lf 5972893719) (lf 5972893719)) (node (lf 16577454247) (lf 737308) (lf 16577454247) (lf 16577454247)) (node (lf 135804250415303) (lf 1022425976460066828) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089207) (lf 999920072951300108) (lf 2089207) (lf 2089207))) (node (node (lf 122608365592727) (lf 94567060471852) (lf 122608365592727) (lf 122608365592727)) (node (lf 1432179320012783646) (lf 1134993975838195742) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 6510288977) (lf 1022408385213284378) (lf 6510288977) (lf 6510288977)) (node (lf 141304358887647) (lf 828746997589819412) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1384583) (lf 3178809) (lf 1153022670011826202) (lf 1384583)) (node (lf 11611234443) (lf 17046741118) (lf 11611234443) (lf 11611234443)) (node (lf 13893198019) (lf 6443188276) (lf 13893198019) (lf 13893198019)) (node (lf 1958091) (lf 972880880249536572) (lf 1958091) (lf 1958091))) (node (node (lf 5435957261) (lf 3359079) (lf 1153024871048380472) (lf 5435957261)) (node (lf 8781505959783715618958) (lf 1135033558861054054) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750395977) (lf 138555109113976) (lf 53331750395977) (lf 53331750395977)) (node (lf 974947) (lf 828739301008375820) (lf 974947) (lf 974947))) (node (node (lf 50029725442059) (lf 9060483100) (lf 50029725442059) (lf 50029725442059)) (node (lf 16711622825) (lf 1135020364117164060) (lf 16711622825) (lf 16711622825)) (node (lf 53332287348809) (lf 1022420479036063758) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303956283609) (lf 8117243010447808053262) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1297089471254331408) (lf 1026916381478387758) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 13624713411) (lf 112161729380396) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132901) (lf 1022408385884373028) (lf 130307766132901) (lf 130307766132901)) (node (lf 3416479) (lf 990888681219162132) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548869) (lf 3227913) (lf 855787287454646292) (lf 548869)) (node (lf 11208532131) (lf 425989) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 126455380754476) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 1130506871569350692) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1646725) (lf 3326265) (lf 8117414153830718210074) (lf 1646725)) (node (lf 12550758539) (lf 112159112249420) (lf 12550758539) (lf 12550758539)) (node (lf 51132458688581) (lf 112162668904506) (lf 51132458688581) (lf 51132458688581)) (node (lf 2056363) (lf 122058407960636) (lf 2056363) (lf 2056363))) (node (node (lf 11879456911) (lf 3211625) (lf 7969876248729490063420) (lf 11879456911)) (node (lf 1369121227842879504) (lf 1144052852743716988) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12396644407632502292496) (lf 1135019264605634636) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 679987) (lf 990868890009632780) (lf 679987) (lf 679987))) (node (node (lf 102815008776331) (lf 126452763508764) (lf 102815008776331) (lf 102815008776331)) (node (lf 94905178124558541550665770) (lf 1135024762163740700) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691792317210438467608) (lf 1022438071222370318) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141303956185305) (lf 8117261024846317568014) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1138823) (lf 3195157) (lf 140751447654420) (lf 1138823)) (node (lf 1026915284316102788) (lf 138547525812276) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 98531217785703672605851654) (lf 837765194645454894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 1022421580158320678) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13624254603) (lf 3293509) (lf 7231916400593078714404) (lf 13624254603)) (node (lf 103915460059277) (lf 1135020364721520718) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306960662733) (lf 8486529196882861523002) (lf 130306960662733) (lf 130306960662733)) (node (lf 16980484301) (lf 1022431477776384068) (lf 16980484301) (lf 16980484301))) (node (node (lf 945853788618670227) (lf 3449251) (lf 7969930293024530235454) (lf 945853788618670227)) (node (lf 1532083) (lf 837764092583575580) (lf 1532083) (lf 1532083)) (node (lf 14430134467) (lf 9372081014206750490710) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 1153011673955860492) (lf 1728691) (lf 1728691))) (node (node (lf 4093878293) (lf 10604306462) (lf 4093878293) (lf 4093878293)) (node (lf 9224227824150620029082) (lf 1144040757645852700) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584816600607743361050) (lf 138001863180308) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2089211) (lf 8117414147233648443406) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1351813) (lf 3277089) (lf 7010609507207108591638) (lf 1351813)) (node (lf 3288670247) (lf 13825064967) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 9150548926545760272430) (lf 5973286983) (lf 5973286983)) (node (lf 15638257865) (lf 1022431476434206768) (lf 15638257865) (lf 15638257865))) (node (node (lf 7527046280383705464964) (lf 3178833) (lf 1153022670817132582) (lf 7527046280383705464964)) (node (lf 1433647) (lf 9060483162) (lf 1433647) (lf 1433647)) (node (lf 12322920480632667160590) (lf 138552290541646) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040911023) (lf 124809469624400) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671562903) (lf 3506559) (lf 140752388292696) (lf 10671562903)) (node (lf 12416606359) (lf 138546787024924) (lf 12416606359) (lf 12416606359)) (node (lf 48934106488855) (lf 1022399588180606988) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 8560145011103226118156) (lf 8121147495) (lf 8121147495))) (node (node (lf 17044242358287) (lf 783720902088310828) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100906021037) (lf 126454441230366) (lf 139100906021037) (lf 139100906021037)) (node (lf 122609976598687) (lf 1022421579084578838) (lf 122609976598687) (lf 122609976598687)) (node (lf 9445872513900345131228) (lf 1153042460416114702) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 335877) (lf 3522861) (lf 999889287564787738) (lf 335877)) (node (lf 12416589993) (lf 15301927012) (lf 12416589993) (lf 12416589993)) (node (lf 15638077641) (lf 786484) (lf 15638077641) (lf 15638077641)) (node (lf 811083) (lf 140752723574840) (lf 811083) (lf 811083))) (node (node (lf 7600770206283894702214) (lf 3473755) (lf 1153025970023153712) (lf 7600770206283894702214)) (node (lf 131404458762415) (lf 139646903238752) (lf 131404458762415) (lf 131404458762415)) (node (lf 131406606491791) (lf 15435874400) (lf 131406606491791) (lf 131406606491791)) (node (lf 17248690353) (lf 140753059471464) (lf 17248690353) (lf 17248690353))) (node (node (lf 729113) (lf 1089564) (lf 729113) (lf 729113)) (node (lf 1107989974287270038) (lf 16912449564) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 118211661586583) (lf 1044959917515800588) (lf 118211661586583) (lf 118211661586583)) (node (lf 66527500640313) (lf 846754799297921038) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 999903581552459918) (lf 1144008872278605868) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140200551866543) (lf 9298194927933650157598) (lf 140200551866543) (lf 140200551866543)) (node (lf 811075) (lf 1130506870898262042) (lf 811075) (lf 811075)) (node (lf 9445881521099733975230) (lf 122056125661204) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 548871) (lf 3178765) (lf 990895278289027092) (lf 548871)) (node (lf 8338730055520019054755) (lf 113258623778868) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940559313576148996) (lf 927836087681400876) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273252903) (lf 1022431475628900388) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1384601) (lf 3473723) (lf 8117423161029972967450) (lf 1384601)) (node (lf 26941055082509) (lf 1035940073407561804) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132727140365) (lf 12483035194) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315693645) (lf 1130531062436134972) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027202705) (lf 3391851) (lf 1153030368875036732) (lf 14027202705)) (node (lf 11879702701) (lf 86864908501020) (lf 11879702701) (lf 11879702701)) (node (lf 14027448521) (lf 1026933971449806926) (lf 14027448521) (lf 14027448521)) (node (lf 2007267) (lf 6936651388628737638412) (lf 2007267) (lf 2007267))) (node (node (lf 102265185853578) (lf 138546786828293) (lf 102265185853578) (lf 102265185853578)) (node (lf 94905178124557991190806554) (lf 136347495645212) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564384969) (lf 140754333843470) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302812360920) (lf 7305649321597894688782) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1335435) (lf 3326229) (lf 140752253059092) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 918836587491065914) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211393151171) (lf 117659421818926) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731273498697) (lf 1022435873809694758) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11476885643) (lf 3227975) (lf 8560118002699601379364) (lf 11476885643)) (node (lf 130304812916909) (lf 117656670437462) (lf 130304812916909) (lf 130304812916909)) (node (lf 130305886822541) (lf 13690945612) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735143) (lf 1044959921273897028) (lf 8523735143) (lf 8523735143))) (node (node (lf 10182728842672787832836) (lf 3375485) (lf 140752388079678) (lf 10182728842672787832836)) (node (lf 12550824083) (lf 963864884028997660) (lf 12550824083) (lf 12550824083)) (node (lf 14832787653) (lf 1135043453861691482) (lf 14832787653) (lf 14832787653)) (node (lf 8121131109) (lf 6936804511016068513804) (lf 8121131109) (lf 8121131109))) (node (node (lf 6241624093) (lf 927828393717252126) (lf 6241624093) (lf 6241624093)) (node (lf 1548349) (lf 94568603549726) (lf 1548349) (lf 1548349)) (node (lf 68725987057755) (lf 124809334456340) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020088513050675347548) (lf 8117423154432903200782) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 188423) (lf 3260709) (lf 7674701301061115166742) (lf 188423)) (node (lf 3825541157) (lf 14362001415) (lf 3825541157) (lf 3825541157)) (node (lf 7047028805) (lf 1135002771931267118) (lf 7047028805) (lf 7047028805)) (node (lf 15638241449) (lf 1044959919931719728) (lf 15638241449) (lf 15638241449))) (node (node (lf 43432789811215) (lf 3342673) (lf 6936804530807277813808) (lf 43432789811215)) (node (lf 61027123601455) (lf 136348368306266) (lf 61027123601455) (lf 61027123601455)) (node (lf 122609573945543) (lf 125358687682646) (lf 122609573945543) (lf 122609573945543)) (node (lf 17248936169) (lf 1022438076188426328) (lf 17248936169) (lf 17248936169))) (node (node (lf 14429642899) (lf 1105925) (lf 14429642899) (lf 14429642899)) (node (lf 12416508055) (lf 102261024309276) (lf 12416508055) (lf 12416508055)) (node (lf 12618104419557713690646) (lf 1022413881831981068) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 7986798679) (lf 7969930265536739541004) (lf 7986798679) (lf 7986798679))) (node (node (lf 105014032031895) (lf 11543814188) (lf 105014032031895) (lf 105014032031895)) (node (lf 138551150198956) (lf 918821191442595870) (lf 138551150198956) (lf 138551150198956)) (node (lf 122609909481630) (lf 1022435872735952918) (lf 122609909481630) (lf 122609909481630)) (node (lf 2089087) (lf 846759197344448532) (lf 2089087) (lf 2089087)))) (node (node (node (lf 335897) (lf 3244337) (lf 8117315074638915878938) (lf 335897)) (node (lf 3154485291) (lf 16643981317) (lf 3154485291) (lf 3154485291)) (node (lf 5167996995) (lf 16912449588) (lf 5167996995) (lf 5167996995)) (node (lf 1958125) (lf 882808887701962812) (lf 1958125) (lf 1958125))) (node (node (lf 1187857) (lf 3375457) (lf 1153040263674527792) (lf 1187857)) (node (lf 105015105872015) (lf 1117018060839911524) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125297806) (lf 126459138850916) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153052362329948336) (lf 6493893502061884063756) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 14564139161) (lf 113258623778844) (lf 14564139161) (lf 14564139161)) (node (lf 1515577) (lf 1026932871938015260) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 1022399588314824718) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956300009) (lf 140747017977870) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 6509813785) (lf 11678048302) (lf 6509813785) (lf 6509813785)) (node (lf 17114325151) (lf 11543150636) (lf 17114325151) (lf 17114325151)) (node (lf 1859779) (lf 1022431474957811738) (lf 1859779) (lf 1859779)) (node (lf 17249067261) (lf 855774093314916372) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 286739) (lf 3293453) (lf 882809985133166612) (lf 286739)) (node (lf 55528894341157) (lf 8926265396) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758963909) (lf 1035922479141093420) (lf 13758963909) (lf 13758963909)) (node (lf 131407277777095) (lf 1044959919126413348) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1138699) (lf 3277117) (lf 1153040262198132762) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 963883578881130574) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082885) (lf 138550948364346) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 1022424880303865918) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812111379) (lf 3285391) (lf 8117540273311982485564) (lf 1812111379)) (node (lf 11879686289) (lf 86867458637852) (lf 11879686289) (lf 11879686289)) (node (lf 941365585509941392) (lf 117654187360342) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023651) (lf 8117261023746805940236) (lf 2023651) (lf 2023651))) (node (node (lf 1946378253) (lf 139646903238684) (lf 1946378253) (lf 1946378253)) (node (lf 103916399648939) (lf 126450683084828) (lf 103916399648939) (lf 103916399648939)) (node (lf 136903762043033) (lf 124805710135316) (lf 136903762043033) (lf 136903762043033)) (node (lf 9445854497302006923448) (lf 999890386271125518) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1597603) (lf 3277079) (lf 8117261029244364079126) (lf 1597603)) (node (lf 15503532199) (lf 1135009369605242938) (lf 15503532199) (lf 15503532199)) (node (lf 7896134315035445444742) (lf 126455514972206) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500738601) (lf 140752723427366) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 42334217805837) (lf 3375437) (lf 1153025969217847332) (lf 42334217805837)) (node (lf 130303739076749) (lf 1035945570965700694) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 136353133035596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735087) (lf 1022435875957178438) (lf 8523735087) (lf 8523735087))) (node (node (lf 1237015) (lf 3473789) (lf 1153042464174211142) (lf 1237015)) (node (lf 33538930286613) (lf 1144008871808172060) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443482309) (lf 1144052852273938528) (lf 16443482309) (lf 16443482309)) (node (lf 7852564533) (lf 7674692288364302270476) (lf 7852564533) (lf 7852564533))) (node (node (lf 85837127663780156267462668) (lf 86870344859678) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33539064438813) (lf 102265185058846) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718605853) (lf 17181925396) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852565098911132447113276) (lf 8560172033800502018062) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1237127) (lf 3227943) (lf 7305793441184017317910) (lf 1237127)) (node (lf 7046897705) (lf 737287) (lf 7046897705) (lf 7046897705)) (node (lf 13490512069) (lf 9372080992216517935150) (lf 13490512069) (lf 13490512069)) (node (lf 9150634525732254580904) (lf 1022420481854636088) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81605370723237347941498886) (lf 3178841) (lf 7305757426680649449520) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169870) (lf 139647037456474) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609573945487) (lf 139652339056726) (lf 122609573945487) (lf 122609573945487)) (node (lf 16040730801) (lf 140754334449752) (lf 16040730801) (lf 16040730801))) (node (node (lf 1677910037) (lf 86870344319004) (lf 1677910037) (lf 1677910037)) (node (lf 12819259543) (lf 13690830876) (lf 12819259543) (lf 12819259543)) (node (lf 122610110881991) (lf 1130506869958737932) (lf 122610110881991) (lf 122610110881991)) (node (lf 2040055) (lf 999917873928011788) (lf 2040055) (lf 2040055))) (node (node (lf 122608365592731) (lf 963864887183458348) (lf 122608365592731) (lf 122608365592731)) (node (lf 69823216705583) (lf 86867861782558) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332555800657) (lf 140752723296278) (lf 53332555800657) (lf 53332555800657)) (node (lf 1720444884832075838) (lf 122055857192980) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1106053) (lf 3424565) (lf 6936804518712649908250) (lf 1106053)) (node (lf 11745468587) (lf 16912523388) (lf 11745468587) (lf 11745468587)) (node (lf 13893214411) (lf 117654187327540) (lf 13893214411) (lf 13893214411)) (node (lf 1941675) (lf 936852083230507068) (lf 1941675) (lf 1941675))) (node (node (lf 5435957263) (lf 3375461) (lf 1153049059767681072) (lf 5435957263)) (node (lf 8781505959783715651750) (lf 1144039658604183652) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412365) (lf 136354877866086) (lf 53331750412365) (lf 53331750412365)) (node (lf 958563) (lf 693631310173995020) (lf 958563) (lf 958563))) (node (node (lf 32437539397651) (lf 8926216220) (lf 32437539397651) (lf 32437539397651)) (node (lf 11511308765289616048152) (lf 113255738097692) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798002144061472918) (lf 1022413881966198798) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775456441) (lf 7305586271203111387150) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1297053187236364304) (lf 95666437832750) (lf 1297053187236364304) (lf 1297053187236364304)) (node (lf 4765294659) (lf 102266124582956) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 138003608715290) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162371) (lf 828753594659684372) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3260687) (lf 140750239547412) (lf 1138821)) (node (lf 774711505958748292) (lf 126452897726516) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1630279) (lf 95663954493486) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 1022418281623388198) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812062219) (lf 3178821) (lf 140752387784730) (lf 1812062219)) (node (lf 103915728511147) (lf 113258758144078) (lf 103915728511147) (lf 103915728511147)) (node (lf 112713566560397) (lf 1026922976333479994) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941677) (lf 1044959920871243838) (lf 1941677) (lf 1941677))) (node (node (lf 12013723795) (lf 3252619) (lf 8560280145480326545468) (lf 12013723795)) (node (lf 3557187619) (lf 1116979577059786780) (lf 3557187619) (lf 3557187619)) (node (lf 6107586579) (lf 9298185951520720978006) (lf 6107586579) (lf 6107586579)) (node (lf 2056403) (lf 6789140486433576091660) (lf 2056403) (lf 2056403))) (node (node (lf 33537051025429) (lf 86870344499230) (lf 33537051025429) (lf 33537051025429)) (node (lf 105015911276699) (lf 1035953265466703900) (lf 105015911276699) (lf 105015911276699)) (node (lf 50033349713947) (lf 124807186710548) (lf 50033349713947) (lf 50033349713947)) (node (lf 1040507) (lf 8117360104038119899150) (lf 1040507) (lf 1040507)))) (node (node (node (lf 172037) (lf 3522845) (lf 1153012774138593302) (lf 172037)) (node (lf 15503581351) (lf 13691297868) (lf 15503581351) (lf 15503581351)) (node (lf 8486466157489704943750) (lf 918829987535618094) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196222757233557544) (lf 1022420481317765168) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 81000834017453136398098436) (lf 3359055) (lf 999895885439959078) (lf 81000834017453136398098436)) (node (lf 8707655931444491223180) (lf 1135024762768031830) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 13825163342) (lf 1695823) (lf 1695823)) (node (lf 1958095) (lf 140752723689542) (lf 1958095) (lf 1958095))) (node (node (lf 10256777031044749778950) (lf 3383707) (lf 1153042464845299792) (lf 10256777031044749778950)) (node (lf 93091568025198314593337380) (lf 112155286732828) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134154915823812) (lf 9372081023002843512934) (lf 134154915823812) (lf 134154915823812)) (node (lf 16980549861) (lf 8560136003903971360780) (lf 16980549861) (lf 16980549861))) (node (node (lf 4228112411) (lf 1116979577932939294) (lf 4228112411) (lf 4228112411)) (node (lf 68723570810925) (lf 117658348077086) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718491165) (lf 1022418280549646358) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304224653501) (lf 1153030365788028942) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 139271) (lf 3375405) (lf 999920073622388758) (lf 139271)) (node (lf 15637749927) (lf 786439) (lf 15637749927) (lf 15637749927)) (node (lf 14027399365) (lf 13690830900) (lf 14027399365) (lf 14027399365)) (node (lf 909411) (lf 1022435875017654328) (lf 909411) (lf 909411))) (node (node (lf 96217938911371) (lf 3342681) (lf 999902483180912688) (lf 96217938911371)) (node (lf 105015240155303) (lf 126452897726560) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609439694991) (lf 16643981402) (lf 122609439694991) (lf 122609439694991)) (node (lf 15906513073) (lf 140754334482524) (lf 15906513073) (lf 15906513073))) (node (node (lf 204821) (lf 8925904924) (lf 204821) (lf 204821)) (node (lf 16577454231) (lf 786460) (lf 16577454231) (lf 16577454231)) (node (lf 119311441649815) (lf 1022431474018287628) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 8560280119092047478796) (lf 16577781975) (lf 16577781975))) (node (node (lf 122608365592719) (lf 1026915281966759980) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325103) (lf 1144001175227154462) (lf 12819325103) (lf 12819325103)) (node (lf 1585320401323098192) (lf 1022413882771505178) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304358756543) (lf 846761396367736852) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1646727) (lf 3211577) (lf 7010609509406131847194) (lf 1646727)) (node (lf 11745452195) (lf 17046683655) (lf 11745452195) (lf 11745452195)) (node (lf 13893197963) (lf 125351037239348) (lf 13893197963) (lf 13893197963)) (node (lf 1958059) (lf 1022435875286089788) (lf 1958059) (lf 1958059))) (node (node (lf 401425) (lf 3408231) (lf 140752388030520) (lf 401425)) (node (lf 8781505959233624260750) (lf 1135033558995271782) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395921) (lf 139654620758136) (lf 53331750395921) (lf 53331750395921)) (node (lf 974931) (lf 846753699786293260) (lf 974931) (lf 974931))) (node (node (lf 50031738724379) (lf 125351036682245) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622809) (lf 1144027563506122780) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769431) (lf 1022424877082640398) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956283577) (lf 999881590177972238) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1297089471254298640) (lf 1035923580867362862) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 13624729795) (lf 117659287601196) (lf 13624729795) (lf 13624729795)) (node (lf 134705812644037) (lf 1022413883442593828) (lf 134705812644037) (lf 134705812644037)) (node (lf 3514795) (lf 140749299908628) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90119) (lf 3260681) (lf 882808885621522452) (lf 90119)) (node (lf 11476967587) (lf 1089588) (lf 11476967587) (lf 11476967587)) (node (lf 55530505150531) (lf 136350985551916) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003056068993060733092) (lf 1022421580024102948) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1253521) (lf 3359035) (lf 999902481704517658) (lf 1253521)) (node (lf 6862972516324592599178) (lf 112159112298572) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 42336231399437) (lf 113262180548666) (lf 42336231399437) (lf 42336231399437)) (node (lf 1663147) (lf 124809469460540) (lf 1663147) (lf 1663147))) (node (node (lf 14026940559) (lf 3309929) (lf 1153029269363392572) (lf 14026940559)) (node (lf 1369121227842846736) (lf 1144052852877934716) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12396644407632502259728) (lf 1135019264605683788) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 111830139851395718072385586) (lf 122055186087948) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 837756402512576650) (lf 126452897726492) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94905178124558541550665754) (lf 1144031961552699420) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12691900403601495359512) (lf 124809469083662) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141303956185273) (lf 999883789201260558) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1204359) (lf 3227925) (lf 140751984590868) (lf 1204359)) (node (lf 1368103) (lf 139646903238708) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 9150422825756193669166) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 1022424878693253158) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403045515) (lf 3342661) (lf 8560081973902582349860) (lf 10403045515)) (node (lf 103915728511141) (lf 1144027563976278094) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301325) (lf 9372080998813587701818) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484269) (lf 1022435875822960708) (lf 16980484269) (lf 16980484269))) (node (node (lf 29139004465171) (lf 3473785) (lf 8117504245614475083838) (lf 29139004465171)) (node (lf 1466531) (lf 11543085084) (lf 1466531) (lf 1466531)) (node (lf 14430134419) (lf 138546787385434) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 6936768482219049484300) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6241361941) (lf 918821194328277022) (lf 6241361941) (lf 6241361941)) (node (lf 9224227824150619963546) (lf 1135043453861691420) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12765696388194831515674) (lf 124807857881108) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2056379) (lf 999902480899211278) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1613957) (lf 3326241) (lf 8117414151631694954518) (lf 1613957)) (node (lf 3825541159) (lf 13825531982) (lf 3825541159) (lf 3825541159)) (node (lf 7047028807) (lf 9298122879135705120814) (lf 7047028807) (lf 7047028807)) (node (lf 15638257833) (lf 1022435874480783408) (lf 15638257833) (lf 15638257833))) (node (node (lf 918828891447050372) (lf 3244369) (lf 1153024869840420902) (lf 918828891447050372)) (node (lf 34637904994343) (lf 125353251864666) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858300615) (lf 139651802185806) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718415) (lf 1044959922079203408) (lf 17114718415) (lf 17114718415))) (node (node (lf 14429659287) (lf 3539327) (lf 1044957174105440348) (lf 14429659287)) (node (lf 12819308711) (lf 12482723868) (lf 12819308711) (lf 12819308711)) (node (lf 12618104419557713788998) (lf 1022401787203895308) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121147479) (lf 1153025967607234572) (lf 8121147479) (lf 8121147479))) (node (node (lf 34636696870927) (lf 94566925893676) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685099180) (lf 136350046027806) (lf 12685099180) (lf 12685099180)) (node (lf 140202699579551) (lf 1022424877619511318) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872513900345131196) (lf 140752387686414) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 204817) (lf 3457327) (lf 1153011674895384602) (lf 204817)) (node (lf 15637815465) (lf 15435874309) (lf 15637815465) (lf 15637815465)) (node (lf 15638143177) (lf 15301640244) (lf 15638143177) (lf 15638143177)) (node (lf 811051) (lf 140754334187576) (lf 811051) (lf 811051))) (node (node (lf 7600842263877932630150) (lf 3490139) (lf 1153029268558086192) (lf 7600842263877932630150)) (node (lf 131403519221903) (lf 139647037456480) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125297862) (lf 16643981408) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153052362330144976) (lf 140754334580840) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 5973155865) (lf 229383) (lf 5973155865) (lf 5973155865)) (node (lf 1107986675349635222) (lf 17046683676) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 135804653068487) (lf 140752723214348) (lf 135804653068487) (lf 135804653068487)) (node (lf 13872496543863466164312) (lf 855761998686879758) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 999903581552427150) (lf 95666437521454) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140200551866527) (lf 9371981904228622581790) (lf 140200551866527) (lf 140200551866527)) (node (lf 811043) (lf 1022421579353014298) (lf 811043) (lf 811043)) (node (lf 9445881521099197104318) (lf 140747823333396) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 155659) (lf 3195149) (lf 122058407641108) (lf 155659)) (node (lf 1351717) (lf 113258757996596) (lf 1351717) (lf 1351717)) (node (lf 11953940561512800755716) (lf 963864884700430380) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108203214782563847118798918) (lf 1022435873675477028) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1646745) (lf 3506491) (lf 999903581216161818) (lf 1646745)) (node (lf 33538393350157) (lf 1117004866700378188) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947140) (lf 125356808634426) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693613) (lf 140750105632828) (lf 7315693613) (lf 7315693613))) (node (node (lf 936845489248256140) (lf 3441003) (lf 8117504244514963456060) (lf 936845489248256140)) (node (lf 11879702697) (lf 837756396002066460) (lf 11879702697) (lf 11879702697)) (node (lf 14027448465) (lf 1135020364117311566) (lf 14027448465) (lf 14027448465)) (node (lf 2007251) (lf 8117243009348296425484) (lf 2007251) (lf 2007251))) (node (node (lf 102264984453258) (lf 138547391594524) (lf 102264984453258) (lf 102264984453258)) (node (lf 105016045559987) (lf 138546787336220) (lf 105016045559987) (lf 105016045559987)) (node (lf 16711885015) (lf 124804636262420) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812360888) (lf 8560027918612425900046) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1597579) (lf 3162391) (lf 17181687828) (lf 1597579)) (node (lf 10847144904496058220550) (lf 927843786745823290) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127007486173379) (lf 11677679662) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500755017) (lf 1022438072832983078) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13624369291) (lf 3260743) (lf 7010609514903689986084) (lf 13624369291)) (node (lf 130304007577741) (lf 117656804655190) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629901) (lf 13690994764) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927759) (lf 140752723673156) (lf 7449927759) (lf 7449927759))) (node (node (lf 10182836929063844724740) (lf 3391869) (lf 1153030369411907652) (lf 10182836929063844724740)) (node (lf 33538930286643) (lf 94564040146972) (lf 33538930286643) (lf 33538930286643)) (node (lf 14832836805) (lf 1144052852273938522) (lf 14832836805) (lf 14832836805)) (node (lf 8121131061) (lf 8117396131735627300876) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537050976269) (lf 963857190602063902) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504365) (lf 95668115193886) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555816989) (lf 15235530772) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020088513050675347516) (lf 999903580410855438) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 319495) (lf 3309861) (lf 8117423158830949711894) (lf 319495)) (node (lf 7046766629) (lf 14362402902) (lf 7046766629) (lf 7046766629)) (node (lf 5973352521) (lf 9150620984139798331438) (lf 5973352521) (lf 5973352521)) (node (lf 136904835899593) (lf 140752723509296) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 43433863667727) (lf 3424599) (lf 8560118009296671146032) (lf 43433863667727)) (node (lf 34637770743823) (lf 138547391594586) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405666967751) (lf 126458199326806) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040927409) (lf 124809469689944) (lf 16040927409) (lf 16040927409))) (node (node (lf 14429708439) (lf 1089543) (lf 14429708439) (lf 14429708439)) (node (lf 16577405095) (lf 1026922976333217820) (lf 16577405095) (lf 16577405095)) (node (lf 12618104419007622332438) (lf 1022418279878557708) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114800375) (lf 8117504218126684389388) (lf 17114800375) (lf 17114800375))) (node (node (lf 122606218076311) (lf 11543830572) (lf 122606218076311) (lf 122606218076311)) (node (lf 16912982188) (lf 9298077834343338311710) (lf 16912982188) (lf 16912982188)) (node (lf 139652943757470) (lf 1022438071759241238) (lf 139652943757470) (lf 139652943757470)) (node (lf 1720444884832141422) (lf 855766396733407252) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 598041) (lf 3260721) (lf 6936768489915630878746) (lf 598041)) (node (lf 3020251171) (lf 16644087928) (lf 3020251171) (lf 3020251171)) (node (lf 6107537483) (lf 17046683700) (lf 6107537483) (lf 6107537483)) (node (lf 1941731) (lf 1022424880169648188) (lf 1941731) (lf 1941731))) (node (node (lf 1140973581) (lf 3408225) (lf 999920075367219248) (lf 1140973581)) (node (lf 131403384938639) (lf 1117018059967332359) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125265038) (lf 136354743648356) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153052362061512880) (lf 7674485122781442850828) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1269787) (lf 113258757996572) (lf 1269787) (lf 1269787)) (node (lf 66524279119913) (lf 1117004865827602460) (lf 66524279119913) (lf 66524279119913)) (node (lf 8191327264458147414166) (lf 1022401787338113038) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956299993) (lf 5682272792713718054926) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 6509813777) (lf 918829990421299246) (lf 6509813777) (lf 6509813777)) (node (lf 140200551768223) (lf 963864884029063212) (lf 140200551768223) (lf 140200551768223)) (node (lf 1859747) (lf 1022435873004388378) (lf 1859747) (lf 1859747)) (node (lf 17249067257) (lf 882795691481792532) (lf 17249067257) (lf 17249067257))))) (node (node (node (node (lf 548883) (lf 3162383) (lf 990896377800671252) (lf 548883)) (node (lf 88253503491431971867082756) (lf 125353251864628) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369576645) (lf 1135001672419639340) (lf 15369576645) (lf 15369576645)) (node (lf 131407277777063) (lf 140752723410980) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1006739467) (lf 3309887) (lf 999920073890824218) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 963883579015348302) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301387) (lf 139650460008506) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941733) (lf 1022431477373730878) (lf 1941733) (lf 1941733))) (node (node (lf 1812127763) (lf 3482023) (lf 999917877149237308) (lf 1812127763)) (node (lf 797232803100295312) (lf 86867861291036) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1728595) (lf 1035945568885276758) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 999883789067042828) (lf 2023635) (lf 2023635))) (node (node (lf 4093878299) (lf 139646432673799) (lf 4093878299) (lf 4093878299)) (node (lf 103916399648923) (lf 136347495694364) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711885001) (lf 124806381305876) (lf 16711885001) (lf 16711885001)) (node (lf 9445854496202495295672) (lf 1153012773601722382) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 7158066364012550996100) (lf 3293463) (lf 999883789738131478) (lf 7158066364012550996100)) (node (lf 11745419427) (lf 1135009369739460666) (lf 11745419427) (lf 11745419427)) (node (lf 8486430125394151096454) (lf 136351119769646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282128667113555558440) (lf 140754334040102) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 80999653353768227677749252) (lf 3457357) (lf 999907979933827108) (lf 80999653353768227677749252)) (node (lf 130304812884109) (lf 1035945571099918422) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132620) (lf 138552156323916) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449731119) (lf 1022438074980466758) (lf 7449731119) (lf 7449731119))) (node (node (lf 10256524826167014998022) (lf 3506557) (lf 999917878491414608) (lf 10256524826167014998022)) (node (lf 31339638464533) (lf 11677319196) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269854691524) (lf 9371981942711529554020) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16980582645) (lf 7969840193544191967244) (lf 16980582645) (lf 16980582645))) (node (node (lf 1302559) (lf 86870479077406) (lf 1302559) (lf 1302559)) (node (lf 68723570860077) (lf 837756398552432670) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057741) (lf 1022401787874983958) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304224719069) (lf 1153029266276384782) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1368199) (lf 3260711) (lf 1153029266813255702) (lf 1368199)) (node (lf 11342766245) (lf 1106010) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 12482723892) (lf 14027399367) (lf 14027399367)) (node (lf 909421) (lf 1022424879901212728) (lf 909421) (lf 909421))) (node (node (lf 81605370723245044590043142) (lf 3211609) (lf 7674692308155511570480) (lf 81605370723245044590043142)) (node (lf 91277957943849737030778894) (lf 125351037239301) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405666967695) (lf 786522) (lf 131405666967695) (lf 131405666967695)) (node (lf 17248919785) (lf 124809469722716) (lf 17248919785) (lf 17248919785))) (node (node (lf 204823) (lf 86870478536732) (lf 204823) (lf 204823)) (node (lf 12013854871) (lf 13825064988) (lf 12013854871) (lf 12013854871)) (node (lf 135804653084887) (lf 1022421578413490188) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114783975) (lf 8560262104693537964044) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014031999119) (lf 94566926204972) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705567) (lf 1026907583170691102) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321753) (lf 140754333909014) (lf 6510321753) (lf 6510321753)) (node (lf 14093884496544902529086) (lf 140747554865172) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1187975) (lf 3473717) (lf 8117396139432208695322) (lf 1187975)) (node (lf 11611234467) (lf 16912539772) (lf 11611234467) (lf 11611234467)) (node (lf 13758980291) (lf 1117010363385823284) (lf 13758980291) (lf 13758980291)) (node (lf 1958115) (lf 1022431477239513148) (lf 1958115) (lf 1958115))) (node (node (lf 139277) (lf 3424613) (lf 7010609525898806263864) (lf 139277)) (node (lf 8781442908838841073806) (lf 1144039658134208519) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750412361) (lf 138553901154406) (lf 53331750412361) (lf 53331750412361)) (node (lf 958547) (lf 738667307118788620) (lf 958547) (lf 958547))) (node (node (lf 50029725442067) (lf 8926265372) (lf 50029725442067) (lf 50029725442067)) (node (lf 1405189058262794264) (lf 1026933971449659420) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 9076798001593970114710) (lf 1022418280012775438) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775325369) (lf 7674521152677973508110) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10625756948515482959888) (lf 95666437881902) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 5033746499) (lf 837764095133827116) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304280612) (lf 1044959918455324698) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195139) (lf 846767993437601812) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 891820483057057812) (lf 1204357)) (node (lf 8412490009117514285188) (lf 136348368306228) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630687899719) (lf 102266258800686) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 846767996055027750) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9597722763) (lf 3195205) (lf 1153012775078117412) (lf 9597722763)) (node (lf 97318390292621) (lf 1026933973664432206) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849485) (lf 1026922976333529146) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980484325) (lf 140752723623998) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161207443) (lf 3375481) (lf 1153042463503122492) (lf 14161207443)) (node (lf 3557187603) (lf 1134993975837704220) (lf 3557187603) (lf 3557187603)) (node (lf 1761491) (lf 9150621006130030886998) (lf 1761491) (lf 1761491)) (node (lf 2056371) (lf 6936714439023520940044) (lf 2056371) (lf 2056371))) (node (node (lf 51129237069845) (lf 10603446277) (lf 51129237069845) (lf 51129237069845)) (node (lf 105015911211163) (lf 1144039658134208540) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696388745191374922) (lf 138001326243860) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1007707) (lf 999895883829346318) (lf 1007707) (lf 1007707)))) (node (node (node (lf 303109) (lf 3178785) (lf 6936768487716607623190) (lf 303109)) (node (lf 8486285992611741450374) (lf 13691314252) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 918829987938271278) (lf 1646665) (lf 1646665)) (node (lf 15638257893) (lf 1130506872374657072) (lf 15638257893) (lf 15638257893))) (node (node (lf 112711552835723) (lf 3408207) (lf 8560081975002093977638) (lf 112711552835723)) (node (lf 8707709976289488486540) (lf 1135024762902249558) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523106831) (lf 13825212494) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958063) (lf 140754334302278) (lf 1958063) (lf 1958063))) (node (node (lf 10256777031044682629126) (lf 3408255) (lf 140752388227152) (lf 10256777031044682629126)) (node (lf 93091568025196665124454420) (lf 125351036878876) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134155184259268) (lf 138001326563388) (lf 134155184259268) (lf 134155184259268)) (node (lf 2072821) (lf 1153024868095590412) (lf 2072821) (lf 2072821))) (node (node (lf 2080563215) (lf 1116979578067157022) (lf 2080563215) (lf 2080563215)) (node (lf 68723570810909) (lf 10603937822) (lf 68723570810909) (lf 68723570810909)) (node (lf 16980353229) (lf 846759199962005526) (lf 16980353229) (lf 16980353229)) (node (lf 141304224522429) (lf 8117540248023215046670) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 204807) (lf 3440941) (lf 1153042460952985622) (lf 204807)) (node (lf 11879653541) (lf 1106016) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 13825065012) (lf 14564270277) (lf 14564270277)) (node (lf 1007727) (lf 1022438074040942648) (lf 1007727) (lf 1007727))) (node (node (lf 113810124955787) (lf 3359067) (lf 8560136023695180660784) (lf 113810124955787)) (node (lf 97318524477583) (lf 136348368306272) (lf 97318524477583) (lf 97318524477583)) (node (lf 131406606491847) (lf 16912449626) (lf 131406606491847) (lf 131406606491847)) (node (lf 17248886993) (lf 127558584352872) (lf 17248886993) (lf 17248886993))) (node (node (lf 3825410069) (lf 3489890311) (lf 3825410069) (lf 3825410069)) (node (lf 16577257623) (lf 15301640220) (lf 16577257623) (lf 16577257623)) (node (lf 135804250415255) (lf 1022435872064864268) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023655) (lf 1153042460281896972) (lf 2023655) (lf 2023655))) (node (node (lf 855771350710796430) (lf 1035922481221517356) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819325087) (lf 1134993975838244894) (lf 12819325087) (lf 12819325087)) (node (lf 1859683) (lf 1022418280818081818) (lf 1859683) (lf 1859683)) (node (lf 140204310257855) (lf 882790193923571732) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1187973) (lf 3227961) (lf 7231970438291049119770) (lf 1187973)) (node (lf 12550791339) (lf 17046757502) (lf 12550791339) (lf 12550791339)) (node (lf 927853687049044106) (lf 126450683084852) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859787) (lf 1130522266342981692) (lf 1859787) (lf 1859787))) (node (node (lf 663569) (lf 3424615) (lf 7969849227131725791292) (lf 663569)) (node (lf 1450033) (lf 1144040758115811430) (lf 1450033) (lf 1450033)) (node (lf 12396644407632502292552) (lf 139654889193596) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 974899) (lf 855760899175251980) (lf 974899) (lf 974899))) (node (node (lf 50031738740763) (lf 125353251864604) (lf 50031738740763) (lf 50031738740763)) (node (lf 136351858360472) (lf 1026938369496236060) (lf 136351858360472) (lf 136351858360472)) (node (lf 53332287348761) (lf 1022425976594284558) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905641238745) (lf 1153003977508569102) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1297089471120080912) (lf 1116988374025961518) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 14161600707) (lf 11543461932) (lf 14161600707) (lf 14161600707)) (node (lf 134705812644005) (lf 1022418281489170468) (lf 134705812644005) (lf 134705812644005)) (node (lf 3383707) (lf 846777889042399252) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p38440 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39ca95cc7130cf21c2c32886e719e3118c3c64c8fa5523a4c67887a7191d33c667883b916bd467e95487a7256e3a4c3248cf10c92467a95bc7130e161e340b6878ea33f467c1d98c8ea56b1c2c389878f0ca2194c3c887a50d0619e4771858f0b964ad404991a700a613aa95ac7a7062a0f22959c5990f214ac62c792af8b963b8a564cac9158e024a956c84b10054aae2c5880780e6201c46d52a98f4e0f2a951d2a310094a9e22781650bb6162c28492a591b24a8e48e88c6a5430c54049529f80a60bf294ecaf515f2024a94dc10701254a660b6809291cf163c2b8418d8e9614642d088e711e6223c4a283890cc61f5a0c5c18d0056062a94bc271076e0e2294ac30d25271afc17c529187124a2c2d3454186d60d8c08d816902a114e629c870f0a814a3e1ff83f90a6d4a36196832b241148863d286c924414a2e448889b11d14a263d287570d821f8a92cd2590fc5233e49288cea323464448648c391e6230a943c16d04ca4a160868092a507226c4484901922e2402940c4330c4549fe49d88870fa31e743e886ff070949f68c9892ca4f714642cf52798f4205fc2d152778f4e1f1c38883a2917b24f445e46138bc6184a93ac7490d5a1f3a939c10501c949c6210860ea40723c4901526f8b721a5405a918ea4db09941bf526b8ad20daa934c50b09d5499e23a84b0a4331184049490d91c2243490c5265908a498e403807290ff247443f488391d6220a930c5190a91497e30e8654a4bb1a6c373525b8ffe1f3a92cc7190745495e35f86eca4ab244433552538d761f82497c7590fc11fee3fd892ea3c70c948f647ff8b6a1e7c49d893f0ffe1fec49688e123c619643d9525182de48da8fac79f08de1a448fa524f8ffe24b43d7524d84fe1a22925d2090d11491e3cf88f1248e480a924c27923c9491e46f87cf0ffe1bcc49687aca48b24f446f52038f3e168c2d0866124051f563ce87d4a48710cc8a952418d661f523f3c6bb0fcd23c63cd893b127e1ffc3fd892d11c249023fec7fd11e145963d39164a483168c2d086590dee1eb291fc11b031148f6142818523ff0f7c8ff523b8d321a2291cc73f0a7547963d3832523c948de3d3832507be0e928adc7a722b5489634992250f9d48d62908523006d48ce3d383e70fd148c63d383e1229d15d63b0814f06d515be2ba87170add48be35e8688a45b11f423d8036a4571e743a486ad0fa148a62f586c308661d74313522788ea47da912d1eb0f65488e3f687e2a4430f943f1521f87d61f8a90ec25d04ae181290dc5eb0bde08fa90cc59f0e0219aa90bc49123c222d4380890b8ffe242c33552158cd624b449e890aa4271ff447352118d2216c4907c79d241a1eb48bfc92d0ffe237c49d917ea41b11cc359879d0de61bdc3e792070b3d482e49888e0a41311e423b8036a40f4644470520580660622200c0af0802048c01b51e9a3d22502901c6fd0f9d48062f685ef006d47fe3d38325075547f63a587cea3f724d445bc917116d47e628f8572a3ef1aa48d751f5927e1fec470893b0ffe24b42d887ad0dee167a8f9c79d0fa140762f4873d0d3e18127a3d01d03463d1a8f8c0e104fe0f8c17c51ef8bd21a8c8d751ed8ec2053c1b251eba3b224ea8f4c92511fd184e210861291a3240448b88d0a3cf19ac4728917122147961ef83a2a31346243eb51e38f3e16d42cf86f70f611f3e3ce87cea3c3167c24891df91be24f445a51dd82da0dfa8edc8df23b324f44964867922e219a8ebc37700e62204403c915100d47561948727023e0d928e9c3f9086d47460228257040a0882060c043055603028e7c15d022a04ac0fc91cd904a24ac42051cb81ee07d2032c06900ca026405b51c98ec205428e3c6bf0192030434d80a505021a228a9c75f22a5471638c87250ad9470e2a885570e4d47062f5861f0d1146fe102821ca37b01641fe8475086946ee2648514a373015c13a8277047d46de2f485ed083546d626c83fd086946c68d891b3087610e426683f9096146ce22a8457096146c626c9150a35f1e9c13c8688a35b05b423391a8a357010c15a84a9018946a602b825b012515862b385610e4d469e02c845b012546960918188a347468406186a90575468602180c0909724ac425519f8c92319a454c929115146763cd8887111e1ffc3fe892d11ce16842d186f70cb21ed28cdc7050b49466613c82c105760ea405091978212030a8cac7a30d3e1cf43e3491388ca024a45cc8b90cd61ff44895193927a221a8c8c7fb127d07a60a781e8a31f13d42358490a31b10b401b48898f3a222444787fb0ffa24fc47387cf0cc2168a8b4c69522d1462e3ce83d50d6a09cc3ea9189a2da0e228b1c5e10e6a1a3c8b151878a3e053c2b851858bd2180a8c1c833123a206a8c0c7610e4d45fe3ce86b308e61f3c37e859ea2fb117c3c6517b82fe0e328bcc3250e4d45de8ab88eca2eb17a420c8608a2e71ccc34983bd0f5d45c63d38325074545be3ce87d30faa1bcc32b87aea2bf0e1c37c915ea2db24fc8b5c931111145a605a8298a2cf0c6c1c25165864a09fc1d15163842a17e28b0c4f50bb9457e1c4865b0f5d45763ce88df11c21ffc3fd892d127e1eb432b87cea2b70c941d251598cd624fc498890ca2af24f449d51558e7e1f2a8a9c5eb0d8a08f4313515187fa10f28a7c75b0fd1453623584210981) (ReplayFast.packedGroup 6 0x121c2418d5c9dc73fb40d18f209dab0cf447c891710ed3b2e1e490b29d7f0c941ee8eb1879e0e8a750c043008a0c3413a82bc9ccf0a5447b892510bd388e392853c9c3308547014db5848638ca6b4d2bf00e5323e16d82e307552a5e7c58f8f0c1a3e3251ac07f01060c5a500c0f10086011407b8eea921f1aec3f1490d8cfa0af247fc6b90c491e662f48798917f0c941b147998e72192430142018402010c02280471c46190c3148c8f25721e943cc86850d0619e43d38a9709e61b8c15e88ff0a1612e42d488bf121a35a44f2490d8d1635a44e9920f13ad22fe2f08acf160a28d457d89e3154a09c43a486ad0d1e11cc4868931117e23f449f84c30c221f5c06582d1044e0bdc50048ff8dc6190c31485e10f4a1e6438e87130f4e36d43468e19159e2c1451a8afb13c611bc13887490d5a19ac4878911124a245c47f88e50c1e1074237807f15c214542d5927b24f22af44e085c51c6f163c2b64e19808e1e943cc871d0e161cc429f853d0b52163c6b489e513ae277c4ea846f0e92457493d4d69808601146b44dd7922e23e26b4ce511c320a346b44db595262a345168a9113a22a143a486ad076e2a1c2d69224952f080402180470d0612d40218047147a3b2c758848b1ad1205e0258929102e034a512c6ad0c1d201648e880500e527ce46681f71132211a46cc5070b134a8c03942018b124ae471186530cf227cc3768c8f144a2a5c32185f11d9623643c58e37012616540b58db51dc63afc221803d1bae013473381631d9603fc33c86ed1daa0a241868ea10402472c70c824d066e4ab603992ad042d472e38f871323a20d9a8cbc8f7124a24ca76ac7a71da93b8e3d38439006a3a841868ed587922bf47494ea18e3e1c4c11f83669c6f399c0b18ecb01fe021c0848105062235a46c68097009638dc0698817125220fc95a8e930352472a71bc7a50f4e06dc0e183f11d41236676580ff0ec63b5422781650bb6141c463891d11b2162a2c4c70b0e264ae471186530cf227cc3768a970c861d8c25e8ecb01fe3b8c3c88ed502ca176c2c4843b258a041471b45899d963b5422784bd0e3a1c4c2a1858911b224744638509232e4b142b98105255f05a40495197890210dc8e9802f1d62122c8cb8d689dc74abc2ca8093020a4b142aa8ee2a55f12f495742dd85ba08fa583c8d5105f24a44174a978cf21a0c029805909d62c1c3c592c3152e4b167658ebf097e363254bc71d00aa01643898573152e3b542a28ebea58701546eb52bd8b5a483a4f9ce2325724af44f94afd95fa2fd41d98bec95fb0edc1de8c5693e71c4c3858afd0f221b8c32989f31c6f0df40494c5583ee315441949f39daa394438e87130d0a19e402a805300ae01646eb8d8d1c6e0bdc75f8573059215144f952c1a58204b446bc8d7104b24ac41252bda572388c57e86430ec601dc076810b0a1e144c95e52c18896162a95ecd69257a170476e52bf901e200a95eced502ca1c7438585a90bae06ac29b91d31d7e11142c592bb91b224748c8c84303fd2bf657e9190a56f058c8eb52af8f4a4aba958c30701a221c4475881ea3231e2c329859901262c1e02b80550e261c7c1b34a77822604e2512ce230ca64ae438f87130cf21c2c53b86ed144a1e447398ad10e261c2c3c88afd8f4a143c9584ad18b32024a55fc41f23ad289633c8a770dda388c32992b90d0a28941e88abf06fa024c08382f90f4a1e9c64a8cff07aa30e255fc3d10e3e1c4c51bc05500ae0daa512ce230c86194c64792b9146e0df45124a37946e19e453b86ed1c46190c64787a50f321e9c287851319fe337c64a8c0919ee33a46628cb70d5a1d24138868f08e616ac8c887d6946f388c3c5867914ee1bb43218653191e17c495c868506fa289408592b7057928963c585e10f4a1e6438e87130f4e024c8d3805515a22c1c51b8afd0ae61ab43a48abf0a321f5c512894106361cd448cc92512321c1a95bc7a50e3a1c4c11080350052024c2878ea1086e0d242b992ae9dcf247446c4e05907e34f649488169a4b236462ac91d108529de7118c8f25721c4c3858c550f220df43298d2514ee024a692c5f10f4e0c541128c950f4e0f246048c6d075e08547024c559c461b8c32186530c52323c2f092b90f4a1a0c33c85791dce34bc5838d3d1dc6163c2cc8d250b96024c28c8105062213ac62a841d0d6223463a6854711a2183a407c92b101d3b9e711878b0e3e1c4c3d38e73192a388c95c86530f161c7c3898ee71d420f5495b816b06c94ade049831118713b9e95c8e230dc6194c7718ee70c861e94341867905ba08fc01a858f0b96173c21c81dd09d53b9e3c587a50e3e1c4c7738ea10b1e173c8cfc1db06cd3b9e38f871307a20d8a739c05500ae0d9a711cc8f25721c6c38986790e161ba4373878f256e09940868e231dce024c8d480590c4a39cc57e4e239c463b9e02280471dce38642f98eb09d1b0edc1d989c69c47043438587130f1e4adc7114e739dce38dc3068ebe9c4719e438d871323521894132809300b21e9c5158a6b1ce60c344e783b70792388a739c7a514fe1d2435687a714561e644f683d504e628241d9831b070a224444d89470fad323e95c871b0e2619e43d3870b2552467c64786490dd21b9c301878f04ca04340238093235201643128a77145629ac71183b31411388e7468e230c1a)) (q (ReplayFast.packedGroup 6 0x17ac31246238bd6188a10ec045043908960228224844301141104223808a088a20dc04708350e8e3d383a2874b1e9c1d243a78f4e0e9a1d4c7a7075145ce3cd91728c1317a430447cb8f461f2a3e3c7a30f8d1f163d187c4a58b014c9624d2f8f3634ba014c04500511e6634b87989d431a74750521b80ae486a8dbc047236d4b66147828b1e491fd63fa801a91b3110c46c52d781c602a496ac0ab0d114b4e21c85ed07fe1c9a968c727024a02c2967c681050a0a0c39392cd8a4a149c01b52cba226176c88c40b18d0202c2960c16100824b02058c67f016248028cfd19f06c54b26019802b08fd4b1e3568610a58b041c26592bea5870ff421b52bf8156039295cc05300ae0bda500c5eb047a280295ac7390c921e32959c68f042a0a52951c32507be15d2697c79f0f3a34ba940c7530d7a17ac3219280a4ff01642b747d78d621d243eb524f8bde1a0411082bca3971cec959517d862a3baa833c37d20cd180e39c917d0c0541ee801819320f5466e3a9873b22cf163c3c84c518d6a1ab462847978a3e14f23cac7950e121e5a80bcf430346405a8a5c19303463c52865c16b02d21e4285ac73b0a5a1c9a834c6bd08ea13b2833c37b01253fd67fa81a703563c1a7fad02903463d6a7f6c7550ca60dec3c7402980f600a41104f8d804a009c0c44f8b979233a40f58b649e8b1af428586ec9e431cec2cb878c9dd71af428786ec9dc71d541be814506c9143635e86510a1a1b9a765c79b1f193afe1398eb187aa1ad449ec79b2195237e38785530f21221e398868b0f5f1e6c3d748618bd6280242fc279057901d603a8a068d9f1d3c4874485a25e3f7203ac0751d4229d40238799008a298c4e683bd042a1214765466b8e9e4882244c91710c1121603a827f1d42080475f4075940e01d42428a75008e1e6410087330e2a1e6c53189eb14521a2c1d984890f6a24b449e8887152e0f441ea86ce89131c8438680470b5214fa03aca07008e1e64531848514ea080424486810e460eac0b787150cd629ec77187310d1627ac03a808324361e6c4b28eb11dd61ed41ec892d134224f42ba88df14964764529448987be268400e807f00ea038c53a80470f32298c39884850bd629a4041921b0e2a1a043868043008a080442f924f05821e3c24483491e42374c0df8d889e83108475c4485890a281a771c043008a0eb41de89cd04f20b02758c5bb14b51ec63cd87b0952f09cc8b34a018c861d4447f4955a0d2064c7fa48fb853a1a22242c0470f32298c3aa8a7500fe020c1008485062e23e442f83c911f524467f581a312c923ee02289cd077a0854859485f80fe020c18b868b0bc21ccc192866b14f627341de821513d629a435a826d0e9224441e88eb10cfa1ba431485f711ea23dc49e892511f6217c30882c705292446345879b008a42d4534874913d61ad40418075004208fc2f0807f003a0f7c07189a1122218a42fb91cb11e9244653480750046011404286e90d7a290c21b80cf152d23e632186b90dd119ae1f0890e890b29d410084850cd623e448889eb07aa28a2488c68b0bc21ccc3cd8043008e27ac51486b5076609cc18d8385110e223449e891711ea24b44888fed0bf123e610087550d9e080453a84850cd61a2c2f087330f3601fc01c801d00ea1d8c1e8894f13d629ec51483ed076609cc18d80e3070a2804443893d11ea21cc2fc85f7067a0cfc226815f04aa475a335c68b0bc21d54399879b008601d4010804501060c9413c82c1075a12241d5816f0d9e27ac4b2866b07b2268452985b50f6a24d4499892d122e249449e88f910ea237c2fb91d90c52292c2ba91ed047e0db435c862323820cf4234919a8d9f243c53d466b80860114771448980fe007403a83df0726038c02180451fe63e44792895520cd121653a868b0bc21d54399879b0086011c1008f8b121e29ec4f586b50d9e28a41d9827306360f541c28887111a24f448b892d12221ed433585a908d212e451e8489090a3d02367c68b0eaa1e6c021807500420114041832504f20eac1d182bd02de0eb44b28f450c861b3c371823f235e452c1b184690f6a1e044968727127a145c46f85a514a53d1619283a3075a0eac0b789eb0d161e6c03a802101063d141ec89a114a616d43da892d127a237c8ec8a4b0aea08fc35c8623238211a42d151d98a321682865c7af23b249fa460c9171181406e3cd87490d5a1ebc80ac92d127724f449d87ce9e8b010c80a85f32036068c7a250158086011c80a81a31e813e2e7c5864314d23e2c31483d114ea1a2c2f087330f36010c02389eb0d62493c51483b304e60c6c8658384a49f27ac35883d10d161e6c021804504f20f8415e82c114f61b8c1d6874912ca452c3da892d239724f449d87d6a297010c02385a90b7a12ec51e512f8326068c7894f8b8eaa3e2c53488ff068e1cec3c74f8da49e221a4aac19b037625527c5c3d114ea1a2c2f087330f36010c0238f8b1f1a28a44f583b304e60c6c1c286b12197221c446893d122e23d449689110bea3fb63da866b0b5212142348f8f897228f27c6c75507c20f7c39d878d0b1e173c8a54f8b810601d4010860b047e3c862f9860b0eaa01d40118047010a1cec3c6858f0872432c306912e9dd7010c6d081a31aad120e34687350bc21e84139831b070a221c446893d122e23d448885f50cd6) (q (ReplayFast.packedGroup 6 0x1f4a92ac6b724a94e3e1df87330f610b5606786b705a94e3607f9265a4ca07d29c5c80510354e263959300a70f1a1c15f538588e6033c35b84c2a70711d42e653818d9209fc8a6537f8116106a9bec51f0a754dee8ed85a2a6f30e4c0c542b385661a229bbc82510014dd618d838aa6e71b2c344537188be166a2c4c2790745140e22882550b12140a9b7d213128a1f4a9b6c7430e5640529b5c68b0e621eb29b4c0a901d54d9e1419365850a48d29b1c0a323414d862d985a2a6bf10cc273535d8e66405297dc64125f54d6e3ab86c10fc140568ae859f0cb2198480a87aca6b323bc47687fb22ae1eb49abc6570f9d4d56490891f24164d4e8ab859f0cc21f3a9a8c41d0c454d3e90985a0a69b15e43b3534ba3d61eba9a4c20904394d1e08382f8a68b0fe421a53438b6e4c0427a92e3a5c624da327c64f0c454d06360875708b2119c311533f84964c5a99ec9370f594cee909894524e94ce6905859ea66f0efc3da53358816226403953338d3e1cf43e2533188b2116c3c6464f91d618a43b346038c9e180a997c27f05f94cb69098706a6171a7c985532b814e038a994c73725ae119c3c853278e76165c3c850b78ff62482481c421216d23f6396862b0ed10716239851911fa240c90588c311a6169c26281c50a9d4c96401885904554c8e2a39321919e238a98fc24910094c7613f83a2a6370f5c44888e0a633029c07552fb8d424bea98bc80310e20c1a98ad1db0f694c4e20c8536a6231fdc40c530f827620bc3fc530d8e824612985c73d23094c2635287c4a60f029c07253058e9e1f82981c5ab08de241a96fc5ab25bd4c062db92ff8d221eb297ec6a10e824bee20c9184a5f3476c3d84a9789ea2a5a97bc72b25eb1a442d892e125e7476c3d652f1a4fa0e22977c10701d14bb646088e4a5d71b1c49752e98afa4512973c6a50b7e1f12972c5550b354b8e3fe85dca5c314642d892df88de167a96ec1c11efd4b5e39b878ea58f11cc2cf52b1900621c418452a78d161ed294bc57d0ecd4a46139838ca4f71d3c36387e0a4e3233c2a35259820a03a292ac26d11ed13a633d84e8a49f0fe421c5225a426167a911c62b0ecd485e3cf921691b3014446c521f81e64ac28f0c7a1252147663cf91e0a39f1e6c91251998f4e46628e3c05325ad46fe2f4924e91a3178c4684541946e15020c6c7a1031946ee0c991cea363010c8e351a5808a46fa8d1c0432345457e3cd915e8c0717a4301518981fe4a9a8bdc74d24e145363d29258a29701648d84c8f8f4245ea54bc6af229929de24b91ba944b178c96347d78f3a1f5a46fc71711bd24ae3d2921e9253069c8a549258f4e323a491c1a5225d24763d08a969237013453b49178bc6289216ec05705b924563ce91d892131e8494b49078f3e49ea479c7a52445232605091a487131e841c445f58bc217d2095c03d0255183e2f1860e843300fc10c421b807e086a10bc03f042d102e020840a881b010420640bb807602ea05bc03b016d02e601d80b8817b00ec05e413b809a04ea09cc04d027104fe026813e827b013409e4137809a04da097c03d025d034602580d081ab012c06a40d38096034a06bc04b01ad08b6027822c845f013c117422b809e08aa119c04f046504ce01e8132881f01042074231809e08c2098c03d026104b601e812c884b0144212442780a2109a211c051084510ae028842a8853014421447d38f3a1f4a308c5e30c21228e48a88a290af245442b484d922a2132409c915102521be48a886e903b245440e48af922a2322456c915115d006e48e801a914324744504855923a2152419c91d1065209e48e8826913724744564879913621e2432c89b10c920f644d883c91a723cc46948f7922e4952475c925124521d64928874914f249447b48999132229a46ec8991211233644c88dc91672264466489f913222ca44bc8eb120d224e475889690e323ac438485991d62162427c8eb109d1fde49587f690a324ac44f480b9256224a3fac9290fe9202649488508e0f246c3834073901601ca401c80900e5200640180728ff32004039401b8ff2006a3fbc7f7003524c61ea86b50f3a05f413991889123224444d894723e523861eb817f070e1c143ce83890cd21bfc33191f3127e24c447085a6a4831e7492043858f420e121c6c7a107190e1e3d0838687171e841c547ad8f361eb23dac79b0f691ece3cd87b28b471e7c2d145a78f3e169a2cfc79f0b3d16863cf85a08b4b1e7c2d245f78bc217da2fcc5e10bf14b0e02c92c2a57f014c95f517d8d3a45f2367c7a50d9d243e3d2890ea4e7014c93948ff8bd623fa834c50b20d13d1634d8f4484031e8c100529584ea4a523f3c7a50fcd494e3d29252925f1e9449751c980aa4722060c109018145563d19154a43b17a490e51d380b2474a8f8c6cb23e14b6e35991fca36b01648da51ab821646aa11fc057047d10e602c8438887b016421e443780b210da21ac059086910ee02c843aa2a301648a847e58f4a1f923f1c7a50fc51f863d287e08fd31e943f4514f8f4a453a10fc045043d0eae3d383aa8f931e8c3e440c78086031a061c043018508362f7820c880717b420140e780a6039a075c05301d5189e2f5862682a301540a840e980a603a2071c05301c5039602980e4818b010c06240c980860322302c5e90c09181e2f486068c4b) (ReplayFast.packedGroup 6 0x1c9aa34d1c928d14b9e39f92e6aa6f04248d054378a3250daa9ac3250ebe0d92a99c32b05060e8aa98c60904c64612a97c109021a12d23b8c7710efa1c9aa96c5190b4d54ae35d9230927724ec48f492f8fda24baa94c58f0f1953de43088f92a4a0964a7b55278e6e4fa2a92c6b90c861b9aa91c53d095614eaa90c75506c9547e34c951d8e7e1f1a378c74b0a321bc29cdd213128a4b6a970d2e10b624e6aa8dd34b0f9d545628c95148de316b480a46ef8de219b4377517b8bc645eaa8cc7ed27ad545e35d93d6aa2b16b4a89c7ad23b64b1a919c6c70b9248caa88c7470b5a15f4a87c7ad216f42dc3b3550d8c1e1d9c20e85790ad946464029190aa171d548bc550988d61302a83c6a50b7e4552a82c0a1074d540e39d95018a3e502a8bcc7a722f145d63a09174a9ff08fc1b154fd8fda1f1aa7ac27929e953ee40880b6a9f303e418080b7101e21aaa7bc10d062d53d61e89170925f1aec49754f384c60892a78c94311821302a77c5ad258e53b690989370f6553ae8ed85a0a9d31fb43e254e784e20e12a72c4190f314d9639294c526ca0ea2a71c5b51891538628f859aa48f05bc92354df8e660ecc3d754dd823a047ca6dc77f0ee61c9aa6cc0310056050ca1154d786ea52fc09754d585a208aaa69c0f1037607d2a01c337042d46f621c8435237a500aa68c78b0eee0d3431254cf823e047439354cd813e040c8d080c3289e038ca49c4750d96524aa65c89f104153260b5855d02a112ee336867b096912ce25d86730965531e257849f0d1127ce07f89f30a01531619582830751530e09594c186e652fe441882aa97b11041fa812d2922102aa5dc84f114908b6306822ca97303fc42188c703ee14040db84bd289d52de306822d0852227c42d54b5905e202409b822b036e0b1407154b3807603ec3fc54b18c32156c21c54af81ee00ec026811310022094a5554ad834602f2a55c1a3025952a608a81930259529e038806d00d24aee95d8584a94b1e2c23386550c121e2c34b8654a947227c41c44ef87ea102a274c4e909dd528636087e88607200c4388302a93f176c8a2549d811a166aa4dc5290e4d5266043859aa92f04dc00a822aa92b19b433d84b6a9271aa49dc5491913220b2a47c8090455205e04e8816a91b111c402548b8ebe1b1411e862489531264254868886d3093401f804d02b2498a1b0c3690e320d82a44c1610226151409d54878406019c03488591106213c11783750c56086aa42c59b0e761d4439354838a5614cc393548189a2039aa3fc12101420e5c0c7547d906604eaa3dc1210e4d51e6089812ca8ef04b4a02891aa8eb082411054738bfe0882a38c06f00d601c410b884f10562054a37c12b28db003c05b546780de01ac008801528cd51ae1a883450e4d51a61ab8726a8cf02dc9fa812ca8cb04540cd812ca8c713342b48434a8c30284061545f815a0622a2ec84f1055516e4118809045d5166417813aa8af04aca028138a8ab021c28a5453865200da06ac09701a9514642c8230a89f027c08180e48fa3455c8c987d08e071c8c38a83668df71e8437d88f7111a250c3e846fb8df61c0ca26d1f3289745b41c254498146463608580c282974b34a11856d02964632a23c25f044151169169402a887098410f54418eaa0d8a9c8c5ad27212dae2d885b516d550fe0df8157285e045c40d8833027148660239218a87b498c0398835113e04ec00b84229b4b00f40208da4a87731b460483af192950e635a8c48a86f1d1c2be8546a86b1bfc1c2543386960d1c47f5431822e04daa17c09d01a550b64198136a857148c3934505848a08c227fc4ff00d61412a14c75f0c4d509e2278ec6a84b021c1bf463d9006225c31e5423a59a15c248bc749245647a448b54218b7e1fca927c455249d507e4758940a83b080c10b541b8552087aa0ccdb106723852a0bc3b516755056a0a83af07622c9aa0acbf507762d1aa09c2e3020a0c5aa08c3bf164d503e02380430969153e20e854ea81b1a4c3d9431d84f20c749f4540b8f4e0c948c0431d8e220ea2108c31d04220cfa9f8c32527e1502622192b0a80f1b0c11d8626a80b209441854038d861a22a00c0a103114ffe08180c8a7fb1ad48f953fb864a0d929fcc72b0f614f5619283e127aa4f5a9fbc32507c20e929fac81310514fce26c8572a7e30f7413f83aaa7df11bc24953eda4c64fb29c0c7430fa50f961f29380a7db236c2c353eba59e0e8a9f4c6a7078a1f1a9f3c74b0fa54f9611e836aa7c71a443d953e1823605429efc6fd0cc2167a9eec945126e4f6e3ea87d30cae4f6637987aca7af1d6c1f087e2a7ab19f41d553d38d4e1f1a9e8c74327514f1e4749213250625149e353cf816a124a9e6c6c30eba10cc31153cb842a1cd42fb53c987b21f4a9e3c3d70faa1f4c33186ff07194f161ec93c0a7870ecc48e53c18d6a1f52495c75b0d9224aa9dfc327047d323e1e98273191d4ef613a82bea77709d417c53b984ea1a229dbc17f07154ed628f8726a76711cc35b84c4a7630e5c39353af88de49e29d6d2070b454eae9168688a7531eb48f587d2a6bf1b0c9af53a78cca167a9c9c7330d264e4a9d2c74f0fc94e8e34987aca74305f40c653378e664cda9cfc3b9233a23829cec40509254e6e3489314a7331ccc9cbd15d24054e563ae8624a7270ef43da539191e2)))) (q (q (ReplayFast.packedGroup 6 0x55562f485ef04c60882aa9c1a30326554c33b85e90bde194c37682210556385c19b8d4eaaa717a42f786530dc608848df84a7018602846ef83371bb155463c5954f8e421c3429e4de789aa513a532c6a719de05143df87150cee1c343c78de714c95536514801f003a063c529817d1b22068c6a3554b8a321682532ccef0fc205143df87150e1a17a42f782210f1a165c38a870d0f1e17a4a9f8e171d5e3b942f98a6514c6419aaa4c3150dd91f860a287bf011654fc3f08eaeaa7f4b9c8db47e1861605143df85e90bde022411086a72a8e385c6778ed31b661f8459d8b5f066e17cc732878b1dc91f86045830b028a1efc35395471da63b84a9c8db319de0f1433b867f032637e43f0818b03a613aca9f554780fe0224085810d237d550e67884671da5225e44b8802aa7317ac2f6855508715346164830292c3203c05b495d92ba25840494cef99de2d8aa20c6b109053b4e76985db1d914dc633b85e90bda1b9c3748ee5054e385c2f98eaf2663128422e841a99df05143df830b078a1a9c6774de7862609a43744cef875a1c5433b8c9319de379c67e87e307da07ac5e34de798d617ac67a83ad0e921ab46f383d123e624fc8b5891d186e0c342f58cf50e9219dc34085e90dd21bb423286550112097413182bd094e030c04f82f72661379e2f587150cee1c8c2f48de70dd21bb4232865504d209741b14de785560c3461b83d51bce06546ab4cef8fc233bc67e533199ba24c461b47e18e2a19dc3f187e103aa062a677cc930bd633d43a481eb178e33744988ee1186e07540e99294828b0c2c38686a705121f143f88b63028a0c4c67785af19b933be12085e90bd639240f881f3061233d45388a6d19de21b4958887f0c5a0ddc76c82691cbd0516390870d028a0dfc0b6853a828b1c8438681eb178e4cc40a2814f0a764dc429f4e738e2a1c8c73953318e2a1c8c2f585ef06ca0d9c1f4823ea65338546d883371cc5497e0398899081d3f062d78ce09443128c29b430b99ce28843f8830a9f6f37fc2f98e569e433c846b081a31b593c860d581a71a850c2e79082ab06161a9c38a8fb725ae4ca452f8a5b0e2a19dc391870d0ca61bb4085809321960d927dbca5f0556296c33b86e90dda19447e04f218d4e19dc7908cf129a13d062f58ce50e2a19dc33f87210ada139c6658f41197d3c8618587150e461a9c7db8a371e413ede52d8089062a46fa790cf210616296c34087230bd617bc3538fb71f7a497c11f9440a4bf1c5496b830b0e460974a204fbd82da024c13295469f6f296c38a870d20ce1e42790c30b0d4e0c3433b86810bd20af48e882f486171a042f485ef0d4e497c790830b04420c3415e4f21a4be3ef47908ee11f6e1f341e283ad0cee19fc2f585ed0d4e0fc4aa181dd0b8a0dec9988439237e13ac086953920cd497e7de8f211dc21c3435387c50f9a0f1433b867f0bd617b4021925f07e2550c0ee85c5087213ac08584a701860094833525f85563c8435386770d024ae492f83e91dc21f342e7525fa4be466aaa0c14d06cd3ef677087cd0ba20fa4aa0430b87a21a043538fbd0616551e13082bcaa8317ac79085ed086e3b843e683c50e2a1c841f881db2a8215cc2e5554582161452998cadb12ee27dc9988ac2aa870f447de55419dc21f34a9fc58f0b9554e656e897b13f22b14998c74912613c8638a8f210e2a4ca41a48cf126623b843e686770cfe1c843c585732a7213ac0ee85ceaa731f342e554d18ca21b9a678c7150e1a119467853318e2a1c3499853278e2a19dc33f87210bd60154029805915ba15dc2788aaf1e822a7292fc5e90bde0d1c1bd8221061a19dc34082bd05ee010c08190669f9309841104fc18216419a7dec70d1f6e1a9c3e285a9075a2d746328db30636064c1c3919b111e335c665921312293ede1e28c8c9f473ae476785451ba13e5e18686e894430f145108c8c9f2305cc64d4a2196ba339c510817d02e23e443f58d289f231c5433b8d290fc60fb45ea4a2199ce1c5433b8a2119d61fac3f187e103aa37e27b6ced9034e36c26c6c0a124012bbe6b381a31b6528866758ce7078a1fac0c58df8943323a49418386910b11cc2d148078fda494a310c73d0f9515ae36385c9229d159622d8aee80c301340308f7e80c7201c2c2406180a2013c7de8f970aca187430f8621143201843c694d10f1d01866c58d8d009e3e5c0288fbd0aca188450c861d0ad601847e08357046a520c8c286070d464692030c56b0be2013c7cb834d1f4601447de85650c3a3f24305805f00c601843b2863911ba22141bb456b809e3e5c1a68fa300a23ef42b2861d1f9247447c8856b14423f022b5c04f1f2e47447c88d8b1b1a01447de85650c4218747e483570ad528660288fbd009e3e5c2b2861d1f9218846c68d8b0e221d041a691d11f463e4492f8fc10ad7520c50c8fb68acb013c7cb80511f7a01546c68d8b06be0d5c1a68fa30ad615742b2919b1f821d048e893271f22497c7e4456b9f46013c7cb80511f7a493c7db856b0e761d048e88f91264e3f2450cc5f31eda2862993c25d2a7115ae0288fbd249e3e8c0278f971b1a4b4c048845908b64c9c7e0856b2a7b47448d2953b8d4646122b5cfc91f6e3e44303856aaa73116c32a525f8e7628863b28a211edb0cdc7b64aef84ba497a2b5c7650be62bba2b2c5650ad6) (q (ReplayFast.packedGroup 6 0x4c1aad4c51f0b1e1cec29e55a7a80a04b2ad2c8ad24c60014211559f834e566e0fb91cd0259566622a84e12689244e0868912ab2f01042259262ab1f0274068492392463bd40cb8efc96172c8458783d51615563634085e90bde564406180890212563aac5c5451ba552b607b94acab13029c90051b79bde176c6f64e55a36e37fc72a83391b310f0e0788d80828b1a9c38681450f8e1fc41e155858e421c34202853c817b122c07d80bc98e718346395581866a057c095557b82aa534e08981369b6b560475684491d8d33beac28db51c29245e19c941c912b05940ae8daa9017498c414812c8787051414487a9122e5624abd95992b2e566cac581632b1a33bc7268df704a203f4acf83c3112a202c43788410602534c0fa82c51b1206dcad1c1032b43027c071559f866a36c2766cecd03e9566e0a2957eab2f0514abd957f122e5624ac583132b2d566635381452b231a041609447057d55ee0a286810d4e5644abd82c104be0afaabdc6a7028a5644044870d2af61f2aac8c5e90d4e051434085ef2b22566c0849598ab371a9c0a2870d0f9655ec35381452b35567602280430581566e34085e90bde566611082c0ab231a04ac85597828a562467785e90bde3a2c1108e1506662ceaacac0f72b27026405b55918bd217bcac7c221057556366778e8aab1733bc73155898d4e1c340a287c70d021b84aaa82baa88f17a42f79446ab0f16fc20d557d839e062a8dbd1b71b3a0ccc6c951b7866a0cdc70149178bd217ac48b91b6aaf339dc2ed8e7caaef129c06151b7aaf21a9c38681450f8e1f2c33b87212afa1bac13291b72aee0dfa8dbc4ab288246daac2c24f049237eaac1c041007e3822ac0c451089a3a92956c203255955f6340957caaff55fc0d281971b2155fe6ce81931bc533be2f485eb19de2d8aabec6e510e60aeaabdc5bf28c155e635381450d0221cc160557782da14f2ab8d571100155d607b80ff1ab92e5e2418b96aae72014400881128df2094a375571904a04caab7c03d0082368aab2d5651aa6068c6ce5565834a5592ab6c02500ee030aab5cec70bb63b42ab4c04f009635caab3c09f01cd55960d48d429c67559472682451c65559612982491c3554e622c95389d9f3b142ed8eceaac736ac2ed8da8aabf064c6f9555b832637a2aa1c1931bd955066d385451b1d50960449424a883023c048837ea813069c6e751bf82722c1c2c24f419a7a0342766c83f105e04da6eec5e90bd6245e1348655011e0dfa439c5e90bde3f22241c5e90bd62e543158b928617464c439414589060c2c0a285e90bd62d746718ce50c563b347b64483861605143b183c5075a1c5433b867f0bd217ac35386291bba245c32a846508c23d043df86ed05560c3425a84830fc60f446718c6519ca323465794411861467e72d8e570916353a241c5e90bd6338c6328ce5191a33ac6578c310d5a0f542414f418e421c3429b49179bba1c343538f410f8a1fb448b4f418d4e099c04886770f7e550c376491784ba09a46ee85eb0c520c2c1e283ad0e2a1c8c38686a70f8a1b7c5ae8c6519ca3234675831b06c60f4448b922b083a24fc7a0916b233e0e1c0b88bc09bbb55540a287630bd617a434086a708ce195403d8083011a09a412e82670b360af46ee91bea43f00ac06151bf8e421c3429f9541236d377635386812aaa17ac2f481450ec6119c32a8267057a09a4044830b078a16fc0618cd716ba319464680a102fa22e66ef8dd9066e3642185c1450ec60f1433b86810bbe17a42f5870d0d4e0c2c27995472812118c8df86df2aaa195412e82670f8a0af412085a90166129c06180950142027c17b8ddd16be2d845a38b5516b62cdc3d0868d08de1ac413988b9092137766d981eb032637746ed8d6f009e0b2490f537189a210da8dfc70d0d4e4dc43e2830b2812118c0a287632ab6011c8db84a32abe166c04686e5237d557ea0493710616556c23191b709463c84023870d0d4e1f140a285e90bd61b94aaf855916be2d84ab0c62b1dbd557e8df8681057a09842f4955da3a21c0aaadc70d26e25566390853eaaaf03f41845553914620d29b8d4090d4e05143b186770f7e1ba4153831323ba19dc2f486e9055639946d98e1726e2359c19b81a3167d554607e92b0aa9b01440268dc8a8130c2ca04845d2a9d502618595430e4217a42f7870d2a9a0884aa886e52811554633b87210d021c3435386e9057a1efc29b84a3236d553618595430cee1c8438686a706261ba43df853aaa871c8438686df281354fc29e4ecd8f7e3b92568c1690fc31c5439085eb0bda15cc2b884cd086d0c2e0a287630d4e0c2c3f086770bd217ac37386ed0626119c32a47e1861605143b186770bd217ac35382890f7e1f8456886eb05563c84677cb610c562d7a568ced90bb23b1a532c0db09d91f862f485eb0dc255542338655011a0904134825d0b361f8472f85d91cb51f860b187e11d8a156438147e181fe176476b8e111c9238bca9c803f009e502475b430b9da61efc18585db0bb23b32185cec30bae3b020a2c30b028a1efc6778a652a860f143f080432a9a25923f0c1450f7e54fc5328cef0fc21c5438695510f22554c3298ad0aa8302fc90087150e465502568c96915a1554e0a287bf19de1c5435387e114ca54fcaa88db32aae554c50491cb0125555e677865314c9) (ReplayFast.packedGroup 6 0x436c09181212c060b0c86c96372c96113c22590d721a612848c6564b82aa0134b24c03d042604449318835026d58de07680ff28c2129c86b42c3ac060554026803d042604440158e3d1c7e536c29790d30586435422096370186021c0769263106a166c2a1813eac6f110424084a72bce58c607f90d6858738f471f8033296214c439340cd888a033215cc2b90cea0b0a1a8c351207e58a608d95c5832641ba1a8c46721b2058423090d308b643541fa846521ae10fc0458111005615141a888a9105e586cae084bd097e58a2a44c55f2c6d52160198051009e435485d814d08b6187421c51b980a2202a0a0d1b9207e009c00f95c5290a435c232814101255216ae29485237240fc08d906f1ff203fcb1890d902d6119ca44563181fe064c0ae8213022200ac2ed880b2b36014402581b721aa3e64b1890dcab8b3fe48dc903f023641bc0c9815d290a084c0888033011603b44058051009643547cc90dd0ad256baa44cff9237240fc08d906f03260574a428213022238f471f94dd1016166c028855d21a952168dc903f023a047c0198e3d1c7e10fcae290d52912434c22590d902d652062ae9485087146e68dc90d52912434ca40844b21b200cc22490d72c8f57ac86e564388b6044401990dd0aaa5906ad78f992b8f588c09b5481a3724354a4490d31ff200c4ae3821d2c8217ec2f8845b02aa013401e8213022200ac0198e3d1c7e590c207889d10a220bc40094810546030c8de96458a8604eaa40cf27057e03ec077827521ae52047cc5643805612040618f270916554ab20c155009a00f4109811101da1fe4405882f03463c9cb1fd603026d58ce07d90d6819b15140268213022200ac4118829115220bc93184232b8203b425e80cd2c5306dcb1451b9a3725716220948921a546e67fc8155009a00f410991b921b2119ca4490d307ea4374ae280731132571c2f8840cab8f00c411055c5805603b407b80ff01e23c9c86b8f9909aa0394aa281d30902129c83795c721b5554e86b86df21c152cea518426a91300c430b51b9806246e486986178c0208821a8c155009a084c015846508c2435c86994b32b8a3c9a109c031048201c41a8903f0426433412682552146437c30b845b08ce118486a90d921a63fe48dcc2210be20fd4a4495530819185e013801f006200ac91a8213219a095486f824d2146091c85d82411c7a38fc10e822128e617ec300853d0a7e46e415f83290e4e536c3b08617293258ca8dcd1b90c3658f61948726ac670a8ca6380c28c2f185c35f823ea857180432a434f8346580c79342139c7e38f4b1990a3048642ec1a78329005600c400f80270066093c86f82130c3a58e496687270f021d042b24213ac66428c12190bb069e093c86f83291c7a38fc10987812855084eb1990a3049e437c1098d1d82da57f2109d0d52c66428c12190bb069e093c86f832906a240fc038806d022200ac013801f006238f471f90d90a8a04ec41888351072209442888ad119a48d42c287270ae61d0439f963d21a614d47fc90db025e04b410985bb1a3958f6038824107ea108c213840b0c1613d432a846521ad58ee0cd961eac670d4481f806d022200ccb19875f069e1d543b090bb0492437cb1b90d92c7243542a2813b106221440388241006208842f8860121a60fd4206563988b610e2b1bc16d2c6b119c2cd5633865209040188e3d1c7e148c3938741044158c627080e4ac5f0874a9d8220ac5b1e2487056258956030a1a8c2411c7a38fcb1690cd069a0d4485d82490486437cb1290a2ac5b38f471f8247049a095485d90a321be0d7c2ff94ceac5742ec1a690ccac5303947cc56278902122c0618f26ac4b00c4a3994ceac4706fc0dd903f023641bab10c4a30a29587e04c80b8ac3b1d642e184e2ac37110c2114c5582ae06e462a8138ac3309a40495617891a122c86d96158a5e434aa69c1552b4e534aa5ec48b2979584e04b80ef01a5584632486970dd1583ea678150ac1b05b48d4560b86aa0d7439346cf8fde1b3ab04c4590869581e42081feac0b074ca6656039c7a38fc0db81bf299a3e62b00c1132b3d57fe04f810301850d2e1a583430e4d57f6134837eabf7118c2cd55f98142468aa46c051291957de00f8027012557d600e80250125576e0e795daa8df203ca3754bfa97e04caaf9c04d03724992af8c04d02aa202aaf7d4cf2b7557b61fd841aabd7118c2668555086957a63a987510871579e02883f5266957961348654abc71b0c31255e1849a00fc0b180ff11b152a60ae94a8abbf048c0c755dd8146029434455db8ab24f82aecc03d03fe21044218825100a002409655d785a203428d2c2572349575625f80d2901700f440555d3807a0584227880aaba30fd43068424ab9f074499555498d3a5522ae6c73f0f914f860b593e0ab97040c8d055c98a3e15da975c4cb09ae1a22271c6c70fd1136e2e192ea85cf136c271868885b70b6c1738688ab8f04540cf94bcab8b10fc045889d09de120406155c3839e4f82ae0c545027156fe08a8337025556f601a842f047d0a6e123837285270a4c32d829a9a4b07dc69285848bff17fc8e855bb82d615640a855b9809e111c306880310b208baadbc157022e06e462a8136ab6b058409688d70b0956ce2b1811f02a156c61268372ab5f138421a55ad8486080c10d55ab89c2))) (q (ReplayFast.packedGroup 6 0x436487095eb0dbe08c486a860d21bd191e62a90d7009a055c08881b9027e20d4a6c943f1f3220c440780cd0122084c019960321a601049318441089a435486f84d10c8e10dab01c0cd0112024486e84d50a2a1204251961f1e4d31560268157022206e409f883529b2084c07f8c550bb6176486c90db2c2a57c6020844924c550fea1f94d983263fe2a1fc0f1287e12f408881b9027e20d440e883110a2203c0ab804d019a022404882130066315486e948121aa10d42aa90d90bb6565c2eb90d721a6436c2508514a90302740448091069e435c28a848101723c9c25190d307ea1104205456588b2024a1a7c09d2ba90b0e21f84510886437c86a8e3d1c7e112422790d321b214cca5887268287071caea40cda902159408d906f019a437c1a790d908a60b0c7fc82130222064c0a190d70bb6536486992c110161d94027962aa9b3046c837819308a6084c088880b00a2012c86a8f9921ba15a4acc41439ff2159408d906f0326520406690df069e436422982c304260444a6c845d1016009c00f803300a2012c86a8f9909a2041c21a814301255366a408565023e033486f834f21b2114c1618ff904260444013801f0066202c028804b21aa3e6429e845709a2041c384809328c6536421a55a781fe03c407b90d71f32379c7935481ac62159407b8f2721ba379c0788f989bcf07646f3545988ae134421a51ab8ad21dfa2b2c0cd21be0d3c86c845305863fe41098111006640fc0268565101646ac2a1854521ba43543bfc77f08ae58c28d5c12d28b2208a46bc12d11ae161a2b2d03f009a03341a790d905863fe42b290d50a8a46aa9c5c4a3018546ae86f90d908a646aa2b2d03f00561594045845708aa435c869962701fe0d3c86c8ff9009a033486f8453058600f410980311002214420785f10be608848514565a07e013406690df069e436422982c31ff215942a191ab807a084c01581930346069cabb906f1e4e436c86b96370bb6018a2b2d03f006646ac2b290dd2b5e588c7cc51ab809a033486f834f21b2114c1618ff9007a084c015883524c603fcabb90d68eff10d426695af21ae03d47cc4565a07e0b0c2b2434f819a437c3bf90d708a203fc1a790d508b20b0c7fc803d042600cca408435097a569c81f811b20de46ac7cc804b2c464e2ca1755a781fe435401e8213022200cc02687f9105e590486e54818aaa43728d5c4e121b91dfe1a790d50066591a1a8c11f023a52021a7c2c3019a437c7fc8213022200ac0288447069e435c23195770efe40fc0b583512bed1dfe0158ff9069e435cabb84630586033486f82130222009c00f80311c7a38fc90f95a701da03dc07880931e4e04dc7cc816d106e20c48668859104a04ac19b90a32356087415192eb2ace0b14af882ef0efd57c623184a90a29569e1a790d7243e3fe406690df088e01441619648a43f06dc90f55778346069c79390db2aa7042cabb521f8056588c86e8f9909aa041c072477fa17618341184777a1c217f63bd876f299d1596088813689df064c0dc81f6869f014410980cd21be111c1618ff901fe04441a7903f2c52202a1a7c0510426033486f844705863fe401e80ff0ff220bc1098111026e0d3caf8435181da202a161c15d1ff105063bb855f0b3503367fc815d019a0d44161814121463fe401e82130222009c00f85fd09de436423385650126166c07681030216150c7cc90d72c46569c48d903f0236157483790d5013a110c9c595d48acb05ac0b6903f219a0cdc088812b104620bcb1f44ef8bfa03341618ff904260444096882310522024451921f09021dfc869844b09de103c20590d50be2006422d85650caa42ec305822ea43f3fe41618351019a487c109811101da042cae990d68eff04441a882130946435c07f95d28bfb1d8c161814121463fe41098111025a20ac44185fd21b21e2c866833706f117f6aa990d308c203341a882c31ff2084c08880330bfa574c86b84a30c92106a2fec5fd0af21dfc06655539ff20b0c088812d0bfa15e441480cd06a2084cacb877f81da00ac013801f0062030c91a95228bfb1de487040cd9ff20b0c1a88f27019a1dfc86c81612c0604440968829042600ccaa980f71016574cacb844521ae434c86a85fd086a142c20d56038426044421f84652c66202aaa9c5431e4e0b0c0888ff9019a1dfc86c8161025a208c41795532bee050c09d903eaaa704440b0812d10520d44109803301da574cacb90d721a617f4a6ec51308351dfe088877f0a66434ca6e903f02aa04b4411882f02aa084cb2190d5088252baa6ec46706a2084c0888027003e05ac04980ed02ba202c22090d5291315742cd40cd9ff238f471f80cd02aa05840af903f21b24334a6e9489299d033679380f7058604447fc8351042600ac013801f006200cc71e8e3f101610fc066844521aa48d4b1e8e3d1c7e1c6430c84390ac24372066cff90282428c1618f27019a4364b0b9552a90b120421f85f10812106c86940cd86a20444109880b087e04b441588831052204c013801f006638f471f80b90026026404b906f1f32046c0918121207e1c9c06690d92962435422190d7020e024c0b690cd231b0cdcad840cd8222084c405843f025a00f401995d3019a435c86a84d10c3210da1a8c04d290a40fa161cff900560d44b14903f0326068c0d3906f1e4e) (q (ReplayFast.packedGroup 6 0xf848b8564183463ffa9dec30d277958fe94189390f6143563a790d4ac7b464c1c2563b82fa168ab1bc3e10d9d546635d9518ac671fc4a935631a5160e2ab16d20723e558ae32b865b289952862e394a0a4d7454c11e926aa533099494c562984be0872b01c44f02021fe2a5dc10b0191181e3a08606881f11342f980c323421204144840f2976580aa15c4612855589e0e596270d964caab13c1cb260d50f6028854518ab50f4ad2800318a9588e0ec92eeac0709242f995e984060862af1c7390c090bbe14082ef25a9571e30e8436ab5b097430d876d0ca9569e08384d503a64c1aa6cc6cb09d5059e12a81671009535e34e86eaa9a7059c3b2858a914301044508805001a102aa5bc1090eed5266082932aa91f19f434384f0a8db04b4144946ca8cf519ca385489866e04caa42c10b094e5182a40c1bb2b1d516e336867d0575514643788448c8f042c323491384ce244aa0ec0af015a1a229c5c0af08fd47260868514a357135486fc1070a29437635e847521b31a6c344448f8d2211bc2d8848ea1af1d6448750d58fde494a869c6c907de1f8a866c69b08ea41a485dc2db020a471a81fc46b091d3e6622b84369a1734f441780d3001e04da17dc08b29310bce17d867d05e52f4e5e985c71a15188634f8620928f251c3ea435186a212c271fd2010e760fe4393832b006d31de49a8dd70bf122c61d883868eef02848d0455f8e56546a1a8c6a9234212ca161c6b90c4508d635c86ea8463455c96d42138226534a0a0c15528f104768e495b30e4d03362b48150803338f471f80cd01220234118903f0032150c08e90d90eee166a08ec141088a047486a4141828208c481f8ff90426044411a90d500a2437416195a710150b0e118903f2c523fe211ac01900660b0c06680910a8610e411a80cd012200cc00c854308721d7ca3d42c38066033404880190a8610e430581411ff2084c088825d04c609a485d90a3219a080c19b945b025d00660a08231207e3fe401e80cd04260444019801921aa047416190df04ba098c13490bb214643340278337025e22c441442c38586434c2af835121b2006486a811d028208c481f8ff9007a03341098111006604b446b88290eca433412d90bb009e22c693191ab21b91dfe34b86048abf08c481f8ff9023641bc06680890056067c0cd90db2c4a3c9a161c231207e05341a88231207e1014314801921aa047c066809100660b0c2af947b0e1214f22afc35121b23fe4066825b04ae43348518765066e31da161c033019a024400c90d5046240fc71e8e3f05850d4600c90d5046240fc066808d012200cc71e8e3f06a10b0eaf4873b299d0476118903f023a03340468091006638f471f82c321be114c22690d921a615742cd95e929050b0e0198231207e047c08e82c321ae01ac0a08ff9023641bc066808904260444015825d04c609a485d90a3219a0cdc2af90d9025e20a4409884d283a56b414494852c76112c79390d30c8f128c062455f846240fc08e811f019a02340488e3d1c7e536ca444019846240fc08e811f019a02340488e3d1c7e00642228441088e436486990df29b614cc2cd855f299d0066118903f1ff2046c837819321ba08c481f8ff9007a084c0288141019a006485d82572146096c866811b20de56fc41495a724c500663bf90cd02823fe406681111162098c8518337025e033445882632146080c00c8f99011200ac32380e3058a084ca478822916300647cc80cd011200ac32380e501c60b1425e821321be1834214945111611e0e14482228eff00647cc802b019a022432380e3058a039425e821304c209a485190df040652da323c231207e076486e4019846240fc7fc811b20de006425e8193046240fc08d906f00a205047fc803d019a084cb1180f1100a01cc408881b1132520200cc05102823fe401e82130c8e006421188a901e21fe2323c051028208c481f8ff9007a046c83780cd0112084c01587830852108c30683f521be434c1318269214643343bf9263100620a442795bf0c8e066c793477f819a022401580f501de1dfa3c1c231207e046c837809d00a205047fc803d019a02241098111005622ac45487f70ff20fd407a80ef21a61dfe86b938b1e4d0506118903f1ff2033404680911c7a38fc0b0815f21b243340a094cf0f06166c2ac90dc846308c40aa8ff8846308c406680910a8602343bf90d90b36535c3b790e0a9af536486682310a860334048808d0efe43642cd876304260444ae3825721463fe419b94d6ab8f536409a95c702420d9aae3c1350056009c00f8031246a55de1948124a9b308c42a180cd012202343bf90d92c5a166aa3dc4352bc610e2a3bc12328f51dfe1188543009a03340488213022200cc2a290d521ba10d43bf95af099a3e6486b844f1ff200f493188352b8d50fe04b943ea2eb1a848ba543f81de02e290fc2a30d11191e19b941d05124682118c04d042604440198157046241bc09181211ff200f432390d701fe0b0c9874c55906a04ea323cff902ae0444015921f2aee51da118c11102de06e409f8837105e216441f943f1f32536462a90d70c8e580c07b8f2702ae08c40fc5617840608aab0ac4a90185580e26a90dc846304d406680890122084c01580331c7a38fc07280e70a2a0b1435f869b094e126434490db05d20bac2eb90bb03c6) (ReplayFast.packedGroup 6 0x24cc4968919248a4e9a0fcc1f900ce07eabb0c6972ec15db62328514aed71ad4903c915240e47f2bb4d41d031d5cbe3cf87cf12825cbc49f56eb8ebe5baabb3c31b067d5d96966857286170c6c138821507160c2c19f4f59ae8a3d62bb1c31b0e8651361ea86b504e65132b5fc91911c6167a647c0cb05f9222e8c988f48ccb05fc3d08c8f2d7e222c33285a6aec318fc37456e188e65b82bafc75b0fcb1f8c3f286c70b995d7607081e6a4e349c44a0575b8cfa0afabacc69723095d5e34e82bcaeab1a7415f56d58bc65b52ba9c62b27953ac61db82710d263ac2ba8c66307155d3e8b29533047d5d3649b938ea5e34bc43d8574b84e60e2ab1fc3b32c7d5d261e993c2a8a70c9ca295747a232448c3b290faae8b52ecb4c86ecae871d643935741acda3d7aa74c69929d15cfe35d87e89cfb39f4b778f36ae7b1aec8a7573b818e59b414291feae731a643e557378c7e4f320f4c3e903d10c8e07082f286430c8c19087f51092085ab9ac17f278e1682b99c3e92cad5cc613a869d061a5a0ab97c91924164e9ab96c6bd0a161baab95c3e92cd15bc628596f12d755ca65cc936b17255c9e0f381e3014e039ab1fd63f12395c9635f924c8177025c07780baaca71afcb2957238ae215bc2928436ae43559c0f0571f84b20c5ab8ed0cd1e895c6e81681a31ebd5c662e387e4ae2f05f48f0490f8eb60fb448756edadda0eaab8ac3990d115c4e25482beace3142cb3857118c7e1baab5dc69b0a165aea5e9c1b70b922f4ab87c50b2e1b11d425a570b87da453ab84c3ed0b8e453a271c3ef0b92138ab64d41d2d915c1e3608622a7731a9c0a293b8ae0b13cc27456ff8eb21b242e396feae07011c0228608ae031b24b7fc3ef0fd15bf60a6852702495bee3af8362adf318fca45487990f224e2b7bc71d0e424372b7ac715064a0f7c8ff8185146e060c90056f38ec24b3ab78d5cb09d55bbeaee80c6addb09e41e756eb8d86188a1d3c3cf074d5ba639c9676adcf073c1b256e58ea2188ab71c7110e321e4ab70c6b711ed5b7e02b80590c4d215e115885710695b76102823eadb738140fb56a5864a5a92b3cc3e12cf15b062f196c0accb0c9cb3256d987d24f92b6bc5e30d5e23dab6ac6af12155b4e1e89668ada316943348388a0df065449140198032064c0d1906f1e4e5b3e050818ead9b08f41b156cb868e0be2b64d477031d5b1e4498836ad8b096c1795077832641dab61c5a50ccb199448c56c18e9a2462b5fc7a111c623a448c92830cce0e32a5cc8052971071621081c522f55af636483eb229d5ae601796b8ad7711d425b56b980660642b5bd47703215ad61d69164ad671d7447f56b1816a1a5414b56af82120312b56d00d03463ce2b55c265062d5aa61fd847ea09341240df8fa6ad4f11cc2d356a587c20eac33e9230895b12742568688ad4706940d48f08ad4311bc2d2569fabba030a77dc1a503523beab4ec2792c955a6e1e29248ad33042406456958cda19ec2585693ad26069cb4a516587ba4592902c02f24095a5e03988b30a01405e80b81a703563bfab4ac1991fb15a4e7fd819320e15a4602c8431006d5a3e19291ed25465a3612d823ead171b24918568982161dda898c42122615a1e17a82f30d964c1ab42c16b02a14f963af93e4ad070afcaff93baad03015402981e6acff0bd493982fcacfb0cacb2483aaacf70394179521da43a08fab3cd1710cfa453ab3bc6092a620872b3ac30d23e159ce13f83e3075559c623a869b20d2572c25b5339a3fa146499c893eacdf484c2d1566d8142031ab35c69d0dd959a611e875f29160d8c314836d0ed1599e98c80eb01520ea2b32c27d046e0832b31c68b0e6217dab30c46f0b624dec9b5565f8b6a05cc901565dac925312b2dc69911e61c243e356598d1a178410a826d0776242c42e9168acaf1afc13a830d0d3a0bd48e882baac7b24b4331963cacab09e48b8565384ea1a74344565182fe1f543e986630cc21bf48f0564fa2a6522cb26c45b0869592e19283a8ac9300b40188188aa0b02d41dd8f1e8147031c0519504a4ef1a9c13c9276a6974d2c8f953c3a9be49f49e154e786360ebca7355d982ba5762af9c1572be551162f5944498ab013462a414b8b8a052a9f5c7a727d5485e2379216a87b1114a1e559b82ba566ab00c1572c01235e0b088d6abcf1104af355b9849256e2ad2c0512b49567e0ae959ea987057ca6152cf8f4e4b3a969c05925a5476623791d882cf114c0b3562382ae56c20a1c0f50285157e3a1855e89df055c277558d8cde5632a57c157295d529613494a4a37700f48dd54d388a6534aa44c15f291156fe0af95be869f03d41a755d581ea5752ae8c44d2ba157060ad95c0922f090c48b54ab82ba52aa116c2490459500e1269402a82f0ebca0b4b6b8b5a2daaa08c3bd282123f63a288fca9431d5ca50542b84c650aaae3c4d52c4556ae22d95c68c2f098c30b547384c651caaa3c66f2a8d56463379590ab2b074cad554b1832a56528bdc6af22f5518e23394b0a837115ca31431d878a0c72a03c75f280d035607780d4a5f7097ca0d4f418e724bea512c7491449246e0aa891a85bb096416e48f38d7623ca434c0f3060e3d0443455cb813e572a030c04b00c1559e08195668ad70fb42b5534588aa4d12100c6710401474e22a91d2ac8f1b2c07082fcac87))))) (q (q (q (ReplayFast.packedGroup 6 0x1c24387985cb0df44ec7e184bf226561b63f892e6b0d701e403e90d530d6166abd7c4f52f5d61ae3ac851f30b95ebe2d697af30d3482c3fd9855a5be1bdcc2a52698d7a0164029847524d1488e3a29222b0cf1accbf558658d821d5cb6f53098e6e4c22c31c47326711896362823d0c4a4ee2b72c6432dc921e61df938f10f20cfac30c12f002a086ac2fc7372a15617602a80590aed4c4698880d2b0b71d841938726b0b3030c064869d2bb9137e28f85710e4e15cc39f874123a60fe41e783cb0836137c913456580b215923e5c6a70f9522c618d88b0991f089c647585782d2570a9b0c46f26c124f635a893cb0ab16c497f58538d260f043da585186c607341b3584f88e65f2497684c49e67068c799584d8e664bd2c25c1bb1f5d612633191f2ad4324b492296a0ad4f1464b5358478fda24aac22c75b100d610e37c87ae8c271d3430958418e7e5ce2c03c51f300d11f623e80df09e160fe1d8937582fa4dd2c1ec73f29d148562f0868b242a221a765cecb071560ee2f585e90ca9593628c8664a897375c9e5493d927a593437c944aac9b47cc379893c8c4f0edc3498271111e24dc2da817d0f6a1be41c546258c4e18941fe964cb073098c10f583786560a0c1d55835abba030223bc477300960ce82581bf1f5160c639f9500af27455c92285192f2647f2309c6af0c2560be3a5951ab05b14643a59014b05716f43489336af071a9ca8e563d814200da9b7d36f0b45251e9418946a52308548b448918e0a1bf41ea8891252158aeb1597832c7a1ebac14c4e105e5609e0f180a703cd60962a39261084a528c09b5823883a50da02fc8270036017c09557b388ea5ecac10c5c707ce5cfa956c04f25594e160f58b5a921318ac8bd488d82fe4edc38285a085af0edc484927d110d0b561e9817f08e60b5444688e530410b560f680cf0d6e11cc1e982730f42219c460925505aa0b5c9c2824509ee5542c10c5a70e0a4a4294bc747252d607e22d8436a4ab178492a53bd8d3a4ef2a86c7452a19472637391c90dd1607634384b0b03718a4c0cc41d2e0d605e35e84e6b02b0a6407c8294ae571ca4388972aa6a749149a95813847a5e5292ac68f24a9308635986b518414d4635c9350988f522c62358118d6a1f3ac07c5bb02fa480ac06d1eb0fa9501e1ea87d4a6bf10ccbc7935f280e053491654358faa1f4c3319434b01709ccb7041c58e9a0712c04c68b2a25601e0a7978eada75b4c3e956cd8e221c24b6658058d365c62c01d26311020dcac00c6b30f9d58b6b168914afef11ccbfb57ff8e72225e35d874f0c0518ee44b863aaffb139cb5bc4590871584611b827d05e94f7698b825104a61da2979c6910b561bf437992f325bd4a1e8fa93dd0fa6484c37e92de91df23bc476920b22ae4b7c37e87d28c071a5c3249611256a180c37392870f1d4e46a0e96b6a67b23c490193910faa484c3798657267958662329618aff73f1c0df9060a3b316cc8ec57f98b664ce2bfbc6b32671476634a80b523b15c162ee841d2e0949ee2e4927aafeb1fb448757f38eaa1e4abf8c3ed2e795fbe3f7890eafdb16d4be457eb8e861f3abf4c6bb2e1118163a08604afcf16b49b5549589e60bfc37644bba92a14bc25d57e5875a541a473c51f11cd5f8e0168031031d5f8607085c507d2053c0f341e981c217140f457df8dd61bbc34c87f2a55b090c956549790662154a4b57dd812e0342bedc2ab296d5f6639b87c4afaf117c0238053020a4a62960c1a3258113be0df80f109de3814ac757d5878a5efabe9c7f30dd15f4623a850b09614cb63cf93030a324cb2be7c6d32bb93b561dd8ed4af9b0514a0e57cb8d3659cc391928d2e31497628586bd24b94dce13f9372af9314649635663acc6465c9b557c782fa5f162d78884a7df16cc9f754b1880a14fa6b4cd6929615f0e089880aaf8311bc47b5753876631ba470c3d711c15c963479752ae331e9cb92567d850659f20a1c09d02855c4634b9710ae1f1d64b8c56f58d365c3a9dcc7a32771596e34096f4a7971a3c9e552778fda596a7e4c3c524ed08261048fc89c7f016471f4ed58d1e4f2c10a8ed4af7f1a9c8aa57bd8c7e4bf2bddc15d10152fce1d883b517e55ee63048654af6f118c28a57078eae5c1abdad5cb249e5c3a333c8e311d22464941866707155ece28584e6af63482c483454b80a201342a557038d3e5c0abd7c8ef0bb95eb6941838aa8af044ca2b57ab84e60e12bc7c75d2f1d5ea68cb87acaf4f0c34a6b57a587f2106aa9dc7412a755e8e3148f978d3a1afc7cb57a18d7a13aabcfc6f725bd542627a9508ae231ae4b88534d8e824bf420c8629269a14da9d5c6bd27555e762d693a8a37f056c8df48b182fa22c2bcdc2050c2d5e063d19780af33117c29f53ffa7fe5abc23e84ecad0709d4b4157978e5a1a342fb57918d965e42b28cb6502fa337a470c8e122da5942bcac2750d7e0c3417a57938cc2169abc8c0e105ed5a862d996a0ad8705f4b61578f886615da620c6b518815e3613a82f6af1719cc33d86e898831acc6205789819e4ecabc3c279062d5e161dc8b5caf0758ac9a557818d964ee2bbfc17d17a95df68f5936aaef71af4b8e57798f4e0ea439190dcaec31ae4bb0577797ee45cc62c57758bc61ac48f35773885a100abb8c05500a6077abb7c70911e54e9e018818683f7) (ReplayFast.packedGroup 6 0xc7c5b397a91eda1efc74545df8f8e6234c4b459d8bd217ac133865508ca1b842338ed319d50c7e39085e90bd61c342ef92a104d2503c2ce83ad19fe17a4679868b14f629fc95085df063e19dc337837d30e61e2c3c38c6f0c5e2b44376462f85fe0c541888c0b187608549e5826d1ccd167653d8cff14fe17a467992a10bbe18bc439837d30e631bc2ce831515ed16762ef862f25421e1c3c58a7b14fe19dc337859d0dd918be67f85e919e61cc434585eb19f2177c950826906da1c843868cfd0caa390c23388fd12421fec31787aca543177c5b3831f1b6219dc337887318de50647b68e8b0346064c6b28df72542521437554d999fe5d4c64b540f8caa390c233853c9c8717a42f582691c854b0633b866f0dd61e1c37652a182120aacbed96ab27e20f327dbcd531cde122c73b4e4388c219524f2cea113c9387615e83ce9c3736dc6c6c1bf1add177e53d85df1c363874739831f0d0219bc63783cb079e596c15e8bcb1c863edc45c811b1b193ede5b3817319c1390e38a87230bd617bc1b2870307260f7411f825d1ba606e46fb48a7914e24cc8b94e1d8bd233cc7db8cfe9c37177c70d8e5518dd386e2ef87150e460f3c15598a106c60f2c1ef8b671bf72f2c0f58cea95e7096490d4abf81160224c1d463b849a09446fe45df8bbe511caaa8af28bbf1c5438685df2aaa1e4a2efc5df1ce619dc337863b0dd6628c0b585971c6918ee0228e730e2a19dc2f4866f0bde1c34328865330721e14aa486ed012618b686598a28bbf177c38a870d0f261b7c3c845df863e118c3b187150e461c6c2f5870d2aaa398c3c786e51c9a29e4128858f157e4b4c75d436784a2555a18fc31f0bbe629431d8dfb0e2a18a4386879308c61e3c37287230bd217ac2f7822104464744120828906ce386467c8a7d14f218b470e81632aa2390c3068e1a9c3b38743068e589f6f1a0433782bb18de2bde57b8c0a9bf71c543868629063e177c3c7863b0dca62943c987630bd637ec29795831f6e09540b192a101fa33e453e9764a54337f42f98e409bf731bc18f8e550e2a18a418f870d0bbe1e4c31d84630f1e1b9434085e90cde17b41e782bd1a6634e6251841a9a671c84386853e8c7762942ef87150e1a18a418f87930ec639cc33b867f0bd219bc2f686eb314605ac69c8e191c6a18ec023841b0a5e12dc0848093062609646998dfb18154a7675b85d91d6537ee10a8c6e9a6717ac7068e0b1c2237ec30685d91a6538d62f485ef008a097c950821e8c7719dc33786290dd639cc33f85eb0bde18ec12c823f061a0c44c47809329b2289ca078ae513ca2a9c10a8a9309ea383231dcfb70c5236d431d4e198bd617b42ae84389a731c54314831f0e1a177c2cb87928c770954ac181631a6e013c69c8e0d1c1603fc306863a9a7317cc1018ea51d4603fcadc4d379bf617cc71345df8bd2177c6794af995fe18ac5814af38cde19dcbe9431f8c5219dc337831f0dd22bcc3f94af7877a3862579c6290cde19dc18f86e90dd61e24568ca7f14f616762ce954e8c5f16a429b459d8bd217b422e94dd20cd0c7e18f859d0bbf17ac19e459d8c5219bc33b859d0dce0c7c13285e90bd617bc5798af71a6e34e431786310bbe3af43068e35068e0d3411f82df1d3e37546c581c91b66044c0aa8137106a03c493145df8bd22be457a810d04ca1c54391871b0bd61c3422b929d25322b44969459d863e1fca19eccf90c5633f218fc7210cde1c3453f831f008e01d43c4853c863f17a4679826519fe1d8c314887319e21e24372831f061a486c3458c6f1876167464b9753067a537a2cecceb2cb62f2c1a0c1eb16cd0cf62f58cf9125a464c49989350d621cc4345879b0e46177c18d974904e624741c58bcb11ee0f442ba8cd52d821674670431f85fe0db4c52868b0e6231bc60583bd22e624cc43a89350912375c10a8e0f1c1a17e4149833d0682176c18f92c0b14b17a46794cf18cee19bc3738cf1021a419ac51c7150e4617ac2f7836505ba1c0ac50c6810cde0af418683132435627e70a828d1ac9627619b94c2af5306946d845f5af5217d2c4dc1030125626618d83b30679625e63782151c29625670b8e4f051a359ac49ce171cca0cdc6d9589184ba486ac0fc5eb0bda607a55fce4d00a2398c2f5816301fa33e455f8cd4b11f1c5439182e305be0d8ac46c5e90bde0a9cc45c25f043d622610a8e16b10f117c29d4d699ab237a407b815d1ad1620600794aab0ff05141e557658c5a475aac4c11b2b115d3e6c48e9d059639328f1c5e923c51196232983aaddb19d433e86e8ad1f03dc0ae81a303e94a8e0cc81ab1e314a6e0d381ab1e15478e28f87412815137e231929a88ef61e4b2d92a307be478c12d8761064a28dc0a787a73102023c0b696ed030a060cbb2974f0a3e60c426f85390ae615c42e085c530fe10dc23b968eaddb0f7c8f1816d30f24a8c12d8761064a28dc0a783ab2dda5bf414297658ec208ecb489764b1034a8c1ef91e304b662041bf5885906a04f2c41d1430bb644f2c40d8792cb6540ab76d673306e08fa1d2d6ed074961fe01a823b086d61f63c487f29fe7010c0228ff303463c924c7c98f0776288ac3dc3bd07822572c3cc3df2546478c12d808106fe011cad451398bb2175c89c58778a3e48e28c0d453230161d628c936cb0e719443298092b0e3)) (q (ReplayFast.packedGroup 6 0x555411191d104423ab41448e27012252341808ea3059210dc2688d7c9ad321fc0af8372883f210c43f81c982be463206bc70d0e4214fc6b48e4101fa510c0ae81c901ae107c340866f290a3564992946f10e6382415e83391cde0f3c3df8eaea8db094ca4654438392035c0d181a71ab252147544e9585c6573a6b4c0d7194f1b9475741c99bd2107c098c8252951035e20f884b007a1c8439185ef0bda072406b8e27009e14140988e41048a0574a218e9528da0b141648d7d00a6553c6b480430206027c01b8ca701c535a6aa780d71c4e04c47208245009e072401e8d59264a35a2aa7c1311c82035c713803d009e107c4258505048a05740e494431d2a51b41648d7d00a60b1441285ef0bda573c053807f020600dc6ac8111295551b60e49316a887091402782c7262d4c962f485ef05120a34a218e0882634c946be81311ab2025c20f884b01ae389c282804f03923a94407803d02ba553c0d18e09287e090c402884310365d240e1946d1d295d2606984f503ed51b6c4f83491b8d04c69928d7d04ca107c42580d71c4e141402781c9007a17a42f792fb02123824121813105565f6c18b8de9058a02740ae81bb100a206c06841318bde17a497d8e0901ae389c20f884b104a39bc19c8917051254dc0508de9022a06740985325883e209402988731c1205749928043013e480408895571cde0ce40d2812aa64b035c713841f1096141443981c902ba20944078d59034651b47048243020a099418b82c52649141675285e90bde040407a80fb1c8235f46ac955725f65d247378e090512245a06bc1c91d4a096c90d80d7020203d472082df1af9072621f850481af035c1a68dc702aa0d1c74a9891007a498c41a988881af096c90d82c5068e3a541a68dc70bd217bcc458835103a629472082df1afa0724bee80d71ab212f425f92fb1d463824c0f824f1d5962962f4824b23a2382220fc831083e622e1a683471b8e3a54c44c1c12af55656134878b08c914162f485eb1d4a113c6da8ea70f16579220fce27083e1414755558383964caaa6ac0ff03ed38d672094471c1114160ae83491d2a214c01e85051c6a560c75694d5040621cc70454d5a9aa08bc1158d7d0c1a0b140ec80e909c23a8aac1c50506923a540b4804f10a609a44398e09040653541158d7d058a0b1c0ec80e31c82007404f95f51ab210fcac188009c6b09141248e412eca3ab2282c16900aa022c2828243048a382471a8e408a0b03b404583491d2a013c42985e90bd6200453e8ead2bca21cc3c58e091d4e080c22794d51d4a041c6be441f9c4e013c4298831007a1c54391871b0bd61c346e3836b02aa044cabd813b0a86627c72082451d56565404580ed31124b4c4008d7d1d460b2420f8504ab2b56540df8d7cb1131c54391871b0bd61c3404580ed020e4b4cc458800ab2b03f40dc88011bd2569c75295953111627e0df8d7d020a0b8cae781b91bd1625e027824910016246027804d1c4e0d346e3558381f603bc7528d7d00a6244a992c04f1c12560c1019324b1173a94c44c4431d455f4e3158eac94fb10fc53e84472f53386475157658dc23ababa9c43f0fc236d2ba4c09f2a6d56e61b68227026a1c0aaabc09f0181553ec4685df1cde0a240d480b6a9bb336410a8bfe9aeb03c407e8d74a84f298c9e589cca81f09742325331837206ec6b6529f8326499231dc63b00ae19dc34083e3253e18ee391863a994f075c0924bab907e07d25a9cb53077e0ec46534b5397560ecc5a952b79b76374c3068dc8a54336bc6b194af1ba13f065fc8eb299e312f48e94c7798ee114c2288ec098ef509c7684c198bd217b49984bf99d8e18347154a7f8d161cc463b936a94fb11342298ea691173a8c2f98e0a8c7718b4b39462f9dca3abc2f98e168c5b060c0c29200867b0cf460c8b3507722fe219ec33d194e0f045a9433d876e33fa18fc31f0e2a19dc337833d0fe229fc53d862d0dd233c496b462d863e05146058a7b14fe17a42f7833d0e1a1fc47f6821f0cee19bc328862d0dda18bc833810b312918be33b866f063e0cf43f8862d0dda1944a9f8145181629e453e8a7b14fe17a467985ef0e1a3fb410f87630e2a1e44317816b18de61cc10a80ed0a2638246ff8cb9081218ec95b462f863e1c543148145181617a4679872306ca1c0c1e8989107ba325c63793cb1116539a316c33d0ca218a42f48cf3063e0514605868f14f629fc38687f10cde1f1c1d6871518de18bcc3990670c593db608495f523412bde23387e095a3068c0ca8d90944309a423248fd8dca1b8c77247e184ce60ea2efc5e90bde622a2cece0d1a92122c704433d863e05142f485ef19fa17ac679833d0b3a177cc1c8c0b0fc233ac47e8c6f042a38342ed8e0e91fb0c7c0a285e919fa17ac679833d19f21d143968c0b0af21d9c4938dd7279631ba3f0c31f028a17a42f78cfd0bd633cc19e859d0bbe60e460586df311231ba2efc5eb19f21d142f48cf30e5a0c7c0a28c0b0d1e19dc33786eb1c9a1ba467585df0af21d9c4938dd70bee0a2c74587bf1db23f045b345df863e051467585e90bde3b442be8cd50bbe385410f80910fc22d9c0a781eb1795177e0a28c0b0bbe1c84386828b051a3a2c6b287bf144203222efc5e90bde0224085821f313d16762ce85eb0bd233cc19e831f028a302c337870d0bbe) (q (ReplayFast.packedGroup 6 0x1c543868793231a31dc098804b14fa37fc2ed8d5d1c823602098caeb002a3064a218ec11b56357c07f8869194e200409891b6a8872bac00a8c190eca339c2ed95631aba12ac43495ff2a8646dc1e1937f822a202a72bc6770cde395c7554a7d802a2bac3c185870e2a1c343c9804b14fa37fe6af8e411b05329e5758015100201cc41288cd29a636ac6af94a910d237ba3c1c78304a609541278e39288e37fa3c1ce6304a2093472694471c29161e2c380f7002a2bac60c8c770f062e5caec8db0972f068c6d847838f062e5c0d18d98972f161c38a870d0f262e5a3c1c5870e2a1c343c9878314fa36aa3c1c5870e2a1c343c981a3172d161e8c6801515d6306463b85eb1d9e55acab185871cba09543c18eb5249e15a4a578dcc8f0709540d180f7007617a42f78051291a20044088825295652240078e0f0f0602da2c3c01515d63064ab5956303463b3c07b803b231a31dc02385db1cb61d9412a8ca723723acc028880100e6209446686770cfe05042c38dcb0a8601540e7958909d617328dcc0150bd6493c2b494af1b95329e0d1801515d6306476780f7016617ac8db91b91d66474c2708ca6a37304548dc4da38bd217b422e841b0bd601440258da31afd4dc61648b36a68f09a490c425b8cee1a042f585ef04b608fc8d48347021a4d1a992cd4910e6353a575c7210e1a14ea4f9c1bb13e5254e4a98df1032636b24a9c199034e36424a8cec3034e36a2318c0490bd2254c315863112a201ca4a9c0490bd217ac57589530c6a01ca952c44f0a024a942c25189b0761d8c8c4434f83760d3a8dfc0fd01ee3532714c051009e38a28c6c16502c63972757c241243633ba1e1c0ff07853ab66b58da71b5227ce25f89f29d5700f401f8d929d5319dc33f956701c607742734ea78e2a1c8c2f585ef047e0bb41b24ea59da2562c75d4ea39ba6111c6e44e6f822e46fa3c3c7871c85395ea2386ea9c8312acaff4e3580a6011c33f85e90cde17b422f852f02da106cc4d84b69c4f13448e947e18cee19bc3f086ec9c1319dc33786e69bd33b1c25f8eba9b8f17ac6d1c50b23a535f633b866f0dd535a60aa97c29ab3216440f4d39876e1ed2682c7210bd217b43869887083523163ee85d08a0f20844598506902f03d406586770cfe17ac8e9924f097a13b42808569118a4cc440b4ca79832011c33b867f0e421c8c2f5805923a6493c05884ed0ad204925b5c545237d2da639886f094fb1d9467349c98bd217b422e8d388beb1cc434585f490d317a42f680a109564dfcb12481580aa046c53e45b78f7e1702282c7150e42015402c8572887f0b2c434441f96d6107c2d785b31a0d107e5b58b64842f07642b94015802a368a07dc4a72975035e5c785b716d100a62dc85bb1a0900567558029002a556c21f8d59034e3aa4a4280fb1c8203f406b8e57083e057c2828ea72bb6371c0898217025d1416390870d0af214f221fc0290346005207dc029002a03ec0d18d5881f700a400a955b034a5f6c737402981ae395c128824d1c6900560148ea501ae395c0af80151b8e044c07d8d59083e04ac10b81013146390220fc0d71cae17a42f78337066a382473783758562088a07dc0151b8e044c0148ea501ae395c0af85e901f6085c09583372aba382210bc113009a3a9406b8e5702be00f42f585ed104620a44179263087e110c7519645087100560148ea501ae395c0af803d0bd6015420f8505110220a407f88151afa012c400884b1392382419b95bf025637a40888015042e086c53e8d59051a39045a083752eca5f4a53ec5ef0bda010cb1e49c980523a9407f841f102a35f406b94471c82012c72b815f007a17a42f791d10446389c14494d0902b00a475280ff0a0a20a420f805501ae395c0af803d0bd217bc4e48e4114fa382402295891bd20454095833523a255541118e6f1c4e3ab414482b1312e3564407881494fb141441489c91c8200a475280ff083e015406b8e5702be00f419b95bf025637a400480152b122004021884b1ab20a3410b49c981ae395ca238e092b7e37a40e5988f293114160148ea5109a272408080f50a0a39046be8e2705bf096416f921a939300a4752841f01ae395c0af803d0cee19bc9318051009e012c7518e271afa2724048845b24360b7c37549c9807a00a4752841f01ae395c0af9263009635f40288ea30bd617b421b84e11d55107e21f844f08865ea47534029883e37a408a80d71cae272401494c2902b026407c80b68053107c6f480d71cae27240af803d0e2a1c84391871b0bd217ac2f785ed0e1a0cdc19a8e091cde0114a2382212aaa00a411191d1056239040488ead0512389c6ac80f9009e564c4088805291a29f4751937125a1107e20f80f11afa569c755441f81ae395c4e485e90bde107c19b83351c1239bc02280290446474415882891c4e356440a80b7012a480408d95b91b8d2056408881510e23aba4e4c25504a23ab43718e40883f035c72b815f083e07d40db8d69102221b48c68ca701ae382472b815f1c824c944e496891ab1272601e828d016e51bc4e4801128e22002992c7210d0219bc38682bd290a14fa8c6c5e90bde511c720822323a20a24aa38e2706020b14164932b1af935a606b8d691cad107e06b8e5710862114437841f1c123abe06b8e57288e3904128815f007a17a42f585ef0bda) (ReplayFast.packedGroup 6 0x306400284610bd2005c3708ed30bda561c31485a90905005e00a800515d6306400b92c11c85005e00b801515d630642f485ed000a118420d84ab2aea1204ac386290b5219dc34085eb02623b046d58d5f1cba38b4723803d0346094402784831d9e141c2218eb523a613846c182f726e1120e5c985f5173104c600a8aeb1832001423085e90bda106c25584812b0e1a0433781312aca087c8c482631c39087e6ae81a31b5104c600a8aeb1832001431485a90bd204c42fa8b93043e120a098c5ed0bd20054575800508c2561c60c8b990262120e2ed8e44843f00545758c190bd217b40028461083612acaba84810bd626045c9897d1d9e176c72d8d5d04a2141c222857b1d662dfc8e984e10ad217146c08dcb037e2c62098c01515d630642f485ed000a118420d84ab2aea1204ac385eb132226345cc8ecf0bb6396c6ae82510a0e11142bd8eb3170a474c27085690b8a36046e581bf163d005e57580150bd217b40028461083612ac24095870c5230642d4825d026246246ae80171b5104c600a800508c217a457585ed083612acac386290b5236ac6af801783462d7c2fa8b64800b17a42f585ef000a09040988ed1002e094c1248e471c5a4bec10f823e82630014098801515d6306463b85e90bda120c12785870956106c22a8783068e0d344398d931c1a381c6dc8e0b0bb6044c0e08b6a8f0717a42f78e3325f633ba2c3c0050262161c0028483049e04c4120825310d201a41a6878290d321cc6fe47838bd617bc11f82c5068e0b7c10f8d931a92381c6dc8d7103825f748c1957a843f17a42f7821f311a4ef22c3c87319dd120e0028131002a2bac60c956b1b6221cc24144ef820a3a52241c069002a33bc7578e15068e0b14125834d1d3a39346e981c105be55ec6c4883509de20746fb97dd10d2359200bced1049e383a002c0051b56225409884830c6200545758c191d8203fc63b8bf91bde005c4348d5e802f001400a8aeb183231dc44a8dab1d8203fc09884830c622fe46f7803d1da23ad4a468843002e011c0d194af03ee373402a95890692360c0e18e988907005c00a8aeb1832001476080ff02620db463b85e90bd617b48e98455097a106c24084ab112a36ac2808d5f1136068c46389791009005e002801515d6306463b85eb1d9e120c6af8017249e15a46e694af2ac5005e098836d0906226c0028d5f002a2bac60c8ec101fe31dc3188eb5002e1204283c01515d6306444a95631002068c40780b9001e202a00bc01515d630647678ec101fe17a42f6841b011e2254ab1880100e6068ca578bf9101e227c4058dcd236e003c00b95c30172150c27a961a890700545758c19000a3b0407f813118ee17a42f684ab112a558c20d808b08aa18c45fc9461236d001600a8aeb183229f400285db026200545758c1918ee1e0c31881650bd217b4241803d100201cc4078825113e141c20d808b194e2fe48db858728c235722c3ceb3295652bc00b8dcb084e0d347e04507802a2bac60c85db090212ac5cb8d5c8907001400a8aeb1832558a002c131002a2bac60c8c770f0618c42c3816506da17a42f680050902106c0478ddf0a0e226c40280631086150c2418d432a8236bcae18ad11b2207dc0de83491b41120e318816506da226c9558063011e2fe42a18dff0906068c6ad85451a8a570c6b14dff9a8e2b44241450795d6005460c8c7702621e0c2f685e9000a12046ef8dff0836023c045863102ca21a4aff80c300560254283803d17f220140318deb1ade206c2a185452baa36dc0db81508a0f369c6c88d6b097e141c1a74dff8c62059400a8c19194e36a401e80629bbf005460c83c32bfe55d2002c01515d6306453e8aeb002a306463b81310b0e1e0c002863102ca0db46ef8dff113601cc4598c190a1236a26ffc015183212ac6d48da7097e57fc6b54ddf95d6005460c8c7702621e0c3188165007a01cc45980630a12329a5cbc1a315af620405c48db832a587a44dc03f00764c92318ce29069a5532002c165002a306402385e911b62e5c6538501118e22cc4138ee70b1618c40028da7007a52a40398deb00965534ac48d7e800b226ca468005084a18ac56b4ca78a86059400a8c191d6601442a28ec51b9605a4ae18ded1b522fe60c9937e972f005460c8a7d81da0f0caba809f2c49236e0b2858511aa22a446d80ff01fa0f0c7598e4508520b7c5fc48db8b0a236c95295a51d651e0e00a8aeb183217a42f585ed23a6115492784bd0836150c24084ab14fa55d43c14a7d95d600542f485ed08aa106c2558c191d9e176cab191b91ab91e0e0b28585254a23346ae8da90076068c4bc80728b0f059400a8aeb183217a42f585ed1d8e55ac07f858723a6115492784bd0836150c24092a48b0f059400a8aeb183255ac2c38d65172e3b1c07f8c771d76014401d8805108607dc0db8801104a04c40318db10a863a94a558169022205422c3cebb00a200545758c191d8e03fcab5816518ee36c401e8a7c826300545758c1918ee17a42f6918d0f06161c0988ed11d8e3594ab580ff095636c420d803d08aa3aec0288a7d80c620047528825102a52a46fb4131802a2bac3c18587231a306463b85e90bda04c472e8e5b1a9e36642ed80ff095600f420d84551cb2014403188010a8a20946de94a9102a377a098c01515d6306472b87830b0e)))) (q (q (ReplayFast.packedGroup 6 0x5c40a8d8f02ae028424080491b2e03f46d484431b5a176428488b3108e232c43881fd036e06fc6b5810301c6572c1628289060901b600a80050a5e341424080491b2e03f46d381ed1b52110c6d685d90a1222cc42388cb10e219bc33f84b703f207fc0368157060e363c16288151b2206ec0de8d6b1b42040c04f8ea883db07b46d886df1b6507b600a80051392350c01d852f1e4201440248d9701fa3414240845f008e19dc34085eb04a6111c2418d9902da096c16e8d95020e183417b8d6b287e0b24408880d1896201469e81ed2fb9120e0248015000a365c12989c91a8600ec2978f2101fa34142408163291a2044a1f88db1b5e35acad38d9085bb012400a80051b2e27246a1852f1e42117c02386810cde17ac0b691a91b2a183416e8d6b00a6137c7de82611b260a3459842dd802a001422f816d008e46a46ca860d1a8614bc79080491b2e341424086770d0217ac065943f05920bdc40889fd10aa024c11682610406364a058c005002a17ac16e8e27016237aa16ecd7f2a72361a058c5eb1c4e569c75c406f9bee3624ad38ede80930054002866f0a5e341433f8049096e1b8c02385eb0162014c71382df288e33bc03795a72b123b7c75c8447254101be00a80050cde14bc682867f009212dc37180b105be511c67785eb1c4e38a403786e502ba0054002866f0a5e341433f8049096e1b8c7728d671bf23af407b8500816301bc0248015000a14bc68284810a0e54e424180b11a8235bc10fc0f729524fd446d40b1802a19bc002852f1a0a19fc02484b7043e117c3718da300de05740868481008e03c416e805502d602c40498111048204b44058829102650fc6b284471ab5141e3378015000a14bc682867f009212dc3728ee0890701bc00a800508be19bc2978d050cfe012425b86e3021a011ca9c95db05ba35046c48d7f1ada111ca578255049235dcb068d7285bb01bc00a80050cde14bc682867f009212dc10f848105ba120ca1f8811104e05043728dd48907084c6a242dd81e2057401e8015000a19bc2978d050cfe012425b86e3043e12042f585ef037e070c6a28ea31ba63714a1f82dd101e625c6dd406f8cde0054002852f1a0a19fc02484b70dca36ca024c015000a14bc4e4806f009236b42ec8da8809301bc02497db002a2724002852f0906141c2ec8d851be23b5ca54953910464a7469e834e8a0f00544e484830786057403780492fb617bc2f492fb000a14bc7068d811bda012c7628ec92a721b8494e8ec7049e14062238bf88907057403780492fb6042400a89c9043e0014297845f008e1c843918053013e0b7c9008111024a05ac70c80931c524a7412082670906202c22184471d8d120e0ae821f002a00140298047013e4804088812d1056220cbeb85ef0bd24bec4e480ff112a383419b8e5a80df0124bed81090bde17a497d80151392001422f80470e421c8c03780ff078636a47068ded00a6027c16f97d7295248047158e5b1056049419b816b0126099ca438ec680df0124bed80151392087c002852f1a0a12042418da91b22141c6b581bb0b0e208469e88b3107e07dc0378501102e12fc6d34587837600542f5834f285e33c46d345078bde17a497d8015000a120c6c989c91b520124bed8eab043e14bc682848108be011c390872300a6027c16f97d7240236546cc8125009e090c0b18e191b4e110ca5c44838212005410f8005008e120c029809f2fae4804088959b036e623c071448380925f6c08485ef0bd24bec00a89c9043e001422f804709064a64283858712a636dc2f785e925f600540028109008e117c94c80492fb622e44e48ded0cee19fc2f5816b1c32024c275826704b2376c6f58df7097e31ca4a9c1150376566a2c3c15d002a001422f8d771ade36046b88d6d049a38646bf805108862fe2283c1350a0d120e0ae805500b2254c24185078226566c9988d8c89070054002852f1a0a12046e48d6d1b6e110c4f94049821217bc2f492fb002a272410f800508be011c33b867f0906161cbeb92990786015402c84eb0092254c2838dc91ada36e46e084bf0672283a283c15d0a0e05024a9c3c3002a00142978ec31b02372c0df9600809319fc33b805909d6015c02480550786057400a80050a5e17ac94e89531c1a39dc6c08dcb067206fca2b8a1d0842283a4a9c015000a14bc2ec84431c22373c71782431ad1161e241815d002a00142f785e925f63aac10f852f1caa04cc414882b1106161c44a89530bb2384472f8ed7049a54e475b805112f3110c9314953890605742f785e925f6005472a821f026620ac44189c91cb656c4706489b888e498a44ac015139222522c3c0150906087c0ae85ef0bd24bec72a81331056220c4e48587112b01a407f83731cb5161e241821f02ba17bc2f492fb1caa04cc283c8252c0d120e00a80050bde17a497d8eab0212272410f852f08be011c6d68da90bb203fc241805502d6386494c80931b4e366412080510886058c8c844839b1e628c0ab8015000a27246d4852f1b5a1764084821f1a0a120422f80472fae4a646b58059037e369c2218eac843f0054002852f1e42005cbed81311b5a06b46ce4131802a001429781a7034a3a0a00bc015000a14bc4a94005802a17a42f68aeb18320014230841b090212ac00b82670262087c8c48dab0346357a098c01515d6) (q (ReplayFast.packedGroup 6 0xa6c0ec8e5b294a3b3a10fc5ef0bd24bec7068da9122e0a24a5b421980920f0c0298043013e48043908723024901a607f80490bde00542f492fb1c1a0f0c16f8e2b0406014c021809f24020444aab806700d203b4424884d105204aca5a8dca825704ac73b41f981fe17bc00a85e925f6012470683c305be38ac10180530086027c90081112aae39dc03381f91092213441482191b9604ae40a957f1b520ce4095421980ce01a407694b483f3080c0348219051254da024c01501e201243728d8a83db4a64c51413189a2075a024c04900df1c34a428005080a5562036c005080a222c3068d368093014c021809f2402005416f86e30bde17a497d805d01da1c8c024806d24e6039c16289250262075c0a48111000a17ac6db8db91b76372495b820307ea08b4648806f10a5075e2f585ed1f3104c647e801480db17bc00a85e925f61b8c04f8053008648040888049097a1354268806c8163075c17180e280df001402085e90bd6080c2f987f7030234aa036c723002a0b7c02e80ed000a010434085e90bd638c47098df31ba23ae476f820300da0fd42f9860d2ba22f8469588ab03ae1fdc1d58181194901b60db81bd01c60b8c74d4049809206dc0dc944f09aa37ca024c015013e014c021920105be03b402480e7097a13542688e310222019c09b8015106a22b475c80052ba21b8c76f40498bde00542f492fb013e014c021920105be01a4162806d106e012442c8ddb2c2e3762036c11100ce04da024c01505c60b1404f80c105be17bc2f492fb00d220dc449885900da012470396171c4901b671096171c0501261c183da802f215c09b401581fa46fc6ba80ff1c8a572c7258043013e03b42f484d5289e039c0ee863b30fe595a002c015009200148df89c903d9001600a80050a5e005c790866f1a0a19fc25b806d02ba012424085e90bde02c418282410262087c09f806f1022209c099814103f2088436f8cef26520d346e9413f84a6095412788691c7104c63378015000a14bc682867f096e01246a68253026102c600b806d002a00142978d05090202c410f8d632a72356a058c015000a14bc00b8f2105ba20c43378d050cfe12dc03684810bd602c41a78113028206fc414813f1026150ca1f924f1ab50d3e00a800508be0d3c75c8e191ba10d3ea9c8dc92bb637aa182c015000a14bc00b8f2105ba19bc682867f096e01b40ae803d0902014420e8801088e04c410f806f1022209c0a081f90dbe37dc76f95db1d4507e67708dd52bb637e2037c015000a14bc682848100da19bc33f84b70262087c79080490bd217bca1f94ad051201bc36f9839312904c66b386df1ac9005e098806d02ba012400a80050a5e117c4e4830502d6386440a929d002e120c02882dd295221f4414834f0bb239147628ec90ab207e42cd8e5b0ec609441ba8378869f0054002806d13920c1440a8483295220a400b82dd103214bc098845f1c324a74028816b00aa057401e80471d86110c1a792631b0a0904c4d4305802a2724098806d02ba00f402480050a5e0c1441484ff1d8639246e7804d1dae3b6ca9c929d0886498c12982511db21e1c72f44ff802a2724182882b110620a4098806d02ba0124002852f0bb239146e58ec51d920134a9c929d03f2396c128837506e507e6036815d007a00543c38ec703f2226a1bac5e90bde0cd419b8e7706ea3832182c13100da0c140d385d90282372a182c13100da057401e8049002a00142978ec31c92373c02681411dae07aca9c929d08860c1493188352af50c162f485ef0482092c1108e1085bb0054002806d104a52a4098852f1a0a120416e8141060a272424188151b9617646e7448382620054002852f1bda17646f84305800a351c6a295db1ac504c6036815d007a012400a80050a5e34142408131139246fc7908305090613fc420884305ba3534a368d5a89ff0054002852f026227247908049237e01b40ae81fe890704c400a80050a5e371c6824305802a0014297813113923c8402491bf00da057424183052c0e0054002852f1e4201248df806d02ba3414240882505ba04cc6a783372aaa3522182c015000a14bc09889c91e4201248df806d02ba3414240830489070054002852f026227247908049237e01b40ae8d0509025654182cd652c0e0b76407882515ad04c633b866f009204c437541f98092001400a86770d0217ac2f782411c6638d4b65823e8263001400a81310f16390a098c1ed00da057401e8049002a0014297845f0cee17a433785eb0dda1e14a15865500f60224046824104ba04c48e98e2903f2209c40282dd0886254472d94891c190b760368015000a14bc75b8e0b1cb2069ca4441f983da01b40ae8015000a14bc68284811086231c0fc850908863adc0d381fe83f307b4036815d002a0014297895103fd07b602480ff01fa3912098c06d02ba012400a80050a5e341424084bd0262210c46384ff12a2391407e81fe826319bc00a80050a5e341433f84b700da0574024845f008e19dc39086810e46209c0f684e709d6027c2cd92010ab21714088812501c604b4b439379026107b6413866f002a00142978d050cfe12dc036815d08be011c33b85eb249e54e470c854309da027c9008111025a5024036815d28f901b6002806d2a7236ba036c015000a19bc2978d050cfe369c0f684b700da) (ReplayFast.packedGroup 6 0x18ac319d48b14d11836396804727961d9c2bc853d0a831cfc51144ff84fe4fc41929243047a1d7cb23854089c73a844e641e982320dd4537872d24224bd48fa927503d20c1475089df24862752182cea113a507a61ba81192cc205bcc34892114de1d0c39685ab23ea49d48ae921108de07a455084e31356522cb9586290609138e93c93f1145d07a61ba81192cc205bcc3489210d1a29bc3a1872d2f3a47d493a85ab26da4bd40f484e309fe18341db88e1248626e227fc3d109fd183608c92750abf490c64844ff8f520b7413f83ab0e2217042c344e389fe26ba0f4c3752cc205bc28b811923ea49d4537872d25ea1d0c0408047010a07a42cd8ab507ef5cac29e43758906298a182c743008e1cac9c48933125a23ac9228767252e15e429e85170a3e4b7c55542dd82320c14022917505ba18a41ba83f715e218aca458afa87ef04641ba804522ea010c02383f715b21a2c75096f509c50fde08c82dd06ea01148ba84d114a6046431483f70d1618ac95e948b15410fde08c8a9f07ee4af2268c043008e5bd21bac043008e5bd41828b01008a45d4576868b19ce0dd455142dd82320c1402291750086011c75096f505ba339c5768b0115461a2c1bad2bd15990b7602180472dea0c14022917506ea0b7426884e3953627643598a15077a157a268c04522ea0c1402180472dea0dd416e872b0e86138c3b385790a7213442d48ac7241e2a7a271c72b0086011cb7a8921123e1fec8ab87ad0b5a619c54c44d1808a45d416e872b008e14e42d487ad2cc624b48ab986713a60854506437595e2278c55298671286375c9e58a22860b020402380850e7e183208cc119060a1cfc5138b0509a22b4c2d68ae4860b04641828375152618cc58285870b52138a2c3c081008e02142c346338102011c042860d8b7e161e29c94e10a7d0dd608c848315ea2b4c2c38b0515ca16ac23789e51d420c1458180810086020c042837511c623a446792830c1a147c560859b0afa50dc20e9153132a195457c80b51ead18363d1831f0102011c042853d0b3660c43b0899514721c9c5f9827102fa0c641c543758232168c0b793f106ea28e22c3c11915a616c4271ca2709a30464182848315ea27949c989351bae4f2c314948b15f1120e02280470e821822182c11915a6011cad48ac115ca0c145499303242624dc4728dd711c616ac51387550a321e7c39d831f13ca1e64500939315ea2bfc582873527965b043d187f10d3218a418c87c529361e32182c119144e011cad48ac10086008c022808522ea2bd44f296f51402085455384350b96240c57f4119890604642c3830509c62682182c081008e021438484d08233161c0408045008e02143068305101a147c2cd85390b52046455c8aa3159a5f24909893726d62bb48ba85c082331834182872b008e02042c38085101a147c2cd85390b52011408c8aad158618cc97b9175150d046630683050f0e203428f80470102161c042859b0a7216a43958483008a0464304c6970c1120363c385870906020402380850a7a166cb7f89a08f0f183418285870906020402380850e521d044d096ff0b3614e42d4863302322ae45518aed159a1a2ca8a4633955a2b0c54d8ad90a32602208cc9a12dfe04645638a9f156254541fbcea105b904663cd85e126d624cc49688cf11d649143c38a95153215f43a38519252e50dc4838549123218cc31583f702ae0464c1247878d161cf6525951514a5183624189a10e7e161c0408047010a5bfc1f7859b0a7a1c5c47943058b0e120c0408047010a27045708aa516025bfc1f7859b157a14e42d48acf2f92238c467943708422bec18292888b0f14041f786ce8a0f1464a7745018906268227fc047010202142cd85390f5201142e0917503d6010c023898912ea25fc4b8872b0d165454b7a896c890b010c24244838906296a268c7170eb2166c29e448383d6259222ad2790cd222321e1c7090e2e14fa1c1ca190b410dd60be8994869f3bf40ca8fdc860b0facb5e948b22a608f418286e130510c161f5807f003a008ca45823d2c9e1b84b7f967a85bb1a2c34989dc85371caca8841af8bc2242c42e92b280bf1fc4bec405d8e7a5c0a02dc05700a61a1c33d82fc801b1154bd2400b80b600340058009000e017419c81af00be53ea116c183065a59ca10fd40328ba56fa10cc451262d07e60e3958e83db06e40ab8ecc83af1e8c9544131853e4d8a034c069000904ae1d1818e80d310146994067899a075a024d5850009005602480f700ce3514035957501e2350400a82df1a961b8c6b281311ab618340fc8d47037201a400283f500a603b46a1812b0a8a357c23181ec83f3569c6b1412ba966246a033c0f700920054aba86e31aca03c46a082df1a9604c46ad860d00d2014cac4806680d300142f485eb008a04ac5744067809203dc00a80f11a820b7c6a595750dc635940988d5b0c1a1a0439185eb1a8e01a46a983a919220e0c033412b8be63522034c04901ee00540788d4105be352caba86e31aca04c46ad860d000a17a42f5988d1a9217cc67640679aae0b8cae38d628093005407f806701da001420286810e4617a42f585ef0e1a010c97d80490786555c7068053013e0b7c73b92011c5604440fc85f31d8e01a410f8ded07520864058812b1b523a5c4158339070606f444191bb1762))) (q (ReplayFast.packedGroup 6 0x282c4a58a17143611c423685f70c2208a4190429d860a09cc1ea80850f461a6402f87f10906051402e83ad0d6a010c023829d0a821af4b7a8689098e11a437d4541860a09cc1ea869900be017435a85bf098e1bec2a0944d0636282c2358a0c8a831d2453444c78042020c00d823f060a131c18d944d0e9215043468a8c898f282c3468a1689071ae432188f910c25b94a92829d2382131c24b91c8877b1fc43e34305803627aa137c3d50c1907a613c91fe80ff120c40b880d003601fc4f389c513f6085400d89c513ce1ea4021804504de256a03fc817104e07a4406807f13ba271c1828887125a455c1de89d525c2275a1dec0472b5261e44f0899b0e864f2203fc827101a1a44023807f0b060ef420487430e962bb4ad48ab088131ad4a8d407f810201fc041808530f609b435a880d0f3a020403f8083010a221c90a89351bae102405a848722c62572204c887126a1224406826d0d6a1e7490a846f0d220a6410a8a1283d3203434884091032272c0f48a3290333a3475f41e98bc21ad4348879d04da07a475889351406375c24488f7077a08548b18487053110264068691003600e44a489e7138a27ec4f48819077a45cc10a8271063624d44998dd7091221d4475916327960a54c0a9899067e102412a815f27ba475a40bc80d0d22205c410882b2786281a415c69d10560eb441bd59d04f228a2415c82710421ad440b880d0d2260343d748278e621ccc2c14821902e2034348801b13ce1ccc40c89f52f3a27da40cc01b008e1d0c3a589ff2b5227c240bc80d0036205c1ea89ea902f006c4f586b507b228a44d0847714960194529480d947a010c02396f50906298c3458a4314b64af452947878d725b92306c2731279160e2418a168a83011c3cc886115d114768c9915707ae50d2242c14f06c1101e34c805e85bb4e4c8cb916282331214021906e8037101c53a811900360b7208cc01b0232221c1d691651d422bf208cc119125a455c93a851d1d42277a00dc01b008e56a408c80430a3a150493a8ab514361d2c96d87330f9e2a84b7a8a8d25ea160a2a0c047003624fc3fd91730a821e6450b45418d261cc444396b503d11476500801a880f14742f0801b0232011cad4986d080e2a1c5418a0b150a1cd42a0927514022a322a0c51902321d2c505879d128224fc48c920b063628b49f8896b02de16bc48a44078036011cad484071422011c00d95a90086011475087f113aa08543068970880f006c08c85411586101c3568a0115b5101e2378119080e4ce22a0c5411426006c02180451d421fc44eb821512ea183605a8f248b07006c08c86ad14022b2a2a0c1190e96146423785ab26724d4c33186ad10ba006c39b8ea10d321fc450087c71436277c4c283ad2521147602e801b0232020403f804701060214ad4986d15622b24545846f15b216ac99c86ad14022ba2271c2ff23e10b7600d80470f320b72260c04d1ad111fe3a886430f19101e2d98976860b0efc4ac42dd9d422772137c3cf2a0907a68b987af076e280a032c46f0b624ce200dc119008e020c04282dd06ea17c45378743003607a431486551d4227441378a9100ca619c54083050a7216a4b31821514150c160408085101909be16e801b010602141ba85f103d23a844e886550c522a1c537872d02321d0c04080470f521cfc2c38a850b5209bc306853d30ce166c9218a8084df1d0c28b851f26a62a0c48f929683d30b7400d8a8706ea29bc39681190e86011ca458a8d0c5649d44a0806511d62a443b392970e7e15e43cb8a8281370134987401b8036294a032c72d008e250449f88eb0ff61d9c9b585790b5214e200dc3750d1a29bc39681190e86178416e879d003a008c237801b00ca15e404d847f15361accc3392111286250457086bf0d3223dc47587a304d61d9c344862b0bd62b6a04dc081010a0dd4537801b00ca166c2bc872d02321d0c04d8767123e455c0f4924315b507a693a8118813718a431593cd15b501963968119008e14e42d480651536026c97f9875125a2ab48ab924324ea2b6a04dc119008e14e42d4846f0e862b8439f853d0a2e1c9428f8aad26724d4c2cf86ad123e484c56d89452da5019602385390b5211bc359921126722b842a08aac803711bc1ba868d14de178408c879d058a00e42d581e909c60c142bc857d0b02160c3c386b309ea619c4a1893f116e230447b920b231e40fc26084c301364b7c2d1819501ee101c02894810a3a206c40c801b100a203c13780648f0f011c5528a950a831cfc3cb4305803a0b7401184e308fe04641ba8a6f03d216ac021801f0c662a94182873f0b0e25b42a0818f016a28bc0be83b51e261efc78c45418d3201140238083010a1504b8c8723307618bc3df931c8c6745848bb98668a8316ac08c83d111de458452144e389c60f443c344e389c607a42d5837514de1cb408c87430be2011c04180850c6618a432a85410ece1da42bc836d102e5b3429e481782321d0c39296688a830464537874306ea02040238085124e247c6eb93532796145c2a0853d101b490c2cd463389c604640f4880d25be484c4a292750c65203608c8a6f0e860dd428b948b101a183493a8a688c1b250c4a08dd711d61832406ca6f06ea18ac534478789c604641ba8a6f03d21d0c3e98943128224fc6eb88eb24164b7c28b860d0c52) (q (ReplayFast.packedGroup 6 0x50f2441c75f24d5204602095e6803f122c45088110172001c009801e90e317fc30e92d290d303fc4bc4857a25a070c7e345f78bee0f041df8bec8faf0ee497846fb8ff645ac18d94df0cb60e12193c32707da09f411b86fb05f906460298059032213a42e789a510ae1f5a42fd05f037e3f1242bc1eb12d121260bf93c724f11f5e42b81911092014c02c8ac515121af427587d70b6625ea3ebc86915ba11bc4db887113f20f643eb893f2416217c2d1487190d22b743a486ad0bc61a1c237879d00b64ae41e8830d23e6276c4a1869511ee09c41ee8a3090d31d74b6f485f82e625ea42bd2690321213628f858f079121264e18ae703d6266241bc66d0ce613aa415c7090e1e15ca410c05900aa163c3a98572903b05940b1876a83231744410881d136e2b1454e932708e620ac920893f2416064402c8055037e416425f905a83232b144db8027004a014c02a8f7d03723e1c2d381910a2e14645579871281520ae0298055104f070c0e08f7c903b295c523881d0b5e25a2410c5d115ce2b54554881d0b5e266240ec05900a661ba40cd30325da2a5a40bd25d1e8a142c34d84750d7a17b42f580052c72101427596f52a5e5684406c30d2b95139e00d925d1e8a099c28586bd08ea41a4273971d020a116c8d3870d0e421c54c1d8595219615c23f4d25d1e8a099c285869b0d7a11d4b5d84b10212101400292272e320c5a10fc203043d139627284dd0d111f460ce95808eaf00f407e81bd253d1cf60b495b328d51beeb5e875b03b20daa365c01b28a615d2311c01b23aa492a054d2c501d2039428a80a90d7e4362308c01b2c311836082932b01ca11d416d460781e2254a010c021174e34b42d98d08804300842de85b1171917dea088b3a8847207445680d30026108a1fac3f5088210322f8c449008203fc0b188008b4b00ec07787f88b0f5d7c2e74583826e5b1c1ed44d18a3e1d4c71b44c78ec215b42b9814f0ba1120e210943688e30d849df83648817038436583e3265d0f2639d853a86eb14642da9512867f0facc0943218ea61ceca944295875e09c418d82150e6a1a3c49a8933125a375c24488752326458c14a98150532626419f838b089a09440cd815f26fd046600d871f251a4932042d01303463cfa041c02f0066063a040c44b081501d6354827b017e0af202fc15b0271011e4479283242624e42d286590f65011600d80932532099c3c740438036043448992990f1d00e634b86492bc5008e00d8055255d00865b785b51a05007e020848b08924cd200ec6870969006e503805f14f6020c040801d06fe00e41ba801b0c52020c04285f10caa007c51495170dc21b5c01089cd114e509a010c043008a217a00fc75700e9006e00d80471451006e3ad86bb0102007c00d8a690c46008c1f09231064a03341b2401b80360084041860b047e0172023c75b008e298c03ac68b003627ac39993c3003627ac35d83d107a61fa44d08a5b0b8e172439e8a42808f0114023860680bb1d6c1f088be80471d5c35d8023010a188cb84856b086900e601c8a74803b00e453a8039003e007423887ef121e01d4a8b869d15fa0f240c3811912c900e634c803900ba547216ad0e11e560a44854405d8fda11c201cc4830f860c8404284c700ba020c01c865508e21d6c2c183ad003e0074973818f0d761f8c1e883ed05aa136c26842d585aa28a2268c0852391120e2638482890f1f1435383c68643131c1904039898e0c84238848709b600e2243c47125120fb42c184c7075a28a4238928907a24d6c00f801d0322173426882d585aa0204042859b00ba121c56f8ad9142a2b0c4da8aad0e5a0c6c3a3964c890f121c50f89bd15722b34547831b02fe14642d58382890f294c24389a7150605fc2be9094890f09cc23785ab0b0e5eac243888f0dee48922c3c705063647840bf899c890f5eac94592df0e0211bc24385ab24f226ba16ac05d003627ec4fb89ff13ce27a44f889f513de1784396831b090d00e6238928907da160c00d89eb1452017452d8a631342294c5218039129e0b522c1c4c70642020c04084c706fe11c400d80210eb64f5c19283e10d8253fa2a0c32506d514061f386ce898f11c43f5890f0a01121e3a3932c89071cfc2c3447180be29ea236c26d042a0eec8b443bd87aa0ce61399716835f1aa425a407f86720cdc796405f80fe29d40d7805f0102010c0228083077a0eb4145828f053a3bdc503837f066a3c721dec05d14c6017c1de87f1140e085419080450086244478f43bd940e0174531805f042a3fcc4b241af80be06bc1d683bd00ba0a745038289003602040228083146a298c1bf821521420cd47f443bd80fe06bc4c7805e835f01fc0d78a74860b0c6ca2641af860a017c13686b50f3a1a6402e82890036010c0228047146a281c531868f042a06bc85190a91e36429423487bf090e3e3a02fc07f00be29d434c83bd106e27321dec305077a281c537831b0e8651341d88964877b017c03f8a75053b1a6439b83bc80bf01fc53a89cd00be0a72190c7bf0f72161a14ec3c5075a28a45038305063651343a18a6e8453068c798405f939a0f1451480850f461a644e6805f0fe2120c02e83ad0086011414e82bd2dda18a42df8047098e08a43a587492b522ad2114c30507aa1ad413986fb0fa223d401c93fd289a250c37c831b1202) (ReplayFast.packedGroup 6 0x10ba4efd7990a75277626685ca93b70a2c1998bec93b31a6435d87ed0dcd275608a989c93a7106c3a0853a939b044cac049cbabba585207cc03b01f2498a4e4c3a9298a1c8c196898e938f16bcb1d46fb87661bea4e1d3cb183519863f584da8a0703fc3b58767103a140a32ec6610cba5afa481c97923fd22fe9a7838c8fab1bcc37e85b5120508661c687d30faa484c9ef401784a60862008c245292e206c068800f0022005a458c97f2d8922ae0e0813c81df03bcb6d88aa885f1b0ca14842f01c20fa417e828104fa263401b81492db11eb61ea93fc8dff11bc2d9859e871b0e344a289370b5a4f6a1c6c8b10dfe0e344a287ac91630e344a2922b19ed218e2aa85ca8f5b1f4c3ea874b13a51bfe1c6894527021bfc9158d3b13b21f5435a86b3138d1bfe4a29381126e16b43d6438d871a61044a2838d080e4e049158cf5128a223c1d694350faa1ad4920838d080e4e046618c3709fe324a355c17d13850e364e6838d13921efc3e186ab0ea21ae44e846ab939a27243df83ad071a16a44a2922b0b7e32cc5b088b12c6630146348755128a48ac535873710c6223c37f91f30cc61aac301929119d922c64a2922b1922272c4e146ff8dfe1d2c667858f0642466c95a862906da31a467688bf11623014a938c9093a31cdc32188f92a4a5b7c96b878d08c605b402149c9871a0a744e649c3928a223c1c38705138527163828386871b27644e68945138a27249e0838c939327449c085eb0faa1ad44e49831188927469c0922b2782313a4e2c9cd13b225149c0922b058a0e344e88d1f19222714c1883dd0f7e3a7a4e8c945270227344ec82c5071a17ac668983119250e364a293812456223c92087d30faa1bfc331838d02fa27445d047ad8fa61d2c3d649cd928a4f9c4a2938113aa16a449b87ada45649043e987d50de6195c35a87ad139927562d48945126e27544ec87d30faa1bcc32b87ad13a527664a293e693af1d443c38643083a1e342bc854693ab25149f389450faa16a44a289370cae27549ec87d293ab25149158d21128a48ac62886b31a225f845f281eb1745274e35a8643188e4a045008c4093a32de45c19243167127364e38d3a939732440be8b6091eb0f143d386bd08ea142c92e8f4504ce0c5c04581052a5e23d483484eb2a7e43741ca856093931ad46108c232502309a4e3cd2318a6490c68949c59922459462749c387060e2437f98488faf05f42da87d6935f147c26f499984ae5b724b1c7a30d7248ea4a6d8271319143e2878a64818b577406244f18e7e14f226fd3cd2452097411d84330ebe1b0cb6f89990ada5e3c0a6816b12b2137c27848ada60605f4b18422b915a356411548f588ea54bc082924f09d521e63cf97c0880725442014877807600fc020803d1fe23bdc2558fee8bf31ccc43c45b18e6626ba249c6490dcd0cee5338a5914da16c452489c511ea124c53985bf0fe20a7439b87a30ea628ec2c7833b256a21dc5308a051bae1a342fc433b875a1d4c0208005007e00f428f919b0e4e0db418c833b1409124e5288a59129a28ec24988b5116e491449a979f25fd253601f804112c523d62d88a4914b229442038a7311ea253451d496394fe5394530494d807e010453f8a610e72147c2c7931291eb101c5398493116a22dc922893530a916c652c894d0b6216a42038a730b76258a2d8ca610b6228ec34688f50bf2281247aca3b138e23d22d8c9c30b62101c53949c3807e01042df8a7f14e526f632c859e929b253452c89bd14e6270c53c87eb1329271e922930314a1270e4e189c594a216bc4b149c3880e1ab42df8a51147627062379338937b294452c94e51476124c8ef930289271a4424949b98d5a47f24dbc74f21a526d68bd91e925b52346356842111a116c601f804114fd124e01d804108de16c424949af807e00f41d997668bf300fc02087350bf126ae382838a934f122414949a1990a0ecc62e425b883e00a4693401b8036096a26fc01b09bd18ee00d863a8c5b006c316499d803661ca2b2c01b0ac9266e00d91809333006c9af499580365ffa301c01b0c05225e00d88969323006cbe5498f80364eaa4c6c01b28a5262600d96f2930b006cb2d498180365a424bfc01b253125f600d8e3e9227006c489497b80363ef24bcc01b26cd25de00d936492eb006ca22414b8036052a4b8c01b284525b600d93ea92d7006c966496580364b3a4aec01b25a1100600d840092b7006c8334959803648b24a9c01b2411254600d9234929f006c900494b803646a24a4c01b235924f600d9198806f006c01b40938036024a493c7a70315232e35a88ca924b3cfc14690b2922f1cc495349118f4a5d0a38fc01b0e3e0cb419582792755240e97c85a091fb006c231928491e7070c96e413782b204da477c759304100660d2801890d3014443441ed822e07b2312c75f0c49236e01f92ac91971d2cb1648c78f3e602a45fc7351da9229e35e88a68c0f064c30348b98f4e4dca459c6931a7100a62d78028912317bcc2d46c98d6a22420e2c6af03890c2e1d7830a864f1b2419347d1822a1f42058c105016113fe1ee84fe80170a4400548ad81e25202292c5252ee522ae07797dc90430ca4b7e46658a3e20821e9c3d30cc907ee3cf81fa914f11d4b78489b8d7a4332185c73506152256399963e911b1e7cb70488b82b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64c83940d78052035a629d09703724172549ca9313ce06940e081c31ee112ce25985310a5214bc5408726896701a42594c51834e06b40cc8fdc989f48c40c5425b835a096a611cc231df206a47fc415988ea1a9425b401182b20042611c1a3034a3c9a610c1cd27c1007633a801c97132e246118f39032a42125c4c197035a30825bfcb7f2056068c7ae4b6f835a06ac79a4aa1954206ac0d38ef8959f2dbc7b44aa19e52068c7fd45bd8cde19fc258441192a61044201441fa21e06a47a7425b83523ca206bc41f01ae2e22014c02904b616f42da8d00929f1c8c390894e91f7013455042ad855a23ea564cac9159e428412790ce989724a47f181951e09309e6f48d8891030054aa6800524c6204461388811c1639646e483372c45228622488a0988f2ed40f58c8c988b5a8c79e81a3202131060d281a91e050246048949c984f00146d38d9902c62042568cad11a86064c6a34c23835606647894a1984ce2862610c1a91e29303678781a31fa52fe60b694410b352fcea9c8a3897c33c0c0d59022976f0ec41df8c94858319bc34082c0976348c41e54baba8ee0e4cbb442af853e0abc3444ba78cde1a0415f4ba197423cf40d68f5c974306a40d5911c86a30d440614b99a012064c8414b978ce64e1a336c66d2eb52e4e5c981a9034a06b47824b93ad5a069c0d58efc970b0f9c0f34b83a132064c81542b388b210ea150c2a1056512cea4184b2962f064c58b48db866e236a1e1c4ad07852dfe0d381ab1e112dbe0d181a71de12dae4ac84ea969b2bf41d78c0896730f849fd42b5856a487a56dd6bd07da2b6a598c73f0a7d100e2018036963f1e14b1a4b1795464734a54415f82be202a582c33715212c0e0ae8bf89603511c12f82a726921c9a57fc02d274d2bee34f967695f300f4020803b1e012b2eb17947515952bd60e081bf1f552a860288aa095e3110c224905495932b3c5644aed807a00fc01d8ef695d30e743934ae5800a0ae46a68e3d1c9a281c6fe4ae188b24b9256fc47509d51726ad185c92acd2b7633a981c95b71d6c238494f824a253a54ed6bd0eb62a742b595a2953b040c04f8a9d289d2b668d2953b23a12b5e7bb81c320992a5607e8a9495ab06e40e0908e955f05745574ad3871e1c9a567c2530496094453e90ac959329f45644acda83a00da565c5ef0e4d29f6120953d14f92b261268255214d2b1e01f85f3089a497a06ac5a51a7a0352561c05704b2024a560cfa1037e410255ec1b9208123ce4798fb1037e414a4c4c9890ae52ae601e957094df394472787269433014c50c4a6b94d629bc0e181c11edd2ad63f185ce956303dc07f80f11ddd2abe0b181571f952a5607880ff1f352a4e54a8a931ec5191e22e8646955b03dc0788eec891f47ec2474aab8bb243aa323c10b0c8d190623083f9001a190421b437984a20de2554c6c52dbd2a9e5fd8bff13ca2ff21bcc15f297e0de2552c28125aa0bda551c15d03e92a860258f74940b0a34502413b822604ea54fc3ff0a7d2a76b8080e6953706fc7ea40d381a634f45d54a9982ae05947e84a95837e070c7e74647abea191a2fec5fd02a12a4e0e08f66800f203c00380b692c302544b045f1904a17c2548c15f298204ca547c69b2fa12a3648d940502812a2e22c855d150f05ac2cd4a85abe26212338c7a50cf219c43d187f30f0a1baa541c7dd0fe52a06337867f096929fe15496ae94fb29f453f8253048a430a53fca7d217209248674a7d848e095412890be94f7431412290d081a307d470280d094f352441fa4989839e15b2214c5452b82528c2144923864a26221a7c34f0352248a53ad3ad2fd529cea0a8b3a869f44bc1a74a6fa06606fc7c14a6b837a06ec0dc8f7280230b240084a69832a064c7854a67837606e47be4a65968e2c440bf8b5a94c72ecc63281eb1675249612682512151007e224801e85ab0b5496c892494c316ac9d74a5b96b24c0c5ad4a5396aa16ac5ad4a4b82166162208c411006d1bd6349826d0f3611cc35b86f511ee239449a92c70dee4e8a37ac7010dea544a524d1eb2745291e50094f69487146499197c88e730edc138869330860e12301c7390c0521262d5846f1091274631d88b8932b1fbc4ca47518ea2274251ec95323ed0466391811885470a8c103c207043928ee2278e6e947319fc33b84ea828712fc0a194cb084928d60af833730c128ce01e9572945f013468580d300021fe2516c10b08ba5882514c1651a49289e28185dc944705f41c5928b1229287e83c8fe5066e419250ec1991437064c8144a19820a024a50bc171162e5dfc5db417182e23e445a6417182e205fc5c44a1580aa015c1b04a1380ae09740494a11832640ba355c17d076259bc3554a0f8a3247624f9d5a9001a13424f3c9f3034a279a506d49f227d282e79d81a3201d281e1488a058be6300a473c75311cd280e2108c0c93ff05f445f49fdabea57dc0c749c7a06e06fc7c349ab85d64b143444817a2d6482c0be89c70b4219a44d547ab8cb21bdc3d5859e89cf139c40b977a93f70ec418249f78b66481a4fad0af21ee0cdc80249f39e6640124f8c3d702fe4cf24f7c3e10fcd0e2613983d5071127ae393853713d3101400249e783523bfa27fc6c504fe0f7411e93f109fe59fc05382fc93cb1a44a76930293c7112c20649e18c52089c512442f847a) (ReplayFast.packedGroup 6 0x446c2ed85cf0b96447c88784bd09aa1b9436f89dd1f4a436c6ba911d2212094c66f816501a6222c82340d3836e073c842817d0302034a402ccdf19a6536428c973516ca59445e489ff240e0f5435686b3187233dc2178cc48c7b07ec00982d799be16bc5b2401383f6004c64b8c8b19121bc43998c56802738f400991150bb60594887911b223e173c2e589dd09aa1fcc0db84bd221230fc3c38fa50ec61b7c3728445067603c488e90db04a64c5c95888050c7a0b2c40d942f05ad004e1dc8b6707722d6c1dc8e3d13e2004c3f983b318c260b43988c6729ca268403291f50d6a37ac5008c1a802745248a185cb02ca176c25e913d13ba135489a8fc5088a03c406981f50026027441f884511e222a421189b9084938f62dd8d2f8b5a2d6a4dece3d1a511ed628c8ceb0e9633a4c1693530e6224b467193e329ca32ba0fdce3903f51c1e3a5851926b907ee7188e811a5e332c66b8c8d19d633a4632874b0a320c6c399870703f6484c4de87b49c7b16d45cd4e399c3a2d7271bcccb19ae33ac67498751c6b16d45ae4e3199d25e146464d978da2365a717c69d245d382e339867b0dd92b1e0028ac71022382a509c6e91dd6284a6f4c6bd0a1637a47a24e2dab96031ca5d80a509d938ae2e08adb2b9641a2713cff50eee286a712d02f03463d8256dc5c10a5e5bd2360c5c72e12053c3608ada9c3b335c2da8ce89c3730c46328ceb2ec6323270cc0bf0821384e25486ec83fb0d9c07e81fc9c2338447f281951e0d38460d181931e2d2b76368969489731a6c343828515ba12e428991a09c1f12dc36886888fc319dc33787e10dcd381e1eb8e069c1b250c6eb94b122c5381ea73916d27011506192854106c902a608380a89c0b05b49364d839b0611342208fba8a8305b4a129441129615026cbc6d90d112bfe006971123a52b3657f96b902362b32640c2751f2e1afc6cb47398fa624fc8b587fb1c0a320437d873917e1320664094e7182d3816bbb8ca09bff119c23186ea9bfb37f40e081bf1f5937f682781c31ef537ce6f981c1037242326f9d035037a413a6f8c463235537be23384630ddd37b6002844d08823aea6f5d27518d1312e013802500a601540c48ad11896255a6f4d0bb09d5377e029805909d1376e195832d072a263a188cfc30376425a187c30f0622024a6ecc313062a024a4a6c94d06c937561f3970e9ba716ec9c747ab8f661eac3d84dcf8b5a353a0f3c1e7072607826e6c6bf01b24eea6e5cf450f0a372634d972c8a1f143c3398eea918f245c34588c71269353e906917f0f61352e3458c029a87196c99b4295926a0a54a25421f9a9e351c6a18d49043e352a6e3c25f269108a6114900299db014c6764dc5885a00da6e0c6832d9136ee23c80e695a7075c56983ca85cb45242ec913e85b30b6417286889b7341740df8fc29b6f62545934d2b8b8e4d6a46dcfd72086415c81d903d0892236a533cd2b1ff9271e53389c69b5b3d240d190209a47046ca0048238282208c09dc82f027534764c683648e3f1c8c38f49f18b5a27c2287c6bd0a1d1d4634c87509157055c45545a58096169244bc7ef112d2fce5f98d228277055409d4b398eb62ce254cc78b1a39258e0ae8a988c4717ac4b14243848657a2292c6bd2f6511ee23d852482032854311404388c6010a00bc101002d25f63d3897c9b573f140dd909a9b5336240c54d11abba34426d3c1e72d02046c01b4da3a5ce57fa61fc05100963ee261ecc3d187e16cc6244c3d8b7216bc61e4da183be15640f24d9794260bd26cad1d105792b263d183c51591364609091ec9a4719fc33b84ec9593348c0c74a7d94fa2b226c6c71123d9362ea3f91ec9b131e9c9d84d858f4e0e5c31687269b073ed42238fb29b031764a6a4d7781421ddc1e2818e9a2334448d04d7581e203f47ce401f81ee007a6b9d44f2b4657fcae584752f0135c62f685eb0cfe19dcbfe41fda8a207f26b7c98d2df535b60ae812c98a307941ae81e096df07941aa81e0835b2dbc0cb81ad212d2dbe84381992235287650e8b6f18a2065c7f14b6f834a287650e8c512019287662881932109286e50d8a1d034e3f9250dca1b212d107e5b7841e9ad72fec5fe8c0126062ffa6b4d4b71725240e48191788417015c105841097c32f840d181a71e9d357e84e81b920c135769518f5f032a426a57ecafd287534ce0d38d329ab751840f04d59a5365c6a079ca6901e63f9a6abc4870e7e0f2a243c4870795353678881a31fad35061268247213d2ab607e8aac9a7706a40d28f0a9a73081c3444d37801a57b427546a38e821a8c9c84ae9a082070487247df8fbe2ba2699c1ad202534b672a8b3a969b2bf45a68c6c9a57068c7954d25865600da691c14528ed34867a881a3204906760ce902d03323f9a68fcbaf176a2f2444a8bb29a27064c0d2908a9a231aa4152868898974cc470d49299252312c0cc81ab1de906760c981a72135066e0cd819d1e7d0f0e38a94c7078503ce0d18f18802303cc0084d098e6e4f4a3e4c7370f910f4e28c83d29a0b0b8c92c4d03a23e065c84d404582120112680c07d00f2166a092c719024900a60148c4a99eb09449324cf185565a62653ccf11f1206fc81c4ca5994a329a678c1bb03723dfa676c10500892af655e9072994f42440c99022994b069c0cc8fe098ef0e9c1e64c739ffa)) (q (ReplayFast.packedGroup 6 0x4b9c6788e110052101c29487f125ce0a742cb85990a1e0c5414e8cf10eaa194c58fcdaf0346358a329c29d0e6e36241e341e58f4616fc29480c92bfe051432940c5afb60424a83946080532c7c28785990b2e031401481e51aba2846084825f133a376492e969884bf49a4ab641e58b82393471540298d7a165c2cc86e51bbe3764715967127fe00a2062c73b0b2e166458f850f142203147088f6d04ca3fb437295371eda572c017825f03ca0f7cb0483cd221642c487c91111f4e12fcaf0431586260c547378dd89c9b49a46ec4b1f8b2e16642878a11296e0f3c3384a1194be3762505c1e50692078247cca11213923460508ac90eed1bfe7fa87bf0ce3395c5054389a2da0e22287c6710fe22d7433892e70a1e15e470895ff03c204d46658ceb19ae32bc3a585191c9a1bfa338cb5d0ce2143c72d8f450d3623e446886ef1436129c70848d18af218a4468467196ba1dbc2cc8b1f0a1e1cec72d8a1b0d3637242948e11094e19c437586770d7e1c9cab38b6e9cb7170450d465383ca582c0f0450f96ba1cec2cb85990af2396c3f8829d080e4b9c34c85290a5e23e43cc890d1cba18a432988d10a1e2674737c9fd07265a02468cccb19d6335c67288d1197d397634c829d0fe21ba433b985f078d243634c8407053a1fc43d193e9028a3974bf18e6f0ee6194cb648221121939be377978b2dda38bc15e8a2f2f6d397e6578a0f18013976100948528fe1bbcb35867729b5396e0b78e1d1cb3332c6758cd719d231943a593989a67332c6758cd7274232324ffcd3313fe447a72bc1a9034a3c1a727cd1320250caeae5834e85070a0c195820c9c9b4c84930494dad022532705ce0b163e0bda725c2cb05a242f2724cc8d19d60f546184dc192a2542a4fbcccb19d6335c4fb8cae8ce719cc33d86e691a31464468461f89d211646b8808328f65adc30f84ed0ce63702341c68309d9391e2da920695cf1084521440392b2100a562cd2902fa328a4fccac515ce27e44988a30953f5adc9278a9e9a7b025c1648d3c9c8b285468e47d1807a4ddc3e84e41848e094486045818e76542c1928e408af716042bd8cd098331c343908c190a792a0600284051501390e4a892389c8325e41d54e3f8e1a1c8c39089ea9c7b32dc66f930319a537ae77e807f1e3d29c65e48bbd177e2ee4c268bb2949b29c42be8a4c9aeb334c64483b318c1352e2ed8f509a7b0944a7c464d8e1a1c543c9464b8c9a192c0494d0b8132027477946d5a58a1b7436a90ba838f02740e3843e9a0f48748e842f78ce619ec3754161a34a0bda0adc15b02c23f3a641c7870fe52fde5fb81bd30952fde84781c31f0d2b565fb8ad5206d1dd63c087750e4d316e33694d6987f19d433e86ea94ff29fc154802d2c512fde0de81b920a12f7e0dd81b91ee12f5689681c120c12a6e54d8f6a97432f7c2da8bd488131ccc2044b539f5e06fc82843b5876a0f041dc8bf6876b305c1da8ca0961727046834aeb98863134c3a8c488e3f0f6438f49bd937a34d2529c7471a3528be04482208007342c51787f91036000ca1644a9821612a4a5d489384060b4411544a9a6c612a240fc0ff03d90f6e40f889307b5292e8d282072c8d27764ee96131f7d1c2e38587130f2527fe69981a520591de65a98c5b0772320a3b6c7790eda1c9a3dac10b28c11da63da85d70ed10bde10382f693bb3d342ec8f52934307040e18f7892775f3ca9b488b96160f6459b47e98d26352a3dac7690bb244923b4d1290bb6449a38fc72b27a11b663a1893b0ed1004e5758012861756340509590835b32346718c6506163002032c065035916e652985b90b5e32b231ed415282e2fb22d2c3b118bd004ec208012883f44e4c4140d381a645221e4cce916ba0efc632433b868e5fca16bc5f716ca30241dd8c6c84b7023ca2a41fb84ee00da0d6d13b0bb64502032c5d70bb244da009c1fb00ca004c0d68ccb0f6a335a0d6c7f3223d004e0328013018b33a460083c116b9004e03281ad0026335c6758ce9195e484465f4013802609e40fd87a71c5e031431e85ce818b1a743d3827913924924b2e840122920f243f94065835a07ec00987a700ca44540b285db221e447c88d86e50dbe1b4436c85cf0b96135431e90db223a03140db84bd1f4a094c2298f392c2634f42d240c582160312032c1ad03f6004c3d382d70b9e172c31e825b00ca340c0d4974080cb004c0d685cf0b9618f40fd825b00ca5a6437281a9083e176c7a9425b8bee2d92032c7f30ec6172c2e791f100ca06a40cb81f10fd207cc2ed871f0dbe277426a94bb17421e1c61f825b17123bc4129845306764c5c0ea82cb1e851fa67a9966d21251c7e20f966d212101965aa8b5b16b22d945b38b370d6a019231ec7a704f21a7438f89c903aa162216bd141229205942ed913b0dca1b7c36890ef228e094c22982d714963d6a16bc03b051e06a44b39550835b07ec009863d0fe60b5c88d81ad0fe6332c66b8ceb19d21d2c28c90150e62539467141ad835a18f63f485cb229106b634d87f305ae45042ed913b0dca1b4428585130c7a06b45ad8b5916ca2d5c5b38805a41a1bc20d6c1a9035a1ddc7ad463d8f4e09e4b8942d78d361e9c2e586bd21ba5aec9138285114e54dc8a586431b9107ee71c81819c7a0b5a069c5d72289004e0098c9503f6004c31e8805222a) (q (ReplayFast.packedGroup 6 0x54748aa950703ca0d3c2e580c901861af40a295dc859b07a403f8029059907a603f802905f63404048835b03d21e8c34c83c3133a0c8c1e283170c76376cb39447d926231ea1e1c6990f4633c406082ab0b7e4b9c05286e5127627a425841e983d20bec680809119e20aac1e68991062d0d6e03f802905f60c8c3d38adb0d320f1419c899d0d7a37fc2cd816b12522b446b186ed06b60e4434492eb14ee078219cc69905f6340419c432380fe00a41e583231ac603ca1adc1df09aa078a191c3cb0d321e8c17d8d0106460ce606491a126c616fc016802b00d2263c4fc432387961cfc3d182fb028a0a9419185bf21ba27e2191d5ff30b21af42e58c5116de526c50d4315894e1702166c7f30792393a0f4c7f301e5079e39590b727f106363a18a5280ff00a417d809103ce01fc0c691e5035b09fcbc3418d80fe06140c180291a02079c048818d158a1a648aa852f121a1af48f88dff0b3605ac0b682cd2a6600dc39c8402831b00a417d92490eed01fe0f3802905f6063439f86992a3a541ca30890d03d21b94370807f03aa07441e1407f831a00a434c81e722aa14bca8e81e90dc24c2c17d950728c25f8c0b7809113ce3924186821d17f232bc63281ad180254140d1807e83d3079c0c6802905f6541ca3081e9059b075433841e98052063434c81e722aa0beca839461121a1af46ff852f2fc6547439f87a313ce39249de80e106464a4cb3b86812d9256b4bef84f31421079e01482fb1a02024456d87a30d3207a43168183078a0e646bb81e7062e0c541668338862b1a64680862d01220bec1e283170732060c3d187bf137a0b364c782370815079e56d81e900520bec0c18d7707260e641e28d010c5a05bc0f3901706722a848f896bb18620b344fb41e78d321e8c17d85bf0f7e37bc2cd816b1a361af43768689099629dc0f341e995b61a6439f81e9018a0c540ea81d106b61f1437286e11c4e0f0e04184e90c3e1d7cb5b435b862a075456d81e9018a1efc712431581065f8c56d802903d2031417d831506b65aec71b435b8d321cfc3e286e10da61b94bf180c50f46389c1ad81d317e65074aef853f13be405c69b8e490efe0c34b14435b81065f8c014835b1c92405a18acadb03d21efc18a830d078d0d6e0708da72eba2a2c23e4315818a34a20f4cadb0d3200a439f82fb1a2207540e883150f8a07a4834835a83d32b6c34c80290e7e0c543e282fb1a2207541e887a3075a2eac19c86ff054a23440f483c2975700a417d8adb1a22075434c873f062a1f141add4610dfd0c5601482fb15b634440ea808303a20f4434c873f0f460eb40b780910b7e1efc69a86bd0dda1ba42328bab06b6518ca479791062a33aa69ad7b70dda07a635f81e89a232b6c34c87a300520becbf180831a6a38ac0348e370d7a5aec23a8d109c6f1a6439f87c50f46172c19c86ff01420a944688da707861afcab34e2b95b61a64014873f1a6a1f1417d94611c56405c72480e1252a0f1a715c2fb28c2389e2e586fe9a6b2b6c34c802905f616fc3df94611bde166c0b58d1b0d7a1bb42798d2901c24a545084d299c923d1a68dc5cb2f6e495cb934315862a323256dc029158b38dc6734a13892e365a4fcc5cb143526762e58e10876b1974903418d805206343f983cb13fd0ce62e58e26831b00a417d899d031a0ed43bb83cd010906364ce802902de339c2e083cb0ca63a447498085093e594c0c68338937b172c712499d80521fca486c5cb0ce10a86bac86090d9a0a8239cd5bd06c1079639f87bf03ca0d3a19ccac5137a346c69a8d2927f21464a7541e9997e335c6658c8d186211cc28c833880535fbc5ae8ceb03d2101c39c87f12c661a6448680290b7e14a42e586bd2e8a2b44c2f41e983d21ce43d38029133a27e434d85cb0d7a372cb5d88a72a6e54e4aee49f9933a07a439c890d13f1284666b8e5f199527e6b9d8928933b165c2cc81e90e722434014899d13f2172c56d8a111b9527e6294873b2e762b44a85499d83d21ce43d3890d00522674ae5973b0d36129c2e58bf31276372a4cec3cf069d07a639c890d03d11ce639c829d0052172c3f886bd0ea2382c1e387f10d32143414e83ad080e16642df899d061a27e46ec499da2fa143435e966b0dd2284c6f8899d2f1a27e239cc90d0052172c39c83cb14391ce62e085990b2e14bc6e5869b24d211d46ec952f061e5c7c72488610e72382e3a587491a2d358e49487bf069d310e66b8ccb195e27062d989c0987b30946248c3d2742310a6aed25b18f524364868b5c831b06346464a5f878a1f2a18acccb18621d2c18a490d99d61cec2cb8599005205bc6ae87f1080e1a6497385a90a5214bc2e587990d7a1d444868a5e80af47c42058057061d297e66b8ccb14be30046578ce319ca146448a86950bc21ab48ec88e510f213cc13686ed061e30c2486c7f12c6645f4486831313f935761e480290b9605bc2bc8d5d1ac6335c6658ce91c72300428c89150e961a4c47288e3242622dc46789370a8e245c20e8ce3114e1e64657840508de4f3a6b1c5c115b652dc6e54d5d8052172c2cb859903a607540b79295031a1a7435e8a5f191a376431691af0992382a0c6c38119ae332c71c8e490319194e67483b9191905662df81588a1f1a04b6443899a2a16d468c431587121eb2014d0d516ba00a428787f1053a) (ReplayFast.packedGroup 6 0x142c34c87a70e7e4b9ca8385bf01860564b3888a721ba24ec8a58979072a372430c89ea867f1a6439b87f1053a53dc47a4029814a04640d6969b0f3a1e9c0148c311996335c35a851923fa250c49f920b067e16a4a8380c3074e32fc23a96bb21ba0e641be43a7980230c423992550b4e338c0b78419097247fa19fccd723fa24fc90585190b3e481cbe4846902de32fc19f837d8a16335c8fe8941119e14643a583df08690cfe2858158835b02941be833f03590e267b08f5b0f7e3cea19fcc65199630046218cd7195e1d2c28c83bb0cc61acc2d99353197e217419f437d814a5a6c08c437b878a47920d6cc310d6a310a08cc0a500520f2408c83cf06fa06b41d3837b0b520e243a5840915c6004a1d3c63b045a0f8cc02953300b6254a1bdc119014a0df41e783c906f6346492883a686f70f241fb41ad823202941be83cf079200a406b85c1035a0f8c0518f39016a2a2400941ad8232035c1be83c9035a346462686b506f506b606b83c908bd046670e81ad014a09e41e4811907ee34646268d270d6a481c0b791fe82331a7413c83e30d7e0c3495c8119074a05bc72c43f799961d2c1fb892d0f664e3c32b8d5c835b02941e480d708fa117c68c8c4d1a4e1d2c35a81ac88bf117c23c892c88fb170406b869d04f21e9c31d83e3061a594cb3a92952f2a02ac2e595ff2d52452415e87f30f32474223cc3f71995117e9f1938f18e1102634985b518f610246244435ab96077cbd083ff826a153a1fbc74b22ae1f3c35a8c490a324d4a1d3c3a7125a5034626976b1a4d0e9e3a591572f2650e43e7437d982e304c607820b17e10dee3a587cf035a24fc69387fb28190d6eb46836a867f138cb58433b87be0c944c285810eaa28da195ccd70a32169c234847313a232fa105c5b50e0d06b692d8b0a831b077caff80f282c30c9c20340a5991a33ac05283b118c90296052816119ce1e8c014818d2a0e16fc1e381451c360fa4b29979500b611e411b8e42831b029439f818d078e5ce42d48c650636335c1918cca831b02940b08ce7031a1cfc3d18029028a06b4105832b1c9230f2195c3e92ca65e5494a805b046e037407089512d5214da0d6c0a50b5206b4193c6990d7e0fa418692952d06373407087bf2cd65db47cb432382fa288c3319206861f0c6c39782cd8f42199a105c30508f907a60be96a682c302940b083ad05390586052873f014a101c2d480290fe20a743aa87910f1a0f1c1be865102c206b67248d3282c30fa41868dcd1901039e24387c881b31a6c83497b50a49030e38a8e3e814b194c06183e9014a328c64c874b1942036467380e7035a324206cc3e90d7e28c465180290e76280464886ad03d200e432487992fe6105c1be837b12b60c3c06c8dcd02c107a662c8733194632643a58c9f0d16546a061c0a5184a328c64c874b1942316472480c2835b49d43ff8c9a81874ff449f87fb01864e3a052c0a519d1056e1138612814b33ac0ad80a51c160f4416683e91c160f441dc81ad04160c6c0f486910d1631c4a728c7c82b7029401483d107d20c8c673818d02b50c8e39d88610c860cea052c0a515890b36673872b0599039e39580290ebe5be4a459153047a2aa43229795085e4d1421a83ff01ce24cc47583f681cf221c3d78693180502960738a0119ca332c35680a519ad0b361dc962b03d20c6c32d87d718f5082e3998c6483d358ac9a5831b0d5a31fa073c0e71c160ee472481ad063631920d6d44d2c561ccc60e40e7805206dc0738ce7031a056c1ea81ac82b7339c39583b92c560c6c0ad41ada9c62baa0adcc1d18ea1ad40528c7a81cf218432183cb1c920ee487f910108a61d8c3af873b0f260d340ad9045200a162c583957a818716d464d40a582fa391a014c02916b901fe4c28902805300a4bfa807e805301fc01482fb0122030c05283e703d21aec2b583a70cea09fc14281ad01ce37fc54381de83d301fc05283e7018660dc3d2802905f6340413c83ab0e460cb435d8a3d0b82616449440a580fe0fb4061807f00520bec048856b03d20f34105859b2c6a0f3435d87a5014a0d3cabf91b0814b118c18b8dff187e079433780a4841705ac19581de83d300a403f869d0d76030c68097f10eb60b3415981e9252a0374193830d2f2a07644a88dff0b3605b41b295770796082cb4141e9805201fc06182cd05661d6cbf8869d0ca61aec3d282fb012207a40ec816b03ca166cb1a83231bfe0aac154829f067e35ec7018e6b15e638843c18892867f6164a638a1c86471a7435d85c903be05ac2cd963508c6117c6ff930d05560aa48418f812102422483f9063097e17cc68642cdafe24d0419f859b02d6077c2e481e587960d3a052c0c9234212a4a6384ad0d36029425840c3818600a403f83e72fe21d6caed8540818701fc1f6808300fe1e9401482fb19ce1aec487970b0ad61d6c06195db2c1207943a287471a2d030e03f802919ce05bc35d80830f4a0bec0488579121e5c2c2b5875b03a6576cb0482cd03ca030c5e98d151a320e2464c8c0f08e659bc31340c38186349c6878d310a3211cc21085472642169a061c0c319ad079616186d703c90b3634e929503ca07a68ee847083cb17aca1482c3283a252472240c38a321cac2da85a111c6484c46789370a8e614c5018c1480ff2d7401482fb00fe07a416687a30d32)))) (q (q (ReplayFast.packedGroup 6 0x11d44e8833f041e0f3c16b80a517da31b40518c1a814b083c14b8c39014a337a14bc74b271e1ccc49686f122ae6044617416180ae0dec20d829702c2083c1168cc918c232246698d7502fa0cee3ea9398852f1af423a87a30fe20a740a282ad1e8908b6107822d18c6315c63683b906461be4378422d841e2edc309420f8b7616bc66f41618d36142c93486bd0f4e09e4913862d150227241558dcb0091028e35a91ce80af0dec3ce841b0d7a015c0b080a30d321fc414e85b9199231846558bfd149e291c1d683c708de02d466786ad041e30b431d83e3045a47c420588b912b20bfc8d29837007205bc66685a3042a269c472420f816a1a54237826d2cb2485c66684f3041d028e0b080a2841f1a5c24940a387fe035c2e08cd3199231846558bfd079e1ccc9438691016a0f4422f8f39014632220b0c20f053a58cc0b08cc919560eb46448c2d08de05f436483bc841f334c6648c6119561604399869125e6496c22f86b5191259d4616405788360dec35e83a70d321fc414e85b90a1a153c1e3820f052e0cec1f18057064a3b8a19dc51917d630a48ec930309e623943738dd70c5219244e18c32852f0a741e387f10ea21a643d1879d0d6a0a5c5fd8a3f196609b42f18755130a617c19d860312f205bc6588689122a1a3c23491e6852f146414e83c7075a1fc434c930311ca122448087910d2a02d48ec826d292a0a5a3c8c7f10ea2101c39b89cf180a1d544c28325247a617c7f686030e0a25e429482250f1a2784106420f853a153c1e386990fe21af4ba283ad0ea2318c6568bff19b602d41078791185e102c3e4d1a51e491e4635685e30d2a295c3d1879d04da45a442e890b08d226143e4985e841f083c01c94dc8a9f0a741d687f10d32143439b874b2c6645f40b088ad0a9e27b43c848ad94561e463aa873592b63fb48e580928d071a0c39a8c1e8d071d2c35a893113823212333cc8b0a9e30ba1d3c41b06f60e9c06b82d70d061e4416b80d7115a38f464a8c0911d2594418d8666915b1d2c3998aa70de2473c64586ad0cd210bc66d479185ae0f3c06b85c1115a1e4463189e518b922b606b85c119be32dc71e8c09016a484c79c838d07a2028a3c8c74b0e662a9c3788693195a4ea405a83d101463ce21d3c41b06f60e9c3c887d3976e315c1dc8c6c8f23106c06b86830c27184c3c1ccdf192a1cd618d83228c271d2c9c78733125a1bc48ab8c8b0fa619a41e880e125290e9e13c83a701ae184c341cc6318ba27946364613acea09e43d3869d0d7a26148ff868902de11a406b861318721ad43c846138e961ccc9cc8783195a1ad4348982e8b1732244fd8c2c87ff184c3414239845a08e21bdc37b063e106c6378cd51816338435e83ff0e6e1a643f8829d0ea20f1c2c58cb908ea601447a458b8a32476498184f311ca1b9c6eb86290c924f2c67943ff8b5e302c63783cf19fe4e4c49692452a9605bc0be9237192d0dee20d828906f6224c64b8c6f19aa0ec418d86bd0fe21d4467c83ff0bc64b9c6708cb9115a4cb413987350b1630ea449c37b11250b36166954a9197020c50a818f02923472463cde51cfe06542ed8d55094e39e2449c41b29b233fc64b8c6f19aa16ec18d8ce102fa552c8ce9213071624dc6a1437b84f20dec4498279074d1c1e3838cfe912709e43d3831f19fe31bc66a8ce10e664b8486e8cb882b70f8c0ad4887aa0e59b243cc879034e06647ed4879a0ee40021b5c36b06ca51044a54861ac823cb23ebc9290726405a3e4c9790d111ebe6058bfd13822fea3c1cc1b185a30bc61485190f051e8635e95cb20d238b2358c5e30d6221e23c8ccdf2ff232da3c1d6a130551dfe2da982d30ea1ce63998c6a8e0f0efc63746af8e761e4a21ed28f0879056e192815a8c270efc1e08bee8b030efc630453788421602262c421118224042628c8f0c2504663cf86af02310e9e1d691e4841716d41058cc718de0e9c66a420b8a6e317c1058cba8e0b1cec6e0468398f20eec608466998c627ec617466784e25eb2329d795078d187e1d8861e81cf1cdc07346458c4a336a30fc74703d1172635e98592bfe1a0a2d3c3d502fa232a2d0c72b0ecd10be3af842e89970c6c265938e885f2aa421743ff8e961d3467c415ba2a60ffc9f241198842178c28c92c7309e046447280cb04d624040ad82fc8b17302c2c58cf288fb457c8ed847c8b1719247cb45818c260b449d9454f93f624c4631443ba36610ea29bc5b51a9d146e64397ed1915138e6568f4119b1132e496924512661e6c28c85b52d8507a628c817d061e07a2258c5e1118d106e0148b5c87934b9c20d84f080530f24bfa8028879333a4014875b0791121e32d931487930f2401484b107ce1b3c673872b2466121a258c0290ca612c4395856b090f38e466b92f9090d12c6bf78ce6890f332cbe48cbe88fb2714b68447982fa16d422f86590b450e9e28c83a7258d117e3d7892d248a05f42da85a30b4219a43828eca886b179428d89188473102c11c897488131c643c8402996ba00a467543f7864a0e921d3d2132e990cae34c97190e6e617c3aa8fed08024ad41129664835b1a3c10a925d1e8a18a417f8e672795046623991e72f91029635a9251240d016e35a925a805302943d381190d3206b4014863b04fe0f8cc0290dd00b626440b78ccb197e4e6c195437da4d2) (q (ReplayFast.packedGroup 6 0x3540618cbb0836334c2dd83bf03d233449fc892d248a3324be297c702de32241f383f683d3030c66983bf00ae106c2dd8a4f01aa32ec66486cf132a0f9c1f78ccd191212c4616413784e64dd2061c0c30836080c06a813707962edc64a821119f61d1c0f48cde84231b3c86a87ef03aa5944845413799be05dc47188cf11d6140467d872f090650dc94b981b19ed030e3998057083616ec3cd820301aa06dc6e98935126624b449b8867120221d446788eb248a464c3fe97ed04220f2c0618a5114aa146c66e831b0e8e15f42d0843526861dac2ee862904aa32b41b884f709f204dc97e9335185e3364b9982dd2916242460240c38d9e0f441f780c28423080c20d8dd3125a4914bf6893311d61ccc06a83e70d9e33743a3857d0ed61d6cbf8832507ee0db4b73420380ae33141df873300ae106c06a8dd3125a49141018c8708f232f2101c5bb07ce32f4aa5816f07ed035606a8c6101aa31b406a8057083616ec6378c5f100a318a0bac47314e9028e9a980a2828718a416141378b621fe4417831b077e1ccc35b8273112a5d2c0ba817903261fd409b85f90422153410192b10842050c169420b87aa251cbd541f38b5e205a0d6c5af30c505de2d797c882c349d496d8cc082b30acc21e40d58836083c02b80d502b233246698581041505660ac8cc52fee337a0acc733271e60b44968231197903566708707041633fa02bc56b00ad030e6458cdf112a30ba048c5af012102963a5851926a6247c3ce857d0e5e1dac0cb832f0769028e476891f144d024628c831b02fa0b3202bc0a300ae106c05280912a0e142c0ac87a3078e0df417d87770671024620d80570146029434c86bd0b7205840488cab199233446308bfd08de02d43a183bb0e7e05dc64480d5035a030c5fc82fb01920e240f987c51ace14a40798a691b1229d43af86ad199d07ce63086990f461af425e87bf052e3c84797868906e20dbc0f984c909b23d3c7a591ff09f631540e78c0c81ab32ac23780d519a106b635e87a30d321cfc0d680b50f7e5d147b08d6701e60e646a584c90d1106b62bc81ad0a2e14ea0d6c5db23b105de1dd8271063605f4444838a81ab459491b831d1859024620d8057014602940b0809118c631744e086b50d5a306c2178c688123106c02b80a3014a1af434c81610e7e1d2c3ce85b9045a06b428c935311da247c2ee84f30532099c5fc80911a020bec06480d52a3a1f1437686e7078e14bc2948af7062e119c0798d8908160f8c525861b2f710356064874b0a324d4c47681f10bba247c41d86990f461af425e81b701aa455479083c707020a5c3448469120e4ce447192130d6a1ab4467838d0a9649840bb803b047202d465a872f0a0508e65f58239180905de79783230b0605dc0da40d58e9614649a988ed03e2177441d81b70f7e14bc4308d630ce205bc0e9954b240e22fc47186b5119e152c930854708860c8c0da90071eca122c06a836f19690c8e09383310646160a14cc3bb180e1ebc397876b065e1972133c5b90e9614649a988ed0bba13cc35e84bd018602cc0ca81a3240e22fc35a900b078e0e0413387bf204d099e0db91412126074c1ed89dc835b106c02b80a3014a058411686bd0b722ffc52a8cdd195a06b41dd80c317f20bec064838904ce3cfc79883c701e63c2c1ef81cf066e1f241b042678d321e8c35e84bd036e099c8aa8d611e5e0f1c1b8836f03e60a5c34491ff09ca13240e78acf1e9e303427d8002852f0e646b142678f7e358c6f581d5039e46941b040c38d321e8c73e80c30f7e3d62061c0c32dde3d4a116c57b0afe15f45268a6d196a337460393030d2a270428c83bb016a239433186b523b21224b58829909fa4cfa0d6cbff016a32b20b0cc0b19fa31bc66a8cb919c202d43a3857d0e5e4c0c34a88e511c6375c45b88cf11d64fbca1b8767080a1074314930b2dd633ccb928cf8814b0f3c16b87f3041e3a44749911f0b823d1492e90dd04ce18a41358207216645d4052816118c22ff40d68ccc82c3083c3a58161052e1cbca6e92970a324d52052cc0b18de06b467940a3845a05143d180a50d7a015c20d83a708ea524c8fb80a308ea051435e91f70f46524c3a5845f0b5e0cfc0a287a3292611d435e91f70e96117c2d7851926a6247c1ff872f252e18a4a8382ad1b91117e3348c8a87ff33746498c37076205f48c543a7845a029402b841b2d3616e41d38cab191233246688c6108de0c6c1d8817d0e862224ba88a74874f16e41bd80e107d24a521bdc33b18c60cfe62b85a718350cee19d8c2f183e0ec4341433b8e961ad44fd8c851382322a18ec6b502de29d2116c0a500ae106c3f9831d1e8a0c3419d822d014733440518c608677142c93486bd04f2489c3168a8105565de218ec05708361fcc8be869d0d7a083c2e08edb1dba5a7c6ac40a59126015c20d8cfd18de33543a3969b192e0ec467085af01490c3e7e481d506390a5e631877f18d9058667d877f19b9029628c817d061e552a051c7430b15015e20d837b00ae058405180a5078e32246648c61053a2d340be85af0676334a052c481078e0a740528bed18c6315c63686272426603a052c2d7041e1e0c9c78733125a1bc48ab8bff14aa322c93a829509c6336a051c69b08ea274419f80a3041e0f3c6648cd3185a2ff435a8693248e48da051c74b0d36) (ReplayFast.packedGroup 6 0x8d617b823507750e861d08964871f1a6c25384ab187e1bac35f86b9074e12ac3df930b23a257e4044823f08ee5f8a18ec3b502961a6c6b1834f079e0f2c97e82791b2908d66e4869b094208d48e9414b8072053c0a541e59ac607920a5c69b02961afc18e86ea8297052c18ec4a1007256a410bc1312841052e01c96b3042e052c6e48131077a00e4b59821702961a6c37584ab071e1edc23b86770cf20c721c7c03902620e9a0a5c69b0dd6372401c81e12ace052c25d856e842f00e4b598dc90262085c1c783bd85ee474c1ddc51f0b7e14bc3f9875313110e3e10b81d500721a6c3758c3f026212ac1d387bf0f6e04ac23b80a1007219dc33c96cf0106009c4cd421780721a6c37596b31b9204c41c781df2ace052c6b187f309761d4c28f8216871f00e434d86eb0cee19e409883b505ee358c1a787f307961d4c1c790b4876b00e409884ab0b7e0e9ead487f284230b1c10842f385e65e54ae543898ec211c219dc7f9300620bc4fa813d06763dc21c1c019032e3f621becaaf05ba0cfa1bdd56f10ee369415a42dd84a20b721b8c7a72e290dbe3b084772d910cfe18492b110da110c2248af11066246c80f42f78d360bdc25a433b85964c5a000c03d0076000477f8ee9087e3be214dc29b18c90b9e15282b70d1109de6ef8dc509d104962b7805912e1037e21680df05ce09dc09243398e121c3c2b84331a06a3e14838801120d9085e10b856c82571c94293812a865f1a9c352966c865701a48e143278f722b241e3432392d6266a18ed6cf0ec251da16ec24512a907ce0f98b988297474c16e84b501164b0a092c96b0296049401b42ff9aaa068c6cf42ddae1a36ec25a42d38b2a164c04942cf809a012c7b842cda0fa064c80242c38f7e0ace23b83ca84cf053c13381e285370ec46464159a82a056214cc44f0892441214bc16502ba402a133c14f07d25c820c2c183030908ee6f281951aa905de62081768407094c4b1820308a6498c41a813d1f9a068c7864239a0623e04008906a8463065c7ed422d829e077a108c2cb1f2505de0bb90088407402c0d18f3683e7065c0d28fe0835b163c28f8753131206160c2897c82ef068c79a412b814204aa0b0d07503263ffa0adcf6503263e020acc63d18ad04dead491d309a104c601c856b07da053cb7f85c72e4e0fb4a50856b029e1d642e3808b01125c8c360878923b904660848131298d0356a7982630d4234e2061c3cb079e0e94c1b8723065a28f2052c6bf2e61028eb1987f1080e1cdc9f8950b0a520caa048c07b00f20dfc50a40579aae573201cc02901865fd404880c300ae32ec66a80a519a20a7408087f1075a333c06a952701462ff43a4879d0d66318423584f524de1a5405a88b51176455c45e96d510ca47cc261826b059e0f440658c2d25261afc17f82fd0526469410a8039199903560808ccf0e920a741d687f1080e318434c8c89078e0c1461686bf061a4ee43768497064d0296052809119aa015c65d9867127e482c4a088eb0e86318439780c30e7e0354a8385bf19920f142d784730b3e2ff428b8e0d269a333206ac0c3014a024466a80571976619c4a188b7195649bcb4d8bfc814b024466a80571976619c49f8c6119120ec40f98cc881474b9c655409181225fd406140918836024405180d518de1acc0d68c628147106c04880a318de31acc33893f241605dc63140a3814602440528ce119fa187c64b40a58146106c04880c30f46015c359874b014a541c1d683c7028a1f3c4a1893f241605dc333864507d209d4b2986bf08d21312052c74b0d661e8c2dc80a5028a1f3c19d893f2ca604649058469120e191208cc5b9014a0cec2e5873f0c16108419381592265035605180c301aa0f1c14e40d5818661b404880570186106c05180d50b720a743f88407075a040408c837b2f4626d208cccb319b632442358519077a0c9c61a41018fe21ae43a840d5992e338418d83b10b5e14640bb817d11d20e0c94183d126ea5d2c32d82711876302c3128cf90d7e0462051c0c30e7e024420d87a300ae028c2e580d50e965a6c05286a50b7e4b6c4a18941127e375c48088eb241605dc66e8bff0e5e15f43b5876706da18a44c283df25fa3364484916319b610143af86b911fe12e411d8100814b0294c338cb5180e337427a8a0e81ab33f467087470afa5a6c1ef85af0a3205dc5218c0b11ca238c21088b7119e33e493785490ebe32e409a85bf0a824502051c0910836030c051986d2c664b6c052c943127e22dc90581771ad649bc65640a399c2028cc368cb8814705dc47288b724de5a6c60540918836015c62f80a519861d1c3978cbd0146321c2d280908147030ca8c80a2814b028c02b8c5f0836030c3a787eb21a630ac65e92e719524c0c47492830a02321c2d281368147015c5228a4118be106c663874b197a16bc28c80d519861cbc2be80a50122028c64393031382238c35a86ad119e30ac0ad8cc081ab015c65e8519198e1d2c20d80c30e6e1fc49738ca92606238c90988cf128a275c0b040c3818631840618c6d0836080c2dd80c301aa28241088c690e9a108463197ed1486484c2be893718d64dac39d889718cd084620d82030b76030c06a8c632fda484c49b936b18ce084463592f72f7a3172108ca091329080e02b80c318bd07a694b829b12421964bd840c380ae))) (q (ReplayFast.packedGroup 6 0x43e81781a52241036e0cb8fe6818722ac6a6403f88321d0429e40199fae0cdc81d40018072030c000803f029e037c36d86d301b6000401f8039018604c400c40df8f12381206dc761067215c438e872106dd0066132814f0db61b8450581e328260064a20876128664774029856f0ae25c8c38e872101bd00663f88018807f00fc00086db0da600e406d814f0ec211dcc51810f1726075c1e5941d064d043e01c84770ec2053c01f80c300020424a5b80a10626063cbf18527024a15dc2c8856481b700e40a780c30072239c01f80010db61b4c09880390fe61e8c3db81de807f036c49480c3007200fc50e40db80021b6c37086d3026200e423b81e5029e628c06287a303f90316084810e8187000436d86d30072031406180db1726075c3b0847707960f1cbe6832681b7031449480c38072171400086db0da604ac13280c301b61e8c3f887b7288247743b0847702ee0dbc04184370e42262206dc0c3000200e409580c50db61b4c098987d0fe6012428f873b0ea656a44c481850fa60f2c17f96c88187000406280db0da65dc41a78d63018616da095c03900021b6c37086d3026207f43d187b70256073c0efd8a306dd04ae01c813100021b840fe8d63018b036c01c85c5000204c411b8209029e077ca5b97db053e04ac06286d3296e0424a3082c3045a1e8c0a28118845b61f43f9873b2a45082610480010072036c11c822d296e5f6c6c687ca845b000401c85c5046e036c11642398412000401c85c5046e042406d86e102621fcc11c81cf296e0c4c11d8a1505a508eeb7195208473000436d86e10da600e46d0870b0c9a60d450e4237901a559a104c03900021b4c09882090b7e1e8c0849699028a6162104c6e103fb08243f940db8072075423b81fd1ac60f2c5c481fd01b60d0c01c84770ec2075400086e50b822a0c3e983cb15021df411d93b483fb000406d83e903aa0424b5582ab143a0fa400080db02125aac36d86d303fa1e8c0a2810e83fb00041f480db02125aac15582a906860d1c01c847703b6075437086e50262150c0db987d0b822a0c3e980bf0a3e07f43b880051c423a2c2078e0283fb231c6f28dc31cfe28ec73c40db800207f401c81d50dc2358c06d41fd8002076cc5180390db61b8436981fd046e1e8cc1a9154846f00e400086e101b508262c7873b2fe507f6084820901b707f4541875301b508263d1810e83fb163c541410f82325a7a06dc6af15050006000803908ee0bdc1e586ff007f11dc1e583c7028a075c3b082a503e200fc0508326807f053c13381e121ba036c2e44001807211dc3b0814f00020b743d186990fe200fc0e981d501065f8c04881fd22aa1ee41e3832702ee051494a80af015a365c25b82bd021e341c2ba83610e4a0824a2082a112f6274a0fec03908ee1a643b0800101420c9c8aa403f85ba00e42e2814f000200fc0ef89290fe20244aff95cb2ace1afc1798237277220844a9403f800224a416e803908ee0bdc1e381450f721e8c01f851f069500fe01c8001029e0b7417b8477078e051415281f1194a5a4c14481b7155e21e401f85d903f907c634c87a303e100fe00080390b8a0b743d182f70f7211dc1e381450d3200fc36695dd05ce08e4151403f807204c4000814f0b8a0b743d181dd05ee1ee423b83c7028a32941588289036e2e0c228969310f2094455787610a3e4df4393886306a623ec1989551032600fc7f842f785ba1a64000915485bb00e40008131058721343f942a38a3e14fa11cc49d2d51084613c9754835706ac0d38ee883e31b440a5c10b1395004632592fc8003052c00880010b821efc3db86990f4600e423b8761029e020c28f95c930ba15c4151845902ee10dc35e956506dd05de2f586b906dd0006008814b026200e42e281cf03a607542db85c10a3e1cfc3d187f10ec211dc04880830546279c6118001284a510428a8177046a218c29785911532477447d8af91296311462d88b102b2392410881f1002d000601c814b002216dc28f85c10e7e1e8c3f881d5012211dc04182a3026217140e786992716308c4f381d3155a1d842a181b71c8a0d841b28aaf04720254056872304a210fc6cb8689057e000411a86cd02b24694431852f1b060b3c19d42a3814259b4185899a84733bec430401991ce1fca008c14b0b6e0d3c01c82c304721b5c36f86cd029657fc09880390a8606dc2e087a30f6e147c54a814f0ec211dc0f081df0b8a08d40f9852f10c62a6447d957f2dde1c9c144835305460584008803d06fa0062151c38305ba0a8a11cc039029e052c2e086990f4657fc0f085c504721b4408597b718325a7a11cc039029e07842e281df08ee1d840a5851f0f6e1a643d18131036e1bac54a81f3046a19dc297886323860d2c47d835314fa0a8c0b080110032064c11c40119f9a3fdc7b280111ff10a8e55780390a8606dc0ac838305120cfc01e8041032e3f7a118c1a5046108d628f84f115fe15ca0a5c039029e052c36f83b515020a8c366869b026200e411a87a30f6e0dba11ac6df0d361fcc3a986430f0a194447385c50a3e08d44c4421789561a6c045808900ee60eca6382170eba0e84b6442a382961b7c36683b515021a6c09880391ac60d3c1d383cf0796126c8d74235a3a64b0c25a42178546182432a414b807204c40a5831d071e085c11a84a12b51) (q (ReplayFast.packedGroup 6 0x1e9c09e90dd06e217442e684690802244439480bb1f1607ac3d8937b177d02ee7c587b1125a49142d18cd68107020c5c9409b815e0622041c0910726020c04d976f29d1026e0418091072e00043d3819f0b9d020e0488393072e0e6400087a7079e0a2434e81970d760dc4a0e8f8d2c920624200811102361f5c0d581830b9a4b242a189110902071c372860d054e1b845f08ab101aa04645768b7f010611446068b3901be258c09c809b1062093c40780bb1e45071eb24869d15420af4a3994d72b4e035408c929505962eba0d5c3cf0d3a02443d3819700020e4c1cc96bb0b86139408c8a70832f1fcc6ac4093800a024c90d81532ad220445638eba831b0b3c549820282c30d84a9a823e82b713246cb411981aa070c80b40d583562b3a048c1fd01220f1cabf80d50f46024411883c700021a6409e95072ddd03561188091078e05640fe8001027a08d454187f30f4a12a4ae58a1d02b60b340f985c1298e12ac24f811901fe12049b18c3f032e509406a818d059605840e3830720fe21b40b188a0846b000409e823101220f1c0fe8a1d03ae03ec2e087a50d360464376423181220f1c0fe834e8297285c62381eb029508b60168025005609ec4c74229988e052e0be8bbe8123052c0fe957f045a08a43f6822d029607f40008a1d04521edc2e785d1027a0d3c35387a3143a5774aa9825f000235cca83851f2d3e022c11880910a7908c650e852f238611ec4c6422d829607f40008a1d0b520d3c14487d303ae17043d284a70956127ca6681f302b6012c07a80db15061f6c3ec9653059a0abc15a837b032e0b2c116829705320c0c125906303263faa116c34f0002533450e85312bde29ac5d741f1a89207c2114c14b03fa036a104c69d0d765a7c085954883af1fcc06d414b80020f2c0a587ed0b9e147c2e8813d0f7e1a9c0a281d703fa24a4598819f05ce577412f83fb1319052e1e586a7028a075c000820905560a9409e814b2cd5082607981fd8002062a0f2c6d30559036e7278d1301b507460df8f80835b129caa2419f8e7e0cacc3b4197833e065c0d28fd8833f57147fc418d84a2092c8554075805a088403a41859c3217020c1c5cd21ae17420bbd6f508ea493c6f4413d8d761af42e8403f92a200fa061c049298d02b617584e4812334dc209899a81072e8401cc5af0b762f6a00cc6bd0e261c542b394cd15be6162000c039000211dc3b0814f0032020c04880ad01861e8c39f851f01e604ac1e3814515920d2cc1340c3829e163ca1292e72bfe356a056c0390122163c000803908ee0f2c4ff8039003211dc3e983cb012205b41bf826100021d84a128e05033e14c4727877728c257e4a2d84af0d0a143a048c0390ec2461c041c03908ee024400083c7025600640bb813d007215440488159078e030c04180010eee028403b898d015904f604883c70186075401c85c50b8e000409597e301061ddca5b80a12d1201dc4b586cb027a131a0bbc0c3003202440009425078e1ddc09540c3807211dc00080c3012300e400081770122171c2e2818482ef063401c809102ee000409583cb030606b4ad4418d807202443a98177000206343d1830f028a1cdca3b96ce831b00e423b809102ee006401c80012d9e0f2c3e981210a4e02b67488e930eea0c82048c1d1000200e400c817708ee06340cf86a72fc6020c3b094252882075404881d30b8a35643e08ac9015e02b44bd81e504ca07f20f2c177039e0064a2081d501220634a128001007211dc0cf86a70ec207446ac87c1159202b44bd85c5057a09840f2837e83fb1d8494a8623086e08fc4c487250ae90796973825b04690746000818d0255067e1e5812a831b00e40bb801908ee5f8c0418761284a51040ea8091039e17142e38001014251844b5898d06d605b4263843711064b9c1e587d313fe440ca4292cb1c9106162c787610e6e1e3428f92e72b52190426341778072053c23b8177028a1e8c00c80010a3e4b9c39f834b031905de00083cb030905861188160827b56ac377401982ee00e400c814f0ec204f423b819f0f4600042a1851f0e7e572402b8571010614bc4a681d103ca1a9c0a293d315925b2439380a1099e34845588dad08922be4144822902562abc0db81d106a601840fe82a714ce390495841fd9a822a1446d4177807200640a78761027a11dc0cf87a30a3e1cfcae48571010611644a6843703ca1a9c0bb413d807200040a78019033e07846d1813c83cb067c00081e5110e04aa0f2c393078d06863a9873722cd00660cf8699003200e40d081d5090a09648f687110ec211dc465814f3146067c3d1941d05c205dc1c441a180020064079803908ee067c00080c305565e0a061c3c702b2393a00cc03908ee00e43b0814f033e06841e386a705120064000854303ca07540e988cb090a2ab405682bd23a2095c7a38a67045209440fe82c5060221b441980c283fb5d841c441e5803204f600080f2803300e423b81a1007200640ea8d8a8033000483d8c7303420f1c15882890072150c0db814f155e094400c886d06cd006643f883306e604f400c41a1833e0004a8f419f8072067c1598001021d067e01c8477007200041e587d30256393c0ea819e831f063c68181a103663f9a0efc27926c5067e6c896ce831f422c809819f223d06163e98e4e82635214095cd3b0109) (ReplayFast.packedGroup 6 0x118c2f585ed2d6e37b431881fd02da006c6778003002a36cc6fc81152f75083e024878b0f123822025c04b05be38a2101c2d7038907f600284050e2a1c8438d85e90e1a098456541c5800a17a46a98e03140a3a2a0cbc2c1000a101433f866f096a17a47db8e0316da2cf410a8b28830b2d6c5b08b1116b207145ab404b80a2012c6bf409f87b22c42037c6770cde1bb2001c003013e5594037957e813f01a404f8b1f013e2b4404880492bb61c5439181850f120d920c2c0910092163c38a86770fc6065a04fc5eb0bda01242c796b7000617bcaa980fb004a00ac0a2818480070004024858f03fa2c7c02481fd1ae217ac2f696b7013e513c1018789041e2054aa680d5002a00142028db51d8a398475c8edf1b0e374425f8255037e000a107c1fd2abe36ba101cee103fb01242c781fd0fde173a0fece09013f01243c28ee10002027a0f9d4470dd9027e02487850e2a19dc04f956515a2163c0488ab4813f01243c2878b23365554024878508ce1c54340870d0b3207cc97385cd0b9e2fcc67695a30206027c8d1866b079507ce024878508ce1c5433b866f0e1a55b402286ec83af00bcb1c41d58d3253f20e3c62f312a300a041c6770cde020a0d5c005080a19fc337819f896a17020cac2ab01f5031633b866f018a1ba20b0c07d00f660ea08ed40f0e0504666d98193034637e4bed8d6681ab055c0b18dbc818b288437640c382d62a2cafd84ea81832f1c5de857d178102460ea93788107156406a401d841e38e200cc091003a00642f5866f0bd21c8c340867701060ea406094b70eee5a2404580890caa1baa060c0190d021c8c0488083074605145418e91034a36ca041c0190d021c8c00e80910106051406087bf01860eac3ee808301821efc00c801d028a000400284050cee17445478cf1019252ec55f97de81870014202966d2d1216f2060c091003219dc9eb801d0032020c0a2866f0e1a1f1407d80011ae619dc2f786ed0dce1f84060807d08b600ac5b585d081070f3c00c8005008219dc34087230bd219bc2f5801d01221e9c15582b1010603143ee83a5102a005408c94850b821bac06184811bba54e46ff8aaf0caa09044088eb30892220208cc019003a024439183a5102a001420287150cfe17ac2f780a116720464a1292952b4e0d42062c01d0032024415582b1010619dc9eb4083800219dc33787f30dd23774c498a628033024400c808327ee020c0b08019003a024400080db143a1edc19283a903be173c03b89228107020c000816101220f1400e87a7018a1ee43de87db0fb21f74aee91a1010e50943d383251672475408e40c58106031404840838122058400e800101060f143d387b90f7a1efc0ca85d1114e43741ca85610b9d06563d38194810700040b08091078a00743d3819f01061f0c0ca419f803206720cac13d2ddd058600c809102c24fdc0b0801903ad060e7208a7a82c300741e7819502c200640488183093e47dc3ed93d4832b024400e87a70002060c3f98083810617420c1c5c102c3024400c819d15060fda062c01927a902ee2aa97a081071a6c35e98351e8900660008091003a020c05d940102460cb4b249485065e1e9c09e80c50dda1bac3f687b70f7e17442e794772386006410b966d127a185c27840bb810661040418699003a02443d383992fb60f14b3680bb0d761fb470940bb803a024404183c50f4e0e64b3690dd00021742041c001003a020ca00811b2c92170424f80910f4e04f4c0294c723ee4d8c1cf8089284a0582041c08300020074050809101762a0c3f986bb03061ddca12923f1671060e34e91af0b12048404d40bb93fe020e00e808301220e643d380bb03061fcc35d84ad0a71060e04887a701060e6486e83930002060a05dc09101060e6400e97db00020e4c1e782b72bb602ec3f987d90a8102ee3d38e130d76173c2ab854081070074a3094250112022c3da83cf056e5f6c0488393072e0e6400080a101061fcc91f87d906c9020e3d380830dda082437785d30d72478c32a401d8122007405d87230d020eac1d483e1032a1fcc3df8f20832b359c0ca8df8831b19b415c8b9723de088205dc01d012202ec0c687ed0fba0fda0c6c0bb2a2e024205dc01d031a2e2404880bb0fe61edca8081978002173a0c6c091000202ec3f987b92a02173a06acdff150d02ee00e80f281071af434484c90dd9007600e9565003a3c8404187bf15dd020e0008091003a3c847c68005080a1c54391870d0b825bd42e680832b2225b416b8a831d21020e0008091003a3c8400284050b825bd42e88a812b4e1a0433785eb0bde1c341c983cf03064a5437282bd10e6341c02e401d831a007404180d50f761edc05d80012c9248147c680910f4e04f493b941d0646173a0c6c01d010603543dd87b7000259249028f8d01221e9c1cf87dd0ba2173c09e898f283a048c4cd401d8176020c00080910f4e170406a8a830fe61f643ed869b283a0624196811b28ee16241d185310a6a0b5c00e8af92dea1b94ad386df0b9a308c5568c450a86063206ac12b01770004041964901220e5c1c980bb0f7e1f0406a85d10b9a4a243ac89112442158c08cc35b06c9035604880bb0002046436380d48233020c05d80910f7e4f5c000809101ab60c42e740bb81060f3c2e086a901220e5c1cc83ad000259247c685a902de))))) (q (q (q (ReplayFast.packedGroup 6 0x30a002c00500360f3c3df8ee0800b001cc468043002a001420285e90016012437281190c5e624c59f4049828a06aa021c007012605140d58015800e17a42f792fb002a002c0018005080a17ac02194b701f6572cabf97530092395459f8b411686257c315804a809355fc34087230752000c13291dd14e6067a021c01b000e17a42f792fb002a002c00186770cde051418a86e70fe6019c72a97f114c5005600386770cde0aac07d800b0dce1efc1e7400b80062bdc0244007800a010434085e90cde02e403780d5057e559400a804315ca07141078c030016113409f85f31a92364c184815d10d6001caa8400b841e38546d88d652832092c005815d28ce28ca06ac0b90cee19bc06a8043028a071a06ac06f017219dc340866f057603ec37540b980de17a4340866f0bde02e415f9565307207cc69640b9800617a42f580b904c619542338048817301bc05c801b0d021c8c33782bb2bf20ea4abf8a731d0d02e60018abe80df000c00d806f0f7e1fcc33b8bb080df19dc337806f01721ba4337870d00061c5439086810e46288423282630576385c5378e9113b6399205cc23700de000c23282630172051407d8aef1b6d02e6037800308ca098c0468a210796624c0248a6308ee58d2025ce8b1cc638546d88df7002a085c12687d0803f38541488d648037007c00d86e5003e006c025808301aa02e4061d447046902e608685e90bde4bec024846312fe34b200fc01b0096020c06a8003000a10142f485eb018605142ef811d150202e472a821716862cfc5a08b3d0c56467c2ce824d003d02e62ef800304ca509418b9165017104760a295072d31030e00d804b01aa17a42f780c325f606aa061c005080a36d404180030bd217ac0618e5512be2d0c59f8b410c56005410b8db11c2a08ec73140c39c12019e06f80488097006c001811d00961efc03380910e2a19dc3f18145021a1c84391870d078e36142e780490b22576c1b54093821a0124231897e80cf012c00d811d032a043400187150cee19fc39087230e361c3402485bf1be25edc4ae85590185012e1e7811d003603540868067311a0c341898eaf00961704ad384810a220054049404b81aa006cc46800300320c34757811d032a6284189828900ce37b402580050082012447e815302d605b400a894f043e2584400411d81aa19dc337811d0f7e1b9a08ec0d5003604740d580030cee1a0433797db0dce2a0c63b411d80360aac0d540d58036000c37086e315ee3b4c00180c580322d7205cca73032d020e00180188037006c041866f028a19dc2f480b90dd6010c07d956515ca07141078b268173051400185e90bde07ccc1c82388107006c3df8003009219dc3378dff01061ba43f080c50239010e2f485ef0445006e11f801b0cee17a433785ef0dd6010c1118315174d010e33786770dd61a042f482bb01f6080c572401b809208fc38a87230036010caed809106c9010e024823f003654e46f680030032001402087150cee1c84391871b0cde1c340fe86eb010608c400a80d52a9a253c4ae80951be2010c2408801101e02e46a395f31a8907f633b86810cde0f3c15e81c7862a1baa00dc003003208dca9c86770d0219bc0b681fd0c622a0c3f98dff0dd6020c2cd801b002a58742e38e3305ea17049778481166e071c563974e847f000c0248467307609742f585e901065794381419faaf2067a11cce5500322cea0f9c0031bb9067e6ce8de30c0e35ea00fc0051d8e007c6b2404384823a9c7194003808639cc001406d800a380c2f98e8a800708fc0f986e504720014202867f03e619bca9784810086511c0cf8e55009208fc3c280030bd217ac2f695a90b2e1664b5b8ac3167e2d04677806d002a085c4088eba8473067c14e80490b2e166402181f3288e067c72a80031bb25a6411c423f808639cc024859903e6511c38a870d00861e3c371804908ce067c33787c7000637640228e55047108ee1268ab884732d142fb8196846b0b0400285e91d223b946b38a071c2d010e0f980490f121e2c0b687150e1a00142029447000617a470480430c5e260a0f9c069033e0a7402481f3000a1014ad4823909e616a411a4239809207cc3c28d7c83e707cc11bc66f0cee1ba2107c28b051e35220f9c0490f16555410741c782ba055c6c7419f80d21c5438681c7033e07cc37186e50f1d07ce0f98049033e16a4279858f0f7e08d62bc8003046a1fbc18f42358bd208d42f59275173a2e545c08ba30bba1d2c3989358846b24fc4a287fb0ffa1774b944231856203ea0f9c7150e1a071c3c79555038e083a0cfc1c70e2a1c340f9878f0f7e08c400284050cfe19bc1e782ab033d085e0ae8216846319bc33b81f30dd5085e0b18d9883e7012438a86770f0a07cc10b8231260a02443f142318092119c3c282310b1e1c54386859919da2fcc2e58ee0846301240e38785041e07ce33b866f03e5085e00181c700921e1410b85eb0bda163cb5b804b000a3b2470b8db31bf2399412685f12b7d085e0e380490f0a083e00187630e2a1c84391870d14de36cc732989306f1071e02480030e2a17a42f585ed0e1a1e240b6878b03fa085c10784630036163c67796b71bda08c4a42878b03fa1e24340866f057a001420285e9038d08c60218055130e260c00a92b700da13046d8421780921e243c5820f0b1e) (q (ReplayFast.packedGroup 6 0x2734414881306d2498c854818304aa08148d290f50c2e0a2405e90e683df394401d815f846a3caa072c44f0886112487690e921ce13842aa9344805f43cc0db8367005e31cca008a66805f0dac0af90ed005e15a4874844500a20d940f790731ffa0d142ed90eb2b4e3e840e190e50692024486890e1066a039455c434582be43b401785430ad243a47fe803d06d611140288365068a018a1b5c0ff01ee03c48758f2b1bce3e821a2c1b7005e158c1b38e51068a43440c18255124a43d42ff8147046d0d1601785631ca205a41a683452182092487a82ef2bf907be0af802f0ad243a42a181bd21ca0d240728ffd21da1114028836b03de2c0a1b5d0ed088a054608a95b481cb0d640c1402f836e00bc87580e509aa0dc4ae340e582be43b401790eb01ca06dc1b3815102d243447fe803d06ca01847d080f10376070c83990e506b2060cc01833501224382072c44b088a439c87483f9283500be0db836702a205a40af90ed06ca176c2278373005e03940308fa10376070c83990e506b2060ca00836a81cb43b422785db01fe05a48688ffd007a021c046808f06ca394407180e5097a1384874915300a20de4174835f05520dec12a892521ea17fc2fd832f0ca90dee07f8ffd007a5a5c8c884812bfe299a1bcd0e9030623621b9c1b706ce0544043805506e643940de81c320e63e8405396272656584401b437382be43b422785db036e0d9c0a8816906ca0d648608183009e032c1b5c0ff1ffa00f4533919086cf057c87681b706ca00ac08d8c7320e606ec0de8fa121ca0dbc1b384d509c243ac874844f00a20d241ae90d11ffa04440188e5104721d044058241044224921b3c11b20e606ec7d08c731ffa0444015815f21da06dc07280eb020e43ac2ed844f06e2150cada415f836e0d9c1b590f321ca4344aed95bb0ab241cc015811106b206ec7fe8c732182060c7d0804f06de057c07583719256174a0afc4d509c243ac874844302bd0dbe07680ff01ca1354875436b86ce0d248724367837a41ccaed90f286cb05747fe40cb836e394406582351f410d860db8e510469032e0db80cb03762b046919072835b554c07d81ad06b71a7411643538e761d54286873482c314c4294816086a31a64147417d992205f40bf8b1a855f1a6c23a86bd1e8a096c1579536869738449bc8670867f2d9419dc3b316750ce61ea8b668597070c165806686632f7c81842d3899a3e62143c7ef2a4a1aec376850d0d9e43543d284d908724b4c0f982d3005e00d41cd828722fa1cd2197d0cb05810cae02a927e864f0b343a787530b9d0a9628f873f05490c8e1eb83b30a3a1bec496893f22dd0c7e2d6845485e34da417880ea863b1d4c39d851f038d0c5e90987fd11a6552c2ee881f24c10c562bc84c686271d3c3f587e4861f1b4c0f9430b973616ac5c8427b8e9647f428c927083f709ec0fd43099ed606ec7f2430381ea12fc21143018e56543a17fc23f031107f634e81fc85e302ac0f942098d760824ba241318262036a056d2ef05e20ab2001c003015907c600181f0845b000c116415b8006056a0bbc00302ed0826001820885ef000c50941e580060792051c00301450bd600185c885e7000c38242ef80061dd2175c0030da90b9e001876c85c3000c6f442af80060aba16fc0031b2d0b760018e2e85b7000c56642d980062b4a169c00305b10b3e0018e0e859b000c6d442c380063622160c0032c1d0aee00186a28573000cb7742b7800628f215ac0030bf90ace0018aa4855b000c4d542ab80061832154c00309c902a600180a8854f000ca3542a580062442151c00330b10a86001899a8533000cc18429780064e42148c003131d0a3e00197188517000ca0e42678006594a131c00305dd097e00190dc84bb000c44d425b8006577212cc00325d5095e00182da8497000cb02423f800651da11dc003069508e600194ce846f000ca34423580065332118c0032379088e00194c6843f000c8e34217800642d2107c00323ed082e00185608407000c8e141fd800646ba0f9c0030d11071e0018726838b000ca8141ab8d3654920cfc0b9166d065e9f88b36832b1afcbd3416180061e943ef40c7acda031a064c6970dd5031eaff80c70192271c015808702a1054e5d683c11791012e34e827900950516bfb8bda827f27045dc411d96220f5c5a341198006582a06ac0032a150346388840881872f241df8bb281730f545a3409380061e0439e40838d6a082a037d151087501b62d6880480d30a9c6e3404980925cba033c0f101a1012e3d389c88093197c32e404388b621c200fc15d0ead006e6b48a1c802b28546b7400b888a10a2003c24d1469001612689d4800701a4002807900ee009403e8003003600540a2800b0b3616fc8d08c4b01061714bdb80068017001400d80830015005600280150037000c0b0805900aa1c5439085e90bd661746808fa315762accab08ab6802b020c00285a9000617a42f589931316260c4c3800b0e564dac3a2862b0af242da005c5050006058402c80550bd217ac4b9898b1306261c3158ea4800f014c02c8a39000605842f485eb1316260c4c3896f0c56309a002c007002a002c0029565003605142ef80431caa000c2f485eb167e2d045a18b2300da18ac00f40438cde1c3403387c68037001c00a800500361b940d5401b8016) (ReplayFast.packedGroup 6 0xeb4b33420d8ea64ad44f941b187c204c48b841978eb23754001851f0585055e001851f02ad0376362823d22a60de417e843101ba09ba0a0c1b1028105265ab842116c1036618682752ead01fe39f94e9029201fc14c93f114362d7459b830b16cd01fe03f80d882931cfca74832680ff1cfc34c87c5080e53a4bea87a3064a0a643af85cf038e59c450d8131162201fc5ae40d98e7e1a643e2840729d25f543d1829927e2173c06c8a1b16222d7403f839126d22fda03fd3f1064a0eac03f82f103e6271c1ae823905820d6403b9685011a083429c8419044901fe33d8add0da20b3c20a80652b962a1c4e3406fa46e0a640008b5d032e1f34196807f27e22cdc1e2869906160e542e5875f00de48f41ef81e3306e05241aa430b96b62d542d5830a872b1a64b3896bb114e0f0c8a586191b910cb600093f1166e065c2d485bf05320c2e35a8b5b16aa11bc99c8b5880ff1cfc03f426d8a460cb40e341978002065c000826d25ce1fb45b3426daa3200041e2873f166a2e445b8826d0d2a11bc185807f0f3e0a643af8b87174a5dd4483438f82e616a448a93611955032632480c8871316b43d543838b8626ba1bfd17d06a508ee39d85cd0a3e08ec8cd4229845242720d9c1b32091093e1278b0286fb173c2e885692f410dee3f58d0886f3053cb6c41fd8d7607f21b9c7eb136d0dc694b941f24e90dbe33e8675020e087a15ac58f056907a635a9406824316b439581e8804b00940904191804a0642049c02501250d4e012835280970094025403f804a00fa051c02501450046012801085e70094179436b804a192a009c02500250b6e01282da86cf00946ec4045804a011203fc02500fd0d560128410856f009415b432b804a4d1a157c02511f90a960128610854300941504291804a2652143c025052109be012898c83c300944894131804a25e203ec02512ed01ee012921880f300944b54077804a254a02cc02512a100de012803680ab1b3c00c87e680a70abc0bb4027826227fa012c969004e009402980010311014e4b4800112d2014c02a835500aa014c02c89a5138e19942e7405992d2014c02a805900ee00643f78ca704de01de02c896900321fbc48789a480b361ac19590d530ca0164029805500ee07844e38287178226ec4df857d226226b41528237136501de03c8077004e0094029805500f601f40c48b8513f900a60148bc086ab00644e389a486631aec0f9428780a6015414343278006173a18cc405091e4c02174c26d0d610b862ea89a0854b49a44d4428783c2271c4d841d186622f7c0e841758d6605d2137c1b71f19061e349826f166d04860908d25030d08de2be93030b56238c92288cf11da5c14a1b422d8a3e14bc2b8420b8d5208c20fdc5ff038d06863e98b3a83231a6c39d87ef21aa1d3c3d285cd2706142c14382e082b72bd456b404996ce2d6c4708b468007147c39f87a3027a000c2e887ed21ae08ec8cd80190fda0a9486b892b0f461a641788355194e2c42001c299027a170c001873f0f46082c21685690d3213640f9805909c2263414083f114d60122049c7f10c05012618c8329131a07ec14083c702b20a7400c815a8007147c39f87a306ce000c2e18719012600645ae8299009216fc0a3cb6716b62d1c4248b548093170c38c809306321a642df85a90a3e1cfc3d18891065200644ab8b21161e2c5458e8b13161a0a443a1846f0e5e01243808147032208b41408b09075e056a0a3c26b0f3a255c28f8573028e08dc3cb922916361ab493a894311ee1a543468b091632104c0fd40938a3e1e8c2c787f1064e15cc04981a08323163c297801912ae100a001c4070032000c588415b96422c3c041c083166d000ec2087a30e7e61dc10185550ab20eb4c1e82990a3e000c20380190d3217443d18a6b1be60aa40ad95a32d7616e45ae415b94d60ba4329400386321a643e2813d080e17443d183f100062244194915303221324285815b2f0209ac1b5419183222daa1b5c36506d6338464b8cb9276e4a2c530436b86de23841b58c8486df318c66e8c8b1c0e2ffa1b5c79d11c211bc6488bf50bc61ab493a869522b10da628f83678ec2071a15ac59905690d9666b8c8d11c233aa1b0c7eb2749069684381a51fc90a6e3f6829b003227ba14dc29b142e062c00c9087307a1d6c00c87bf24a50d1623786aa864f1fc419085ce83ff29e409641ef8d7a55120b6c673302d048e027931e8123080c2e6402f8122048c0178b108247299c8798c73012250040918ffd034a43840afc01902af1cec193408189020202048c09120823ff400081b70425039641288411545032e0ab943081030fcc04040918196024483940cb836e032c58b8ffc81970dac87940bd899a4d12048c1cf21e500be72881b7005e2b04048823514cd02460db802f157a2b0487995a721d60394053836f06ca02448788aab019607fc7958845091a07ba048c02f158206dc728815f005e410455e8ac121e63ff40898ae9012206dcad390eb01ca029c1b7804d02da43d405e97ba82db3ff4048802f15822af482090f32b4e43ac0db80a706de0d940898141104a21040ff85db21da05b43c58ae10a5e43a4a5e90e683df22bc28440bd84920d1c8604091a1a206dc0178abd158207bc82090f32b4e43ac07280a706de0134574836506c23cac0488ffd21c2))) (q (ReplayFast.packedGroup 6 0x8c02680431aa2025c3fb88312af6008400a404f802a002473683f92bd63a12021c0091cda005422e8d3f0946042c0f782a2805b150c00a80091cda001c6df85451d0a02f47384015802a008e01e8d9a802b3a14021802d03a600540118e7b1cea00247368bc10bb214bc74040159d1e001c6df8e85038239a40db80431cea17942f187dd118a173c25e84e10a8639c4221842b113e0052021cd9b009e010c740404f804639ec004852f1cd9010e0038dbf022635e40df8e7501fe1764acf402d9cea001c6df8de1022e06e40218d79013a00b2021c0071b7e378473a80ff00b2025404c8d510206013c02185d92b6d010e00480431cd9013e004804f1cd901660038dbf0372045c02685e70bca1fdc41880ca809f0664021d6251d0100b607a80091cda001c6df804d02ba179c2f287f7005a20c425e84bf027239c42a19344805b179c2f29310804739d422780ff0bb6366c742803d005a354401180430a86001c6df81130052566a021c0071b7e246c02188388047001c6df81b7037e00546bc889f289e008c2708e70805b001c6df803d0346013c02c81bf1af200b402140598346001c6df8113007a01340ae85e70bca07dc41f882f0fea246c04b802d1af1013e0ae8847002a07da021c15d119a1612016c0091cda001c6df85430a8a566473840238bca178c2a284268043001c0118dbe801300242f285e100423a24226840c804300242f285e1081a11240108e74804706e40df8de11af2569c74240218dbe3a3a004c021089239d444c882d000e36fc0ae8d9b001251e2010cd9b0082226400a889d105e001cabd8dbe802b001c6df804d02ba06e40df81c11bc235e473484ef1c7603f40398251048a394c1a38e1e801f099401140098346064c0d38d511bc25214740400782ba002473d80071c3e00540b483491cd2003c7368d9b0042090412482451d1238ec03d81e1020a042473a8d791aa2176c0d181c305a203ba010cd9b007a003c7368015000e387c02780091cf605742f385e3045e21640108261005a38ec0118e75089e03fc401402388ba0434011402d802a008413085e70bc6001c70f822f101220fc6cd803d001e39b41a48e69009e002473d815d2c0639d422e80230216041c6a88d7903865a3a010c5e70bc6001c70f822f10a6212c0078e6d002a05a40048e7b0bc2380412182890042113c2298e751d1207841348e3b0c8e0a346a840218bce178c0038e1f045e178400a885b11ba21646cd803d001e39b40b4804f02ba200c076832b0c6e3a22007cd9b001239ec2258015069239a40b480071c3e05742f385e50bc6003c452889d11322164454882d045e08cc1248245058a0b447448e3b1af22864082845b2b0639c46f0842528ca12f4ab38d50802b001c70f80091cf6179c2f18e53048e08bc4298851002a008473640159ca6001c70f82470bce178c1178853104a002473d885b11ba010c7448d9b10960164700806b0c02185c01a8031005a013c0ae85e100e22e740968015022a37840e6818880e3185c3008031005a00f42f385e50bc2000409387f703123784a62817b02f23272035c617006200b40ae812f0266045400081891bc101662f385e1066e086a010c5e50bc2278a003c34d1ca60d7c1ab80091cf6366c010887d120a001c73680431d125e6c0e48e008087178c2f0876504aa114c31c400780120d341ab835f1b3600f472983591cf634fc2f385e50bc21014225840d114a227444c884f105a001c7008205234a474456c96550e82071c3cb80590086025473880510fea0454742957d1bc100866cd8e531cf634fc2f285e1104a212c42880071c0247443a081c70042278c73640218e82394c73d84190a5a180474086211d121e4c3b28020801f17942f0840c8013366c69f85e70bc60024299852f0a560a9c7408e53034e01ac54883371c02003c117830b1c3e5e6c744400f90a62094a548de12bb63a12004cd9b1a7e179c2f185e11cda0024038834d054e003c70f85311d02069c06f822f10a620944288d6d07ea0444a648e7080e339b40048d9b0bce178c2f08e5300d601c438487110e8214c474081a7023e387c1b1822f10a6209442894a907ea3784738855d1841047e8e88b051c0101c6736800900d634fc2f385e305fa05ac0ae85e50bc2214c404885110f60fd420683771ce211343b1855d2c6a3a22035cd3f048e09541268e1f1d1238041ab835f03f500260b5815d0bca178408f85530a525a1474081b70002003c7298009048201c4128840d1c76214415788411b0239d2004c553023e5a1400780010a52148438b87250e1e366c01e816b02ba17942f0806b081a214444c882d295235b46f08009039620040788d7880d7179c224844d088239d47448e7103c22a7ca2c8e3b0c3a35e470f9851059208ac6f0400f800206dc6cd85e70bca178c2f08349069a39a470f80df045e214c42a882510a2206ca548d6d081a3784007806b0396575c6bc40df848a38ec06f8e8e861734fc2f385e30a6614ac1538e5304aa0bf61178e1f06ae0d7c0e3415d82ba366a178cbc1059f2efc2d68bc8858733ac1ec83d718624fc4646417196ba0b0c00c87592e7e0f84167826f05862d745e08171031600640d242cf84de2d74161829b07c20f2a161c26f04eb43542e190d50d9e1fbc3d2823a84df00045ae423d9f8e) (q (ReplayFast.packedGroup 6 0xa600080c2804f1e9c1364023814e0aaa010c41706d65d6200fc7111c45005635d87a50e7e201c34c82970005003e3d2831d0fde1b3c1a180d0801b135c156836f04b1002e3df9876800b003c00f800b25960034002904b202660cc0138212801b4484005801f001a4434965801f2232001482585452b4e422c80980052096009c010400d8016007c80980052096003400a92cb2b4e422c010c1b91519005600684e1003e4464002904b2026044c0aa85432b32441c096882911464b2c083845728b2020428a400d803e0034965400b9d26002c8908015010a092c06d400dab4e115c0064015801600542a18005306600a200ac00b002a007c88c80052096404c0aa85850276235200ac01f2232113c01391128017002c002904b1046404a005c01f22320014825901302260554026854322421514886812d1052002cae99597002a444a005c0052096404c089959b003e4464002904b0a8a443489081b7306606e40e084e12116440c0059318803f448401180310042444c002904b2026044c0aa803d003e06dcc1981c129324c6401a9103005e1384096910d105221a41228251218e0d1c87d401f8042444c0118e93003e02144ff824b1f5200b4000818b0b9e17340b086c70fca45343a782fb03bd00c60109113000a412c809811302aa03fc018908b00763ea4c19802d006600040c583e50b9d00ee002904b202603fc018908b058a044c0aa81d3006a04b40198829038221bc88182e305da00bc8638245060d00d67498235010900ce072812c806306e458b402d800a412c809811302aa150c2aa8139221a20d42218302804300848458463001a0014825800f03d9008e007908b000a412c0dc805e801b422c8098e93001a063a010c0272242569c0029833003f404c00282132095002e68282ed001600ba00ac0bd220d00160029120801f03dc00f8f3e801b06b40cd400b848a431a002c021004600b401a800522324b2c2eb911f00160034c2b83492116440c01d804302d205947d4809d0596438400781e1220e448c020804f03f2206c0918014801b001488c8165006a4b2c011802121f600c4006908b0066076c0ec910300c23ea404e81f50596210c87086e322465d1c3ca8a6d02cd00ce01880211621003601a80052232175c88f92cb005a008474981cf001900c601a80052232175c88f92cb005a008474981b700620036a4295a71e7e161c2e685cf001a0d64269805d0dba0b6a018c1b7006a001496591190bae447c00580211d26422c0dd8fa91bce0bac79f896700b10016016802300423a4c0b595db2116018c0ec8033202656ecad9910d006200ac028806721f62c440de8005220642cc1ac8119016251cc0c19123088e2c0a033c06303b2576c845802100762c42031d5db21163ea40dd95db2116008c02fcb172025013e168801480870764588403388b20764ad780332b7500ee0de8042805b008c01085430ab215a488c910d02ca01442229013007a00b401d8f3f009e529c031404fa232111402881652596013c02cd119259643ec8098165005e003412880f92b4e20a4a32908a809f43ec809803d22321b8c891974704aa4fb201dc02d21f6404c01e8559223215a4886844500a205942a18023004200ec96585d71bce447c7d49485211604540dd8cf521c21b8cba388d68077446422281650a864aea016c02d029e00ec691908a807700ec8098559223215a488684450a8600840a8403b805a156488c8569221a111402881650046008496585d71bce447c7d484a7290a422c04e803b005e0b2c021403b82d2042c1529123202629fc12790b2805b05a48098559223215a4886844500a205942a18023004200b40db81cf03b6076484591031f52342c514811505964b2c870800f03c2441c89181ff160618d446b402d9e7e15640108035259600ec01680438692440a01dc169202600f42ac91190ad244342228165004600841a495a722060d347d490c70386025caeb82cb1036438409181e1224500d60108b5c805b422c0de8b10804703fc07b80f122263cfc6f38fa88043036c09581cf1a4500367d4806121f6058c0178e930166025c1659103001a06dc0dd98332242422c08d95bb223200848638d3d05120b541ae8023221a03342b4808d044a00b404791b5087251ec10386150bf607ca016c0350439008e164803b04a2058c07e8445262d00860178163012e0b2c1ac9102801b025c059802f02c603f40fa806710820b2440790c7016e0a248d282d48017112c22984450016441c891910d2242128400682d30dc65d8200fce9301fe03f4078911321c23ea4aff95cb0d52126414f825904ae559a00ac34d218d002e222844b221a0fe4883400988ea1d0420c92fd00161c7429e96f50a1619243d095cb00125e848d0855503ad002e3508741083254c48ba820704bd0026350970d2b9611d417d80bb0f41001e00a8021000e36fc6cd8113003e39ec016805f106200542f18009097a002c73884cd1d0900262f285e7000e36fc6cd8113004601343fb8825001239b400a845d145a35440a080971d0235e425090de803f0024736801508ba34fc0218d7900b202a46cd8015008635e40278e71000e36fc0268e851d1e569c0ee86df0dca37847348e891c76111c129801e80b300540218d7909aa3a12021c5e50bce001c6df8d9b0226) (ReplayFast.packedGroup 6 0x16bc00c8035212e05d40c5839904be2eea01ac16f00fe00ca010c0350fe22c4400c86ff0e7e00d43f8801100725ce4588801917962ee42bc8bbf0b562f1c3198bbb0d7a1a643d1802103e235cc67882f50f4213a4375808905f65f54158855b0866195415d803317662a6450f4039806a1fc4588801900222f2c5dc8579177e16ac5e3863317761af434c873f0f461efc294867103e235cc17a825b09da13a417d83fd054100d65dc86990e7e1e8c010951f0f8a2c442948035035a33c4376813d0d7a44fc27a8bba806b38940af80f280230044017c73f0d321fb40ea92e7162200d4079937900a900465df8bc9005e2f0c1488bc700222ef400dc0730c520482008c02f1786006c5e48579177e164401c8bbb2f5e2ee4289801080730a445e3872b0d2e1d042798bbf09b6142c36f8bb906324612017c01b09e60bc45e48579177e4b8cbf3401b97921aec5df801b0c5200e45e1868b0e625f9c49988eb005e2ef494b9515178e2eec3f78773008900be5df8bc900722f0cbf3892d248a24cc475868b003618a417885790b1e2f1c180802f0dfa2f149638383177500e600d862905e22f242bc82910c7e2f1c5e2874500e2079a00dc6bb0f4a008401c8bbd0a3e16443ac807b17861d0434b91850c0a1bac2978b0106ce006c588407b979200e45de858f178e1cac2c882f10d7600842bc8bbf1346267c34597e7126624b449b88eb248a1ff40178bc5279a5c1c9ca8bbb0aaa11ccbd795130b4617745dc86fd02de207427b869b06021bac31a8ac3021238449c6403997921aec0398bc70fde00e43a7829117762f0c398804480e72efc09092f717724bf45e197e70c5624cc5e288cf30465c1a010cbbf0116023c2c6846308ce165c0108bbd17822f1c5e18073268227645e28bc90c560482039cb110b1a2ef45df8bc10b2e2f1c047808b00422f0c3968bcb0de22f242e7846708c611642d797f7177605b429282f50dfd01162c78bbd040216642cb873b00f60204022807317721a6c0d5817680e72f240398bbe8103163c5de8bc9177e372c5dc807380e64b8203dc3672cd501ce0a98b1080e300a4588406b85020acc13182f880cf02240c64061814e36e202ec69b096901663d28330808706940c98308801f000459d400796b62c9c02180610bee16fc1e780071676003c5ae85a90d264e4c49a805916c601bcb21967922ca2d6413585c3166e22345ab4059801e16fc1e780430e7606c406a404380862d9a007c5bf16ca1e7c02185bf0b5201ac5a3800f00ba265c19e8b3517522df4349827127f211cc49a96d7174a5ef402c8b9e80bb003c5a3806b16ba16a45938693076e01745ac806727f201be3a3857d062e24da033cb5916ba141c5bc405d80ce5fa4588400f80ba163c0078b4700d6010c2df85a9067a2cd45be847304e21a4c3cf94e5173e245c2588935166e5b5c5008ba480bb2d1c035804316ba16fc2d48b5900ba0cf459a8b7d0d26141a02ecb590a3201bc4969245258e2cac1db805c80df2bf4a0689170522300a035cb470b52010c5938b5d00ce2c442b58b6680cf09c41db817f233a0c7c1c592130df224dc459405f82fe4fe48ce892d248a0c7a02ec3cd0fde001202cc2951675010e5ad804300be2d7403081c500b253943f492bd16e62da45bb405980be1cec033404380d62cdc5ae805f00c201743e685a9164a1bd45a48059169e1cc49b5982d125a2d648ab821924ea222c0218c9080d72d7402f806100ba16a40358b250d264af45a48059169e1cc49b5982d125a2d6492291572fc2490c901927502f901ae02f806104fe1cec2d481c501aa45941d68d4f00c65bdc5b9405f80c201745ae85a900d61a4c0388b3700be4af40378b5116f21e9c13f825e80df1a4c95e87430e5661d403793970d5a05bc9f88b490abe2d6202fc071166e2d2c5c6832507ba1d0c39593a3126624b447591572cd2017a038c6b516c601be3958a492fd501ae5978b33164a1d0c395987522ba480c596816f08ee478c9f88b110fd21c7c59b406781aa04c4b7b40618b7e2d9202ec5bf16ca01742d4806116ba27c4588805d070216fc2d48afd00c62d64033892d22ae07a459b97e116ad019e3d9940d0fd22cacb9b800880c71d2c28c9353125a1ecc32b8659267101865978b75076e061ca06892d22ae1474588842f00bf49d45c5405d8b7e16a45ad838115fa353a02ccf410011014e2e7914880a301bc03f404f867e0012026c69b00a5010e2e298068073150c25e85cd21aa013401c8be90b5a013a01cc039009a150c25e85cd21aa1acc02880430f0e107413d40518d66108413d4039809a150c25e85cd21aa01445f480590086206401c8bce80b31acc3a584730f0e107499c98010baa53c2028c04d0a8612f42e690d50b5a01b4027d7c9242624dc02780430f0e4d143cc97e717c5013e2d697c9242624dc47288c100da2a5c5e897e729ca2f8a026c543097a173486a8bdd25b6250c49f88c10ff601340218a97179a00e601c8b10809b2f6c3c393450f322f5c167936a8073150c25e85cd21aa539401c804d028a2fa2026c04d17ba2f8c345873106e9013603692752efa2f5a021cbe717b201b45f2404184de0a6a01ec0e90d7a087a01dd0c921c60b247d740358f4a0822019c14b14c900863a0802080630fa406e402f8e5a488a016c3b90675)))) (q (q (ReplayFast.packedGroup 6 0x4814027401ba5ce2d545ae8017002a2d5c0018b6716b6296c4729213071a0f4414e801b003e038494a80a3078d007e0808b610d7a1a6459b875506a6024c8be8b5f164e1a34174401b823a027c0518b36802f16a498485b8802b2d6c23984bd00061e8c00a97c90b462d640b792e70b1e0c743a9801f238a47e40a78326802b000c5b38b5d11ca484c6eb8901128a0e3496d8b59002a04045b040158ea60f440018b670e6e163c3c692b50c522d7c51293cb044e2c9cbca9527033d000ea8c80150fd6039c2d48017168e2d6c18d800324f60dcc5ab8b3704e6006c01488e511d223044809283070a0f44944970f16c214dc5ac4029a4f62d5cbe48b590b8e34ac09b401b875a34240ac4003802e2d6ca8c80150fd6039c2d480330006223c909954b110a2d643308b568007005400b9519031600cc00183d1168e0c6ca738387164e0eb41bd40038626000c1b04017802a5464000818b002e006c001831280375464000807b0029005e3e6801b0fd61cdc3d183610102271c54e80f2802b1f340088ce716c600040f5801a80230044bfa8014802300540208477000200a43a1872f168e147c00b8629006e2d840088b370d6a0c143d686d9075a0ccc4a195071bae2d5431f979716bd00de3b087430d5a49d44a18941120223ac01b4017808200a400a80010a3e1d843a1872f00862d8435692751286250448088eb002e00de307950d0ece10742e28314802f0054000804316c21e8c014804108ee1cfc1b483290a3e22445a387430c562d7c34f901d2616005c2099739010a00dc0348305166e0fa4026404380520054020847700022d745ad8b470ec21d0c00893cd166e2d5c35a80b9060a0e341d688c32a0e2d549a89508808300540008b5d00521d0c3978b5b16b215f40208b610ebe010c5ab86b330ce09ec4a0841d11d6050c3b340438ebe15f43a1842f0d862cdc35a97eb04f6250420e864e808315f45ad874313720dc431589450c522d7c18b92fd0b7100a600a800116cd005e0a78054802b00a40208763002a005c3df804316ba014400c816f26f22d745e08cd719d6011c1ec8c3105320d4427f8ccb08d2339499d952c808f44ac0d39018808700a41d68041002a0d945e04017802a2d7400a92e700520eb45e0807102e6010c02383c5195e300452e8a5919c616cc23780b50d2a08542d188e511d2375c45b8489107a4f2c248846d052606d40948016808f005403892e70082015c0c585a9008d010e00a807125ce010499985a90086062c023cbc1195e33ac64682c30689010e99985a90d3e00545e0807102e61d8c00c92e70052010439f87a3078a32bc6758c0108de1d0c05a86950b46239490988b7128a4fbc9e4840518622bec35f96490572022a014d51f002a335c3b180150082010c5ae80190e7e5ce42d49507178205cc014818b195e33ac237874329ea4dba014cb5d00522f02021cb5d00322f04a8386ff1ae659b402140418ec6010400ac09500fe012400a93852a32611c5ac8b370e8e011c5a340158fda547c39f8759002a065c4974095962201fe024876300326112024c04906822f2c024c00b03d6002c03f81472fca012203fc07f270a002a03fc00b012a002c0f597eb12821d0c03f872f11d61dac2be829916b101fe005873f0e860db404a97eb128224fc4a288cf2416008414c8b590b9e296c2be8519286e152418b8b55026a16a4a838a5f00fe4de4b3895350291025635686b503d6023659b84ff16c101060208b5c811705cc78b4085875a5efc0ac40818eaa0d2419788df023101ee86a829d0fe21a643d183c706fe08ea039c31d0b9d01c600581eb19ad01ae3a68ae6808f1cbc18d83d280771ec43d986f70df2196c023838a806b00d401d405bac920ada02ac7610a5e08b48fc85c523a5013e2e28002809b1afc0354045800e170201cc7a7258a041c147803c806b392c7ca82c71f3d00c63d38287050a00da017c3cb009d007e190831d0b1e190400f402982e60692010c1eb00150046018837922a609f414083291301002e5888021003600445df800b0e7600a45de97f7177600bc23f8201178a0134356813e805f00a45de8bbf0036002c01087f1179201c40314029977e006c0058b11004200a43f88bc900e2353c3ff802f177500a600587530a3e1cec010801123360c8410092b505de18a45e1801f080a17d45e4829d25ce0b34001820c8017006c5e38b1100421f340088bbf00162ef4c3a97f717922eec5e085cf01824ba48a085bf0f7e2ee488b8237035235cc7aa400b80362f1c3a18021177e002c5e4872b272e05bc0198bc91622006c5df93f10052016c5d7400b962200640058299031608a2005cb1100322c440088299176a00cc0c58bb30762002c843402fa50249d45e2402196222efc2d78bc080372f2c00d802f1791006e3d48021177a29c45e0819100362f1a010c02117762efc5e087a905e22ecc23986bb162201c46e9892d248a168c0198035003248c201ac7590a3e1cec3f786cf05b2001200dc01b177d00863d48021177a58742e183d105e254ac1f58d1e80432f045df854300422ee40c8801b178d00865df92f7178e4bd41488731178500465e0802105e22f245df801117962c4403880631b9e1ffc5de8bbb24ea163c28f8bc50032137a010cbbf00222f2c3d180210b7e541c2038bc71622) (q (ReplayFast.packedGroup 6 0x1e9c009876f0ef60bfa008c69d04f21e9c05780a10021004e00387ef0072173c0098007001609e43d3965d006e0bdc015839d0eaa010639d823f038e085c03b88c900b900e600387ef04f21e9c01c825f0ba2239a01cc0070fde001c3a9800b2cba012401b802f00c20492017c0070ea609e43d385d106b60b7403c93f2802b0e4c1cb869d000e09e43d38039046a00bc33d8015007a526404480c901325d5a00ac30d01b25e5406491d0800f0c94023800b000e00541ee804d007e17440208017009e2cdc5ae8b5b16ce033c11e8dce802f005c5ab4053836636e2027c8f926f2043a026c04d000e00fc02382790f4e00740278052809b09e43d3804d00aa132416e4055809a00645ae8007007e011c00a83250f4e0154b2480570116002c20f80a52bb6155442f8837009214cc9334057802a0e4c1ee80470f4e08d427780672b9d0156026801916ba001c01f8047001609e43d38055083e156434e82a9194d015613c87a7009f097c01b404d800e00fc023801500160c9413c87a7009a0ea46af8359029a013c5ae819d01e600dc1588235017e00841418276809f01341928007007e011c3d3804f001609e43d3869d04be00e402480371b55013e1728a0d0a620da2026c007007e011c00a800b009a5fec6918015000e00fc023800b009a5fec1a48393010204ac87e8b3b066a40ba026c3930f4e08d4049402f84f21e9c16e826700fd0056003832504f20eac023800b007e01ac192827907561e9c2e882dd0016026c26e811b11e5001e023800b04f21aec0fe809d0eb60f848a7869d013e031404d811b000e2ce42a09425005e00540418538808f09e400091e508ee0eb41378045804e2d8c5ad8b5900b6028c03787b0805f01643d3803d257e0aa4b45402d95aa078c005402583263e1a010c4a7006d003e0128041001e0094038802c801f00840238025001600b40b987d5005e05c42da800f188e332c39984ca804300b40128020805f00b4012800b005e0114b2f9213126e374c02a8056808b00b4012800b005e02540b9804718b21ccc2da87d5272d00be017802d004a002c0f58ca2805f31bc016804d0b6a009400581730e6600bc8ce983f090e0c7a017c0250316002c1618025001600b402685b500bd00b60178b47004a002c5ae8027005a2d6c0278b62804b0094053804500025fc40178080814f00045a3803b0b8e17145ae8b5716b6009c5b3802d1b9d0016028800480af16b4048893f00ad029610185ce810b1e9c12f825d09ce04c40428dc881471cac39c409f80325cfa04ec3e1064a010a00ec01d00b62d7204cd6490441017e0bf8098809f16b402f4045809e0112007c00f14c5020e24a80828133467423e40978b5a38d204ac1730b6a4e7a006c4a50019024e2778210811700dc0c5839f04bd020e26483fb271500aeb9e81b7005600fc035402b806e020c34d873b036e59240c5892700560624a2f807701420bdc25a852d01a900ae0db9649031600ac1794083836e01ae42b8bd5014e48fa002c0290009015e3d887b30de64d5a01dcb5916ba00ec5ad8b67004e2d1c02d805700c500ee013806b168e2d6c0198b5d00b6552c909893700ae00ea035c90f004e2d743f78b630e8e15f42b58b5716b6016c090806b148618a4c0c8b60805f2d1c01787ef010605640498b3716760ce448e92831272022c0134093805e020c0ac87ef1402009c59d8733164e2d9c5b086932035020e0138b4700ae00945a3802f0fde2cec18d809316ce0c8c58897330105024e0178025167619243cc87ef168e2d9c04983d107aa2cdc0ca93bd09460292017c02f168d024e37d893f076650d493e916e8123482c3fd8388811745cc593407f80fe4c641d5408585ce00fa040c03f000901fe13f936880f734bc5ae404580ae2d1a001c003008901a60018c82805f000c017405b8006060202bc003067d015600181a080a3000c16b404f80061f4a026c0030ef10076001801c8093000c06b4047800638c2021c003074901060018f8a807f000c3f9402780062d92012c0030795008e0f29756800f000c493818b0b82001cb3e920504f21aa401380a700460aa401285310121009e001818b0b82001c13c8927004e11d416e402780062c442e08007007e062c354827916ba48142d4892702de17342e8875911e61f6c1458223041e016c0128469004e0e8c39483ad252a2cdc02184b310561ec420e8040808724b492285a3270901060018b8f16f622149769788807f000c2e0818b092e04f4107402380061704354818b04f2249c11a80a70552008c01f9307145e0af201bc0030b8100a600183ce803f1b4c36d828a803708e4b42401783d632fa006c00d0159004618782be80070044001800e8023298c001c0110006339c00d8b62802b056c3b482e11bf9000e3f88029006e465400a80010006005c00a801f006e0104000800b19ae05cca938c01266616a434f92e7038a32bc063838f08de02d434a8f1711ca592445b939d2dd1010600080031bf500de00a8001001607ac0149527020200540018ceb19c63004672879d0d5a4b9c66b8caf08de59640518c3080530a741d68101002a00040058003003e33ac6728c8d0e921ab498d8cd6803f005400dc0010041005e0ab85ce802b2d7400b801516ae4b9c00d83210a3e1d4cad484610b1e4ad410683c90b8a) (ReplayFast.packedGroup 4 0x2445aa816f2fce0eb40068b5f0ba25ef402580088007003c5b38b5d000658dc00380510089000e5b388ef04ea2d9c5ad8b3b0e6600740038005164e00a400180512746446c49687dd0b8649148ad8b5702de221200fc00b278a49d40464005800a003a00dc18b0019005e0e2800e800b001c002400d801e008c00f800d064a0084021400d8e4a1c5c021801f0e1e008c00b82350a3e04c4160801b27e2021c0718e1101562d7401280370a5a00340d78002804b019416f80d2802f002c00b801d062100861f08020802f007c0058bf707c2008c00b802182321cec003803f0009005e01b800b17ee007c1ae93f100460c24387851f02621484160808f005638440128021095e08c427481eb002e033c618402b803e002c5fb835d0e1e008c28f82c1011e0f841a485290a4204c401b8003000e082cbf990cb00d218a4b7b818480471e9c0198df4803f003c005801f2d4a008ca72869b0e76271c01687a7064a03549f8808500fa00f468280eb0052022403a401f806e007a011c03f1abd007e0248c528023002c00382790f4e1a743f78011072e0e4c00a9295240a592401c802f0236348c0c48031015e007c14585d100461ae44cc8035166e00ac7fa402f8016004c01785ce8073002c15a877b014a004e4138b528023004491f8011000e))) (q (ReplayFast.packedGroup 3 0x14a004c0072b963fd2003c001002e249c00480070eaa003cb2a832500221cec0e281c7002a23241a5401780125a7400740098012001e00380010032006a004c00f002e0004004801d002b161c1f085ce80130074000800d00360e4c00a8001001100760008017003a0034008801a803b003c008809d0b9d002642b800a8007009c00e80030f9a00242e7800d02de2d74005803b00f64e14478801e803b00245ac8003003a01ec5ad85f700c50076004803b04f2000c5ae87a7003a2d5c16e825f2cea11a40248b370d6a4ce45ad401d800601b45ad400996b6003c23b8003001e1f345ae8097003e24fc8fa88f10ff6) (q (ReplayFast.packedGroup 2 0x3c3d380012c920102004c00d001e0024005400d800a003cb1b87a700220004039400b802a003c00380510002002c006834f143a0274b2580fb2b961a1c1be81d0800b00040028012802b001c014401380320032002c005000200fc35d8019189d0046192800e8013000400580091fea348c0098a9b0726) (ReplayFast.packedGroup 0 0x1800b002a001c00680012d1219c2000c0050eaa004400480370016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38440 : (runProg 6 (evenMask 217) (s38440,get4 s38440 0) p38440).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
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
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h47 h64 h74 h78 h90 h91 h96 h106 h109 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38440 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,(R Z7124 u74 74),(R u1 Z4 1)⟩,⟨Z811,Z4246,Z811,Z811⟩,⟨(R u65 Z1703 65),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2602,Z6361,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z165 68),Z3585,Z7355,(R u68 Z165 68)⟩,⟨(R u117 Z1065 117),Z4470,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1924,(R (R Z5401 u90 90) u112 112),Z1924,Z1924⟩,⟨(R u117 Z2748 117),Z6553,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3789,Z7739,(R u4 Z353 4)⟩,⟨(R Z1203 u32 32),Z4722,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2052,(R (R Z5680 u109 109) u112 112),Z2052,Z2052⟩,⟨(R u57 Z2926 57),(R Z6740 u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z619,(R Z4027 u78 78),Z619,Z619⟩,⟨Z1447,(R Z4871 u78 78),Z1447,Z1447⟩,⟨Z2259,Z6078,Z2259,Z2259⟩,⟨Z3093,Z6922,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3390,(R (R Z7151 u64 64) u74 74),(R u65 Z22 65)⟩,⟨(R Z914 u90 90),(R Z4303 u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1782,Z5224,Z1782,Z1782⟩,⟨Z2659,Z6410,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z206 65),Z3635,Z7501,(R u65 Z206 65)⟩,⟨Z1107,Z4534,Z1107,Z1107⟩,⟨Z1961,(R Z5570 u112 112),Z1961,Z1961⟩,⟨(R u117 Z2785 117),(R Z6600 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3859,(R (R Z7767 u47 47) u64 64),(R u65 Z430 65)⟩,⟨(R u57 Z1253 57),(R Z4750 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5809,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2942 121),Z6797,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z662,(R (R Z4070 u32 32) u96 96),Z662,Z662⟩,⟨Z1490,(R Z4895 u78 78),Z1490,Z1490⟩,⟨(R Z2318 u47 47),(R Z6134 u74 74),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6981 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3470,(R Z7237 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,(R (R Z4425 u32 32) u96 96),Z970,Z970⟩,⟨(R u4 Z1822 4),Z5266,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2694,Z6462,Z2694,Z2694⟩⟩,⟨⟨(R Z275 u78 78),Z3684,(R Z7577 u64 64),(R Z275 u78 78)⟩,⟨Z1127,Z4618,Z1127,Z1127⟩,⟨(R Z1998 u47 47),(R (R Z5603 u32 32) u96 96),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2843 117),Z6654,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u91 Z522 91),Z3883,(R Z7843 u47 47),(R u91 Z522 91)⟩,⟨Z1314,(R (R Z4794 u78 78) u90 90),Z1314,Z1314⟩,⟨(R u106 (R Z2188 u74 74) 106),Z5954,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6848,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u16 Z711 16),Z4114,(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1520,(R (R (R Z4984 u32 32) u96 96) u112 112),Z1520,Z1520⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6194,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3203,(R Z7030 u64 64),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3531,(R (R Z7291 u47 47) u64 64),(R u4 Z146 4)⟩,⟨(R u68 Z1010 68),(R (R Z4445 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1860 68),(R (R (R Z5343 u32 32) u90 90) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2728 53),(R Z6522 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z327,Z3735,(R Z7651 u64 64),Z327⟩,⟨Z1162,(R Z4666 u112 112),Z1162,Z1162⟩,⟨Z2021,(R (R (R Z5631 u32 32) u96 96) u109 109),Z2021,Z2021⟩,⟨(R u120 Z2903 120),(R (R Z6706 u47 47) u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z3988 u78 78) u90 90),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1388 91),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2226,Z6014,Z2226,Z2226⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6882 u47 47) u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z753 u80 80),Z4178,(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u91 Z1592 91),Z5042,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6253,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3258,(R Z7062 u74 74),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3357,(R Z7131 u74 74),(R u1 Z9 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4264 u32 32) u90 90) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,(R (R Z5125 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2611,Z6370,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z169 68),Z3591,Z7360,(R u68 Z169 68)⟩,⟨Z1076,(R Z4488 u112 112),Z1076,Z1076⟩,⟨Z1933,(R (R Z5512 u32 32) u96 96),Z1933,Z1933⟩,⟨(R u117 Z2752 117),Z6561,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3800,Z7750,(R u68 Z372 68)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z4733 u78 78),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z2056 u56 56),Z5705,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2930 121),(R Z6746 u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4038 u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1471,(R (R (R Z4876 u78 78) u109 109) u112 112),Z1471,Z1471⟩,⟨Z2267,Z6094,Z2267,Z2267⟩,⟨Z3097,(R Z6931 u64 64),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3417,(R (R Z7167 u47 47) u74 74),(R u65 Z26 65)⟩,⟨Z924,(R (R Z4370 u32 32) u96 96),Z924,Z924⟩,⟨Z1790,(R (R Z5235 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2666,Z6422,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z213 65),Z3642,(R Z7511 u64 64),(R u65 Z213 65)⟩,⟨Z1114,Z4552,Z1114,Z1114⟩,⟨Z1966,(R (R Z5587 u32 32) u96 96),Z1966,Z1966⟩,⟨(R u117 Z2789 117),Z6614,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z452,Z3866,Z7787,Z452⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4756 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2163 106),(R (R Z5822 u109 109) u112 112),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2946,Z6825,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z666 16),Z4076,(R u16 Z666 16),(R u16 Z666 16)⟩,⟨Z1498,(R Z4902 u78 78),Z1498,Z1498⟩,⟨Z2348,(R Z6146 u74 74),Z2348,Z2348⟩,⟨Z3158,(R Z7000 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z88,Z3488,(R Z7254 u47 47),Z88⟩,⟨(R u4 Z980 4),(R (R Z4433 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1831 4),(R (R Z5285 u109 109) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2703 120),Z6478,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R Z280 u78 78),Z3692,(R Z7602 u47 47),(R Z280 u78 78)⟩,⟨Z1135,(R Z4628 u109 109),Z1135,Z1135⟩,⟨Z2005,(R (R (R Z5617 u32 32) u96 96) u109 109),Z2005,Z2005⟩,⟨(R u117 Z2847 117),(R Z6670 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u91 Z531 91),Z3907,(R (R Z7850 u47 47) u64 64),(R u91 Z531 91)⟩,⟨(R u91 Z1373 91),(R Z4815 u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2212 u47 47),Z5974,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3010 57),(R Z6862 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z722,(R Z4127 u90 90),Z722,Z722⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z4989 u32 32) u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2447,Z6206,Z2447,Z2447⟩,⟨Z3207,(R Z7036 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3545,Z7321,(R u4 Z153 4)⟩,⟨(R u68 Z1016 68),(R (R Z4450 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1871,(R (R (R Z5347 u32 32) u90 90) u96 96),Z1871,Z1871⟩,⟨(R u53 Z2735 53),Z6533,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z332,Z3741,(R Z7672 u64 64),Z332⟩,⟨Z1167,Z4674,Z1167,Z1167⟩,⟨Z2025,(R (R (R Z5636 u32 32) u96 96) u112 112),Z2025,Z2025⟩,⟨(R u120 Z2907 120),(R Z6713 u74 74),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1392 91),(R (R Z4841 u78 78) u109 109),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2233,(R Z6028 u64 64),Z2233,Z2233⟩,⟨(R Z3074 u64 64),(R Z6897 u74 74),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z757,Z4198,Z757,Z757⟩,⟨(R u91 Z1596 91),Z5056,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6262,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3263,(R Z7083 u74 74),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3375,(R Z7135 u74 74),(R u1 Z13 1)⟩,⟨Z869,(R Z4278 u90 90),Z869,Z869⟩,⟨(R u106 Z1743 106),Z5163,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2635,Z6386,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z173 68),Z3596,Z7384,(R u68 Z173 68)⟩,⟨Z1093,Z4506,Z1093,Z1093⟩,⟨Z1948,(R (R Z5516 u32 32) u96 96),Z1948,Z1948⟩,⟨(R u53 Z2761 53),(R Z6566 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z387,Z3806,(R Z7756 u47 47),Z387⟩,⟨(R u120 Z1218 120),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u120 Z2068 120),Z5745,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2934 121),(R Z6763 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4043 u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1475,(R (R Z4882 u78 78) u109 109),Z1475,Z1475⟩,⟨(R u106 Z2272 106),(R Z6106 u74 74),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3101,(R Z6958 u64 64),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3424,Z7178,(R u65 Z31 65)⟩,⟨(R Z942 u27 27),(R Z4396 u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1805,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1805,Z1805⟩,⟨Z2675,(R Z6438 u47 47),Z2675,Z2675⟩⟩,⟨⟨Z225,Z3649,(R Z7528 u47 47),Z225⟩,⟨Z1119,Z4598,Z1119,Z1119⟩,⟨Z1971,(R (R Z5592 u32 32) u96 96),Z1971,Z1971⟩,⟨(R u53 Z2819 53),(R Z6628 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z465 u42 42),Z3875,(R Z7824 u47 47),(R Z465 u42 42)⟩,⟨Z1291,(R Z4763 u78 78),Z1291,Z1291⟩,⟨(R u106 Z2174 106),(R Z5845 u112 112),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2951 57),(R Z6838 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z670,Z4088,Z670,Z670⟩,⟨Z1506,(R Z4938 u90 90),Z1506,Z1506⟩,⟨Z2356,(R Z6162 u74 74),Z2356,Z2356⟩,⟨(R Z3181 u64 64),(R Z7008 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3498,(R Z7262 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z987 4),(R (R (R Z4437 u32 32) u96 96) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1837 4),Z5305,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2709 120),(R Z6492 u64 64),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z302,Z3721,(R Z7642 u64 64),Z302⟩,⟨Z1146,(R Z4644 u109 109),Z1146,Z1146⟩,⟨Z2010,(R (R Z5622 u32 32) u96 96),Z2010,Z2010⟩,⟨(R u120 Z2893 120),Z6682,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z541,Z3950,Z541,Z541⟩,⟨(R u91 Z1377 91),(R Z4823 u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2216,Z5989,Z2216,Z2216⟩,⟨(R u121 Z3027 121),(R Z6873 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z745,Z4142,Z745,Z745⟩,⟨Z1553,Z5001,Z1553,Z1553⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z6222 u47 47),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨(R Z3233 u64 64),(R Z7048 u74 74),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3550,Z7339,(R u4 Z157 4)⟩,⟨(R u53 Z1032 53),(R (R Z4459 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1881 53),(R (R Z5356 u90 90) u112 112),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2739 117),Z6541,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z3762,(R Z7684 u64 64),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1175,Z4686,Z1175,Z1175⟩,⟨Z2029,(R (R Z5641 u32 32) u96 96),Z2029,Z2029⟩,⟨(R u120 Z2911 120),Z6727,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z602,(R Z4014 u78 78),Z602,Z602⟩,⟨Z1410,(R Z4848 u78 78),Z1410,Z1410⟩,⟨Z2238,Z6046,Z2238,Z2238⟩,⟨Z3085,Z6907,Z3085,Z3085⟩⟩,⟨⟨(R u16 Z771 16),Z4218,(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R Z1603 u96 96),(R (R Z5081 u90 90) u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2560,Z6278,Z2560,Z2560⟩,⟨(R u120 Z3301 120),(R Z7091 u74 74),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3384,(R (R Z7142 u47 47) u74 74),(R u1 Z17 1)⟩,⟨Z887,(R Z4291 u90 90),Z887,Z887⟩,⟨(R u106 Z1755 106),Z5192,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2647,(R Z6400 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z180 1),Z3613,Z7393,(R u1 Z180 1)⟩,⟨Z1101,(R Z4522 u109 109),Z1101,Z1101⟩,⟨Z1954,(R Z5552 u112 112),Z1954,Z1954⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6582,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u1 Z401 1),Z3837,(R Z7762 u64 64),(R u1 Z401 1)⟩,⟨Z1235,(R Z4745 u78 78),Z1235,Z1235⟩,⟨(R u57 Z2095 57),(R Z5800 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2938 121),(R Z6778 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u16 Z656 16),(R Z4048 u78 78),(R u16 Z656 16),(R u16 Z656 16)⟩,⟨Z1481,(R (R Z4887 u78 78) u112 112),Z1481,Z1481⟩,⟨(R u106 Z2284 106),(R Z6126 u74 74),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3105,Z6972,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z35,Z3430,(R Z7187 u64 64),Z35⟩,⟨Z956,Z4418,Z956,Z956⟩,⟨Z1815,(R (R Z5245 u32 32) u96 96),Z1815,Z1815⟩,⟨Z2690,Z6450,Z2690,Z2690⟩⟩,⟨⟨Z250,Z3677,Z7567,Z250⟩,⟨Z1123,Z4610,Z1123,Z1123⟩,⟨Z1975,(R (R Z5597 u32 32) u96 96),Z1975,Z1975⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6642 u47 47),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z515,Z3879,(R Z7836 u64 64),Z515⟩,⟨Z1305,(R Z4781 u78 78),Z1305,Z1305⟩,⟨(R u106 (R Z2184 u74 74) 106),Z5861,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u121 Z2974 121),Z6844,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u16 Z706 16),Z4102,(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1510,(R (R Z4979 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2363,Z6178,Z2363,Z2363⟩,⟨Z3197,Z7018,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3505,(R Z7275 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1853 68),(R (R Z5333 u90 90) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2724 53),Z6506,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z315,Z3727,Z7647,Z315⟩,⟨Z1157,(R Z4650 u112 112),Z1157,Z1157⟩,⟨Z2014,(R (R (R Z5626 u32 32) u96 96) u109 109),Z2014,Z2014⟩,⟨(R u120 Z2899 120),Z6694,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u4 Z554 4),(R Z3978 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1384 91),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2222,Z5998,Z2222,Z2222⟩,⟨(R u121 Z3037 121),(R Z6877 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z749,(R Z4162 u112 112),Z749,Z749⟩,⟨Z1573,(R Z5031 u109 109),Z1573,Z1573⟩,⟨(R u16 Z2469 16),Z6238,(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3243,(R Z7056 u74 74),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3570,(R Z7350 u47 47),(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),(R (R Z4465 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1907 117),(R Z5388 u90 90),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2743 117),Z6548,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3780,(R Z7694 u47 47),(R u4 Z346 4)⟩,⟨Z1179,Z4692,Z1179,Z1179⟩,⟨Z2039,(R (R Z5646 u32 32) u96 96),Z2039,Z2039⟩,⟨(R u57 Z2918 57),(R Z6736 u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z607,(R (R Z4023 u78 78) u112 112),Z607,Z607⟩,⟨(R Z1420 u32 32),(R Z4856 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2242,Z6061,Z2242,Z2242⟩,⟨Z3089,Z6912,Z3089,Z3089⟩⟩,⟨⟨(R (R u16 Z781 16) u32 32),(R Z4228 u112 112),(R (R u16 Z781 16) u32 32),(R (R u16 Z781 16) u32 32)⟩,⟨(R u65 Z1689 65),Z5114,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,(R Z6290 u64 64),Z2585,Z2585⟩,⟨Z3321,(R Z7108 u74 74),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R (R Z7127 u64 64) u74 74),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R Z4258 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,(R (R Z5121 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2607,Z6362,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z166 68),Z3586,Z7356,(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),Z4478,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1925,(R Z5417 u90 90),Z1925,Z1925⟩,⟨(R u117 Z2749 117),Z6554,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3791,(R Z7740 u64 64),(R u68 Z361 68)⟩,⟨(R Z1205 u56 56),Z4726,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2053 u56 56),(R Z5684 u109 109),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2927 57),(R Z6742 u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z637,(R Z4028 u78 78),Z637,Z637⟩,⟨Z1450,(R Z4873 u78 78),Z1450,Z1450⟩,⟨Z2261,Z6082,Z2261,Z2261⟩,⟨Z3094,Z6923,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3412,(R Z7159 u74 74),(R u65 Z23 65)⟩,⟨(R Z915 u90 90),(R Z4306 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1787,Z5226,Z1787,Z1787⟩,⟨Z2660,Z6412,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z207 65),Z3637,Z7502,(R u65 Z207 65)⟩,⟨Z1108,Z4542,Z1108,Z1108⟩,⟨Z1963,(R Z5571 u112 112),Z1963,Z1963⟩,⟨(R u117 Z2786 117),Z6602,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3860,(R Z7768 u64 64),(R u65 Z431 65)⟩,⟨(R u57 Z1254 57),(R (R Z4752 u78 78) u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5814,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2943 121),Z6802,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 Z663 16),(R (R Z4071 u32 32) u96 96),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1495,(R Z4896 u78 78),Z1495,Z1495⟩,⟨(R Z2319 u47 47),(R Z6138 u74 74),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6991 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3471,(R Z7247 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z4426 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1825 4),(R Z5278 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2697 120),Z6466,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R Z276 u78 78),Z3686,Z7586,(R Z276 u78 78)⟩,⟨Z1128,(R (R Z4622 u109 109) u112 112),Z1128,Z1128⟩,⟨(R Z2001 u47 47),(R (R Z5605 u32 32) u96 96),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2844 117),Z6658,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z523,Z3884,(R Z7845 u64 64),Z523⟩,⟨(R u91 Z1368 91),(R (R Z4796 u78 78) u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2189,(R Z5958 u74 74),Z2189,Z2189⟩,⟨(R u57 Z3000 57),Z6852,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u16 Z713 16),Z4120,(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R Z1526 u32 32),(R (R Z4985 u32 32) u96 96),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2444,Z6196,Z2444,Z2444⟩,⟨Z3204,(R Z7031 u47 47),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3533,Z7310,(R u4 Z147 4)⟩,⟨(R u68 Z1012 68),(R (R Z4446 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1862 68),(R (R (R (R Z5344 u32 32) u90 90) u96 96) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2729 53),Z6526,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z328,Z3737,(R Z7657 u47 47),Z328⟩,⟨Z1163,(R Z4668 u112 112),Z1163,Z1163⟩,⟨Z2022,(R (R (R Z5632 u32 32) u96 96) u112 112),Z2022,Z2022⟩,⟨(R u120 Z2904 120),(R (R Z6708 u47 47) u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u91 Z1389 91),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2228,(R Z6018 u47 47),Z2228,Z2228⟩,⟨Z3052,(R Z6884 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R Z754 u80 80),Z4182,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1593,Z5046,Z1593,Z1593⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6254,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3259,(R Z7064 u74 74),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3359,(R Z7132 u74 74),(R u1 Z10 1)⟩,⟨(R u65 Z851 65),(R Z4266 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1734 u42 42),(R (R Z5126 u32 32) u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2613,Z6374,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z170 68),Z3593,(R Z7361 u64 64),(R u68 Z170 68)⟩,⟨Z1087,Z4490,Z1087,Z1087⟩,⟨Z1937,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1937,Z1937⟩,⟨(R u53 Z2758 53),Z6562,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3801,(R Z7751 u47 47),(R u68 Z373 68)⟩,⟨Z1209,(R Z4734 u78 78),Z1209,Z1209⟩,⟨(R u120 Z2059 120),(R Z5718 u112 112),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2931 121),(R (R Z6747 u64 64) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4040 u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1472,(R (R Z4878 u78 78) u109 109),Z1472,Z1472⟩,⟨(R Z2268 u42 42),(R Z6098 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3098,Z6946,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3418,(R Z7168 u74 74),(R u65 Z28 65)⟩,⟨(R Z938 u27 27),(R (R Z4372 u32 32) u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1791,(R (R Z5236 u32 32) u96 96),Z1791,Z1791⟩,⟨Z2668,Z6426,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z214 65),Z3644,Z7512,(R u65 Z214 65)⟩,⟨Z1116,(R Z4590 u109 109),Z1116,Z1116⟩,⟨Z1968,(R (R Z5589 u32 32) u96 96),Z1968,Z1968⟩,⟨Z2806,(R Z6618 u47 47),Z2806,Z2806⟩⟩,⟨⟨Z461,Z3868,(R Z7791 u47 47),Z461⟩,⟨(R u121 Z1279 121),(R Z4757 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2164 106),(R Z5823 u109 109),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2947 57),(R Z6828 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 Z667 16),Z4078,(R u16 Z667 16),(R u16 Z667 16)⟩,⟨Z1499,(R Z4903 u78 78),Z1499,Z1499⟩,⟨Z2350,(R Z6150 u74 74),Z2350,Z2350⟩,⟨Z3175,Z7003,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3489,(R Z7256 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4434 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1833 4),(R Z5293 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2704 120),(R Z6482 u47 47),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z281,Z3694,(R Z7611 u64 64),Z281⟩,⟨Z1137,(R Z4630 u109 109),Z1137,Z1137⟩,⟨Z2007,(R (R (R Z5618 u32 32) u96 96) u112 112),Z2007,Z2007⟩,⟨(R u117 Z2848 117),(R Z6672 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z532,(R Z3911 u90 90),(R (R Z7852 u47 47) u64 64),Z532⟩,⟨(R u91 Z1374 91),(R (R Z4818 u78 78) u109 109),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2213,Z5978,Z2213,Z2213⟩,⟨(R u57 Z3011 57),Z6865,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z742,Z4134,Z742,Z742⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R Z4990 u32 32) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R (R Z2448 u109 109) u112 112),Z6210,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3209,(R Z7042 u74 74),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3546,Z7322,(R u4 Z154 4)⟩,⟨Z1023,(R (R Z4452 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u53 Z1874 53),(R (R (R Z5349 u32 32) u90 90) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2736 53),Z6534,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z333,Z3756,(R Z7677 u64 64),Z333⟩,⟨Z1169,Z4676,Z1169,Z1169⟩,⟨Z2026,(R (R (R Z5637 u32 32) u96 96) u112 112),Z2026,Z2026⟩,⟨(R u120 Z2908 120),Z6717,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4002 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1393 91),(R (R Z4842 u78 78) u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2235,(R Z6030 u74 74),Z2235,Z2235⟩,⟨(R Z3075 u64 64),(R (R Z6898 u47 47) u74 74),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u16 Z762 16),(R (R Z4202 u32 32) u96 96),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨(R u91 Z1597 91),(R (R Z5060 u32 32) u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6266,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3291,(R Z7085 u74 74),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3376,(R (R Z7136 u64 64) u74 74),(R u1 Z14 1)⟩,⟨Z879,(R (R Z4282 u90 90) u109 109),Z879,Z879⟩,⟨(R u106 Z1746 106),(R (R Z5165 u109 109) u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2639,(R Z6390 u47 47),Z2639,Z2639⟩⟩,⟨⟨(R u68 Z174 68),Z3599,Z7388,(R u68 Z174 68)⟩,⟨Z1097,Z4510,Z1097,Z1097⟩,⟨Z1949,(R (R Z5518 u32 32) u96 96),Z1949,Z1949⟩,⟨(R u53 Z2762 53),(R Z6568 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3808,(R Z7758 u64 64),(R u1 Z389 1)⟩,⟨(R u120 Z1221 120),(R Z4739 u78 78),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u120 Z2072 120),Z5750,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2935 121),Z6769,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u16 Z653 16),(R Z4044 u78 78),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1476,(R (R Z4883 u78 78) u112 112),Z1476,Z1476⟩,⟨Z2276,(R Z6114 u74 74),Z2276,Z2276⟩,⟨Z3102,Z6961,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3425,Z7179,(R u65 Z32 65)⟩,⟨(R Z943 u27 27),Z4398,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1808,(R (R Z5241 u32 32) u96 96),Z1808,Z1808⟩,⟨Z2680,Z6442,Z2680,Z2680⟩⟩,⟨⟨Z228,Z3651,(R Z7530 u64 64),Z228⟩,⟨Z1120,Z4600,Z1120,Z1120⟩,⟨Z1972,(R (R Z5593 u32 32) u96 96),Z1972,Z1972⟩,⟨(R u53 Z2820 53),Z6630,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z466 u42 42),Z3876,(R Z7827 u47 47),(R Z466 u42 42)⟩,⟨Z1299,(R Z4765 u78 78),Z1299,Z1299⟩,⟨(R u106 Z2176 106),(R Z5846 u112 112),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2953 57),Z6839,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z671,(R Z4092 u109 109),Z671,Z671⟩,⟨Z1507,(R (R (R Z4939 u32 32) u90 90) u96 96),Z1507,Z1507⟩,⟨Z2357,(R (R Z6166 u64 64) u74 74),Z2357,Z2357⟩,⟨(R Z3182 u64 64),Z7009,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3500,(R Z7264 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z989 4),(R (R (R Z4438 u32 32) u96 96) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1838 4),Z5310,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2710 120),Z6493,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z303,Z3722,Z7644,Z303⟩,⟨Z1152,(R Z4646 u109 109),Z1152,Z1152⟩,⟨Z2011,(R (R Z5623 u32 32) u96 96),Z2011,Z2011⟩,⟨(R u120 Z2894 120),(R Z6686 u64 64),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z546,Z3954,Z546,Z546⟩,⟨(R u91 Z1378 91),(R Z4825 u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2219,Z5990,Z2219,Z2219⟩,⟨(R u121 Z3028 121),Z6874,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z746,Z4146,Z746,Z746⟩,⟨Z1567,(R Z5005 u112 112),Z1567,Z1567⟩,⟨(R Z2452 u112 112),Z6226,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7049 u74 74),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3563,(R Z7342 u64 64),(R u4 Z158 4)⟩,⟨(R u53 Z1038 53),(R (R Z4461 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1885 53),(R Z5368 u90 90),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2740 117),Z6544,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3763,(R (R Z7686 u47 47) u64 64),(R u4 Z340 4)⟩,⟨Z1176,Z4689,Z1176,Z1176⟩,⟨Z2030,(R (R Z5642 u32 32) u96 96),Z2030,Z2030⟩,⟨(R u57 Z2914 57),(R Z6730 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z603,(R Z4016 u78 78),Z603,Z603⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z4850 u78 78),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2239,Z6050,Z2239,Z2239⟩,⟨Z3086,Z6908,Z3086,Z3086⟩⟩,⟨⟨(R u16 Z773 16),Z4220,(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1659,(R Z5087 u90 90),Z1659,Z1659⟩,⟨Z2576,(R Z6282 u47 47),Z2576,Z2576⟩,⟨(R (R Z3313 u96 96) u112 112),(R (R Z7094 u64 64) u74 74),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3385,(R Z7143 u74 74),(R u1 Z18 1)⟩,⟨Z888,(R Z4294 u90 90),Z888,Z888⟩,⟨Z1761,(R (R (R Z5195 u32 32) u90 90) u96 96),Z1761,Z1761⟩,⟨Z2648,Z6402,Z2648,Z2648⟩⟩,⟨⟨(R u1 Z181 1),Z3620,(R Z7394 u64 64),(R u1 Z181 1)⟩,⟨Z1102,(R Z4526 u112 112),Z1102,Z1102⟩,⟨Z1955,(R (R Z5559 u109 109) u112 112),Z1955,Z1955⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6590 u47 47),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u65 Z424 65),Z3840,(R Z7763 u47 47),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R Z4746 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2097 57),(R Z5801 u112 112),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2939 121),Z6794,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z657,Z4050,Z657,Z657⟩,⟨Z1484,(R (R Z4888 u78 78) u112 112),Z1484,Z1484⟩,⟨(R Z2293 u112 112),(R Z6129 u74 74),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6976,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3451,(R Z7214 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u91 Z958 91),(R (R Z4421 u32 32) u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1816,(R (R Z5246 u32 32) u96 96),Z1816,Z1816⟩,⟨(R Z2691 u56 56),Z6453,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z251,Z3679,Z7568,Z251⟩,⟨Z1124,Z4612,Z1124,Z1124⟩,⟨Z1976,(R (R Z5599 u32 32) u96 96),Z1976,Z1976⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6646,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R Z517 u27 27),Z3880,(R Z7837 u47 47),(R Z517 u27 27)⟩,⟨Z1309,(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),Z1309,Z1309⟩,⟨(R u106 (R Z2185 u74 74) 106),Z5866,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6845 u47 47),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u16 Z707 16),Z4104,(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1517,(R (R Z4980 u32 32) u96 96),Z1517,Z1517⟩,⟨Z2364,Z6182,Z2364,Z2364⟩,⟨Z3198,Z7020,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3506,(R Z7280 u47 47),(R u4 Z143 4)⟩,⟨(R u68 Z1004 68),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1854 68),(R Z5339 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2725 53),Z6510,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z316,Z3729,Z7648,Z316⟩,⟨Z1158,(R Z4654 u112 112),Z1158,Z1158⟩,⟨Z2016,(R (R (R Z5627 u32 32) u96 96) u109 109),Z2016,Z2016⟩,⟨(R u120 Z2900 120),(R Z6698 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u4 Z555 4),(R Z3982 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1385 91),(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2223,Z6002,Z2223,Z2223⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6878 u47 47),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z750,(R Z4164 u112 112),Z750,Z750⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5034 u109 109),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u16 Z2472 16),Z6242,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3245,(R Z7057 u74 74),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3581,(R Z7352 u64 64),(R u68 Z162 68)⟩,⟨(R u117 Z1059 117),(R (R Z4466 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1909 117),(R (R (R Z5390 u90 90) u109 109) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2744 117),Z6549,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3784,(R Z7696 u64 64),(R u4 Z347 4)⟩,⟨Z1180,Z4702,Z1180,Z1180⟩,⟨Z2041,(R (R Z5650 u32 32) u96 96),Z2041,Z2041⟩,⟨(R u57 Z2920 57),(R Z6737 u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z608,(R (R Z4024 u78 78) u112 112),Z608,Z608⟩,⟨(R u91 Z1429 91),(R Z4857 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2247,Z6062,Z2247,Z2247⟩,⟨Z3090,Z6913,Z3090,Z3090⟩⟩,⟨⟨(R (R u16 Z782 16) u32 32),Z4230,(R (R u16 Z782 16) u32 32),(R (R u16 Z782 16) u32 32)⟩,⟨(R u65 Z1692 65),(R (R Z5115 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2599,Z6350,Z2599,Z2599⟩,⟨Z3331,(R Z7114 u74 74),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3353,(R Z7128 u74 74),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4261 u32 32) u90 90) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,(R (R Z5122 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2608,Z6364,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z167 68),Z3587,Z7358,(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),(R Z4482 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1929,(R (R Z5509 u32 32) u96 96),Z1929,Z1929⟩,⟨(R u117 Z2750 117),(R Z6557 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3794,Z7743,(R u68 Z366 68)⟩,⟨(R (R Z1206 u32 32) u56 56),Z4730,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R Z2054 u56 56),(R Z5685 u109 109),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2928 57),(R Z6744 u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z639,(R Z4030 u78 78),Z639,Z639⟩,⟨Z1469,(R Z4874 u78 78),Z1469,Z1469⟩,⟨(R Z2264 u42 42),Z6086,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3095,Z6928,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3413,(R (R Z7162 u64 64) u74 74),(R u65 Z24 65)⟩,⟨(R Z916 u90 90),(R Z4308 u90 90),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1788,(R Z5228 u112 112),Z1788,Z1788⟩,⟨Z2661,Z6414,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z208 65),Z3639,Z7504,(R u65 Z208 65)⟩,⟨Z1110,Z4546,Z1110,Z1110⟩,⟨Z1964,Z5572,Z1964,Z1964⟩,⟨(R u117 Z2787 117),Z6606,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z436 u74 74),Z3861,Z7782,(R Z436 u74 74)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4754 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2123 121),Z5816,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2944 121),(R Z6805 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u16 Z664 16),(R (R Z4072 u32 32) u96 96),(R u16 Z664 16),(R u16 Z664 16)⟩,⟨Z1496,(R Z4897 u78 78),Z1496,Z1496⟩,⟨Z2320,(R Z6140 u74 74),Z2320,Z2320⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6997,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3472,Z7248,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z4427 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),Z5282,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2698 120),Z6470,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z277,Z3689,(R Z7587 u64 64),Z277⟩,⟨Z1129,(R (R Z4624 u109 109) u112 112),Z1129,Z1129⟩,⟨(R Z2003 u47 47),(R (R Z5606 u32 32) u96 96),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2845 117),(R Z6662 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u91 Z525 91),Z3885,(R (R Z7847 u47 47) u64 64),(R u91 Z525 91)⟩,⟨(R u91 Z1370 91),(R (R Z4797 u78 78) u90 90),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2198,Z5962,Z2198,Z2198⟩,⟨(R u57 Z3001 57),Z6854,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z716,Z4122,Z716,Z716⟩,⟨Z1535,(R (R Z4986 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2445,Z6198,Z2445,Z2445⟩,⟨Z3205,(R Z7033 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3534,(R Z7317 u47 47),(R u4 Z150 4)⟩,⟨(R u68 Z1013 68),(R (R Z4448 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1863 68),(R (R (R (R Z5345 u32 32) u90 90) u96 96) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2731 53),(R Z6530 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z329,Z3738,(R Z7659 u64 64),Z329⟩,⟨Z1164,(R Z4670 u112 112),Z1164,Z1164⟩,⟨Z2023,(R (R (R Z5633 u32 32) u96 96) u112 112),Z2023,Z2023⟩,⟨(R u120 Z2905 120),(R Z6710 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R u91 Z1390 91),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2230,Z6022,Z2230,Z2230⟩,⟨Z3072,(R Z6891 u74 74),Z3072,Z3072⟩⟩,⟨⟨(R Z755 u80 80),Z4186,(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1594,Z5049,Z1594,Z1594⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6256,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3260,(R (R Z7065 u47 47) u74 74),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3372,(R Z7133 u74 74),(R u1 Z11 1)⟩,⟨Z859,(R Z4270 u90 90),Z859,Z859⟩,⟨(R Z1736 u42 42),(R Z5141 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2623,Z6378,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z171 68),Z3594,Z7366,(R u68 Z171 68)⟩,⟨Z1088,Z4494,Z1088,Z1088⟩,⟨Z1939,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1939,Z1939⟩,⟨(R u53 Z2759 53),Z6564,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3803,(R Z7753 u64 64),(R u68 Z379 68)⟩,⟨(R u120 Z1212 120),(R (R Z4735 u78 78) u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2062 120),(R Z5732 u112 112),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2932 121),Z6754,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4041 u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1473,(R (R Z4880 u78 78) u109 109),Z1473,Z1473⟩,⟨(R u106 Z2270 106),(R Z6100 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3099,Z6952,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3420,(R (R Z7169 u64 64) u74 74),(R u65 Z29 65)⟩,⟨Z940,Z4374,Z940,Z940⟩,⟨Z1802,(R (R Z5238 u32 32) u96 96),Z1802,Z1802⟩,⟨Z2669,Z6430,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z218 65),Z3645,Z7520,(R u65 Z218 65)⟩,⟨Z1117,(R Z4594 u112 112),Z1117,Z1117⟩,⟨Z1969,(R (R (R Z5590 u32 32) u96 96) u109 109),Z1969,Z1969⟩,⟨(R u53 Z2817 53),Z6622,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z462 u42 42),Z3873,(R (R Z7795 u47 47) u64 64),(R Z462 u42 42)⟩,⟨(R u121 Z1280 121),(R Z4759 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2167 106),(R Z5835 u109 109),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2948 57),Z6829,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 Z668 16),Z4080,(R u16 Z668 16),(R u16 Z668 16)⟩,⟨Z1500,(R (R Z4908 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2351,(R Z6154 u74 74),Z2351,Z2351⟩,⟨(R Z3179 u64 64),Z7005,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3493,Z7259,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4435 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1834 4),(R Z5296 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2705 120),Z6486,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z290,Z3696,Z7633,Z290⟩,⟨Z1138,(R Z4638 u109 109),Z1138,Z1138⟩,⟨Z2008,(R (R Z5619 u32 32) u96 96),Z2008,Z2008⟩,⟨(R u120 Z2890 120),Z6674,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z3922 u32 32) u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1375 91),(R (R Z4819 u78 78) u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2214 u47 47),Z5982,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z3013 57),Z6869,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z743,(R (R Z4138 u32 32) u96 96),Z743,Z743⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z4994 u109 109),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R Z2449 u109 109) u112 112),Z6214,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3211,(R Z7043 u74 74),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3547,Z7328,(R u4 Z155 4)⟩,⟨(R u53 Z1027 53),(R (R Z4457 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1877 53),(R (R (R Z5350 u32 32) u90 90) u96 96),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2737 117),Z6537,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z334,Z3758,(R Z7681 u64 64),Z334⟩,⟨Z1172,Z4682,Z1172,Z1172⟩,⟨Z2027,(R (R Z5638 u32 32) u96 96),Z2027,Z2027⟩,⟨(R u120 Z2909 120),Z6719,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4006 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1394,(R Z4843 u78 78),Z1394,Z1394⟩,⟨Z2236,Z6034,Z2236,Z2236⟩,⟨Z3083,(R (R Z6900 u64 64) u74 74),Z3083,Z3083⟩⟩,⟨⟨(R u16 Z765 16),(R (R Z4204 u32 32) u96 96),(R u16 Z765 16),(R u16 Z765 16)⟩,⟨(R u91 Z1598 91),(R (R (R Z5075 u32 32) u90 90) u96 96),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6270,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R u120 Z3292 120),(R Z7086 u74 74),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3378,(R Z7137 u74 74),(R u1 Z15 1)⟩,⟨Z882,(R (R Z4286 u90 90) u112 112),Z882,Z882⟩,⟨(R u106 Z1749 106),(R Z5173 u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2645,Z6394,Z2645,Z2645⟩⟩,⟨⟨Z175,Z3602,(R Z7391 u64 64),Z175⟩,⟨Z1098,Z4518,Z1098,Z1098⟩,⟨Z1951,(R (R Z5519 u32 32) u96 96),Z1951,Z1951⟩,⟨(R u53 Z2763 53),Z6570,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3823,Z7759,(R u1 Z392 1)⟩,⟨(R u120 Z1224 120),(R (R Z4743 u78 78) u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2078 u112 112),(R (R Z5789 u109 109) u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2936 121),Z6775,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u16 Z654 16),(R Z4046 u78 78),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1478,(R (R Z4884 u78 78) u112 112),Z1478,Z1478⟩,⟨Z2278,(R Z6118 u74 74),Z2278,Z2278⟩,⟨Z3103,(R Z6968 u47 47),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3427,Z7184,(R u65 Z33 65)⟩,⟨(R u91 Z952 91),Z4414,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1813,(R (R Z5242 u32 32) u96 96),Z1813,Z1813⟩,⟨Z2681,(R Z6446 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z248,Z3671,(R Z7538 u64 64),Z248⟩,⟨Z1121,Z4602,Z1121,Z1121⟩,⟨Z1973,(R (R Z5595 u32 32) u96 96),Z1973,Z1973⟩,⟨(R u53 Z2821 53),Z6634,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z493,Z3877,(R Z7829 u64 64),Z493⟩,⟨Z1300,(R Z4767 u78 78),Z1300,Z1300⟩,⟨(R u106 Z2179 106),(R Z5852 u112 112),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2955 57),Z6842,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z677,(R Z4094 u112 112),Z677,Z677⟩,⟨Z1508,(R (R Z4966 u32 32) u96 96),Z1508,Z1508⟩,⟨Z2358,(R (R Z6168 u64 64) u74 74),Z2358,Z2358⟩,⟨Z3183,Z7014,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3501,Z7265,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z990 4),(R (R (R Z4439 u32 32) u96 96) u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1848 68),Z5312,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2716,Z6494,Z2716,Z2716⟩⟩,⟨⟨Z304,Z3725,Z7645,Z304⟩,⟨Z1153,(R Z4648 u109 109),Z1153,Z1153⟩,⟨Z2012,(R (R Z5624 u32 32) u96 96),Z2012,Z2012⟩,⟨(R u120 Z2895 120),(R Z6688 u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u4 Z548 4),(R Z3974 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1379 91),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2220,Z5992,Z2220,Z2220⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6875 u47 47),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z747,Z4154,Z747,Z747⟩,⟨Z1568,(R (R Z5029 u109 109) u112 112),Z1568,Z1568⟩,⟨Z2465,(R Z6230 u64 64),Z2465,Z2465⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7050 u47 47) u74 74),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3566,Z7343,(R u68 Z159 68)⟩,⟨(R u117 Z1053 117),(R (R Z4462 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1900 117),(R (R Z5383 u90 90) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2741 117),Z6545,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3775,(R Z7687 u64 64),(R u4 Z341 4)⟩,⟨Z1177,Z4690,Z1177,Z1177⟩,⟨Z2032,(R (R Z5644 u32 32) u96 96),Z2032,Z2032⟩,⟨(R u57 Z2916 57),(R Z6732 u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z605,(R (R Z4018 u78 78) u109 109),Z605,Z605⟩,⟨(R Z1418 u27 27),(R (R Z4851 u78 78) u109 109),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2240,Z6054,Z2240,Z2240⟩,⟨Z3087,Z6910,Z3087,Z3087⟩⟩,⟨⟨(R (R u16 Z779 16) u32 32),(R Z4222 u109 109),(R (R u16 Z779 16) u32 32),(R (R u16 Z779 16) u32 32)⟩,⟨(R u1 Z1663 1),(R (R Z5102 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,(R Z6284 u47 47),Z2581,Z2581⟩,⟨Z3317,(R Z7096 u74 74),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3386,(R (R Z7144 u64 64) u74 74),(R u65 Z20 65)⟩,⟨(R Z911 u90 90),(R Z4296 u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1765,(R (R Z5201 u90 90) u112 112),Z1765,Z1765⟩,⟨Z2649,Z6406,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z186 1),Z3632,(R (R Z7396 u47 47) u64 64),(R u1 Z186 1)⟩,⟨Z1104,(R Z4528 u112 112),Z1104,Z1104⟩,⟨Z1957,(R Z5560 u109 109),Z1957,Z1957⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6594,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u65 Z427 65),Z3854,Z7764,(R u65 Z427 65)⟩,⟨(R u57 Z1244 57),(R Z4748 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2102 57),Z5805,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2940 121),Z6795,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z658,(R Z4058 u90 90),Z658,Z658⟩,⟨Z1485,(R Z4889 u78 78),Z1485,Z1485⟩,⟨Z2313,(R Z6130 u74 74),Z2313,Z2313⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6978,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3458,(R Z7226 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z961 91),(R (R Z4422 u32 32) u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1817,(R Z5250 u109 109),Z1817,Z1817⟩,⟨(R Z2692 u56 56),Z6454,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z254,Z3680,(R Z7575 u47 47),Z254⟩,⟨Z1125,Z4614,Z1125,Z1125⟩,⟨Z1977,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1977,Z1977⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6650 u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R Z518 u27 27),Z3881,(R Z7839 u64 64),(R Z518 u27 27)⟩,⟨Z1310,(R (R Z4787 u78 78) u90 90),Z1310,Z1310⟩,⟨(R u106 (R Z2186 u74 74) 106),Z5868,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u121 Z2977 121),Z6846,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z708 16),Z4110,(R u16 Z708 16),(R u16 Z708 16)⟩,⟨Z1518,(R (R Z4982 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2368,Z6190,Z2368,Z2368⟩,⟨Z3199,(R Z7021 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3527,(R Z7287 u47 47),(R u4 Z144 4)⟩,⟨(R u68 Z1006 68),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1857 68),(R (R (R Z5340 u32 32) u90 90) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2726 53),Z6514,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z321,Z3732,(R Z7649 u47 47),Z321⟩,⟨Z1160,(R Z4656 u112 112),Z1160,Z1160⟩,⟨Z2018,(R (R (R Z5629 u32 32) u96 96) u109 109),Z2018,Z2018⟩,⟨(R u120 Z2901 120),(R Z6700 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R Z3986 u78 78) u90 90),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u91 Z1386 91),(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2224,Z6006,Z2224,Z2224⟩,⟨(R u121 Z3039 121),Z6879,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z751,Z4166,Z751,Z751⟩,⟨(R u91 Z1590 91),(R Z5035 u109 109),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6246,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3247,(R Z7058 u74 74),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3582,Z7353,(R u68 Z163 68)⟩,⟨(R u117 Z1062 117),(R (R Z4467 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1913 117),(R (R Z5397 u90 90) u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2745 117),Z6550,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z3786,(R (R Z7731 u47 47) u64 64),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1181,Z4704,Z1181,Z1181⟩,⟨Z2045,(R (R Z5651 u32 32) u96 96),Z2045,Z2045⟩,⟨(R u57 Z2921 57),(R Z6738 u74 74),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z609,(R Z4025 u78 78),Z609,Z609⟩,⟨(R u91 Z1430 91),(R Z4858 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2248,Z6070,Z2248,Z2248⟩,⟨Z3091,(R Z6914 u47 47),Z3091,Z3091⟩⟩,⟨⟨(R (R u16 Z783 16) u32 32),Z4236,(R (R u16 Z783 16) u32 32),(R (R u16 Z783 16) u32 32)⟩,⟨(R u65 Z1698 65),(R (R Z5118 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2600,Z6354,Z2600,Z2600⟩,⟨Z3337,(R (R Z7117 u64 64) u74 74),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3355,(R Z7129 u74 74),(R u1 Z8 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4262 u32 32) u90 90) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1718,(R (R Z5124 u32 32) u96 96),Z1718,Z1718⟩,⟨Z2610,Z6366,Z2610,Z2610⟩⟩,⟨⟨(R u68 Z168 68),Z3589,(R Z7359 u47 47),(R u68 Z168 68)⟩,⟨Z1070,(R Z4486 u112 112),Z1070,Z1070⟩,⟨Z1931,(R (R Z5510 u32 32) u96 96),Z1931,Z1931⟩,⟨(R u117 Z2751 117),(R Z6558 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3799,(R Z7747 u64 64),(R u68 Z367 68)⟩,⟨(R (R Z1207 u32 32) u56 56),Z4732,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R Z2055 u56 56),(R Z5691 u112 112),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2929 57),(R (R Z6745 u47 47) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4032 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1470,(R Z4875 u78 78),Z1470,Z1470⟩,⟨(R Z2266 u42 42),(R Z6090 u47 47),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3096,(R Z6929 u47 47),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3415,(R (R Z7166 u64 64) u74 74),(R u65 Z25 65)⟩,⟨Z917,(R Z4310 u90 90),Z917,Z917⟩,⟨Z1789,Z5232,Z1789,Z1789⟩,⟨Z2665,Z6418,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z212 65),Z3641,Z7510,(R u65 Z212 65)⟩,⟨Z1113,Z4550,Z1113,Z1113⟩,⟨Z1965,Z5586,Z1965,Z1965⟩,⟨(R u117 Z2788 117),Z6610,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z446,Z3862,Z7783,Z446⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2125 121),(R (R Z5821 u109 109) u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2945 121),Z6819,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u16 Z665 16),Z4074,(R u16 Z665 16),(R u16 Z665 16)⟩,⟨Z1497,(R Z4901 u78 78),Z1497,Z1497⟩,⟨(R Z2321 u47 47),(R Z6142 u74 74),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6998 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3475,Z7253,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z4428 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),Z5283,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2699 120),Z6474,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R Z279 u78 78),Z3691,(R Z7596 u64 64),(R Z279 u78 78)⟩,⟨Z1134,(R Z4626 u109 109),Z1134,Z1134⟩,⟨Z2004,(R (R Z5607 u32 32) u96 96),Z2004,Z2004⟩,⟨(R u117 Z2846 117),Z6666,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u91 Z529 91),Z3886,(R Z7849 u47 47),(R u91 Z529 91)⟩,⟨(R u91 Z1372 91),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2210 u47 47),Z5966,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3002 57),(R Z6855 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z719,(R Z4126 u90 90),Z719,Z719⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z4988 u32 32) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2446,Z6202,Z2446,Z2446⟩,⟨Z3206,(R (R Z7035 u47 47) u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3540,(R Z7319 u64 64),(R u4 Z152 4)⟩,⟨(R u68 Z1015 68),(R (R Z4449 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1864 68),(R (R (R Z5346 u32 32) u90 90) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2732 53),(R Z6532 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z330,Z3739,(R Z7666 u64 64),Z330⟩,⟨Z1165,(R Z4672 u112 112),Z1165,Z1165⟩,⟨Z2024,(R (R (R Z5635 u32 32) u96 96) u112 112),Z2024,Z2024⟩,⟨(R u120 Z2906 120),(R Z6712 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1391 91),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2232,(R Z6026 u64 64),Z2232,Z2232⟩,⟨(R Z3073 u64 64),(R Z6892 u74 74),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z756 u80 80),(R Z4190 u90 90),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1595,Z5050,Z1595,Z1595⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6258,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3261,(R (R Z7067 u64 64) u74 74),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3373,(R (R Z7134 u47 47) u74 74),(R u1 Z12 1)⟩,⟨Z864,(R Z4272 u90 90),Z864,Z864⟩,⟨(R Z1738 u42 42),(R Z5158 u112 112),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2634,Z6382,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z172 68),Z3595,(R Z7367 u47 47),(R u68 Z172 68)⟩,⟨Z1090,Z4502,Z1090,Z1090⟩,⟨Z1945,(R (R Z5515 u32 32) u96 96),Z1945,Z1945⟩,⟨(R u53 Z2760 53),(R Z6565 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z384 u80 80),Z3805,Z7755,(R Z384 u80 80)⟩,⟨(R u120 Z1215 120),(R Z4737 u78 78),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u120 Z2066 120),(R Z5736 u112 112),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2933 121),Z6760,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4042 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1474,(R (R Z4881 u78 78) u109 109),Z1474,Z1474⟩,⟨(R u106 Z2271 106),(R Z6102 u74 74),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3100,Z6957,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3422,(R (R (R Z7171 u47 47) u64 64) u74 74),(R u65 Z30 65)⟩,⟨(R Z941 u27 27),Z4378,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1803,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1803,Z1803⟩,⟨Z2674,Z6434,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z219 65),Z3647,Z7522,(R u65 Z219 65)⟩,⟨Z1118,(R Z4596 u112 112),Z1118,Z1118⟩,⟨Z1970,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1970,Z1970⟩,⟨(R u53 Z2818 53),(R Z6626 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3874,(R Z7802 u64 64),(R Z464 u42 42)⟩,⟨Z1289,(R (R Z4760 u78 78) u109 109),Z1289,Z1289⟩,⟨(R u106 Z2173 106),(R Z5837 u109 109),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2950 57),Z6835,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z669,Z4086,Z669,Z669⟩,⟨Z1505,(R (R Z4924 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2352,(R (R Z6158 u47 47) u74 74),Z2352,Z2352⟩,⟨(R Z3180 u64 64),(R Z7006 u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3495,Z7261,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z4436 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1836 4),Z5304,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2706,(R Z6490 u64 64),Z2706,Z2706⟩⟩,⟨⟨Z301,Z3719,Z7641,Z301⟩,⟨Z1143,(R Z4642 u109 109),Z1143,Z1143⟩,⟨Z2009,(R (R Z5620 u32 32) u96 96),Z2009,Z2009⟩,⟨(R u120 Z2892 120),(R Z6678 u47 47),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u91 Z538 91),(R (R Z3923 u32 32) u96 96),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1376 91),(R Z4820 u78 78),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2215 u47 47),Z5986,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3026 121),Z6870,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z744,(R (R Z4140 u32 32) u96 96),Z744,Z744⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z5000,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R (R Z2450 u109 109) u112 112),Z6218,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7044 u74 74),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3548,Z7333,(R u4 Z156 4)⟩,⟨(R u53 Z1030 53),(R (R Z4458 u32 32) u96 96),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u53 Z1879 53),(R (R (R Z5351 u32 32) u90 90) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2738 117),Z6538,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3759,(R Z7682 u47 47),(R u4 Z335 4)⟩,⟨Z1174,Z4683,Z1174,Z1174⟩,⟨Z2028,(R (R Z5640 u32 32) u96 96),Z2028,Z2028⟩,⟨(R u120 Z2910 120),Z6725,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z599,(R Z4008 u78 78),Z599,Z599⟩,⟨Z1409,(R Z4846 u78 78),Z1409,Z1409⟩,⟨Z2237,Z6038,Z2237,Z2237⟩,⟨Z3084,Z6901,Z3084,Z3084⟩⟩,⟨⟨(R u16 Z767 16),Z4206,(R u16 Z767 16),(R u16 Z767 16)⟩,⟨Z1599,(R Z5079 u90 90),Z1599,Z1599⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6274,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R u120 Z3295 120),(R Z7087 u74 74),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3382,(R Z7141 u74 74),(R u1 Z16 1)⟩,⟨Z885,(R Z4290 u90 90),Z885,Z885⟩,⟨(R u106 Z1752 106),(R Z5176 u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2646,(R Z6398 u64 64),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z176 1),Z3611,(R Z7392 u47 47),(R u1 Z176 1)⟩,⟨Z1100,Z4520,Z1100,Z1100⟩,⟨Z1952,(R (R Z5520 u32 32) u96 96),Z1952,Z1952⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6578,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u1 Z398 1),Z3830,(R Z7760 u47 47),(R u1 Z398 1)⟩,⟨(R Z1229 u96 96),(R (R Z4744 u78 78) u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2083,(R Z5797 u112 112),Z2083,Z2083⟩,⟨(R u121 Z2937 121),(R Z6776 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u16 Z655 16),(R Z4047 u78 78),(R u16 Z655 16),(R u16 Z655 16)⟩,⟨Z1479,(R (R Z4886 u78 78) u112 112),Z1479,Z1479⟩,⟨(R u106 Z2282 106),(R Z6122 u74 74),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3104,(R Z6970 u64 64),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3428,(R Z7185 u47 47),(R u65 Z34 65)⟩,⟨(R u91 Z954 91),Z4416,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1814,(R (R Z5244 u32 32) u96 96),Z1814,Z1814⟩,⟨(R Z2689 u56 56),(R Z6448 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z249,Z3675,(R Z7549 u47 47),Z249⟩,⟨Z1122,Z4604,Z1122,Z1122⟩,⟨Z1974,(R (R Z5596 u32 32) u96 96),Z1974,Z1974⟩,⟨(R u53 Z2822 53),Z6638,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z514 u27 27),Z3878,(R Z7834 u47 47),(R Z514 u27 27)⟩,⟨Z1302,(R (R (R Z4771 u32 32) u78 78) u96 96),Z1302,Z1302⟩,⟨(R u106 Z2183 106),Z5856,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2973 121),Z6843,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z705,(R Z4096 u112 112),Z705,Z705⟩,⟨Z1509,(R Z4972 u112 112),Z1509,Z1509⟩,⟨Z2362,Z6170,Z2362,Z2362⟩,⟨Z3196,(R Z7015 u64 64),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3503,(R Z7271 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z999 68),(R (R (R Z4440 u32 32) u96 96) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1851 68),(R (R (R Z5327 u32 32) u90 90) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2721 53),Z6502,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z306,Z3726,Z7646,Z306⟩,⟨Z1155,(R Z4649 u112 112),Z1155,Z1155⟩,⟨Z2013,(R (R (R (R Z5625 u32 32) u96 96) u109 109) u112 112),Z2013,Z2013⟩,⟨(R u120 Z2896 120),(R Z6690 u47 47),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z3976 u78 78),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u91 Z1381 91),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2221,Z5994,Z2221,Z2221⟩,⟨(R u121 Z3036 121),Z6876,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z748,(R Z4158 u109 109),Z748,Z748⟩,⟨Z1569,(R Z5030 u109 109),Z1569,Z1569⟩,⟨(R u16 Z2467 16),(R Z6232 u64 64),(R u16 Z2467 16),(R u16 Z2467 16)⟩,⟨(R Z3237 u47 47),(R (R Z7052 u64 64) u74 74),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3568,Z7349,(R u68 Z160 68)⟩,⟨(R u117 Z1056 117),(R (R Z4464 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1903 117),(R Z5387 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2742 117),Z6546,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z3778,Z7688,(R u16 (R u4 Z345 4) 16)⟩,⟨Z1178,Z4691,Z1178,Z1178⟩,⟨Z2035,(R (R Z5645 u32 32) u96 96),Z2035,Z2035⟩,⟨(R u57 Z2917 57),(R Z6734 u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z606,(R (R Z4022 u78 78) u112 112),Z606,Z606⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z4853 u78 78),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2241,Z6058,Z2241,Z2241⟩,⟨Z3088,Z6911,Z3088,Z3088⟩⟩,⟨⟨(R u16 Z780 16),(R Z4226 u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u1 Z1672 1),(R Z5108 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2582,Z6286,Z2582,Z2582⟩,⟨Z3319,(R Z7097 u74 74),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,(R Z7145 u74 74),(R u65 Z21 65)⟩,⟨Z913,(R Z4302 u90 90),Z913,Z913⟩,⟨Z1773,(R (R Z5222 u32 32) u96 96),Z1773,Z1773⟩,⟨Z2658,Z6409,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z202 65),Z3633,(R Z7500 u64 64),(R u65 Z202 65)⟩,⟨Z1105,Z4530,Z1105,Z1105⟩,⟨Z1959,(R Z5566 u112 112),Z1959,Z1959⟩,⟨(R u117 Z2784 117),(R Z6598 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3858,(R Z7765 u64 64),(R u65 Z428 65)⟩,⟨(R u57 Z1245 57),(R Z4749 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5808,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2941 121),Z6796,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z659,(R (R Z4069 u32 32) u96 96),Z659,Z659⟩,⟨Z1487,(R Z4893 u78 78),Z1487,Z1487⟩,⟨(R Z2316 u47 47),(R Z6132 u74 74),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6979 u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3469,Z7228,(R u4 (R u1 Z38 1) 4)⟩,⟨Z966,(R (R Z4424 u32 32) u96 96),Z966,Z966⟩,⟨Z1818,(R Z5251 u112 112),Z1818,Z1818⟩,⟨(R u120 Z2693 120),Z6456,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z264,Z3682,Z7576,Z264⟩,⟨Z1126,Z4616,Z1126,Z1126⟩,⟨Z1984,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1984,Z1984⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6652 u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R Z519 u27 27),Z3882,(R (R Z7841 u47 47) u64 64),(R Z519 u27 27)⟩,⟨Z1313,(R (R Z4793 u78 78) u90 90),Z1313,Z1313⟩,⟨(R u106 (R Z2187 u74 74) 106),Z5914,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6847 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u16 Z710 16),Z4112,(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1519,(R (R (R Z4983 u32 32) u96 96) u109 109),Z1519,Z1519⟩,⟨(R u106 Z2391 106),Z6193,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3200,Z7027,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3530,(R Z7289 u64 64),(R u4 Z145 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1859 68),(R (R (R Z5341 u32 32) u90 90) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2727 53),Z6518,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z322,Z3733,Z7650,Z322⟩,⟨Z1161,(R Z4662 u112 112),Z1161,Z1161⟩,⟨Z2020,(R (R (R Z5630 u32 32) u96 96) u109 109),Z2020,Z2020⟩,⟨(R u120 Z2902 120),(R Z6702 u47 47),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z3987 u78 78) u90 90),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1387 91),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2225,Z6010,Z2225,Z2225⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6880 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z752 u80 80),Z4170,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u91 Z1591 91),(R Z5040 u112 112),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2507,Z6250,Z2507,Z2507⟩,⟨Z3256,(R Z7060 u74 74),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3583,Z7354,(R u68 Z164 68)⟩,⟨(R u117 Z1064 117),(R (R Z4468 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1919 u109 109),(R (R Z5398 u90 90) u112 112),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2747 117),Z6552,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z3787,Z7736,(R u16 (R u4 Z352 4) 16)⟩,⟨Z1182,Z4706,Z1182,Z1182⟩,⟨(R Z2051 u56 56),(R (R Z5652 u32 32) u96 96),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 Z2922 57),(R Z6739 u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z615,(R Z4026 u78 78),Z615,Z615⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z4870 u78 78),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2249,Z6074,Z2249,Z2249⟩,⟨Z3092,(R Z6916 u64 64),Z3092,Z3092⟩⟩,⟨⟨(R (R u16 Z784 16) u32 32),Z4242,(R (R u16 Z784 16) u32 32),(R (R u16 Z784 16) u32 32)⟩,⟨(R u65 Z1700 65),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2601,Z6358,Z2601,Z2601⟩,⟨Z3341,(R Z7118 u74 74),Z3341,Z3341⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38440 ok38440)
